"""Independent finite checks of SphericalCaps.md with python-flint 0.9.0.

Compute orthogonal polynomials by solving rational moment systems.
Enclose every node by sign changes. Use the unreduced quadratic form
before the interpolation identities to certify transverse positivity.
"""
from collections import Counter
from functools import cache

import flint
from flint import arb, arb_poly, ctx, fmpq, fmpq_mat, fmpq_poly

ctx.prec = 288
counts = Counter()
X = arb_poly([0, 1])
ZERO = arb(0)
ONE = arb(1)
TOL = ONE / (2**40)


def check(ok, *info):
    if not ok:
        raise ArithmeticError(info)


def close(x, *info):
    check(x.contains(0) and x.abs_upper() < TOL, x, *info)


@cache
def moment(d, j):
    if j == 0:
        return fmpq(1)
    if j % 2:
        return fmpq(0)
    return moment(d, j - 2) * fmpq(j - 1, j + d - 1)


@cache
def orthogonal(d, n):
    matrix = fmpq_mat([[moment(d, i+j) for j in range(n)] for i in range(n)])
    rhs = fmpq_mat([[-moment(d, n+i)] for i in range(n)])
    coeff = matrix.solve(rhs)
    poly = fmpq_poly([coeff[i, 0] for i in range(n)] + [1])
    counts["rational polynomials"] += 1
    return poly / poly(1)


def integrate(d, poly):
    return sum((poly[j]*arb(moment(d, j)) for j in range(len(poly))), ZERO)


def roots(poly):
    # FLINT supplies proposals. Each real interval is checked independently
    # by opposite signs and the degree count, even at a rational node.
    centers = sorted((v.real.mid() for v, _ in poly.complex_roots()), key=float)
    check(len(centers) == poly.degree(), poly)
    f = arb_poly(poly)
    out = []
    radius = ONE / 2**240
    for c in centers:
        left, right = c - radius, c + radius
        check(f(left)*f(right) < 0, "isolation", poly, c)
        iv = left.union(right)
        check(not out or out[-1] < iv, "separation")
        out.append(iv)
    counts["root intervals"] += len(out)
    return out


def power_int(x, exponent):
    # Arb's general real power can be indeterminate across zero.
    v = ONE
    for _ in range(exponent):
        v *= x
    return v


def p(x):
    return 1 - x*x


def cap(d, x):
    # (1-t)/2 has the symmetric beta law with parameters d/2.
    return ((1-x)/2).beta_lower(arb(d)/2, arb(d)/2, 1)


def flux(d, u, v, z):
    # Use implicit differentiation of the actual polynomial, not (7) or (9).
    poly = v + z*u
    nodes = roots(poly)
    a, b = nodes[0], nodes[-1]
    dp = arb_poly(poly.derivative())
    base = arb_poly(u)
    va, vb = base(a)/dp(a), base(b)/dp(b)
    check(va > 0 and vb > 0, "speeds")
    return p(a)**(d-2)*va**2 - p(b)**(d-2)*vb**2, nodes


def locate(d, n, u, v, r):
    lo, hi = fmpq(n+1, n+d-1), fmpq(1)
    left, nl = flux(d, u, v, lo)
    check(left > 0, "turning point", d, n)
    nh = None
    for _ in range(171):
        mid = (hi+lo)/2
        diff, nm = flux(d, u, v, mid)
        if diff > 0:
            lo, nl = mid, nm
        elif diff < 0:
            hi, nh = mid, nm
        else:
            raise ArithmeticError(("flux sign", d, n, mid, diff))
    check(nh is not None and hi-lo < fmpq(1, 2**170), d, n)
    # Opposite signs bracket a stationary parameter. All nodes move
    # monotonically by interlacing, so the endpoint intervals suffice.
    nodes = [x.union(y) for x, y in zip(nl, nh, strict=True)]
    a, b = nodes[0], nodes[-1]
    check(-1 < a < -b and r < b < 1, "caps", d, n)
    gain = cap(d, r) - cap(d, -a) - cap(d, b)
    check(gain > 0, "area", d, n, gain)
    counts["strict improvements"] += 1
    if n in (1, 4, 8) and d in (3, 4, 7, 16):
        print(f"d={d:2} n={n:2}   z={float(lo):.11g}   "
              f"area saved={float(gain):.9g}")
    return nodes


def prod(polys):
    result = arb_poly([1])
    for poly in polys:
        result *= poly
    return result


def quadrature(d, nodes, k):
    weights = []
    for j, x in enumerate(nodes):
        q = prod(X-y for i, y in enumerate(nodes) if j != i)
        lam = integrate(d, q*q)/(q(x)**2)
        check(lam > 0, "quadrature positivity", j)
        weights.append(lam)
    for power in range(k+1):
        error = sum(lam*(power_int(x, power)) for lam, x in zip(weights, nodes, strict=True))
        close(error-arb(moment(d, power)), d, k, power)
        counts["quadrature moments"] += 1
    return weights


def positive_definite(mat):
    # Symmetric elimination with interval pivots. No spectral tolerance.
    while mat:
        a = mat[0][0]
        check(a > 0, "nonpositive or uncertain pivot", a)
        counts["positive pivots"] += 1
        mat = [[mat[i][j]-mat[i][0]*mat[0][j]/a
                for j in range(1, len(mat))] for i in range(1, len(mat))]
    counts["positive matrices"] += 1


def profile(d, k, nodes, pole=False):
    """Use actual derivatives in the implicit boundary expansion.

    In degree zero we require all end traces to vanish. In degree
    one use A(b)=0 as a complement to rotations. In degree two and
    above test all polynomial coefficients with no constraints.
    """
    even = (k % 2 == 0)
    a, b = nodes[0], nodes[-1]
    inner = list(range(int(even), len(nodes)-1))
    ends = ([0] if even and not pole else []) + [len(nodes)-1]
    S = (X-b)*(X-a) if even else X-b
    Q = prod(X-nodes[i] for i in inner)
    f = S*Q*Q
    check(f.degree() == k, "degree")
    close(integrate(d, f), "mean")
    weights = quadrature(d, nodes, k)
    if pole:
        close(weights[0]*Q(a)**2/(weights[-1]*Q(b)**2)-(1-b)/2, "pole")
    elif even:
        close((p(a)/p(b))**(arb(d-2)/2) -
              weights[0]*Q(a)**2/(weights[-1]*Q(b)**2), "balance")
    fp = f.derivative()
    fpp = fp.derivative()

    def energy(ell, A):
        # H(t) = Q(t) A(t) p(t)^(ell/2). The g_i constraint below
        # uses the discriminant at the actual repeated zero of f.
        W = Q*A
        Wp = W.derivative()
        E = ZERO
        for i in inner:
            t = nodes[i]
            check(fpp(t) < 0, "double node")
            E -= weights[i]*power_int(Wp(t), 2)*p(t)**ell/(2*fpp(t))
        for e in ends:
            t = nodes[e]
            first = fp(t)
            check(first > 0 if e == len(nodes)-1 else first < 0, "end")
            s = p(t)**(arb(ell)/2)
            H = W(t)*s
            Hp = (Wp(t)-ell*t*W(t)/p(t))*s
            motion2 = H*Hp/first**2-fpp(t)*power_int(H, 2)/(2*first**3)
            density = -(d-2)*t/p(t)
            E -= weights[e]*first*(motion2+density*power_int(H/first, 2)/2)
        if pole and ell == 1:
            E -= weights[0]*power_int(W(a), 2)/fp(a)
        return E

    rotate = S.derivative()*Q + 2*S*Q.derivative()
    close(energy(1, rotate), "rotation", d, k)
    counts["rotation tests"] += 1
    m = len(nodes)
    for ell in range(m+1):
        if ell == 0:
            basis = [S*(X**j) for j in range(len(inner))]
        elif ell == 1:
            basis = [(X-b)*(X**j) for j in range(m-1)]
        else:
            basis = [X**j for j in range(m-ell+1)]
        if not basis:
            continue
        diag = [energy(ell, A) for A in basis]
        if ell == 1:
            for A, v in zip(basis, diag, strict=True):
                close(energy(ell, A+rotate)-v, "mixed rotation", d, k)
                counts["mixed rotation tests"] += 1
        mat = [[v if i == j else (energy(ell, basis[i]+basis[j])-v-w)/2
                for j, w in enumerate(diag)] for i, v in enumerate(diag)]
        positive_definite(mat)
    counts["profiles"] += 1


def correction(d, n):
    """Test the second term and the cost of using an explicit competitor.

    Use Jacobi functions directly. On the right exterior branch,
    all U_j for 1 <= j <= n are positive by interlacing, and this
    also characterizes that branch, inductively in j.
    """
    alpha = arb(d-2)/2

    def P(j, x):
        return x.jacobi_p(j, alpha, alpha)

    def ratio(x):
        return P(n+1, x)*(n+1)/(P(n, x)*(n+1+alpha))

    # Find a certified point between the last zero of U_n and r.
    lo, hi = ZERO, ONE
    for _ in range(50):
        x = (lo+hi)/2
        if not all(P(j, x) > 0 for j in range(1, n+1)):
            lo = x
        elif ratio(x) > -1:
            hi = x
        elif ratio(x) < -1:
            break
        else:
            raise ArithmeticError(("branch", d, n))
    else:
        raise ArithmeticError(("no bracket", d, n))
    left = x

    def outer(s):
        lo, hi = left, ONE
        check(-1 <= s < 1 and ratio(lo) < s, "bounds", d, n)
        for _ in range(140):
            mid = (lo+hi)/2
            value = ratio(mid)
            if value < s:
                lo = mid
            elif value > s:
                hi = mid
            else:
                break
        check(hi-lo < ONE/2**105, "uncertain root", d, n, hi-lo)
        return lo.union(hi)

    r = outer(-ONE)
    h = 1-r
    Y0 = p(r)/2*(h/d)**(1/alpha)

    def trial(y):
        south = 1-y
        check(south > r, "left outer branch", d, n)
        s = -ratio(south)
        check(-1 < s < 0, "trial parameter", d, n)
        b = outer(s)
        return cap(d, r) - cap(d, south) - cap(d, b)

    gain = trial(Y0)
    kappa = arb(4)/(d*(d+2))
    q = n*n*Y0
    gain2 = trial(Y0*(1+kappa*q/alpha))
    density = p(r)**alpha * ((arb(d)+1)/2).gamma() / (arb.pi().sqrt() * (arb(d)/2).gamma())
    lead = alpha/(alpha+1)
    scaled = (gain/(density*h/d*Y0) - lead)/(n*n*Y0)
    check(scaled > 0 and scaled.rad() < ONE/2**30, "correction", d, n, scaled)
    extra = (gain2-gain)/(density*h/d*Y0*q*q)
    check(extra > 0 and extra.rad() < ONE/2**30, "extra", d, n, extra)
    print(f"d={d:2} n={n:3}   correction/limit={float(2*scaled/kappa):.9g}   "
          f"extra/limit={float(extra*2*alpha/kappa**2):.9g}")
    counts["second term tests"] += 1


def main():
    print("python-flint", flint.__version__, "FLINT", flint.__FLINT_VERSION__,
          "precision", ctx.prec)
    for d in (2, 3, 4, 5, 7, 10, 16):
        for n in range(1, 9):
            u, v = orthogonal(d, n), orthogonal(d, n+1)
            profile(d, 2*n-1, roots(u))
            radau = roots(v+u)
            check(radau[0].contains(-1), "endpoint")
            radau[0] = arb(-1)
            r = radau[-1]
            speed = arb_poly(u)(r)/arb_poly((v+u).derivative())(r)
            close(speed-(1-r)/(2*n+d), "endpoint speed")
            if d == 2:
                profile(d, 2*n, radau, True)
            else:
                profile(d, 2*n, locate(d, n, u, v, r))
    for d in (3, 4, 7, 10):
        for n in (16, 32, 64, 128, 256):
            correction(d, n)
    for key, count in sorted(counts.items()):
        print(f"{key}: {count}")


if __name__ == "__main__":
    main()
