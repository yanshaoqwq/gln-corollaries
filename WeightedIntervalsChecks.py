"""Independent interval and rational checks for WeightedIntervals.md.

Requires python-flint 0.9.0. All comparisons that can fail use exact
rationals or strict Arb enclosures. Floats only order proposed root
centres and print the counterexample to a pointwise speed comparison.
"""
from collections import Counter
from functools import cache
from fractions import Fraction as Q
from math import factorial
import sys

import flint
from flint import arb, arb_poly, ctx, fmpq, fmpq_mat, fmpq_poly


ctx.prec = 448
counts = Counter()
ZERO, ONE = arb(0), arb(1)
T = fmpq_poly([0, 1])
EPS = ONE / 2**90


def check(ok, *info):
    if not ok:
        raise ArithmeticError(info)


def close(x, *info):
    check(x.contains(0) and x.abs_upper() < EPS, x, *info)


def scalar_bounds():
    # Recalculate (22) using exact rational endpoints.
    for a, b, lo, hi in [(46, 48, 391, 384), (48, 53, 377, 366),
                         (53, 62, 343, 322), (62, 70, 295, 249),
                         (70, 75, 269, 236), (75, 100, 258, 229)]:
        a, b = Q(a, 100), Q(b, 100)
        g = max(Q(79, 100), 2*a/(1+a))
        j = min(1, 2*b*b/(3*(1-b*b))) if b < 1 else 1
        A = 3*(1-(2-j)*g/2+(1-j)*g*g/3)
        Z = max((1-a)*(2+a)**2/(4*(1+a)**2), 2/(5*(1+a)))
        check(Q(lo, 1000) < 1-A/2+A*A/24-A**3/720, a, b)
        check(Z < Q(hi, 1000) < Q(lo, 1000), a, b)
        counts["cosine rows"] += 1

    # At the left end of each row check both tangent comparisons
    # in (24). The right bound uses the other end, or its limit.
    for n, last, r, theta in [(3, 3, 707, 100), (4, 8, 809, 113),
                              (9, None, 951, 135)]:
        r, theta = Q(r, 1000), Q(theta, 100)
        eta = Q(n+1)/(n+Q(27, 10))
        tan2 = eta / ((1-r*r)*(1-eta*r/(1+r))**2)
        cos = sum((-1)**i * theta**(2*i)/factorial(2*i) for i in range(6))
        sin = sum((-1)**i * theta**(2*i+1)/factorial(2*i+1) for i in range(5))
        check(cos > 0 and tan2*cos*cos > sin*sin, n)
        rhs = Q(1348, 1000)
        if last:
            rhs *= (1+Q(1, last))*(1-3/(last+Q(37, 10)))
        check(rhs < theta, n)
        check((arb.pi()/(n+1)).cos() > arb(r.numerator)/r.denominator)
        counts["angle rows"] += 1

    # Remaining small scalar margins of §5.
    delta = Q(27*7, 67*37)
    check(delta**7*(2-delta)**27 < 1)
    for k, h, lam in [(4, Q(191, 1000), Q(228, 10)), (5, Q(5, 36), 36)]:
        check((k-1)*h+Q(406, 1000)*lam*h*h/(1-h) < 1, k)
        check((k+Q(12, 5))*h+Q(406, 1000)*lam*h/Q(12, 5) < 2, k)
        counts["displacement rows"] += 1


@cache
def moment(d, j):
    if j == 0:
        return fmpq(1)
    if j % 2:
        return fmpq(0)
    return moment(d, j-2) * (j-1) / (d+j-1)


@cache
def orthogonal(d, n):
    # Solve the moment problem without the Jacobi recurrence or ODE.
    M = fmpq_mat([[moment(d, i+j) for j in range(n)] for i in range(n)])
    v = fmpq_mat([[-moment(d, n+i)] for i in range(n)])
    a = M.solve(v)
    f = fmpq_poly([a[i, 0] for i in range(n)] + [1])
    counts["orthogonal polynomials"] += 1
    return f/f(1)


def roots(f):
    # Opposite signs and the degree prove simplicity and exhaustiveness.
    proposals = sorted([z.real.mid() for z, _ in f.complex_roots()], key=float)
    check(len(proposals) == f.degree(), "root count")
    g = arb_poly(f)
    radius = ONE/2**304
    out = []
    for c in proposals:
        l, r = c-radius, c+radius
        check(g(l)*g(r) < 0, "root bracket", c)
        z = l.union(r)
        for a in (-1, 0, 1):
            if z.contains(a) and f(a) == 0:
                z = arb(a)
        check(-1 <= z and z <= 1 and (not out or out[-1] < z), "separation")
        out.append(z)
    counts["root brackets"] += len(out)
    return out


def quadrature(d, nodes, degree):
    # Integrate Lagrange polynomials coefficient by coefficient.
    # Check every monomial, including the top requested degree.
    N = len(nodes)
    weights = []
    for i, x in enumerate(nodes):
        poly = arb_poly([ONE])
        denom = ONE
        for j, y in enumerate(nodes):
            if i != j:
                poly *= arb_poly([-y, ONE])
                denom *= x-y
        wt = sum((poly[j]*arb(moment(d, j)) for j in range(N)), ZERO)/denom
        check(wt > 0, "quadrature weight", d, degree, i)
        weights.append(wt)
    row = weights
    for j in range(degree+1):
        close(sum(row, ZERO)-arb(moment(d, j)), "monomial", d, degree, j)
        row = [u*x for u, x in zip(row, nodes, strict=True)]
        counts["monomials"] += 1
    counts["positive rules"] += 1


def profile(n, d, extensive):
    u = orthogonal(d, n)
    v = orthogonal(d, n+1)
    du = u.derivative()
    U, V, U1 = map(arb_poly, (u, v, du))
    z, a, crit = map(roots, (u, v, du))
    radau = roots(v+u)
    R, rho, r = z[-1], a[-1], radau[-1]
    check(0 < R < r < rho < 1)
    m = arb(d)/2
    norm = (m+arb("0.5")).gamma()/(arb.pi().sqrt()*m.gamma())

    def cap(t):
        if t == 1:
            return ZERO
        if t == -1:
            return ONE
        return ((1-t)/2).beta_lower(m, m, 1)

    def mass(x, y):
        return cap(-y)-cap(-x) if y < 0 else cap(x)-cap(y)

    def w(x):
        return (1-x*x)**(m-1)

    D = cap(R)
    lam = n*(n+arb(d)-1)
    A = lam * (D/(norm*w(R)))**2 / (1-R*R)
    if n == 2:
        check(A < arb.pi()**2/6*(1+1/(arb(d)+1)))
    else:
        check(A < arb("1.815"))
    for x, t, y in zip(z[:-1], crit, z[1:], strict=True):
        check(mass(x, t) > D and mass(t, y) > D, "half gap", d, n)
        counts["half gaps"] += 2
    quadrature(d, z, 2*n-1)
    quadrature(d, radau, 2*n)
    B = n+d-1
    peaks = fmpq(n+1)/B, fmpq(2)/(d-2)
    S = {fmpq(0), fmpq(1), fmpq(1, 2), peaks[0]}
    Qs = {1/B, fmpq(2)/B, peaks[1]}
    if extensive:
        S.update([fmpq(j, 16) for j in range(1, 16)])
        S.update([fmpq(1, 256), fmpq(255, 256), (1+peaks[0])/2])
        Qs.update([fmpq(1, 64)/B, fmpq(1, 2)/B, fmpq(8)/B,
                   fmpq(1), fmpq(32), peaks[1]*2, peaks[1]/2])
    for s in sorted(S):
        poly = v-s*u
        mov = roots(poly)
        dp = arb_poly(poly.derivative())
        for left, right in zip(mov, mov[1:]):
            check(mass(left, right) > cap(r), "even gap", n, d, s)
            counts["simultaneous gaps"] += 1
        if s > 0:
            for i in range(1, n):
                if a[i] >= 0:
                    x, y = mov[i], mov[-1]
                    check(mass(a[i], x) > mass(rho, y), "even motion", n, d, s)
                    if d <= fmpq(27, 10):
                        check(x-a[i] > y-rho, "length comparison", n, d, s)
                    if d >= fmpq(27, 10) and s < 1:
                        check(w(x)*U(x)/dp(x) > w(y)*U(y)/dp(y), "even speed")
                    counts["right motions"] += 1
        if extensive or s == peaks[0]:
            quadrature(d, mov, 2*n)

    for q in sorted(Qs):
        poly = u-q*(1-T)*du
        mov = roots(poly)
        dp = arb_poly(poly.derivative())
        cost = mass(R, mov[-1])
        check(cost > 0 and cap(mov[-1]) > 0, d, n, q)
        for i, x in enumerate(mov[:-1]):
            check(z[i] < x < crit[i], "branch")
            dist = mass(z[i], x)
            check(dist > cost, "odd comparison", n, d, q, i)
            counts["odd motions"] += 1
            if i == 0 and n == 6 and d == 3 and q == peaks[1]:
                # Differentiate the input polynomial itself.
                y = mov[-1]
                speed = w(x)*(1-x)*U1(x)/dp(x)
                last = w(y)*(1-y)*U1(y)/dp(y)
                check(last > speed > 0)
                print(f"n=6 d=3 q=2   speed ratio {float(speed/last):.8f}"
                      f"   mass ratio {float(dist/cost):.8f}")
                counts["speed reversals"] += 1
        if extensive or q == peaks[1]:
            quadrature(d, [-ONE]+mov, 2*n-1)
    counts["profiles"] += 1


def main():
    print("Python", sys.version.split()[0], "python-flint", flint.__version__,
          "FLINT", flint.__FLINT_VERSION__, "precision", ctx.prec)
    scalar_bounds()
    for n in (2, 3, 4, 5, 6, 9, 12):
        for d in (fmpq(2001, 1000), fmpq(2699, 1000), fmpq(27, 10),
                  fmpq(2701, 1000), fmpq(3), fmpq(4), fmpq(11, 2),
                  fmpq(56, 5), fmpq(40), fmpq(250)):
            profile(n, d, n <= 6)
    for n, d in [(18, 3), (20, 19), (24, 5), (32, 4), (36, 3)]:
        profile(n, fmpq(d), False)
    check(counts["speed reversals"] == 1)
    for key in sorted(counts):
        print(key, counts[key])


if __name__ == "__main__":
    main()
