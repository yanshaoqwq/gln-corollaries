"""Independent finite checks for GammaCompression.md. Requires python-flint 0.9.0."""

from collections import Counter
from fractions import Fraction as Q
from math import comb, factorial, prod
from random import Random

from flint import acb, acb_mat, arb, ctx, fmpq

ctx.prec = 512
counts = Counter()
I = acb(0, 1)


def check(label, condition):
    if not condition:
        raise ArithmeticError(label)
    counts[label] += 1


def ball(x):
    return arb(fmpq(x.numerator, x.denominator)) if isinstance(x, Q) else arb(x)


def solve(rows, rhs):
    # Square rational system with a nonzero pivot in every column.
    g = [row+[y] for row, y in zip(rows, rhs, strict=True)]
    det = Q(1)
    for i in range(len(g)):
        if not g[i][i]:
            raise ArithmeticError("zero pivot")
        det *= g[i][i]
        g[i] = [x/g[i][i] for x in g[i]]
        for j in range(len(g)):
            if i != j:
                g[j] = [x-g[j][i]*y for x, y in zip(g[j], g[i], strict=True)]
    return det, [row[-1] for row in g]


def descent():
    rnd = Random(16345)
    pool = [Q(i, 100) for i in range(-100, 101) if i]
    for m in range(3, 16):
        for _ in range(12):
            x = sorted([Q(-1), *rnd.sample(pool[1:-1], m-2), Q(1)])
            c = [Q(rnd.randrange(2, 41), 2) for _ in x]
            v = [-1/(d*a*prod(a-b for b in x if b != a)) for a, d in zip(x, c)]
            for k in range(2, m+2):
                diff = sum(k*d*a**(k-1)*u for d, a, u in zip(c, x, v))
                check("directional derivative", diff == (0 if k <= m else -k))
            check("endpoint signs", v[-1] < 0 and (v[0] > 0) == bool(m % 2))

            near = min(x, key=abs)
            rows = [[k*d*a**(k-1) for d, a in zip(c, x)] for k in range(3, m+3)]
            det, dx = solve(rows, [-near**k for k in range(3, m+3)])
            expected = prod(b-a for a in x for b in x if a < b)
            expected *= prod(d*a*a for a, d in zip(x, c))*factorial(m+2)/2
            check("Jacobian", det == expected)
            derivative = near**2+sum(2*d*a*u for d, a, u in zip(c, x, dx))
            p = [Q(1)]
            for a in x:
                p = [u-w/a for u, w in zip(p+[Q(0)], [Q(0)]+p)]
            primitive = sum(2*b*near**(j+2)/(j+2) for j, b in enumerate(p))
            check("mass derivative", derivative == primitive > 0)


def matched(n, signed):
    # Even and odd binomial multiplicities have equal power sums
    # through degree 2n+1. The two sides use n+2 and n+1 scales.
    m = 2*n+2
    nodes = [Q(2*i-m+1, m+1) if signed else Q(2*i+1, 2*m+1) for i in range(m+1)]
    data = [(x, (-1)**i*comb(m, i)) for i, x in enumerate(nodes)]
    for j in range(m+1):
        val = sum(d*x**j for x, d in data)
        check("power sums", val == (0 if j < m else factorial(m)*(nodes[1]-nodes[0])**m))
    return data


def log_difference(data, n):
    # Expand (14) all the way into powers of q. Coefficients up to
    # degree R+2 are computed exactly before complex evaluation.
    R = 128
    h = sum(d*x*x for x, d in data if d > 0)
    diff = [Q(0)]*(R+1)
    for x, d in data:
        prev, cur = Q(1), x
        for j in range(1, R+1):
            diff[j] += d*x*x*cur
            prev, cur = cur, 2*x*cur-prev
    check("Chebyshev matching", all(t == 0 for t in diff[1:n+1]))
    # Coefficients of (1-q^2)^(-2) times sum i^j diff[j] q^j.
    # Factor out i^j, which introduces a minus sign at a shift by 2.
    coef = diff[:]
    for _ in range(2):
        for j in range(2, R+1):
            coef[j] -= coef[j-2]
    for q in map(ball, (Q(1, 8), Q(1, 3), Q(1, 2), Q(3, 4))):
        y = 2*q/(1-q*q)
        direct = acb(0)
        for x, d in data:
            z = I*y*ball(x)
            direct -= d*((1-z).log()+z)
        series = acb(0)
        for j in range(R, n, -1):
            series = I*q*series+ball(coef[j]/(j+2))
        series *= -8*q*q*(I*q)**(n+1)
        error = 16*ball(h)*q**(R+3)*(R+2)/(1-q)**2
        check("logarithm remainder", abs(direct-series) < error)
        H = (1-q*q)/(1+q*q)
        check("transform factor", abs(direct) <
              16*ball(h)*q**(n+3)/((n+3)*(1-q)**3))
        for sign in (1, -1):
            total = acb(0)
            for x, d in data:
                if sign*d > 0:
                    z = I*y*ball(x)
                    total -= abs(d)*((1-z).log()+z)
            check("characteristic envelope", total.real < ball(h)*H.log())


def peak(D):
    a, b = arb(0), arb(1)
    for _ in range(150):
        q = (a+b)/2
        H = (1-q*q)/(1+q*q)
        val = q**D.denominator-H**D.numerator
        if val > 0:
            b = q
        elif val < 0:
            a = q
        else:
            raise ArithmeticError("unresolved root sign")
    q = a.union(b)
    H = (1-q*q)/(1+q*q)
    d = ball(D)
    alpha = 1/(1+4*d*q**2/(1-q**4))
    check("peak", 0 < alpha < 1 and (H**d).overlaps(q) and
          ((1-alpha)/q-4*d*alpha*q/(1-q**4)).contains(0))
    if D == Q(1, 2):
        check("chi-square constant", (q*q+1).overlaps(arb(2).sqrt()) and
              (2*alpha).contains(1))
    for j in range(1, 200):
        u = arb(j)/200
        v = (1-alpha)*u.log()+alpha*d*((1-u*u)/(1+u*u)).log()
        check("Gaussian majorant", v < q.log()-(1-alpha)*(u-q)**2/2)


def cap_example():
    for b in [1000, 10000, 10**6, 10**12]:
        eps = Q(1, b)
        xs = [Q(-1), Q(1), eps, 2*eps]
        p2, p3, p4 = [sum(x**j for x in xs) for j in (2, 3, 4)]
        limit = Q(4, 3)*(p2-p4)
        threshold = 1-4*(p2-p4)
        check("large coordinates", limit < 7*eps**2 and p2-limit > 1 and
              p2 < 3*threshold and p3+limit/2 < 2*threshold**2)
        budget = limit**2-(p4-2)
        check("cap multiplicity", budget > 0 and p3 > budget and
              (p2-2)**3 > (p3+budget)**2 and
              (p2-2+budget)**3 < 2*(p3-budget)**2)


def shifted():
    # Differentiate the raw (uncentered) transform directly, then
    # add both signs of the frequency before comparing with (21).
    for N in range(4, 13):
        nodes = [1+arb(j)/N for j in range(N+1)]
        r = arb(N).sqrt()
        obs = [(arb(-3)/5, arb(1)/10**8, arb(31)/4),
               (arb(5)/4, arb(1)/2, arb(0))]
        variance = arb(N)/800
        for shift in [arb(0), arb(10)**30]:
            values = []
            for s in nodes:
                z = I*r*s
                deriv = shift+variance*z
                for a, d, lam in obs:
                    deriv += a*d/(1-a*z)+a*lam/(1-a*z)**2
                values.append(I*r*deriv)
            mat = acb_mat(N+1, N+1)
            for i, s in enumerate(nodes):
                for j, t in enumerate(nodes):
                    entry = -(values[i]+values[j].conjugate())/(r*r*(s+t))
                    ref = acb(variance)
                    for a, d, lam in obs:
                        x, y = 1/(1-I*r*a*s), 1/(1+I*r*a*t)
                        ref += a*a*(d*x*y+lam*(x*x*y+x*y*y))
                    check("noncentral entry", entry.overlaps(ref) and
                          abs(entry-ref) < arb(10)**-85)
                    mat[i, j] = entry
            block = acb_mat([[mat[i, j] for j in range(4)] for i in range(4)])
            check("noncentral minors", block.det().real < 0 and mat.det().contains(0))


def gram(N):
    m = N+1
    u = [Q(N+j, N) for j in range(m)]
    mass = sum(x*x for x in u)
    w = [x*x/mass for x in u]
    nodes = list(map(ball, u))
    B = acb_mat([[1/(1-I*x*y) for y in nodes] for x in nodes])
    inv = B.inv()
    C = 8*arb(1).exp()**2*arb(85).sqrt()
    for i in range(m):
        check("inverse row", sum(abs(inv[i, j]) for j in range(m)) < arb(17).sqrt()*C**N)
    f = [sum(B[i, j]*ball(w[j]) for j in range(m)) for i in range(m)]
    mat = acb_mat(m, m)
    for i, s in enumerate(nodes):
        for k, t in enumerate(nodes):
            mat[i, k] = (s*f[i]+t*f[k].conjugate())/(s+t)
            direct = sum(B[i, j]*ball(w[j])*B[k, j].conjugate() for j in range(m))
            check("Gram entry", mat[i, k].overlaps(direct))
    # Independent exact modulus-squared Cauchy determinant.
    det = prod((x-y)**4 for x in u for y in u if x < y)*prod(w)
    det /= prod(1+x*x*y*y for x in u for y in u)
    actual = mat.det()
    check("Gram determinant", actual.real > 0 and actual.imag.contains(0) and
          actual.real.overlaps(ball(det)))


if __name__ == "__main__":
    descent()
    cap_example()
    shifted()
    for n in range(1, 9):
        for signed in (False, True):
            log_difference(matched(n, signed), n)
    for D in (Q(1, 100), Q(1, 7), Q(1, 2), Q(1), Q(5), Q(100)):
        peak(D)
    for N in range(1, 14):
        gram(N)
    for label, count in sorted(counts.items()):
        print(f"{label}: {count}")
