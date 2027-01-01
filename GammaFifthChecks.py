"""Finite checks for GammaFifth.md with python-flint 0.9.0."""

from collections import Counter
from fractions import Fraction as Q
from math import comb, factorial
from random import Random

from flint import arb, ctx, fmpq

ctx.prec = 320
counts = Counter()


def check(label, condition):
    if not condition:
        raise ArithmeticError(label)
    counts[label] += 1


def ball(x):
    return arb(fmpq(x.numerator, x.denominator)) if isinstance(x, Q) else arb(x)


def root(f, lo, hi, steps=115):
    """Maintain strictly opposite signs at dyadic endpoints."""
    a, b = ball(lo).mid(), ball(hi).mid()
    if not (a < b and f(a) < 0 < f(b)):
        raise ArithmeticError(("initial signs", a, b, f(a), f(b)))
    for _ in range(steps):
        c = (a+b)/2
        val = f(c)
        if val < 0:
            a = c
        elif val > 0:
            b = c
        elif val.is_zero():
            return c
        else:
            raise ArithmeticError(("unresolved sign", c, val))
    if not f(a) < 0 < f(b):
        raise ArithmeticError("lost bracket")
    return a.union(b)


def q(x):
    return (1-x*x).sqrt()


def limits(m, s):
    # No division by zero at the right endpoint.
    a0 = root(lambda a: a*(m+a)-s*q(a), 0, 1)
    c = root(lambda a: (m-q(a))*q(a)+s*a, 0, 1)
    return a0, c


def forbidden(m, s, inside):
    f = lambda a: a*(m-a)-s*q(a)
    return root(f, 0, inside), root(lambda a: -f(a), inside, m)


def table():
    # The two z columns are initial search brackets in units of 10^-10.
    rows = [(700, 100, 6484083274, 6484083276, 359136, 363123, 358210, 363555),
            (728, 100, 5973751814, 5973751816, 402364, 407040, 406793, 407068),
            (780, 165, 4883952270, 4883952273, 529467, 532239, 532557, 532756)]
    for M, S, lo, hi, *rounded in rows:
        m, s = ball(Q(M, 1000)), ball(Q(S, 1000))
        h = m*m+s*s
        a0, c = limits(m, s)
        l, r = forbidden(m, s, m/2)
        d = m+s*a0/q(a0)
        check("table branch", a0 < l < r < c and a0*a0+2*d*d > 1)

        def endpoints(z):
            p = 1-z*z
            u = (m-z**3)/(p*p.sqrt())
            if not 0 < u < 1:
                raise ArithmeticError("inversion outside (0,1)")
            diff = 2*p.sqrt()*(u.asin()/3).sin()
            total = (2*p-diff*diff).sqrt()
            return (total+diff)/2, (total-diff)/2

        def target(z):
            a, b = endpoints(z)
            return h-(z**4+a**4+b**4)

        z = root(target, Q(lo, 10**10), Q(hi, 10**10))
        a, b = endpoints(z)
        check("table endpoint", r < z < d and a > z and b > 0 and
              (z**2+a**2+b**2).contains(1) and
              (z**3+a**3-b**3).overlaps(m) and target(z).contains(0))

        def third(t):
            return t**2*(m-s*q(t)/t)**3+(1-t*t)*(m+s*t/q(t))**3

        values = third(l), third(r), z**5+a**5-b**5, third(c)
        for x, y in zip(values, rounded, strict=True):
            check("six-place rounding", abs(10**6*x-y) < ball(1)/2)
        left, right, end, top = values
        outcomes = {700: end < left < right < top,
                    728: left < end < right < top,
                    780: left < right < end < top}
        check("path alternatives", outcomes[M])


def samples():
    rng = Random(241029)
    for _ in range(300):
        sizes = [rng.randrange(1, 20) for _ in range(rng.randrange(3, 9))]
        data = []
        for n in sizes:
            w = Q(n, sum(sizes))
            x = Q(rng.randrange(-200, 201), 201)
            while x*x > w:
                x /= 2
            data.append((x, w))
        yield data
    # A dominant positive scale, with small scales on either side of zero.
    for _ in range(120):
        w = Q(rng.randrange(90, 99), 100)
        yield [(Q(rng.randrange(79, 94), 100), w),
               (Q(rng.randrange(-6, 0), 100), (1-w)/2),
               (Q(rng.randrange(0, 7), 100), (1-w)/2)]
    # Rational points on the unit sphere. Saturated weights.
    for i in range(1, 181):
        u = Q(i, 1000)*(-1 if i % 4 == 0 else 1)
        v = Q(rng.randrange(280, 421), 1000)
        t = 1+u*u+v*v
        xs = [2*u/t, 2*v/t, 2/t-1]
        yield [(x, x*x) for x in xs]


def residual(p, m, h, k, data):
    # Solve (15) on all of [0, sqrt(P)), without first computing B_z.
    P, M, H = 1-p*p, m-p**3, h-p**4
    check("positive residual variance", M > 0 and P*H > M*M)
    P, M, H = map(ball, (P, M, H))
    v = root(lambda t: (t**4-H)*(P-t*t)+(M+t**3)**2, 0, P.sqrt())
    w = P-v*v
    e = (M+v**3)/w
    z = ball(p)
    # Equalities are checked by overlap, including the saturated case.
    check("residual fit", v > 0 and w > 0 and not w < e*e and
          (z**3-v**3+w*e).overlaps(ball(m)) and
          (z**4+v**4+w*e**2).overlaps(ball(h)))
    cost = z**5-v**5+w*e**3
    if cost < ball(k):
        check("strict path comparison", w > e*e)
    else:
        # Check the residual endpoint exactly in the equality cases.
        (x, left), (y, right) = sorted((x, wt) for x, wt in data if x != p)
        check("saturated path comparison", x < 0 < y and x*x == left and
              y*y == right and left+right == 1-p*p and
              left*x+right*y == m-p**3 and left*x*x+right*y*y == h-p**4 and
              k == p**5+x**5+y**5 and v.overlaps(ball(-x)) and e.overlaps(ball(y)))


def moment_tests():
    for data in samples():
        if sum(w for x, w in data) != 1 or any(w < x*x for x, w in data):
            raise ArithmeticError("invalid data")
        if sum(x*w for x, w in data) < 0:
            data = [(-x, w) for x, w in data]
        m, h, k, j = [sum(x**d*w for x, w in data) for d in range(1, 5)]
        var = h-m*m
        for x, w in data:
            check("rational atom inequality",
                  x*x*(x-m)**2 <= w*(x-m)**2 <= (1-w)*var <= (1-x*x)*var)
        M, H, K = map(ball, (m, h, k))
        s = ball(var).sqrt()
        a0, c = limits(M, s)
        top = c
        if c*(M-c) > s*q(c):
            top = root(lambda a: a*(M-a)-s*q(a), 0, c)
            counts["corrected cap"] += 1
        elif not c*(M-c) < s*q(c):
            raise ArithmeticError("ambiguous cap")
        xmin, xmax = -a0, M+s*top/q(top)
        check("support", all(xmin < ball(x) < xmax for x, w in data))
        d, u = M+s*a0/q(a0), M-s*q(top)/top
        check("outer bounds", -a0**5+(1-a0**2)*d**3 < K <
              top**2*u**3+(1-top**2)*xmax**3)
        # Solve the normal equations for monic degree two directly.
        trace, det = (k-m*h)/var, (m*k-h*h)/var
        disc = ball(trace**2-4*det).sqrt()
        a, b = (ball(trace)-disc)/2, (ball(trace)+disc)/2
        left = (b-M)/(b-a)
        check("Gauss fit", 0 < left < 1 and a < M < b and
              (left*a**2+(1-left)*b**2).overlaps(H) and
              (left*a**3+(1-left)*b**3).overlaps(K))
        excess = sum(w*(x*x-trace*x+det)**2 for x, w in data)
        check("Gauss cost", excess > 0 and
              (ball(j)-left*a**4-(1-left)*b**4).overlaps(ball(excess)))
        check("right shape", 1-left > b*b)
        if left > a*a:
            continue
        check("below floor", 0 < a and left < a*a)
        l, r = forbidden(M, s, a)
        check("strict penalty", ball(excess) > (a-l)*(r-a)*left*(b-a)**2)
        p = next(x for x, w in data if r < ball(x) < b)
        residual(p, m, h, k, data)
    if not counts["corrected cap"] or not counts["strict path comparison"]:
        raise ArithmeticError("missing branch")


def moments(terms):
    # Unnormalized centered law. Only the first cumulant is zeroed.
    cumulant = [arb(0), arb(0)]
    for j in range(2, 7):
        cumulant.append(factorial(j-1)*sum(d*x**j for x, d in terms))
    raw = [arb(1)]
    for j in range(1, 7):
        raw.append(sum(comb(j-1, l-1)*cumulant[l]*raw[j-l] for l in range(1, j+1)))
    return raw


def fractions(terms):
    # Principal parts of the uncentered m.g.f. at the positive poles.
    for i, (a, k) in enumerate(terms):
        if a < 0:
            continue
        coeff = [arb(1)]+[arb(0)]*(k-1)
        for j, (b, d) in enumerate(terms):
            if i == j:
                continue
            v = b/a
            factor = [comb(d+l-1, l)*(-v)**l/(1-v)**(d+l) for l in range(k)]
            coeff = [sum(coeff[l]*factor[h-l] for l in range(h+1)) for h in range(k)]
        for j, weight in enumerate(coeff):
            yield a, k-j, weight


def positive(parts, r, y):
    total = arb(0)
    for a, j, w in parts:
        u = y/a
        # Integrate the normalized r-th power over the Erlang tail.
        poly = sum(comb(r+l, l)*u**(j-1-l)/factorial(j-1-l) for l in range(j))
        total += w*a**r*(-u).exp()*poly
    return total


def calls(terms, r, strikes, symmetric):
    m = arb(0) if symmetric else sum(d*x for x, d in terms)
    raw = moments(terms)
    pos = list(fractions(terms))
    neg = list(fractions([(-x, d) for x, d in terms]))
    check("partial fraction mass",
          (positive(pos, 0, arb(0))+positive(neg, 0, arb(0))).contains(1))
    for t in strikes:
        y = t+m
        if y >= 0:
            yield positive(pos, r, y)
        elif y < 0:
            whole = sum(comb(r, l)*(-t)**(r-l)*raw[l] for l in range(r+1))
            yield whole/factorial(r)-(-1)**r*positive(neg, r, -y)
        else:
            raise ArithmeticError("uncertain sign of raw threshold")


def erlang():
    a = arb(2).sqrt()
    b = 1/a
    lower = [(-a, 2), (b, 16)]
    upper = [(a, 2), (-b, 16)]
    gauss = [(arb(-1), 6), (arb(1), 6)]
    mixed = [(-a, 1), (b, 8), (a, 1), (-b, 8)]
    strikes = [arb(i)/2 for i in range(-48, 49)]
    laws = [lower, gauss, mixed, upper]
    mu = [moments(terms) for terms in laws]
    for i, j, order in [(0, 1, 5), (0, 2, 5), (1, 3, 5), (2, 3, 5), (1, 2, 6)]:
        for l in range(order):
            check("Erlang moment overlap", mu[i][l].overlaps(mu[j][l]))
        check("strict next moment", mu[i][order] < mu[j][order])
        lo = calls(laws[i], order-1, strikes, i in (1, 2))
        hi = calls(laws[j], order-1, strikes, j in (1, 2))
        for x, y in zip(lo, hi, strict=True):
            check(f"strict call order {order}", 0 < x < y)


if __name__ == "__main__":
    table()
    moment_tests()
    erlang()
    for key, count in sorted(counts.items()):
        print(f"{key}: {count}")
