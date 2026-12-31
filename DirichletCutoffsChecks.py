"""Rigorous finite checks for DirichletCutoffs.md. Requires python-flint 0.9.0."""

from collections import Counter
from csv import reader
from math import comb, factorial, gcd
from pathlib import Path

from flint import acb, acb_series, arb, arb_series, ctx, dirichlet_char, fmpq, fmpq_poly

ctx.prec = 128
ctx.cap = 24


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


# Entries after the first are exact multiples of 1/10^6 in B and C.
def scaled(*nums):
    return [fmpq(1)] + [fmpq(x, 10**6) for x in nums]


A = [fmpq(1), fmpq(7, 2), fmpq(29, 2), -5, 880, -6130, 36145, -104690, 105840]
A = list(map(fmpq, A))
B = scaled(3500250, 12038510, 24586440, 471264633, -6799635430, 91323417191,
           -836111303916, 4991343808410, -17256603648489, 0, 289245115904010,
           -1161430090073445, 0, 15116844926902689, -54164196080596950,
           83168869414526820, -49734424011608440)
C = scaled(3000250, 9305019, 28447031, 117983915, -74818570, 4770924761,
           -26377442614, 144226058830, -356862463361, 0, 3002196543981, 0,
           -67390907795399, 242607194452867, 0, -2381893479231837, 7418057218710653,
           -9890270229350365, 5115749644996140)


def positive(f, a, b=None):
    """Sturm test on [a,b]. None denotes positive infinity."""
    def ends(p):
        return p(a), p(b) if b is not None else p.leading_coefficient()

    def variations(values):
        v = [x > 0 for x in values if x != 0]
        return sum(x != y for x, y in zip(v, v[1:]))

    check(all(x > 0 for x in ends(f)), ("endpoints", a, b))
    seq = [ends(f)]
    g = f.derivative()
    while g:
        seq.append(ends(g))
        f, g = g, -(f % g)
        if g:
            g /= abs(g.leading_coefficient())
    left, right = map(variations, zip(*seq))
    check(left == right, ("Sturm", a, b, left, right))
    return left


def boundary(a, s, top, bottom=None):
    def num(x, Y):
        d, w = len(a), x*x+Y
        n = sum(c * w**(d-j) * sum(comb(j, 2*k) * x**(j-2*k) * (-Y)**k
                                    for k in range(j//2+1)) for j, c in enumerate(a, 1))
        return n, w**d

    def margin(x, z, Y):
        u, v = num(x, Y)
        r, t = num(z, Y)
        return -(u*t+r*v)

    X = fmpq_poly([0, 1])
    vertical = margin(s, s-1, X)
    tests = [positive(vertical, top**2), positive(margin(s-X, s-1+X, top**2), 0, 1)]
    if bottom is not None:
        tests.extend([positive(vertical, 0, bottom**2),
                      positive(margin(s-X, s-1+X, bottom**2), 0, 1)])
    return tests


def powers(limit):
    sieve = bytearray(limit+1)
    for p in range(2, limit+1):
        if not sieve[p]:
            for i in range(p+p, limit+1, p):
                sieve[i] = 1
            m = p
            while m <= limit:
                yield m, p
                m *= p


def phase_bound(b):
    """Bound sum b[j-1] cos(j theta) and the nonunit case."""
    steps = 128
    best = arb(0)
    for i in range(steps+1):
        value = sum(x*(arb(i*j)/steps).cos_pi() for j, x in enumerate(b, 1))
        best = best.max(value)
    curvature = sum(abs(x)*j*j for j, x in enumerate(b, 1))
    return best + (arb.pi()/steps)**2*curvature/8


def arithmetic(a, s, limit, after, group):
    poly = fmpq_poly([c/factorial(j) for j, c in enumerate(a)])
    sign = 1 if a[-1] > 0 else -1
    check(arb(limit).log() > after, "tail start")
    tail = positive(sign*poly, after)
    coeff = list(map(arb, poly.coeffs()))

    def dot(v):
        check(v.prec >= len(a), "series truncation")
        return sum(arb(c)*v[j] for j, c in enumerate(a))

    z = arb_series([arb(s), -1], prec=len(a)+1)
    G = [dot(-((z+mu)/2).lgamma().derivative()) - arb.pi().log()/2 for mu in [0, 1]]
    M = sign*dot(z.zeta().log().derivative())
    saved, blocks = {}, {}
    for m, p in powers(limit):
        t = arb(m).log()
        value = arb(0)
        for c in reversed(coeff):
            value = value*t+c
        b = arb(p).log()*value*(-arb(s)*t).exp()
        M += abs(b)-sign*b
        if group and p <= 13:
            blocks.setdefault(p, []).append(b)
        if not group:
            saved[m] = b
    for block in blocks.values():
        M += phase_bound(block)-sum(map(abs, block))
    return tail, G, M, saved


def kernels():
    table = [
        ("A", A, 4, 2, None, 128, fmpq(24, 5), (1540, 387)),
        ("B", B, 4, 2, fmpq(1, 5), 16384, fmpq(19, 2), (346000, 235000)),
        ("C", C, fmpq(7, 2), 1, None, 180000, fmpq(1209, 100), (3280000000, 303000000))
    ]
    for name, a, s, top, bottom, limit, after, bounds in table:
        check(a[0] == 1, "normalization")
        tests = boundary(a, fmpq(s), top, bottom)
        tail, G, M, coeff = arithmetic(a, s, limit, after, name != "A")
        print(name, "Sturm", tests, "tail", tail)
        print("G", *G, "M", M)
        for g, q in zip(G, bounds):
            check(arb(q).log()/2+g-M > 0, (name, q))
            print("cutoff before rounding", (2*(M-g)).exp())
        if name == "A":
            base = G, M, coeff
    return base


def phase(c, t):
    # G(w) = L(1+it+w)/(1+it+w), |[w^k]G| <= q.
    n = 22
    z = acb(1, t)
    s = acb_series([z, 1], prec=n)
    g = s.dirichlet_l(c)/s
    check(g.prec >= n, "Taylor precision")
    tail = arb(0, arb(c.modulus())/2**(n-1))
    stack = [(arb(0), arb(1)/2)]
    pieces = 0
    while stack:
        mid, rad = stack.pop()
        w = arb(mid, rad)
        y = acb(0)
        for j in reversed(range(n)):
            y = y*w + g[j]
        v = (y + acb(tail, tail))*(z+w)
        if v.is_finite() and (v.real > 0 or 0 not in v.imag):
            pieces += 1
        else:
            check(rad > arb(1)/8192, ("cut", c, t, mid, v))
            stack.extend((mid+e*rad/2, rad/2) for e in (-1, 1))
    a = c.l(acb(arb(1)/2, t)).arg()
    return a, pieces


def rectangle(c, H):
    a, k = phase(c, H)
    if c.is_real():
        b, m = -a, k
    else:
        b, m = phase(c, -H)
    gamma = acb(arb(1)/4+arb(c.parity())/2, H/2).lgamma()
    n = (H*(arb(c.modulus())/arb.pi()).log() + 2*gamma.imag + a-b)/arb.pi()
    check(n.unique_fmpz() in [1, 2], ("count", c, n))
    return int(n.unique_fmpz()), max(k, m)


def completed(c, t):
    s = acb(arb(1)/2, t)
    return c.l(s)*((s+c.parity())/2).gamma()*(s*(arb(c.modulus())/arb.pi()).log()/2).exp()


def opposite(u, v):
    z = u*v.conjugate()
    check(z.is_finite() and 0 in z.imag and 0 not in z.real, "sign")
    return z.real < 0


def certify(q, a, lower, sign):
    c = dirichlet_char(q, a)
    D = 10**10
    lo, hi = arb(lower)/D, arb(lower+1)/D
    H = arb(lower//(D//10)+2)/10
    check(sign in [-1, 1] and 2 < lo and hi < H, ("endpoints", q, a))
    z = completed(c, 0)
    check(not opposite(z, completed(c, sign*lo)), ("lo", q, a))
    check(opposite(z, completed(c, sign*hi)), ("hi", q, a))
    n, pieces = rectangle(c, H)
    if c.is_real():
        check(n == 2, ("real", q, a))
    elif n == 2:
        check(opposite(completed(c, -sign*hi), completed(c, -sign*H)), ("other", q, a))
    return n, pieces


def screen(G, M, coeff):
    primitive = {1: 1, 2: 0}
    reps, residual, misses = 0, 0, []
    hits = Counter()
    terms = sorted(coeff.items(), key=lambda it: -abs(it[1]))
    for q in range(3, 1540):
        base = [arb(q).log()/2+g-M for g in G]
        units = [a for a in range(1, q) if gcd(q, a) == 1]
        chars = {a: dirichlet_char(q, a) for a in units}
        chars = {a: c for a, c in chars.items() if c.is_primitive()}
        primitive[q] = len(chars)
        check(sum(primitive[d] for d in range(1, q+1) if q % d == 0) == len(units),
              ("primitive count", q))
        for a, c in chars.items():
            b = pow(a, -1, q)
            check(b in chars and (a == b) == c.is_real(), ("inverse", q, a))
            if a > b:
                continue
            reps += 1
            bound = base[c.parity()]
            for m, weight in terms:
                if bound > 0:
                    break
                bound += abs(weight)-weight*c(m).real
            if bound > 0:
                continue
            residual += 1
            z = completed(c, 0)
            for t in (2, -2):
                if opposite(z, completed(c, t)):
                    hits[t] += 1
                    break
            else:
                misses.append((q, a))
    check(sum(primitive.values())-1 == 437763 and reps == 219348, "totals")
    check(residual == 518 and hits == {2: 249, -2: 129}, ("witnesses", residual, hits))
    print("primitive", sum(primitive.values())-1, "representatives", reps)
    print("residual", residual, "sign witnesses", sorted(hits.items()))
    return misses


def catalog(misses):
    path = Path(__file__).with_name("DirichletCutoffs.csv")
    with path.open(encoding="ascii", newline="") as fp:
        rows = reader(fp)
        check(next(rows) == ["q", "label", "floor_1e10_height", "ordinate_sign"], "schema")
        table = [tuple(map(int, row)) for row in rows]
    check(len(table) == 140 and [(q, a) for q, a, _, _ in table] == sorted(misses, reverse=True),
          "table coverage")
    counts, records, high, subdivisions, total = Counter(), [], 0, 0, 0
    for q, a, k, e in table:
        n, pieces = certify(q, a, k, e)
        real = dirichlet_char(q, a).is_real()
        subdivisions = max(subdivisions, pieces)
        counts[n, real] += 1
        total += 1 if real else 2
        if k > high:
            records.append((q, a, k, e))
            high = k
    check(len({k for q, a, k, e in table}) == len(table), "disjoint open brackets")
    check(counts == {(1, False): 87, (2, False): 20, (2, True): 33}, counts)
    check(total == 247 and subdivisions <= 10, ("totals", total, subdivisions))
    check([q for q, a, k, e in records] ==
          [241, 145, 107, 97, 73, 47, 37, 33, 25, 23, 17, 12, 8, 5, 3], records)
    print("rectangle counts (number, real)", sorted(counts.items()))
    print("maximum subdivisions", subdivisions, "exceptional characters", total)
    print("records")
    for q, a, k, e in records:
        print(q, a, k, e)


if __name__ == "__main__":
    catalog(screen(*kernels()))
    print("DirichletCutoffsChecks passed")
