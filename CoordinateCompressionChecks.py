"""Exact finite checks for CoordinateCompression.md, Python 3.10+."""
from fractions import Fraction as Q
from itertools import product
from math import comb as C, factorial as fac
from random import Random


def check(test, *where):
    if not test:
        raise ArithmeticError(where)


def changes(seq):
    return sum(x != y for x, y in zip(seq, seq[1:]))


def walk(items):
    word, height, least, missing, down = [], 0, 0, 0, 0
    for step, atom in items:
        if step < 0:
            down += 1
            missing += not atom
        if atom:
            word.append(1 if step > 0 else -1)
        height += step
        least = min(least, height)
        if height:
            word.append(1 if height > 0 else -1)
    return word, down, missing, least


def exhaustive():
    samples = marked = sharp = 0
    parts = [[walk(w) for w in product(product((-1, 1), (0, 1)), repeat=n)]
             for n in range(9)]
    for size in range(1, 9):
        for split in range(size + 1):
            for (a, d, am, ah), (b, e, bm, bh) in product(parts[split], parts[size-split]):
                samples += 1
                s, q = a + b[::-1], d + e
                v = changes(s)
                check(v <= 2*q, s, q)
                if size == 2*q:
                    check(v < 2*q, s, q)
                if v == 2*q:
                    check(ah >= 0 and bh >= 0 and am == bm == 0 and size > 2*q)
                for x in range(1 + bool(am)):
                    for y in range(1 + bool(bm)):
                        marked += 1
                        cap = 2*q - x - y
                        check(v <= cap)
                        if v == cap:
                            sharp += 1
                            check((s[0] < 0) == bool(x) and (s[-1] < 0) == bool(y))
    print("ordinary words with a split", samples, "mark choices", marked, "sharp", sharp)


def shape_cases():
    # One jump of arbitrary fractional part and all possible endpoint orders.
    total = 0
    for n in range(1, 10):
        for j, h in product(range(n), (Q(1, 5), Q(1, 2), Q(4, 5))):
            for outer in range(n+1):
                for inner in range(n+1-outer):
                    left = n-outer-inner
                    for atom in range(1 + (n >= 2)):
                        neg = [(-1, 1)]
                        r = walk(neg*outer + [(j+h, atom)] + neg*inner)[0]
                        word = walk(neg*left)[0] + r[::-1]
                        check(changes(word) < 2*n, n, j, h, outer, inner, atom)
                        total += 1
    # In (16) alpha=1/2 fails at beta=0 and succeeds at beta=1.
    a = Q(1, 2)
    check(a*a > a**3 and (a+3)**2 < (a+2)**3)
    print("fractional single-scale obstruction words", total)


def solve(rows):
    for j in range(len(rows)):
        index = next(i for i in range(j, len(rows)) if rows[i][j])
        rows[j], rows[index] = rows[index], rows[j]
        pivot = rows[j][j]
        rows[j] = [v/pivot for v in rows[j]]
        for i, row in enumerate(rows):
            if i != j and row[j]:
                rows[i] = [v-row[j]*u for v, u in zip(row, rows[j])]
    return [r[-1] for r in rows]


def pair(n, even, power):
    # (x,b) at D=1. Signs encode membership in H or L.
    def sign(i):
        return 1 if (i-n) % 2 == 0 else -1
    x = [Q(i, n)**power for i in range(n+1)]
    ids = range(int(not even), n+1)
    rows = []
    for j in range(int(not even), 2*n - int(not even), 2):
        terms = [sign(i) * (1 if i == 0 else 2) * x[i]**j for i in ids]
        rows.append(terms[:-1]+[-sum(t*x[i]**2 for i, t in zip(ids, terms))/(j+2)])
    b = [Q(0)] * int(not even) + solve(rows) + [Q(0)]
    check(all(b[i] > 0 for i in ids if i != n), n, even, power)
    hi, lo = [], []
    for i in ids:
        (hi if sign(i) > 0 else lo).append((x[i], b[i]))
        if i:
            (hi if (sign(i) > 0) == even else lo).append((-x[i], b[i]))
    check(len(hi) == n + even and len(lo) == n)
    check((Q(1), Q(0)) in hi and (-Q(1), Q(0)) in (hi if even else lo))
    return lo, hi


def p(slots, j):
    return sum(x**j * (x*x/(j+2) + b) for x, b in slots)


def convolve(a, b):
    return [sum(C(j, i) * a[i] * b[j-i] for i in range(j+1))
            for j in range(len(a))]


def raw_gaussian(slots, stop):
    # D=1/2 and mass b/2. Integrate (x Z^2/2 + sqrt(b) Z)^j directly,
    # then center the whole sum. No gamma moment or cumulant formula here.
    ez = [Q(fac(2*j), 2**j * fac(j)) for j in range(stop+1)]
    moments = [Q(1)] + [Q(0)]*stop
    for x, b in slots:
        one = [sum(C(j, 2*h)*(x/2)**(j-2*h)*b**h*ez[j-h]
                   for h in range(j//2+1)) for j in range(stop+1)]
        moments = convolve(moments, one)
    return convolve(moments, [(-moments[1])**j for j in range(stop+1)])


def recover(m):
    cumul = [Q(0)]
    for j in range(1, len(m)):
        cumul.append(m[j] - sum(C(j-1, i-1)*cumul[i]*m[j-i] for i in range(1, j)))
    return cumul


def checks_pairs():
    count = raw = 0
    for n, even, power in product(range(1, 15), (False, True), (1, 2, 3)):
        lo, hi = pair(n, even, power)
        k = 2*n - (not even)
        for j in range(k):
            check(p(lo, j) == p(hi, j), n, even, j)
        for j in range(k, k+7, 2):
            check(p(hi, j) > p(lo, j))
        count += 1
        if n <= 7:
            r = k + 2
            ma, mb = (raw_gaussian(slots, r+6) for slots in (lo, hi))
            check(ma[:r] == mb[:r] and ma[1] == 0)
            check((mb[r] - ma[r])/fac(r) == (p(hi, k)-p(lo, k))/2)
            for j in range(r, r+7, 2):
                check(mb[j] > ma[j])
            for slots, m in ((lo, ma), (hi, mb)):
                c = recover(m)
                check(all(c[j] == fac(j)*p(slots, j-2)/2 for j in range(2, r+7)))
            raw += 1
    print("rational endpoint pairs", count, "independent Gaussian moment pairs", raw)


def sixth_moment():
    # Start with the two explicit lists in section 1, independent of pair().
    # raw_gaussian takes twice the displayed mass as its second argument.
    lo = [(Q(i, 2), Q(15, 16)) for i in (-1, 1)]
    hi = [(Q(-1), Q(0)), (Q(1), Q(0)), (Q(0), Q(9, 8))]
    a, b = (raw_gaussian(slots, 6) for slots in (lo, hi))
    check(a[:6] == b[:6] == [1, 0, Q(17, 8), 0, Q(1251, 64), 0])
    check(a[6] == Q(194175, 512) and b[6] == Q(233055, 512))
    check(b[6] - a[6] == Q(1215, 16))
    print("sixth moment endpoints", a[6], b[6], "width", b[6] - a[6])


def bernstein(signed, a, b, d):
    """Coefficients on [a,b] of d! times the Peano kernel, in Bernstein form."""
    terms = []
    h = b-a
    for j in range(d+1):
        ans = Q(0)
        for x, w, g in signed:
            if x >= b:
                ans += g*w*(x-a)**(d-j)*(x-b)**j
            lower, upper = max(min(x, 0), b), max(x, 0)
            if lower >= upper:
                continue
            # Integrate |s| (s-a)^(d-j) (s-b)^j from lower to upper.
            l, u = lower-b, upper-b
            def integral(m):
                return (u**(m+1)-l**(m+1))/(m+1)
            t = sum(C(d-j, i)*h**(d-j-i) *
                    (integral(i+j+1) + b*integral(i+j)) for i in range(d-j+1))
            ans += g*(1 if x > 0 else -1)*t
        terms.append(ans)
    # Raise degree twice, then add the moving part on [t,b].
    for m in (d+1, d+2):
        terms = [terms[0]] + [((m-i)*terms[i]+i*terms[i-1])/m
                              for i in range(1, m)] + [terms[-1]]
    height = sum(g*(1 if x > 0 else -1) for x, w, g in signed
                 if min(0, x) <= a and b <= max(0, x))
    terms[0] += height*h**(d+1)*(b-h/(d+2))/(d+1)
    terms[1] += height*h**(d+1)*b/((d+1)*(d+2))
    return terms


def kernels():
    cells = coeffs = 0
    for n, even, power in product(range(1, 7), (False, True), (1, 2)):
        lo, hi = pair(n, even, power)
        k = 2*n - int(not even)
        signed = [(x, w, 1) for x, w in hi] + [(x, w, -1) for x, w in lo]
        cuts = sorted({x for x, w, g in signed} | {Q(0)})
        area = [Q(0)]*5
        for a, b in zip(cuts, cuts[1:]):
            co = bernstein(signed, a, b, k-1)
            check(min(co) >= 0 and max(co) > 0, n, even, power, a, b, co)
            cells += 1
            coeffs += len(co)
            # beta integral for E[t^m] over the cell, weighted by k! B(t).
            for m in range(len(area)):
                for j, value in enumerate(co):
                    area[m] += (b-a)*value*Q(k, k+2)*sum(
                        C(m, i)*a**(m-i)*(b-a)**i*Q(C(j+i, i), C(k+2+i, i))
                        for i in range(m+1))
        for m, v in enumerate(area):
            check(C(k+m, m)*v == p(hi, k+m)-p(lo, k+m))
    print("Peano kernel intervals", cells, "exact Bernstein coefficients", coeffs)


def mul(a, b):
    out = [Q(0)]*(len(a)+len(b)-1)
    for j, x in enumerate(a):
        for i, y in enumerate(b):
            out[i+j] += x*y
    return out


def polyint(poly, x):
    return sum(t*x**(j+2)/(j+2) for j, t in enumerate(poly))


def evaluate(poly, x):
    return sum(v*x**i for i, v in enumerate(poly))


def diff(poly):
    return [v*i for i, v in enumerate(poly)][1:]


def residual():
    count = 0
    for n, power in product(range(1, 9), (1, 2, 3)):
        lo, hi = pair(n, True, power)
        P = [Q(1)]
        for y, _ in lo:
            P = mul(P, [-y, Q(1)])
        P2 = mul(P, P)
        Q2 = P2[::-1]
        for j in range(7):
            test = [Q(0)]*j + P2
            direct = sum(polyint(test, x)+w*evaluate(test, x) for x, w in hi)
            direct -= sum(polyint(test, x) for x, w in lo)
            gap = sum(Q2[i]*(p(hi, 2*n+j-i)-p(lo, 2*n+j-i)) for i in range(2*n+1))
            check(direct == gap and (j % 2 or direct > 0))
            count += 1
    print("resolvent coefficients", count)


def expand(x, b, dx, db, order):
    # D=1. Full substitution in p_j as a polynomial in the variation t.
    def power(m):
        return [C(m, i)*x**(m-i)*dx**i for i in range(m+1)]
    v = [u/(order+2) for u in power(order+2)]
    for i, coeff in enumerate(mul(power(order), [b, db])):
        v[i] += coeff
    return v


def variations():
    rng = Random(20010102)
    count = 0
    for k in range(1, 15):
        for collision in (False, True):
            if collision and k % 2:
                continue
            simple = [] if collision else [Q(4)] if k % 2 else [Q(-3), Q(4)]
            for _ in range(8):
                doubles = [Q(j, 7) for j in rng.sample(range(-16, 25), (k-len(simple))//2)]
                R = [Q(1)]
                for y in simple + doubles*2:
                    R = mul(R, [-y, Q(1)])
                # Derivative matrix for the free parameters, with group shape 2
                # at the location of a split double coordinate.
                def row(j):
                    v = [y**(j+1) for y in simple]
                    for i, y in enumerate(doubles):
                        d = 2 if collision and i == 0 else 1
                        v.extend([y**j, d*y**(j+1) + (2*j*y**(j-1) if j else 0)])
                    return v
                for y in (doubles[:1] if collision else simple):
                    def path(j):
                        if collision:
                            u = expand(y, Q(1), Q(1), Q(0), j)
                            v = expand(y, Q(1), -Q(1), Q(0), j)
                            return [a+b for a, b in zip(u, v)]
                        return expand(y, Q(0), -1/y, Q(1), j)
                    check(all(path(j)[1] == 0 for j in range(k+1)))
                    repair = solve([row(j) + [-path(j)[2]] for j in range(k)])
                    for j in range(k+1):
                        result = path(j)[2] + sum(a*b for a, b in zip(row(j), repair))
                        if j < k:
                            check(result == 0)
                        elif collision:
                            check(result == evaluate(diff(diff(R)), y) > 0)
                        else:
                            check(result == -evaluate(diff(R), y)/(2*y) < 0)
                    count += 1
    print("corrected order-two variations", count)


if __name__ == "__main__":
    exhaustive()
    shape_cases()
    checks_pairs()
    sixth_moment()
    kernels()
    residual()
    variations()
    print("all exact checks passed")
