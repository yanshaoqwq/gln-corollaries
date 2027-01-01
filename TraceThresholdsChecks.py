"""Independent finite checks for TraceThresholds.md. Requires python-flint 0.9.0."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement
from math import comb, factorial, isqrt

from flint import arb, ctx, fmpq

ctx.prec = 320
counts = Counter()


def check(label, condition):
    if not condition:
        raise ArithmeticError(label)
    counts[label] += 1


def ball(x):
    if isinstance(x, F):
        return arb(fmpq(x.numerator, x.denominator))
    return arb(x)


def root(x):
    x = F(x)
    p, q = isqrt(x.numerator), isqrt(x.denominator)
    if p*p == x.numerator and q*q == x.denominator:
        return F(p, q)
    return ball(x).sqrt()


def grouped(pairs):
    """Combine repeated rational scales. Zero scales are inactive."""
    groups = Counter()
    for a, d in pairs:
        if a:
            groups[F(a)] += d
    return tuple(sorted(groups.items()))


def coefficients(groups):
    """Partial fractions at each pole, in powers of 1-a*z."""
    result = []
    if any(isinstance(a, arb) for a, _ in groups):
        groups = [(ball(a), d) for a, d in groups]
    for i, (a, d) in enumerate(groups):
        terms = [1] + [0]*(d-1)
        for j, (b, k) in enumerate(groups):
            if i == j:
                continue
            lead = (a/(a-b))**k
            ratio = -b/(a-b)
            coeffs = [lead*comb(k+l-1, l)*ratio**l for l in range(d)]
            terms = [sum(terms[l-r]*coeffs[r] for r in range(l+1))
                     for l in range(d)]
        result.append((a, tuple(reversed(terms))))
    return tuple(result)


@lru_cache(None)
def rational_fractions(groups):
    parts = coefficients(groups)
    # Independently compare the constant and first two Taylor coefficients.
    mean = sum(a*d for a, d in groups)
    var = sum(a*a*d for a, d in groups)
    for l, target in enumerate((1, mean, (mean*mean+var)/2)):
        observed = sum(c*comb(k+l, l)*a**l
                       for a, terms in parts for k, c in enumerate(terms))
        check("rational transform coefficients", observed == target)
    return parts


def evaluate(parts, x, derivative=0):
    """Survival function for derivative 0, density derivatives for 1, 2, 3."""
    if x < 0:
        value = evaluate(tuple((-a, terms) for a, terms in parts), -x, derivative)
        return 1-value if not derivative else (-1)**(derivative-1)*value
    if not (x >= 0):
        raise ArithmeticError("undecided sign at zero")
    total = arb(0)
    for a, terms in parts:
        if a <= 0:
            continue
        a = ball(a)
        y = ball(x)/a
        p = [(-y).exp()]
        for j in range(1, len(terms)):
            p.append(p[-1]*y/j)
        cdf = arb(0)
        for j, c in enumerate(terms):
            cdf += p[j]
            if not derivative:
                term = cdf
            else:
                r = derivative-1
                term = sum((-1)**(r-l)*comb(r, l)*p[j-l]
                           for l in range(min(j, r)+1))/a**derivative
            total += ball(c)*term
    if not derivative:
        check("narrow survival enclosures", total.rad() < arb(2)**-145)
    return total


def prob(pairs, x, derivative=0):
    return evaluate(rational_fractions(grouped(pairs)), x, derivative)


def cap_groups(total, d, power):
    """Total in units of ordinary or squared scale, cap one."""
    k = int(total)
    tail = total-k
    groups = [(F(1), k*d)] if k else []
    if tail:
        groups.append((tail if power == 1 else root(tail), d))
    return groups


def case_study():
    base = [(F(1), 2), (F(1, 2), 1)]
    augmented = [(F(1), 4), (F(1, 2), 1)]
    m, v = F(5, 2), F(9, 4)
    for x in (F(7, 2), F(351, 100), F(16, 3), F(6)):
        t = ball(x)
        u = (-t).exp()
        polys = (t**3-3*t*t+6*t-6+6*u, -t**3+6*t*t-12*t+12-12*u,
                 t**3-9*t*t+24*t-24+24*u)
        for r, p in enumerate(polys, 1):
            computed = prob(augmented, x, r)
            check("explicit density and derivatives", abs(computed-u*p/3) < arb(2)**-245)
    check("violations of proposed cutoffs", prob(augmented, F(7, 2), 2) > 0)
    check("violations of proposed cutoffs",
          prob(augmented, F(16, 3), 3) < 0 < prob(augmented, F(6), 3))
    check("violations of proposed cutoffs", 1+root(v+1) < ball(F(17, 6)))

    # Exact rational rotations keep the squared norm fixed.
    for t in (F(1, 256), F(1, 1024), F(1, 4096)):
        q = [(1+t, 1), (1-t, 1), (F(1, 2), 1)]
        x = F(351, 100)
        diff1 = prob(base, x)-prob(q, x)
        check("fixed-mean reversals", x > m+1+t and diff1 > 0)
        a, b = (1-t*t+2*t)/(1+t*t), (1-t*t-2*t)/(1+t*t)
        q = [(a, 1), (b, 1), (F(1, 2), 1)]
        z = F(17, 6)
        diff2 = prob(base, z+m)-prob(q, z+a+b+F(1, 2))
        check("fixed-variance reversals",
              a > 1 > b > 0 and a*a+b*b == 2 and
              ball(z) > ball(a)+root(v+a*a) and diff2 > 0)
        if t == F(1, 256):
            print("upper tail decreases at t=1/256", diff1.str(15), diff2.str(15))


def capped_reversals():
    for k in (6, 10, 14):
        gap = F(1, 2**k)
        delta = gap/64
        upper = [(1, 1), (1-delta, 2)]
        m = 3-2*delta
        packed = [(1, 2), (1-2*delta, 1)]
        x = m+1-gap
        check("below the relative upper cutoff", prob(upper, x) > prob(packed, x))
        lower = [(1, 3), (delta, 2)]
        left = [(1, 3), (2*delta, 1)]
        x = 3+2*delta-1+gap
        check("below the relative lower cutoff", prob(lower, x) < prob(left, x))
        v = 1+2*(1-delta)**2
        c = root(v-2)
        center = 2+ball(c)
        t = 3-gap
        cap = coefficients([(F(1), 2), (c, 1)])
        check("below the absolute one-sided cutoff",
              ball(t) < 1+root(v+1) and prob(upper, t+m) > evaluate(cap, center+ball(t)))


def integer_tests():
    # Include repeated and opposite scales, all-negative vectors and zeros.
    for d in (1, 2, 3):
        for vec in combinations_with_replacement([F(k, 4) for k in range(-4, 5)], 3):
            if not any(vec):
                continue
            pairs = [(c, d) for c in vec]
            m = sum(vec)*d
            size = sum(c*c for c in vec)
            v = size*d
            cap = cap_groups(size, d, 2)
            # There is at most one irrational scale and it is strictly below one.
            parts = coefficients(cap)
            center = sum(ball(a)*k for a, k in cap)
            same = min(vec) >= 0 and sum(0 < c < 1 for c in vec) <= 1
            for shift in (F(0), F(3, 4)):
                t = 1+root(v+1)
                if isinstance(t, arb):
                    t += ball(shift)
                else:
                    t += shift
                ref = (ball(v)+ball(t)).gamma_upper(ball(v), regularized=True)
                packed = evaluate(parts, ball(t)+center)
                original = prob(pairs, t+(ball(m) if isinstance(t, arb) else m))
                check("signed capped comparisons", original.overlaps(packed)
                      if same else original < packed)
                check("variance gamma comparisons", packed.overlaps(ref)
                      if size.denominator == 1 else packed < ref)
        for vec in combinations_with_replacement([F(k, 4) for k in range(1, 5)], 4):
            pairs = [(c, d) for c in vec]
            total = sum(vec)
            m = d*total
            cap = cap_groups(total, d, 1)
            same = sum(c < 1 for c in vec) <= 1
            for dist in (F(1), F(5, 4)):
                for side in (-1, 1):
                    x = m+side*dist
                    if x <= 0:
                        continue
                    left, mid = prob(pairs, x), prob(cap, x)
                    right = ball(x).gamma_upper(ball(m), regularized=True)
                    check("nonnegative capped comparisons", left.overlaps(mid)
                          if same else side*(mid-left) > 0)
                    check("mean gamma comparisons", mid.overlaps(right)
                          if total.denominator == 1 else side*(right-mid) > 0)


def positive_mixture(pairs, x):
    """Independent common-scale expansion. Enclose all omitted mass."""
    pairs = [(ball(a), d) for a, d in pairs]
    small = min(a for a, _ in pairs)
    shape = sum(d for _, d in pairs)
    param = [(ball(1-small/a), ball(d)) for a, d in pairs if a > small]
    weight = arb(1)
    for a, d in pairs:
        weight *= ball(small/a)**ball(d)
    z = ball(x)/ball(small)
    mass = total = arb(0)
    q = z.gamma_upper(ball(shape), regularized=True)
    delta = z**ball(shape)*(-z).exp()/(ball(shape)+1).gamma()
    # The logarithmic derivative gives a positive recurrence.
    partial = [arb(0) for _ in param]
    for j in range(3600):
        mass += weight
        total += weight*q
        if abs(1-mass) < arb(2)**-156:
            return total+arb(0, arb(2)**-156)
        q += delta
        delta *= z/(ball(shape)+j+1)
        for i, (r, _) in enumerate(param):
            partial[i] = weight+r*partial[i]
        weight = sum(d*r*partial[i] for i, (r, d) in enumerate(param))/(j+1)
    raise ArithmeticError("common scale tail")

def fractional_tests():
    for shape in (F(1, 2), F(1), F(3, 2), F(5, 2)):
        for vec in combinations_with_replacement([F(1, 2), F(2, 3), F(3, 4), F(1)], 4):
            pairs = [(a, shape) for a in vec]
            total = sum(vec)
            cap1 = cap_groups(total, shape, 1)
            mean = shape*total
            for side in (-1, 1):
                x = mean+side
                if x <= 0:
                    continue
                p = positive_mixture(pairs, x)
                if shape == 1:
                    check("independent positive cross checks",
                          p.overlaps(prob([(a, 1) for a in vec], x)))
                if sum(a < 1 for a in vec) > 1:
                    q = positive_mixture(cap1, x)
                    check("mixture mean comparisons", side*(q-p) > 0)
                    ref = ball(x).gamma_upper(ball(mean), regularized=True)
                    check("mixture mean gamma comparisons",
                          q.overlaps(ref) if total.denominator == 1 else side*(ref-q) > 0)
        # Two positive unit scales combine to an integer shape. All
        # negative scales equal -1/2, so tilt their total by exp(-Y/2).
        k = int(2*shape)
        for n in (1, 2, 3):
            neg = n*shape
            v = k+neg/4
            threshold = 1+(ball(v)+1).sqrt()
            x = threshold+k-ball(neg/2)
            moments = [ball(F(2, 3))**ball(neg)]
            for j in range(1, k):
                moments.append(moments[-1]*(ball(neg)+j-1)/(3*j))
            original = (-x).exp()*sum(moments[j]*x**(l-j)/factorial(l-j)
                                      for l in range(k) for j in range(l+1))
            r = root(F(n, 4))
            packed = positive_mixture([(1, k), (r, shape)], threshold+k+ball(r)*ball(shape))
            ref = (threshold+ball(v)).gamma_upper(ball(v), regularized=True)
            check("tilted signed comparisons", original < packed < ref)
            if shape == 1:
                direct = prob([(1, 2), (F(-1, 2), n)], x)
                check("tilted cross checks", abs(original-direct) < arb(2)**-230)


def derivative_tests():
    for d in (1, 2, 3):
        for extra in (F(-1), F(-1, 3), F(1, 2), F(3, 4)):
            for a, b in ((F(1), F(1, 2)), (F(1), F(-1, 2)), (F(-1, 2), F(-1))):
                pairs = [(a, d), (b, d), (extra, d)]
                aug = [(a, d), (b, d), (extra, d), (a, 1), (b, 1)]
                m = d*(a+b+extra)
                v = d*(a*a+b*b+extra*extra)
                bound = 3+(ball(v)+1).sqrt()
                for side in (-1, 1):
                    check("curvature on signed tails",
                          prob(aug, ball(m)+side*(bound+ball(F(1, 7))), 3) >= 0)
                # A rational rotation preserves the sum of squares.
                step = F(1, 2**32)
                for x in (F(5, 4), F(13, 4)):
                    def rotated(t):
                        aa = ((1-t*t)*a+2*t*b)/(1+t*t)
                        bb = ((1-t*t)*b-2*t*a)/(1+t*t)
                        return prob([(aa, d), (bb, d), (extra, d)], x+d*(aa+bb-a-b))

                    def linear(t):
                        return prob([(a+t, d), (b-t, d), (extra, d)], x)

                    c1 = (linear(step)-linear(-step))/ball(2*step)
                    c2 = (rotated(step)-rotated(-step))/ball(2*step)
                    check("mean transfer differences",
                          abs(c1+ball(d*(a-b))*prob(aug, x, 2)) < arb(2)**-47)
                    check("variance transfer differences",
                          abs(c2-ball(2*d*a*b*(a-b))*prob(aug, x, 3)) < arb(2)**-47)
    for d in (1, 2, 3, 5):
        for a, b, c in combinations_with_replacement([F(1, 4), F(1, 2), F(3, 4), F(1)], 3):
            if a == b == c:
                continue
            # a is the smallest, c the recipient.
            aug = [(c, d+1), (b, d), (a, d+1)]
            m = d*(a+b+c)
            v = d*(a*a+b*b+c*c)
            check("smallest donor mode", prob(aug, m+c, 2) < 0)
            y = ball(m+c)+ball(v+c*c).sqrt()
            check("smallest donor inflection", prob(aug, y, 3) > 0)


def two_blocks(A, B, positive, x):
    """Density of G_A + G_B/2 or G_A - G_B at x, by positive sums."""
    if positive:
        term = (arb(2)**B * (-2*x).exp() * x**(A+B-1) / arb(A+B).gamma())
        total = term
        for j in range(20000):
            ratio = x*(A+j)/((j+1)*(A+B+j))
            term *= ratio
            if ratio < ball(F(3, 4)) and term < arb(2)**-215:
                return total+arb(0, arb(2)**-213)
            total += term
        raise ArithmeticError("two-block density tail")
    if x < 0:
        A, B, x = B, A, -x
    term = (-x).exp()*x**(A-1)/(arb(2)**B*arb(A).gamma())
    total = term
    for j in range(A-1):
        term *= ((A-1-j)*(B+j))/(2*(j+1)*x)
        total += term
    return total


def shift_tests():
    for positive in (True, False):
        for n in (16, 64, 256, 512):
            # Two unit scales plus eight half scales or six minus-unit scales.
            A, B = 2*n+2, (8 if positive else 6)*n
            m = (6 if positive else -4)*n
            s = arb((4 if positive else 8)*n).sqrt()
            shift = ball(F(5, 4) if positive else F(5, 2))
            for side in (-1, 1):
                y = m+shift+side*3/s
                p, q = (two_blocks(A-j, B, positive, y) for j in range(2))
                check("mode shifts", side*(q-p) < 0)
                p, q, r = (two_blocks(A-j, B, positive, y+s) for j in range(3))
                check("inflection shifts", side*(r-2*q+p) > 0)


if __name__ == "__main__":
    case_study()
    capped_reversals()
    integer_tests()
    fractional_tests()
    derivative_tests()
    shift_tests()
    for test, number in sorted(counts.items()):
        print(f"{test} = {number}")
