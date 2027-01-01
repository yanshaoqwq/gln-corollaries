"""Independent finite checks for DirichletDepth.md.

Use Python 3.12 and python-flint 0.9.0.  No random sampling, network or
unverified floating point comparisons are used.  See the verification note.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb

from flint import arb, ctx

ctx.prec = 320
counts = Counter()


def check(key, ok, *details):
    if not ok:
        raise ArithmeticError((key, *details))
    counts[key] += 1


def ball(x):
    x = Q(x)
    return arb(x.numerator) / x.denominator


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def multiply(a, b):
    """Truncated product, both series of the same length."""
    return [sum(a[j] * b[k - j] for j in range(k + 1))
            for k in range(len(a))]


def projection(a, shape, density=False):
    """Tail at zero, or density there, for integer Dirichlet shapes.

    The knots have multiplicities given by shape. Sum the residues at
    positive knots of z^(s-1) / prod (z-a_j)^shape_j for the tail.
    For the density replace the numerator by (s-1) z^(s-2).
    """
    poles = Counter()
    for x, k in zip(a, shape, strict=True):
        poles[Q(x)] += k
    if density and 0 in poles:
        raise ValueError("test the density only off the knots")
    s = sum(shape)
    power = s - 1 - int(density)
    out = Q(0)
    for x, r in poles.items():
        if x <= 0:
            continue
        series = [comb(power, k) * x ** (power - k) if k <= power else Q(0)
                  for k in range(r)]
        for y, m in poles.items():
            if y == x:
                continue
            series = multiply(series, [
                (-1)**k * comb(m + k - 1, k) / (x - y)**(m + k)
                for k in range(r)])
        out += series[-1]
    return out * (s - 1 if density else 1)


def integer_beta(p, q):
    """Binomial formula for B(p,q)."""
    u = Q(p, p+q)
    n = p+q-1
    return sum(comb(n, j)*u**j*(1-u)**(n-j) for j in range(p))


def test_slice(a, shape):
    """Obtain moments from ratios of densities with shifted shapes."""
    n, s = len(a), sum(shape)
    f = projection(a, shape, True)
    check("slice densities", f > 0, shape, a)

    def ratio(*indices):
        shifted = tuple(k + indices.count(i) for i, k in enumerate(shape))
        return projection(a, shifted, True) / f

    first = [Q(k, s) * ratio(i) for i, k in enumerate(shape)]
    check("first moment constraints", sum(first) == 1 and dot(a, first) == 0,
          shape, a, first)
    for i, j in combinations(range(n), 2):
        second = Q(shape[i]*shape[j], s*(s+1))*ratio(i, j)
        lhs = s*(a[i]-a[j])*second
        rhs = a[i]*shape[j]*first[i] - a[j]*shape[i]*first[j]
        check("slice identities (5)", lhs == rhs, shape, a, i, j)
    stationary = all(x*s == k for x, k in zip(first, shape, strict=True))
    check("stationarity classification", stationary == (len(set(a)) == 2),
          shape, a)


def test_integer_shapes():
    for shape in [(2, 3), (1, 2, 3), (3, 2, 1), (1, 2, 1, 2), (2, 1, 3, 1),
                  (3, 1, 2, 2), (4, 3, 2, 1), (1, 1, 1, 1, 1), (2, 3, 4, 2, 1)]:
        n = len(shape)
        for start in product(range(-2, 3), repeat=n-1):
            if not any(start):
                continue
            a = start + (-Q(dot(start, shape[:-1]), shape[-1]),)
            ix = [i for i, x in enumerate(a) if x > 0]
            jx = [i for i, x in enumerate(a) if x < 0]
            p = sum(shape[i] for i in ix)
            q = sum(shape[j] for j in jx)
            lo = integer_beta(min(shape[i] for i in ix), q)
            hi = integer_beta(p, min(shape[j] for j in jx))
            prob = projection(a, shape)
            check("inertia bounds", lo <= prob <= hi, shape, a)
            eql = len(ix) == 1 and len({a[j] for j in jx}) == 1
            equ = len(jx) == 1 and len({a[i] for i in ix}) == 1
            check("inertia equality cases", (prob == lo) == eql and
                  (prob == hi) == equ, shape, a, prob)
            g = integer_beta(min(shape), sum(shape) - min(shape))
            hits = eql and 0 not in a and shape[ix[0]] == min(shape)
            check("depth and equality", prob >= g and (prob == g) == hits,
                  shape, a, prob)
            if 0 not in a:
                test_slice(a, shape)
        # Include every ordered two-group cut, even at nonintegral knots.
        for bits in product((0, 1), repeat=n):
            if all(bits) or not any(bits):
                continue
            a = tuple(x - Q(dot(bits, shape), sum(shape)) for x in bits)
            test_slice(a, shape)


def test_hessians():
    """Direct symmetric differences from residues, including mixed tilts."""
    h = Q(1, 2**32)
    for shape in [(1, 1, 1), (2, 3, 4), (1, 3, 2, 4), (3, 2, 5, 1, 2)]:
        n, s = len(shape), sum(shape)
        for split in range(1, n):
            p = sum(shape[:split])
            q = s - p
            u = Q(p, s)
            f = (s-1)*comb(s-2, p-1)*u**(p-1)*(1-u)**(q-1)
            a = tuple((i < split) - u for i in range(n))
            base = integer_beta(p, q)
            for c, d in [(1, 0), (0, 1), (1, 1), (1, -2)]:
                b = [Q(0)] * n
                for lo, hi, scale in [(0, split-1, c), (split, n-1, d)]:
                    b[lo] += Q(scale, shape[lo])
                    b[hi] -= Q(scale, shape[hi])
                if not any(b):
                    continue
                var = [k*x*x for k, x in zip(shape, b, strict=True)]
                L = sum(var[:split]) / (p*(p+1))
                M = sum(var[split:]) / (q*(q+1))
                target = f * (-u/(1-u)*L + (1-u)/u*M)

                def value(t):
                    return projection([x+t*y for x, y in zip(a, b, strict=True)], shape)

                observed = (value(h)+value(-h)-2*base) / h**2
                check("Hessian differences (6)", abs(observed-target) < Q(1, 2**48),
                      shape, split, b, target, observed)


def beta_prob(p, q):
    return (ball(q)/ball(p+q)).beta_lower(ball(q), ball(p), regularized=True)


def beta_density(p, q):
    u = ball(p)/ball(p+q)
    return (u**ball(p-1) * (1-u)**ball(q-1)
            * ball(p+q).gamma() / (ball(p).gamma()*ball(q).gamma()))


def corner_integral(p, rest, intercepts):
    """Integrate on a simplex clipped at the first vertex.

    Parameters p, rest and intercepts are exact rationals. After scaling
    by intercepts t_j, expand (1-sum t_j y_j)^(p-1) on sum y_j <= 1.
    The generating function of h_k is prod (1-t_j z)^(-rest_j).
    """
    q = sum(rest)
    top = max(intercepts)
    if not 0 < min(intercepts) <= top < 1:
        raise ValueError("one vertex must be isolated")
    prefactor = ball(p+q).gamma() / (ball(p).gamma()*ball(q+1).gamma())
    params = list(map(ball, rest))
    steps = list(map(ball, intercepts))
    for a, t in zip(params, steps, strict=True):
        prefactor *= t**a
    peak = ball(top)
    # The first omitted absolute binomial coefficient times top^k
    # bounds that term pointwise. The ratios are at most top for k>p.
    tail = arb(1)
    factor = arb(1)
    partials = [arb(0) for _ in rest]
    value = h = arb(1)
    for k in range(1, 20001):
        tail *= abs(k-ball(p))*peak/k
        if k > p and tail/(1-peak) < arb(2)**-175:
            counts["simplex integrals"] += 1
            return prefactor * (value + arb(0, tail/(1-peak)))
        partials = [t*(v+h) for t, v in zip(steps, partials, strict=True)]
        h = dot(params, partials)/k
        factor *= (k-ball(p))/(k+ball(q))
        value += factor*h
    raise ArithmeticError("series did not meet the requested error")


def test_corners():
    # Isolate the first coordinate. Include shapes smaller than one,
    # repeated parameters, asymmetry and a two-coordinate case.
    examples = [
        (Q(1, 3), Q(1, 2)),
        (Q(1, 2), Q(1, 2), Q(1, 2)),
        (Q(3, 4), Q(1, 4), Q(1, 2), Q(4, 3)),
        (Q(5, 4), Q(2, 3), Q(9, 4)),
        (Q(3, 2), Q(7, 3), Q(1, 2), Q(1, 4), Q(2)),
        (Q(7, 3), Q(7, 3), Q(7, 3)),
        (Q(9, 2), Q(3), Q(5, 3), Q(1, 2)),
        (Q(2), Q(3), Q(4), Q(2)),
        (Q(4), Q(2), Q(1), Q(3), Q(1)),
    ]
    eps = Q(1, 2**34)
    for shape in examples:
        p, *rest = shape
        q = sum(rest)
        u = p/(p+q)
        x = [a/(p+q) for a in rest]
        base = beta_prob(p, q)
        f = beta_density(p, q)
        fp = f*ball((2*u-1)/(u*(1-u)))
        value = corner_integral(p, rest, [1-u for _ in rest])
        check("untilted beta overlaps", value.overlaps(base), shape)
        for raw in [(1, -1, 3, -2), (0, 1, 2, -1), (2, -3, -1, 3)]:
            v = [Q(j, 10) for j in raw[:len(rest)]]
            d = -sum(v)
            b = [p*(q+1)*(w/r+d/q) for r, w in zip(rest, v, strict=True)]
            check("tilt constraints", dot(rest, b) == 0, shape, b)
            loss = p*(q+1)/2 * (sum(w*w/r for w, r in zip(v, rest, strict=True))
                               - d*d/q)
            second = -fp*ball(d*d/2) - f*ball(loss)
            tilt_values = []
            for scale in [0, 1, 2]:
                masses = []
                for t in [eps, -eps]:
                    tilt = [t*scale*bj for bj in b]
                    point = [xj+t*vj for xj, vj in zip(x, v, strict=True)]
                    offset = u + t*d + dot(tilt, point)
                    steps = [(1-offset)/(1-bj) for bj in tilt]
                    mass = corner_integral(p, rest, steps)
                    if all(a.denominator == 1 for a in shape):
                        co = [1-offset] + [bj-offset for bj in tilt]
                        exact = projection(co, [int(a) for a in shape])
                        check("residue overlaps", mass.overlaps(ball(exact)), shape, t)
                    masses.append(mass)
                left, right = masses
                first_obs = (left-right)/ball(2*eps)
                quad_obs = (left+right-2*base)/ball(2*eps**2)
                expected = second + f*ball((1-scale)**2*loss)
                check("first differences (7)", abs(first_obs+f*ball(d)) < arb(2)**-47,
                      shape, first_obs)
                check("quadratic differences (7)-(9)",
                      abs(quad_obs-expected) < arb(2)**-43,
                      shape, quad_obs, expected)
                tilt_values.append(left)
            if loss > 0:
                check("strict tilt improvement",
                      tilt_values[1] < tilt_values[0] and tilt_values[1] < tilt_values[2],
                      shape, tilt_values)


def test_beta():
    grid = list(map(Q, ["1/32", "1/5", "1/2", "1", "5/4", "3/2",
                        "2", "7/3", "4", "10", "31/2", "32", "70"]))
    for p in grid:
        previous = arb(1)
        for q in grid:
            prob = beta_prob(p, q)
            check("strict beta comparisons", 0 < prob < previous, p, q)
            check("beta reflection", (prob+beta_prob(q, p)).contains(1), p, q)
            previous = prob
            if p.denominator == q.denominator == 1:
                check("binomial overlaps", prob.overlaps(ball(integer_beta(int(p), int(q)))),
                      p, q)
    check("worked examples", integer_beta(2, 4) == Q(112, 243))
    check("worked examples", integer_beta(1, 5) == Q(5, 6)**5)
    check("worked examples", beta_prob(Q(1, 2), 1).overlaps(1-1/arb(3).sqrt()))


if __name__ == "__main__":
    test_integer_shapes()
    test_hessians()
    test_beta()
    test_corners()
    print("precision (bits)", ctx.prec)
    for name, number in counts.items():
        print(name, number)
