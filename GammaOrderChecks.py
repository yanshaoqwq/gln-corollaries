"""Independent finite checks for GammaOrder.md. Requires python-flint 0.9.0."""

from collections import Counter
from fractions import Fraction as Q
from math import comb, factorial
from random import Random

from flint import arb, ctx, fmpq, fmpz_mpoly_ctx

ctx.prec = 320
counts = Counter()


def check(label, condition):
    if not condition:
        raise ArithmeticError(label)
    counts[label] += 1


def ball(x):
    return arb(fmpq(x.numerator, x.denominator)) if isinstance(x, Q) else arb(x)


def algebra():
    # v=t/x. The derivative of P(v) exp(-v) after removing exp(-v).
    ctx_poly = fmpz_mpoly_ctx.get(("x", "c", "v", "p", "k", "d", "y"))
    x, c, v, p, k, d, y = ctx_poly.gens()

    def dv(poly):
        return poly.derivative("v") - poly

    # Use t=xv after taking partial derivatives, or apply x*d/dx
    # at fixed t to the polynomial in x and v.
    poly = c*(2+2*v+v*v)-x*v*(1+v)
    check("polynomial", x*poly.derivative("x")-v*dv(poly) == (c-x)*v**3)
    sl = 3*(2+2*v+v*v)+v**3
    check("polynomial", dv(sl) == -v**3)
    bound = x*(3-x*x)*(2+2*v+v*v)-2*x*v*(1+v)
    check("polynomial", x*bound.derivative("x")-v*dv(bound) == x*(1-x*x)*sl)
    # Multiply the path derivative by 3*x*(p-x^2), d=k'(q).
    path = k*(2+2*v+v*v)-p*x*v*(1+v)
    dg = 3*x*(p-x*x)*(d*path.derivative("k")-path.derivative("p"))
    dg += (2*d+3*x)*(x*path.derivative("x")-v*dv(path))
    target = x*(p-x*x)*(2*d*sl+3*x*v*(2+2*v+v*v))
    check("polynomial", 2*dg-target == (2*d+3*x)*v**3*(2*k-x*(3*p-x*x)))
    # Cross-check the lower tangent with an integer polynomial identity.
    gap = 3*(x*x*(2-x*x)-y*y*(2-y*y))-4*y*(x*(3-x*x)-y*(3-y*y))
    check("polynomial", gap == (x-y)**2*(6-3*x*x-2*x*y-y*y))


def f(u):
    return u*(3-u*u)/2


def invert(m):
    return 2*(m.asin()/3).sin()


def bracket(fun, val, lo, hi):
    for _ in range(75):
        mid = (lo+hi)/2
        if fun(mid) > val:
            hi = mid
        else:
            lo = mid
    if not fun(lo) <= val <= fun(hi):
        raise ArithmeticError("root not bracketed")
    return lo, hi


def rational_cases():
    rnd = Random(15845)

    def a(t):
        return 2*t/(1+t*t)

    def b(t):
        return (1-t*t)/(1+t*t)

    for _ in range(600):
        n = rnd.randint(2, 9)
        mass = [rnd.randint(1, 10) for _ in range(n)]
        m = h = Q(0)
        scales = []
        for value in mass:
            w = Q(value, sum(mass))
            e = Q(rnd.randint(0, 99), 200)
            x = Q(rnd.randint(-99, 99), 100)
            while x*x > w*(1-2*e):
                x /= 2
            scales.append(x*(1+e))
            m += w*scales[-1]
            h += w*x*x*(1+2*e)
        if m < 0:
            m = -m
            scales = [-c for c in scales]
        # Independent inversion on a rationally parametrized circle.
        yl, y = bracket(f, m, Q(0), Q(1))
        u, v = bracket(lambda t: a(t)**3-b(t)**3, m, Q(0), Q(1))
        if 2*a(u)**2 <= 1 <= 2*a(v)**2:
            cap = Q(1, 2)
        else:
            cap = min(a(t)**4+b(t)**4 for t in (u, v))
        check("rational bounds", y*y*(2-y*y) < h < cap)
        check("overlapping roots", max(yl, a(u)-b(u)) <= min(y, a(v)-b(v)))
        # Test against inner bounds. Both a and -b increase on [0,1].
        for c in scales:
            check("effective scales", -b(v) <= c <= a(u))


def fit_tests():
    # Dimensionless coefficients for (23) and (24). Divide the
    # shapes and Poisson parameters by D, and the scales by b.
    for y in (Q(0), Q(1, 7), Q(2, 5), Q(3, 4), Q(21, 23)):
        m = f(y)
        if y:
            previous = -1
            for j in range(21):
                x = y+(m-y)*j/20
                d, lam = (3-2*m/x)/x**2, (m/x-1)/x**2
                h = x**4*(d+4*lam)
                check("single fit", d >= 1 and lam >= 0 and
                      x*x*(d+2*lam) == 1 and x**3*(d+3*lam) == m and
                      h == m*m-(m-x)**2 and h > previous)
                previous = h
            check("common scale", previous == m*m)
        previous = m*m
        for j in range(1, 71):
            s = Q(j, 100)
            p = 1-s*s
            a = (m+s**3)/p
            if a*a > p:
                break
            d = p/a**2
            h = d*a**4+s**4
            check("central fit", d >= 1 and d*a*a+s*s == 1 and
                  d*a**3-s**3 == m and h == m*m+s*s*(m+s)**2/p and
                  h > previous)
            previous = h


def raw_moment(terms, n):
    # Each triple is (scale, shape, Poisson mean). Scale zero encodes
    # a normal with variance stored in the second slot.
    cumulants = [arb(0), arb(0)]
    for j in range(2, n+1):
        value = arb(0)
        for x, d, lam in terms:
            if x.is_zero():
                if j == 2:
                    value += d
            else:
                value += factorial(j-1)*(d+j*lam)*x**j
        cumulants.append(value)
    moment = [arb(1)]
    for j in range(1, n+1):
        moment.append(sum(comb(j-1, k-1)*cumulants[k]*moment[j-k]
                          for k in range(1, j+1)))
    return moment


def moment_tests():
    rnd = Random(55121)
    for shape in (Q(1, 7), Q(1, 2), Q(1), Q(5), Q(100)):
        D = ball(shape)
        b = 1/D.sqrt()
        for j in range(20):
            terms = []
            for _ in range(1+j % 6):
                x = ball(rnd.choice((-1, 1))*rnd.randint(1, 20))
                terms.append((x, D+ball(Q(rnd.randint(0, 30), 11)),
                              ball(Q(rnd.randint(0, 60), 17))))
            # Include a normal to ensure strictness.
            terms.append((arb(0), ball(Q(j+1, 20)), arb(0)))
            sd = raw_moment(terms, 2)[2].sqrt()
            terms = [(x/sd, d if not x.is_zero() else d/sd**2, l)
                     for x, d, l in terms]
            middle = raw_moment(terms, 14)
            m = middle[3]/(2*b)
            y = invert(m)
            A, B = ((2-y*y).sqrt()+y)/2, ((2-y*y).sqrt()-y)/2
            lower = raw_moment([(b*y, D, D*(1/y**2-1)/2)], 14)
            upper = raw_moment([(b*A, D, arb(0)), (-b*B, D, arb(0))], 14)
            for i in range(4):
                check("matched moments", lower[i].overlaps(middle[i])
                      and upper[i].overlaps(middle[i])
                      and upper[i].overlaps(lower[i]))
            for i in range(4, 15, 2):
                for shift in (-3, 0, 2):
                    def shifted(moments):
                        return sum(comb(i, k)*shift**(i-k)*moments[k]
                                   for k in range(i+1))
                    check("shifted even moments",
                          shifted(lower) < shifted(middle) < shifted(upper))


def parameters(y, fraction):
    # D=1. Invert using the trigonometric triple-angle identity.
    m = f(y)
    B = ((2-y*y).sqrt()-y)/2
    A = B+y
    if fraction == 1:
        return A, B, arb(0)
    if fraction == 0:
        return y, arb(0), (1/y**2-1)/2 if y > 0 else arb(0)
    s = B*ball(fraction).sqrt()
    p = 1-s*s
    r = p.sqrt()*invert((m+s**3)/(p*p.sqrt()))
    return r, s, (p/r**2-1)/2


def cubic(r, s, lam, t):
    # Direct integration of the original variables for shape one,
    # without characteristic functions or the canonical comparison.
    # E[(r G_{1+N} - s G'_1 - a)_+^3], N ~ Poisson(lam).
    if r.is_zero():
        phi = (-t*t/2).exp()/(2*arb.pi()).sqrt()
        return (2+t*t)*phi - t*(3+t*t)*(t/arb(2).sqrt()).erfc()/2
    a = t+r*(1+lam)-s
    if a < 0:
        z = arb(0)
    elif a > 0 or a.is_zero():
        z = a/r
    else:
        raise ArithmeticError("undecided sign at cutoff")
    # Integrate first over G'_1. For h = r G_{1+n}-a > 0,
    # the result is h^3-3s h^2+6s^2 h-6s^3+6s^3 exp(-h/s).
    poly = [-a**3-3*s*a*a-6*s*s*a-6*s**3,
            (3*a*a+6*s*a+6*s*s)*r, -(3*a+3*s)*r*r, r**3]
    end = 1 if lam.is_zero() else 160
    prob = (-lam).exp()
    result = arb(0)
    for n in range(end):
        term = arb(0)
        rising = 1
        for j, coeff in enumerate(poly):
            if j:
                rising *= n+j
            term += coeff*rising*z.gamma_upper(1+n+j, regularized=1)
        if s > 0:
            scale = 1+r/s
            term += (6*s**3*(a/s).exp()/scale**(1+n)
                     * (z*scale).gamma_upper(n+1, regularized=1))
        result += prob*term
        prob *= lam/(n+1)
    if not lam.is_zero():
        # Cauchy-Schwarz on the omitted event, with a geometric
        # majorant of the Poisson tail and the full sixth moment.
        check("Poisson ratio", lam < end+1)
        tail = prob/(1-lam/(end+1))
        terms = [(r, arb(1), lam)]
        if s > 0:
            terms.append((-s, arb(1), arb(0)))
        moments = raw_moment(terms, 6)
        sixth = sum(comb(6, j)*(-t)**(6-j)*moments[j] for j in range(7))
        result += arb(0, (sixth*tail).sqrt())
    return result


def path_tests():
    # Use nonintegral strikes to avoid accidental exact support boundaries.
    for Y in (0, Q(2, 5), Q(5, 7), Q(24, 25), 1-Q(1, 2**14)):
        y = ball(Y)
        grid = [0, Q(3, 4) if Y == 0 else Q(1, 5), Q(7, 8), 1]
        params = [parameters(y, q) for q in grid]
        for r, s, lam in params:
            check("path matching", (r.is_zero() or (r*r*(1+2*lam)+s*s).contains(1))
                  and (r**3*(1+3*lam)-s**3).overlaps(f(y)))
        for t in ((-Q(21, 5), -Q(13, 10)) if Y < Q(9, 10) else ()) + (
                -Q(1, 3), 0, Q(5, 4), Q(17, 3)):
            # At the symmetric central endpoint and strike zero the
            # law is Laplace of scale s. Its positive third moment
            # is 3*s^3. Treat the zero cutoff exactly.
            calls = [3*s**3 if Y == 0 and t == 0 and q == 1 else
                     cubic(r, s, lam, ball(t))
                     for q, (r, s, lam) in zip(grid, params)]
            for previous, current in zip(calls, calls[1:]):
                check("cubic order", previous < current)


def gaussian_lower(y, t):
    # Integrate the shifted square over both tails of a standard normal.
    scale = y/arb(2).sqrt()
    delta = (1-y*y).sqrt()/(2*scale)
    h2 = 1+delta**2+t/scale
    h = h2.sqrt()

    def integrate(d):
        # Integral of ((x+d)^2-h^2)^3 from h-d to infinity.
        z = h-d
        density = (-z*z/2).exp()/(2*arb.pi()).sqrt()
        moments = [(z/arb(2).sqrt()).erfc()/2, density]
        for k in range(2, 7):
            moments.append(z**(k-1)*density+(k-1)*moments[k-2])
        return sum(comb(3, j)*(-h2)**(3-j)*sum(
            comb(2*j, k)*d**(2*j-k)*moments[k] for k in range(2*j+1))
                   for j in range(4))

    return scale**3*(integrate(delta)+integrate(-delta))


def gaussian_upper(A, B, cutoff, middle):
    # Integrate out the exponential radius. In the first quadrant
    # w = sqrt(2)*(A cos^2(theta) - B sin^2(theta)) decreases to
    # zero at stop. Right-endpoint sums give rigorous lower bounds.
    stop = (A/B).sqrt().atan()
    for n in (32, 128, 512, 2048):
        total = arb(0)
        for j in range(1, n):
            w = arb(2).sqrt()*((A+B)*(stop*j/n).cos()**2-B)
            if not w > 0:
                raise ArithmeticError("angle")
            total += w**3*(-cutoff/w).exp()
        if middle < 12*stop*total/(arb.pi()*n):
            return True
    return False


def off_path_tests():
    # A single positive exponential minus two noncentral gammas.
    # The same law can be tested at two different minimum shapes.
    # Shapes are half-integers, so all cases admit a Gaussian realization.
    data = [
        (6, [(2, 1, 0), (1, 1, 0)]),
        (6, [(1, 2, Q(1, 2)), (2, 1, Q(1, 4))]),
        (7, [(2, Q(3, 2), 1), (1, 3, Q(1, 2))]),
        (5, [(1, Q(5, 2), 2), (2, 1, 1)]),
    ]
    for R, neg in data:
        sd = ball(R*R+sum(s*s*(d+2*l) for s, d, l in neg)).sqrt()
        r = R/sd
        terms = [(s/sd, ball(d), ball(l)) for s, d, l in neg]
        third = r**3-sum(s**3*(d+3*l) for s, d, l in terms)
        center = r-sum(s*(d+l) for s, d, l in terms)
        for D in (1, Q(1, 2)):
            y = invert(third*ball(D).sqrt())
            A, B = ((2-y*y).sqrt()+y)/2, ((2-y*y).sqrt()-y)/2
            for t0 in (0, Q(2, 5), 1, 3, 7):
                t = ball(t0)
                if t+center < 0:
                    continue
                check("off-path cutoff", t+center >= 0 and y > 0)
                # Memorylessness and the Laplace transform at 1/r.
                value = 6*r**3*(-(t+center)/r).exp()
                for s, d, l in terms:
                    value *= (-l*s/(r+s)).exp()/(1+s/r)**d
                if D == 1:
                    lower = cubic(y, arb(0), (1/y**2-1)/2, t)
                    upper = cubic(A, B, arb(0), t)
                    check("exponential cubic order", lower < value < upper)
                else:
                    check("Gaussian cubic order", gaussian_lower(y, t) < value
                          and gaussian_upper(A, B, t+y/arb(2).sqrt(), value))


if __name__ == "__main__":
    algebra()
    rational_cases()
    fit_tests()
    moment_tests()
    path_tests()
    off_path_tests()
    for key in sorted(counts):
        print(key, counts[key])
