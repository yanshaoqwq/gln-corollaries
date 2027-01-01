"""Independent calculations for GammaCrossings.md. Requires python-flint 0.9.0."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, factorial
from flint import arb, arb_mat, ctx, fmpq, fmpz_mpoly_ctx

ctx.prec = 320
counts = Counter()


def check(label, ok):
    if not ok:
        raise ArithmeticError(label)
    counts[label] += 1


def ball(a):
    return arb(fmpq(a.numerator, a.denominator)) if isinstance(a, F) else arb(a)


def algebra():
    ring = fmpz_mpoly_ctx.get(("t", "q"))
    t, q = ring.gens()

    def diff(p):
        return p.derivative("t")

    def H(m, n):
        # E[(t+Z)^i] by integration by parts in Z ~ Gamma(n).
        h = t**0
        for i in range(m-1):
            h = (t+n+i)*h-t*diff(h)
        direct = sum(comb(m-1, j)*(factorial(n+j-1)//factorial(n-1))*t**(m-1-j)
                     for j in range(m))
        check("shifted moments", h == direct)
        return h

    def curvature(m, n):
        h = H(m, n)
        for _ in range(2):
            h = diff(h)-q*h
        return h

    cert = {
        (1, 1): 3*t*t+24*t+40,
        (1, 2): 4*t**3+48*t*t+192*t+240,
        (2, 1): 3*t*t+30*t+60,
        (2, 2): 4*t**3+48*t*t+240*t+360,
    }
    for (a, j), h in cert.items():
        u, v = curvature(3, 3+a), curvature(3+j, 3)
        w = u*diff(v)-v*diff(u)
        A, B, C, E, L = [
            sum(int(c)*t**i for (i, r), c in w.terms() if r == k)//j
            for k in range(4, -1, -1)]
        M = 4*A*(C-2*h)-B**2
        J = L*M-A*E**2+2*B*E*h-4*h**2*(C-2*h)
        for term, start, end in [(A, 0, 3+j), (M, 2 if a*j == 4 else 0, 4+2*j),
                                 (J, 5 if a*j == 4 else 0, 3+3*j)]:
            check("positive coefficient ranges",
                  set(term.monoms()) == {(k, 0) for k in range(start, end+1)}
                  and min(term.coeffs()) > 0)
        check("quartic certificates",
              4*A*M*w == j*(M*(2*A*q*q+B*q+2*h)**2
                             +(M*q+2*(A*E-B*h))**2+4*A*J))
        if a*j == 4:
            check("exceptional ratio polynomial",
                  w.subs({"t": 0}) == 144*(5*q*q-5*q+1)**2)
            check("exceptional determinant",
                  J == 32*t**5*(t**4+27*t**3+252*t*t+972*t+1440))

    # Reconstruct both limbs for the smaller-shape example.
    # The positive gamma has scale s, the negative one scale c*s.
    def lint(m, n, s, c):
        r = c/(1+c)
        h = H(m, n)
        curv = curvature(m, n)
        z = F(1, s*r)
        return [(sum((F(int(d))*r**int(j)*z**int(i) for (i, j), d in curv.terms() if i == k),
                     F(0))*r**(m-3)*(1-r)**n/(s**3*factorial(m-1)))
                for k in range(h.degrees()[0]+1)]

    for reflect in (False, True):
        co = [F(0)]*4
        for m, n, wgt in [(2, 4, F(1, 3)), (4, 2, F(2, 3))]:
            args = (n, m, F(1, 2), F(2)) if reflect else (m, n, F(1), F(1, 2))
            for k, value in enumerate(lint(*args)):
                co[k] += value*wgt
        if reflect:
            check("two-stage failure, left",
                  co[0] == 0 and co[1] == F(-16, 243) and co[3] > 0)
        else:
            check("two-stage failure, right", co == [F(4*i, 243) for i in (0, 4, -12, 3)])

    # Integrate the coefficients directly, before clearing their denominators.
    P = t*t-4*t+2
    for k in range(65):
        A = P*t**k
        B = diff(P)*t**k
        N = (k+1)*(k+2)*(k+3)*(k+4)
        def integral(p):
            return sum(int(c)*(N//((i+1)*(i+2)))*t**(i+2) for (i, j), c in p.terms())
        val = P*(integral(B)+(2*N*t if k == 0 else 0))-diff(P)*integral(A)
        expected = (4*t*(t**4-10*t**3+36*t*t-48*t+24) if k == 0 else
                    4*t**(k+3)*((k-1)*((t-2)**2+2)+2*t*t-14*t+30))
        check("one-sided coefficients", val == expected)


def translation():
    def minor(shape, lam, X, Y):
        d, l = ball(shape), ball(lam)
        def f(x):
            if x <= 0:
                return arb(0)
            t = ball(x)
            # The removed exponential splits into positive row and column factors.
            return t**(d-1)*(l*t).hypgeom_0f1(d)
        return arb_mat([[f(x-y) for y in Y] for x in X]).det()

    for d, l in product([2, F(2001, 1000), F(9, 4), 3, F(15, 2)],
                        [0, F(1, 1024), F(1, 3), 5, 40]):
        for X in [(1, 3, 5), (2, 3, 4), (4, 5, 6), (5, 7, 11)]:
            for k in [F(1, 64), F(1), F(16)]:
                det = minor(d, l, [x*k for x in X], [0, k, 2*k])
                if d == 2 and not l and X[0] >= 2:
                    check("linear degeneracy", det.contains(0) and det.rad() < arb(2)**-264)
                else:
                    check("positive translation minor", det > 0)
    for d, l in product([F(9, 8), F(3, 2), F(31, 16)], [0, 1, 10]):
        h = F(1, 4096)
        det = minor(d, l, [3*h, 4*h, 5*h], [0, h, 2*h])
        check("failure between one and two", det < 0)
    for l in [F(1, 4), 1, 2, 5]:
        h = F(1, 128)
        check("jump at shape one", minor(1, l, [2-h, 2+h, 2+2*h], [0, 1, 2]) < 0)
    for d, l in product([F(1, 8), F(1, 2), F(7, 8)], [0, 1, 5]):
        h = F(1, 512)
        check("order two failure", minor(d, l, [2*h, 3*h], [0, h]) < 0)

    # At the exceptional ratios, check the unnormalized columns at the vertex.
    for sign in [-1, 1]:
        z = (5+sign*arb(5).sqrt())/10
        A = 2-20*z+30*z*z
        B = 144-480*z+360*z*z
        check("opposed vertex curvatures", A*B < 0)


def poisson(lam):
    w = (-lam).exp()
    terms = []
    for k in range(512):
        terms.append(w)
        w *= lam/(k+1)
        if w < arb(2)**-210 and lam/(k+2) < arb(1)/2:
            return terms, 2*w
    raise ArithmeticError("unresolved Poisson tail")


def difference(d, lam, e, rho, scale):
    """Y(d,lam) - c Y(e,rho), for positive c and integer d,e."""
    m = d+lam-scale*(e+rho)
    v = d+2*lam+scale**2*(e+2*rho)
    s = ball(v).sqrt()
    c = ball(scale)

    def orient(k, l, n, r, a):
        weights, err = poisson(ball(l))
        y = a/(1+a)
        r = ball(r)
        base = (n*(1-y).log()-r*y).exp()
        N = k+len(weights)+2
        cumul = [arb(0)]+[(n+i*r*(1-y))*y**i for i in range(1, N)]

        def jet(x, left=0, right=0):
            # V=x+a Y(n+right,r). Coefficients of E exp((z-1)V).
            B = [(-x).exp()*base*(1-y)**right]
            for j in range(1, N):
                val = x*B[-1]+sum(cumul[i]*B[j-i] for i in range(1, j+1))
                if right:
                    val += right*sum(y**i*B[j-i] for i in range(1, j+1))
                B.append(val/j)
            tail = pdf = first = second = arb(0)
            cumulative = sum(B[:k+left-1])
            for j, w in enumerate(weights, k+left-1):
                cumulative += B[j]
                tail += w*cumulative
                pdf += w*B[j]
                b1 = B[j-1] if j >= 1 else 0
                b2 = B[j-2] if j >= 2 else 0
                first += w*(b1-B[j])
                second += w*(b2-2*b1+B[j])
            return tuple(value+arb(0, fact*err) for value, fact in
                         zip((tail, pdf, first, second), (1, 1, 2, 4)))
        return jet

    plus = orient(d, lam, e, rho, c)
    minus = orient(e, rho, d, lam, 1/c)

    def eval_at(z, left=0, right=0):
        x = ball(m)+s*z
        if x > 0:
            tail, pdf, deriv, curv = plus(x, left, right)
            return tail, s*pdf, s**2*deriv, s**3*curv
        if x < 0:
            tail, pdf, deriv, curv = minus(-x/c, right, left)
            return 1-tail, (s/c)*pdf, -(s/c)**2*deriv, (s/c)**3*curv
        raise ArithmeticError("at vertex")

    def verify(D):
        b = 1/ball(D).sqrt()
        for z in [arb("-7/8"), arb("1/16"), arb("9/8")]:
            _, pdf, deriv, _ = eval_at(z)
            residual = (1+b*z)*deriv+(b+z)*pdf
            for h, (coef, shape, intensity) in enumerate(
                    [(1/s, d, lam), (-c/s, e, rho)]):
                w = coef**2*ball(shape+2*intensity)
                eta = ball(intensity)/ball(shape+2*intensity)
                for j, weight in enumerate((b-coef-b*eta, eta*(b-coef)), 1):
                    residual += w*weight*eval_at(z, j*(1-h), j*h)[3]
            check("density equation", residual.contains(0) and
                  residual.rad() < arb(2)**-172)

    return eval_at, verify, v*(1-F(lam, d+2*lam))**2


def positive(terms):
    """Sum at unequal positive scales via a single-scale shape mixture."""
    scale = min(a for d, l, a in terms)
    D = ball(sum(d for d, l, a in terms))
    m = ball(sum(a*(d+l) for d, l, a in terms))
    v = ball(sum(a*a*(d+2*l) for d, l, a in terms))
    s = v.sqrt()
    data = [(ball(d), ball(l), ball(1-scale/a)) for d, l, a in terms]
    weights = [sum((d*(1-u).log()-l) for d, l, u in data).exp()]
    cumul = [arb(0)]
    for j in range(1, 1025):
        cumul.append(sum(d*u**j+j*l*(1-u)*u**(j-1) for d, l, u in data))
        weights.append(sum(cumul[i]*weights[j-i] for i in range(1, j+1))/j)
        err = 1-sum(weights)
        if err < arb(2)**-200:
            break
    else:
        raise ArithmeticError("unresolved shape mixture")
    check("shape mixture", D >= 3 and err.upper() >= 0)

    def eval_at(z):
        x = (m+z*s)/ball(scale)
        if not x > 0:
            raise ArithmeticError("outside positive support")
        q = x.gamma_upper(D, regularized=True)
        f = x**(D-1)*(-x).exp()/D.gamma()
        tail = pdf = deriv = arb(0)
        for i, w in enumerate(weights):
            tail += w*q
            pdf += w*f
            deriv += w*f*((D+i-1)/x-1)
            f *= x/(D+i)
            q += f
        c = s/ball(scale)
        return (tail+arb(0, err.upper()), c*(pdf+arb(0, err.upper())),
                c*c*(deriv+arb(0, 2*err.upper())))

    return eval_at


def infinite(r, n=128):
    """Centered sum at scales r^i with shape 2. Keep the full normalization."""
    powers = [ball(r**i) for i in range(n)]
    v = ball(F(2, 1-r*r))
    s = v.sqrt()
    m = 2*sum(powers)
    coeffs = []
    for i, a in enumerate(powers):
        A, B = arb(1), arb(0)
        for j, b in enumerate(powers):
            if i != j:
                A *= (a/(a-b))**2
                B -= 2*b/(a-b)
        coeffs.append((a, A, A*B))
    check("partial fraction mass", sum(A+B for a, A, B in coeffs).contains(1))

    def eval_at(z):
        x = m+z*s
        tail = pdf = deriv = arb(0)
        for a, A, B in coeffs:
            t = x/a
            if t.contains(0):
                raise ArithmeticError("near truncation vertex")
            k = (-t).exp() if t > 0 else arb(0)
            raw = (A*(1+t)+B)*k if t > 0 else A+B
            tail += raw if a > 0 else A+B-raw
            pdf += (A*t+B)*k/abs(a)
            deriv += (A*(1-t)-B)*k/(abs(a)*a)
        err = ball(abs(r)**n)
        return (tail+arb(0, s*err), s*pdf+arb(0, v*err),
                v*deriv+arb(0, v*s*err/ball(abs(r))))

    return eval_at


def gaussian(z):
    f = (-(z*z)/2).exp()/(2*arb.pi()).sqrt()
    return (z/arb(2).sqrt()).erfc()/2, f, -z*f


def compare(D, eval_at, tag):
    d = ball(D)
    s = d.sqrt()
    grid = [-s+arb(2)**(-k) for k in (10, 6, 4)]
    grid += [ball(F(j, 16)) for j in range(-96, 113) if ball(F(j, 16)) > grid[-1]]
    if D > 1:
        target = [(1, -1), (-1, -1), (-1, 1), (1, 1), (1, -1), (-1, -1)]
        turns = [-1, 1, -1]
    else:
        target = [(-1, -1), (-1, 1), (1, 1), (1, -1), (-1, -1)]
        turns = []
    initial = len(target)
    for z in grid:
        x = d+s*z
        q = x.gamma_upper(d, regularized=True)
        f = s*x**(d-1)*(-x).exp()/d.gamma()
        try:
            tail, pdf, deriv = eval_at(z)[:3]
        except ArithmeticError as error:
            if str(error) in ("at vertex", "near truncation vertex"):
                continue
            raise
        if target and target[0][0]*(pdf-f) > 0 and target[0][1]*(tail-q) > 0:
            target.pop(0)
        if turns and turns[0]*((1+z/s)*deriv+(1/s+z)*pdf) > 0 and pdf > 0:
            turns.pop(0)
        if not target and not turns:
            break
    if target or turns:
        raise ArithmeticError((tag, D, target, turns))
    counts[tag] += 1
    counts["ordered sign pairs"] += initial
    counts["ratio derivative signs"] += 3*(D > 1)


def crossings():
    for D in [2, 5, 25, 100, F(1, 2), 1]:
        compare(D, gaussian, "Gaussian")
    for params in [
        (2, 0, 3, 0, F(3, 4)),
        (2, 0, 2, 0, F(4)),
        (3, 0, 5, 3, F(1, 2)),
        (5, F(1, 2), 5, F(3, 4), F(2, 3)),
        (5, 2, 7, 0, F(1)),
        (7, F(1, 128), 5, F(1, 64), F(1, 64)),
        (5, 0, 5, 0, F(1)),
        (6, 1, 8, 5, F(3, 2)),
    ]:
        evaluate, verify, cap = difference(*params)
        for D in [min(params[0], params[2]), cap]:
            verify(D)
            compare(D, evaluate, "opposite scales")
    for D in [F(1, 2), 1]:
        evaluate, verify, _ = difference(1, 1, 2, 1, F(1, 2))
        verify(D)
        compare(D, evaluate, "small reference")
    for terms in [
        [(5, F(1, 4), F(1))],
        [(F(11, 2), 1, F(13, 15)), (F(29, 4), 1, F(33, 37))],
        [(F(5, 2), 0, F(1)), (F(9, 4), 0, F(2, 3))],
        [(5, 2, F(2, 3)), (6, 0, F(1)), (5, 3, F(3, 4))],
    ]:
        evaluate = positive(terms)
        cap = min(F(d+l, d+2*l)/a for d, l, a in terms)**2
        cap *= sum(a*a*(d+2*l) for d, l, a in terms)
        for D in [min(d for d, l, a in terms), cap]:
            compare(D, evaluate, "positive scales")
    for r in [F(1, 2), F(-1, 2), F(-1, 3)]:
        evaluate = infinite(r)
        for D in [2, F(2, 1-r*r)]:
            compare(D, evaluate, "geometric infinite series")


if __name__ == "__main__":
    algebra()
    translation()
    crossings()
    for name in sorted(counts):
        print(f"{name}  {counts[name]}")
