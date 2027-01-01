"""Finite checks for GammaStability.md. Requires python-flint 0.9.0."""

from collections import Counter
from fractions import Fraction as Q
from math import comb, prod
from random import Random

from flint import acb, acb_poly, arb, ctx, fmpq

ctx.prec = 640
I = acb(0, 1)
counts = Counter()


def check(label, condition):
    if not condition:
        raise ArithmeticError(label)
    counts[label] += 1


def ball(x):
    return arb(fmpq(x.numerator, x.denominator)) if isinstance(x, Q) else arb(x)


def grid(m, sign):
    return [arb.cos_pi_fmpq(fmpq(2*j+(sign == -1), m)) for j in range(m)]


def log_cf(xs, d, s):
    return -d*sum((1-I*x*s).log()+I*x*s for x in xs)


def powers(m):
    plus, minus = grid(m, 1), grid(m, -1)
    for j in range(m):
        val = Q(m*comb(j, j//2), 2**j) if j % 2 == 0 else Q(0)
        for xs in [plus, minus]:
            result = sum(x**j for x in xs)
            check("grid powers", result.overlaps(ball(val)) and
                  abs(result-ball(val)) < arb(10)**-100)
    jump = sum(x**m-y**m for x, y in zip(plus, minus, strict=True))
    check("first difference", jump > 0 and jump.overlaps(arb(m)/2**(m-2)))


def grids(m, D):
    d = ball(D)
    q = 1/(1+2*d).sqrt()
    s = 2*q/(1-q*q)
    r = (d*m/2).sqrt()
    eps = arb(-m).exp()
    common = (1-eps**2).sqrt()/d.sqrt()
    values, hidden = [], []
    for sign in (1, -1):
        xs = grid(m, sign)
        b = prod(1-I*x*s for x in xs)
        check("grid product", b.real > 0 and b.imag.contains(0) and
              b.real.overlaps((1-q*q)**(-m)*(1-sign*q**m)**2))
        cf = log_cf(xs, d, s).exp()
        values.append(cf)
        # Evaluate each individual centered summand at high frequency.
        freq = r*s/eps
        all_scales = [eps*x/r for x in xs]+[common]
        hidden.append(log_cf(all_scales, d, freq).exp())
    gap = abs(values[0]-values[1])
    bound = 4*d*(q*(1-q*q)**d)**m
    check("high frequency", gap > bound)
    atten = (1+(common*r*s/eps)**2)**(-d/2)
    check("hidden separation", abs(hidden[0]-hidden[1]) > atten*bound and
          abs(hidden[0]-hidden[1]).overlaps(atten*gap))


def hidden_data(m, D):
    # Extra precision makes the difference exp(-m^2) visible.
    with ctx.workprec(4096):
        d = ball(D)
        eps = arb(-m).exp()
        r = (d*m/2).sqrt()
        common = (1-eps**2).sqrt()/d.sqrt()
        moments, cumulants, obs = [], [], []
        for sign in (1, -1):
            xs = [eps*x/r for x in grid(m, sign)]+[common]
            p = [d*sum(x**j for x in xs) for j in range(2*m+1)]
            M = [d.sqrt()**(j-2)*p[j] for j in range(2, 2*m+1)]
            # Direct coefficient recurrence from the centered transform.
            A = [arb(1), arb(0)]
            for j in range(2, 2*m+1):
                A.append(sum(A[j-k]*p[k]*(d.sqrt()/2)**k
                             for k in range(2, j+1))/j)
            cumulants.append(M)
            moments.append(A)
            obs.append([log_cf(xs, d, d.sqrt()*j/64).exp() for j in range(1, 9)])
        for name, data in [("M", cumulants), ("A", moments), ("band", obs)]:
            for x, y in zip(*data, strict=True):
                check("small "+name, abs(x-y) < 8*eps**m)
        check("visible M jump", cumulants[0][m-2] > cumulants[1][m-2])
        check("visible A jump", moments[0][m] > moments[1][m])


def interpolation():
    # Finite differences: both signed lists, including a Poisson
    # component at each node when p=2, have identical M data.
    Y = acb_poly([0, 1])
    for p in [1, 2]:
        for n in range(6, 23, 2):
            m = n+3
            nodes = [Q(2*j-m, m) for j in range(m+1)]
            weights = [(-1)**j*comb(m, j) for j in range(m+1)]
            lam = Q(p-1, 3)
            for k in range(n+3):
                z = sum(w*x**k*(1+k*lam) for x, w in zip(nodes, weights))
                check("noncentral powers", z == 0)
            for t in [Q(2, 3), Q(101, 100), Q(6, 5)]:
                large = [x*t for x in nodes if abs(x*t) > 1]
                k = p*len(large)
                if k > n:
                    continue
                prev, cur = acb_poly([1]), Y
                for j in range(n-k):
                    prev, cur = cur, 2*Y*cur-prev
                P = prev*prod((Y-ball(x))**p for x in large)
                E = P*(1/P(-I))
                check("pole", (E(-I)-1).contains(0) and abs(E(-I)-1) < arb(10)**-100)
                # Obtain Q recursively from the Taylor coefficients.
                coef = [1-E[0]]
                for j in range(1, n):
                    coef.append(I*coef[-1]-E[j])
                poly = acb_poly(coef)
                check("quotient", abs(E[n]-I*poly[n-1]) < arb(10)**-100)
                check("coefficient norm", sum(abs(v) for v in coef) < 8**(n+1))
                exact, residual = acb(0), acb(0)
                h = ball(lam)
                for x, w in zip(nodes, weights):
                    a, y = ball(x), ball(x*t)
                    r = 1/(1-I*y)
                    # Direct logarithmic derivative via simple and double poles.
                    exact += w*a*a*((1+h)*r+h*r**2)
                    # Evaluate only the small-scale residual including its derivative.
                    if abs(x*t) > 1:
                        check("large zero", abs(r-poly(y)) < arb(10)**-90)
                        if p == 2:
                            check("double zero", abs(I*r*r-poly.derivative()(y)) < arb(10)**-90)
                    else:
                        residual += w*a*a*((1+2*h)*E(y)*r+
                                           h*y*(E.derivative()(y)*r+I*E(y)*r*r))
                        bound = (1+arb(2).sqrt())**(k-n)*arb(2)**(arb(k)/2)*4
                        check("small E", abs(E(y)) < bound)
                        check("small derivative", abs(E.derivative()(y)) < bound*n*n)
                check("resolvent difference", exact.overlaps(residual) and
                      abs(exact-residual) < arb(10)**-90)


def random_laws():
    rnd = Random(9514)
    for D in (Q(1, 10), Q(1, 2), Q(1), Q(7, 2)):
        for _ in range(25):
            terms = [(Q(rnd.choice([-1, 1])*rnd.randrange(1, 200), 100),
                      D+Q(rnd.randrange(7), 5), Q(rnd.randrange(12), 4))
                     for _ in range(rnd.randrange(1, 14))]
            normal = Q(rnd.randrange(1, 17), 10)
            var = normal+sum(a*a*(d+2*l) for a, d, l in terms)
            for j in range(1, 33):
                val = sum(a**(j+2)*(d+(j+2)*l) for a, d, l in terms)
                check("scaled cumulants", D**j*val**2 < var**(j+2))
            for scale in [Q(1, 256), Q(1), Q(21), Q(2**90)]:
                s = ball(scale)
                H = ball(normal)*s*s/2
                center = Q(0)
                for a, d, l in terms:
                    x = ball(a*scale)**2
                    H += ball(d)*(1+x).log()/2+ball(l)*x/(1+x)
                    if abs(a*scale) > 1:
                        center += a*(d+l)
                check("decay", ball(D)*(1+ball(scale**2*var/D)).log()/2 <
                      H < ball(scale**2*var)/2)
                for j in [1, 2, 4]:
                    t = ball(scale*j)
                    deriv = -t*ball(normal)
                    for a, d, l in terms:
                        r = 1/(1-I*t*ball(a))
                        deriv += I*ball(a)*(ball(d)*(r-1)+ball(l)*(r**2-1))
                    check("modulated derivative", abs(t*(deriv+I*ball(center))) < 64*H)


def transition(m, D):
    with ctx.workprec(4096):
        d = ball(D)
        r = (d*m/2).sqrt()
        q = 1/(1+2*d).sqrt()
        s = 2*q/(1-q*q)
        for v in [arb(0), arb(-3*m).exp(), arb(-m).exp(), 1/arb(m), arb(1)/2]:
            eps = max(arb(-m).exp(), (v/2).sqrt())
            common = ((1-v-eps**2)/d).sqrt()
            t = r*s/eps
            xs = [[eps*x/r for x in grid(m, sign)]+[common] for sign in [1, -1]]
            high = [(log_cf(terms, d, t)-v*t*t/2).exp() for terms in xs]
            base = 4*d*(q*(1-q*q)**d)**m
            low = base*(-(r*s)**2).exp()*(1+(t/d.sqrt())**2)**(-d/2)
            check("transition lower", abs(high[0]-high[1]) > low)
            # Direct A and M differences through the first four unmatched orders.
            M, A = [], []
            for terms in xs:
                moments = [arb(1), arb(0)]
                shifted = [x*d.sqrt()/2 for x in terms]
                coeff = [d*sum(x**k for x in shifted) for k in range(m+4)]
                coeff[2] += v*d/4
                for k in range(2, m+4):
                    moments.append(sum(moments[k-j]*coeff[j] for j in range(2, k+1))/k)
                M.append([coeff[j]*2**j/d for j in range(m, m+4)])
                A.append(moments[m:])
            for data in [M, A]:
                check("transition jump", data[0][0] > data[1][0])
                for x, y in zip(*data, strict=True):
                    check("transition upper", abs(x-y) < (4*eps/arb(m).sqrt())**m)


def rates():
    u = arb(3)/2
    a, b = (1/u).asinh(), (1+u*u).log()/2
    for p, ref in [(1, 758), (2, 379)]:
        c = a*b/(4*p*(a+b))
        check("exponent bracket", ref < c*10000 < ref+1)


if __name__ == "__main__":
    rates()
    random_laws()
    interpolation()
    for m in range(4, 81, 4):
        powers(m)
        for D in (Q(1, 10), Q(1, 2), Q(1), Q(3)):
            grids(m, D)
            if m <= 40:
                hidden_data(m, D)
            if m <= 24:
                transition(m, D)
    for label, count in sorted(counts.items()):
        print(f"{label}: {count}")
