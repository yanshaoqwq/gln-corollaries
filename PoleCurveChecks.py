"""Independent finite checks for PoleCurve.md, with python-flint 0.9.0."""
from fractions import Fraction as F
from math import prod
from flint import arb, acb, ctx

ctx.prec = 192
pi = arb.pi()
I = acb(0, 1)


def check(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def close(z, msg):
    check(z.contains(0) and abs(z) < arb(2)**-76, (msg, z))


def integrate(f, a, b):
    return acb.integral(lambda t, _: f(t), a, b, rel_tol=arb(2)**-122,
                        abs_tol=arb(2)**-130, eval_limit=500000)


def partial_fractions():
    # Intervals of unequal lengths with gaps ranging from 10^-12 to 100.
    count = 0
    for n in (1, 2, 4, 8, 17):
        a, b = [], []
        x = F(-5)
        for j in range(n):
            x += (F(1, 10**12), F(1, 2), F(100))[j % 3]
            a.append(x)
            x += F(1, (j + 1)**2)
            b.append(x)

        def residues(r, s):
            return [(v - r[k])*prod((v - y)/(v - z)
                                     for j, (y, z) in enumerate(zip(r, s))
                                     if j != k)
                    for k, v in enumerate(s)]
        p, q = residues(a, b), [-v for v in residues(b, a)]
        length = sum(b) - sum(a)
        check(min(p + q) > 0 and sum(p) == length == sum(q), 'residues')
        for t in [a[0] - 1, b[-1] + 1] + [(x + y)/2 for x, y in zip(a, b)]:
            d = prod((t-x)/(t-y) for x, y in zip(a, b))
            f = sum(w/length*(1+length/(t-y)) for w, y in zip(p, b))
            g = 1 - sum(w/(t-x) for w, x in zip(q, a))
            check(f == d and d*g == 1, 'partial fractions')
            count += 1
    print('exact rational decompositions', count)


def polynomial(n, c):
    # Solve the recurrence backwards, without using formula (9).
    coeff = [arb(0)]*(n+2)
    coeff[n] = arb(1)
    for k in range(n, 0, -1):
        coeff[k-1] = -coeff[k]/c-coeff[k+1]
    normal = [q/coeff[0] for q in coeff[:-1]]

    def evaluate(z):
        v = normal[n]
        for j in range(n-1, -1, -1):
            v = z*v + normal[j]
        return v
    return evaluate


def moments():
    count = 0
    for c in (arb(1)/2, arb(3)/10):
        for n in (1, 2, 3, 5):
            poly = polynomial(n, c)

            def density(y):
                z = (I*y).exp()
                return 1/(poly(z)*poly((-I*y).exp()))

            mass = integrate(density, 0, pi)
            check(mass.real > 0 and mass.imag.contains(0), 'weight')
            for k in range(1, n+1):
                val = integrate(lambda y: density(y)*(k*y).cos(), 0, pi)
                close(val/mass - (c if k == 1 else 0), 'moment')
                count += 1
    print('normalized cosine moments', count)


def phases():
    count = equality = 0
    for c in (arb(1)/2, arb(2)/5, arb(1)/4, arb(1)/20, arb(2)**-12):
        u = 2*c.acos()
        for n in (1, 2, 3, 4, 7, 11):
            poly = polynomial(n, c)
            for j in range(11):
                x = (arb(j)/n+arb(10-j)/(n+1))/10
                if n == 1 and j == 10:
                    continue
                for k in range(17):
                    beta = pi*k/16
                    z = (I*(beta-x*u)).exp()
                    w = (-I*(beta+x*u)).exp()
                    val = ((I*u).exp()*poly(z)*poly(w)).imag
                    if (n, j) in ((1, 0), (2, 10)) and k == 0:
                        close(val, 'tangency')
                        equality += 1
                    else:
                        check(val > 0, ('phase', c, n, j, k, val))
                        count += 1
    print('positive phase sines', count, 'tangencies', equality)


def extremizers():
    count = 0
    for u in (2*pi/3, 3*pi/4, 9*pi/10, pi-pi/2**16, pi):
        c = (u/2).cos()

        def kernel(y):
            if y < arb(1)/2:
                return (u*y).sin()-2*c*(u*(arb(1)/2-y)).sin()
            return (u*(1-y)).sin()

        close(kernel(arb(0))+2*c*kernel(arb(1)/2), 'ratio')
        for s in (arb(0), u/2, u, -u, pi, u+4*pi, 4*pi-u, 5*pi, -9*pi/4):
            # Integrate separately on the two analytic pieces.
            v = 2*integrate(lambda y: ((u*y).sin()-2*c*(u*(arb(1)/2-y)).sin())
                            *(s*y).cos(), 0, arb(1)/2)
            v += 2*integrate(lambda y: (u*(1-y)).sin()*(s*y).cos(),
                             arb(1)/2, 1)
            # Avoid the quotient at the two removable points.
            h = u*(u*u-s*s)*(((u+s)/4).sinc()*((u-s)/4).sinc())**2/16
            close(v-h, 'transform')
            count += 1
    print('extremal transforms', count)


if __name__ == '__main__':
    partial_fractions()
    moments()
    phases()
    extremizers()
