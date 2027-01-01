"""Finite Arb and Acb checks for SampledPoles.md, with python-flint 0.9.0."""
from flint import acb, arb, ctx

ctx.prec = 192
pi, I = arb.pi(), acb(0, 1)


def check(valid, msg):
    if not valid:
        raise ArithmeticError(msg)


def quad(fn, lo, hi):
    return acb.integral(lambda x, _: fn(x), lo, hi, rel_tol=arb(2)**-118,
                        abs_tol=arb(2)**-132, eval_limit=600000)


def zero(z, msg):
    check(z.contains(0) and abs(z) < arb(2)**-84, (msg, z))


def edge():
    # Harmonic rational models Re 1/(c^2+z^2) with c > B.
    count = 0
    for radius in (1, 3, 8):
        R = arb(radius)
        k = pi/(2*R)
        for c in (R, R*3, R*11/20):
            for center in (0, R, R*8):
                def harmonic(x, y):
                    z = x+I*y
                    w = x-I*y
                    return (1/(c*c+z*z)+1/(c*c+w*w))/2

                def avg(y):
                    return quad(lambda t: (k*t).cos()*harmonic(center+t, y), -R, R)

                mass = avg(0)
                for y in (R/4, R/2):
                    left = avg(y)
                    h = quad(lambda v: (k*(y-v)).sinh() * (
                        harmonic(center-R, v)+harmonic(center+R, v)), 0, y)
                    right = mass*(k*y).cosh()
                    check(0 < left.real < right.real, "edge comparison")
                    zero(left+h-right, "edge identity")
                    count += 1
    print("edge comparisons and identities:", count)


def subtraction():
    count = 0
    for j in range(1, 25):
        for b in (1, 3, 8, 31, 127):
            v = arb(j).log()+1
            u = v+arb(1)/(3*j)
            x = [arb(a)/b for a in (-501, -37, -2, 3, 45, 816)]
            w = [arb(t) for t in (2, -9, 3, -7, 4, -3)]

            def value(s):
                return sum(g*(s*t).cos() for t, g in zip(x, w))

            loss = sum(abs(g)*min(2, abs(t)/(3*j)) for t, g in zip(x, w))
            check(abs(value(u)-value(v)) < loss, "sampling")
            count += 1
    print("Fourier subtractions:", count)


def spline():
    # K(t) = sinc(t/4)^4. Its Fourier transform is a compact cubic spline.
    # R=1, B=1/2, U=2. On 0 <= u <= 2 the pieces join at u=1.
    X = arb(281)

    def transform(u, i):
        part = 4-6*u**2+3*u**3 if i == 0 else (2-u)**3
        return pi*part/3  # Khat(u/2)/2

    def pert(u, i):
        return transform(u, i)*(1-2*(X*u).cos())/(u/2).cosh()

    def K(x):
        return (arb(x)/4).sinc()**4

    for x in (0, 1, 37, X-1, X):
        value = sum(quad(lambda t: pert(t, i)*(t/2).cosh()*(x*t).cos(),
                         i, i+1) for i in (0, 1))/pi
        expected = K(2*x)-K(2*(x-X))-K(2*(x+X))
        zero(value-expected, "Fourier inversion on the edge")
    check(1-2*K(2*X) > arb("0.999999"), "pole")
    print("edge inversions:", 5)

    for n in range(2, 8):
        s = arb(n).log()
        check((X*s).cos() > arb(2)/3 and 0 < s < 2, "box")
        check(pert(s, 0 if n == 2 else 1) < 0, "sample")
    check(arb(8).log() > 2, "support")
    check(pert(pi/X, 0) > 0, "positive value away from the samples")
    print("strict negative samples:", 6)

    # Widen the strip in the multiplier while retaining the old pole.
    for delta in (arb(1)/2, arb(1)/16, arb(1)/1024):
        def ratio(t):
            return (t/2).cosh()/((arb(1)/2+delta)*t).cosh()

        central = sum(quad(lambda t: transform(t, i)*ratio(t), i, i+1)
                      for i in (0, 1))/pi
        paired = sum(quad(lambda t: transform(t, i)*ratio(t)*(1-2*(X*t).cos()),
                          i, i+1) for i in (0, 1))/pi
        check(central.real > (-delta*2).exp(), "old pole lower bound")
        check(abs(central-paired) < arb(1)/10**6 and paired.real > arb(1)/3,
              ("expanded strip", delta, central, paired))
    print("expanded strip comparisons:", 3)

    # The omitted pieces of the integral in (3) are nonpositive.
    # The computed upper bounds include the constant term.
    for mu in (0, 1):
        def integrand(t, i):
            j = 2*(-(arb(1)/2+mu)*t).exp()/(1-(-2*t).exp())
            return j*(pert(arb(0), 0)-pert(t, i))

        v = quad(lambda t: integrand(t, 0), arb(1)/1024, 1)
        v += quad(lambda t: integrand(t, 1), 1, 2)
        v += (((arb(1)/2+mu)/2).digamma()-pi.log())*pert(arb(0), 0)
        check(v.real < -10 and v.imag.contains(0), ("gamma loss", mu, v))
    print("archimedean upper bounds below -10:", 2)


if __name__ == "__main__":
    edge()
    subtraction()
    spline()
