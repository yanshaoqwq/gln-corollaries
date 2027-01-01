"""Finite interval checks for PrimeMoments.md. Requires python-flint 0.9.0."""
from math import gcd, isqrt
from flint import acb, acb_series, arb, ctx, dirichlet_char

ctx.prec = 192
pi, I = arb.pi(), acb(0, 1)


def check(cond, label):
    if not cond:
        raise ArithmeticError(label)


def zero(x, label):
    check(x.contains(0) and abs(x) < arb(2)**-80, (label, x))


def quad(f, a, b):
    return acb.integral(lambda z, _: f(z), a, b, rel_tol=arb(2)**-115,
                        abs_tol=arb(2)**-132, eval_limit=600000)


def ramp(s, h):
    return (s/h - 1).max(arb(0)).min(arb(1))


def kernel(z, h):
    return ((-h*z).exp() - (-2*h*z).exp())/(h*z*z)


def kernels():
    count = 0
    for t in (0, 1, -2, 8, 23):
        for eps in (arb(1)/4, arb(1)/32):
            z = eps+I*t
            for h in (1, 2, 4):
                a = quad(lambda s: (s/h-1)*(-z*s).exp(), h, 2*h)
                a += (-2*h*z).exp()/z
                zero(a-kernel(z, h), "ramp transform")
                low = 1/z-a
                check(abs(low) < 2*h, "area")
                if t:
                    check(abs(low) < arb(3)/abs(t), "variation")
                count += 1
    print("ramp transforms and low bounds:", count)


def primes(n):
    sieve = bytearray([1])*(n+1)
    for i in range(2, isqrt(n)+1):
        if sieve[i]:
            for j in range(i*i, n+1, i):
                sieve[j] = 0
    return [i for i in range(2, n+1) if sieve[i]]


N = 4096
logs = [(r, arb(r).log()) for r in primes(N)]


def arithmetic():
    # Compare the character side of (10) with direct prime sums
    # far inside absolute convergence. Remove every prime power up to N.
    count = 0
    for d in (1, 3, 5, 8):
        units = [a for a in range(1, d+1) if gcd(a, d) == 1]
        chars = [dirichlet_char(d, j) for j in units]
        for t in (0, -3, 11):
            z = 6+I*t
            u = acb_series([1+z, 1], 2)
            vals = [u.dirichlet_l(ch) for ch in chars]
            for a in units:
                v = -sum(ch(a).conjugate()*w[1]/w[0]
                         for ch, w in zip(chars, vals))
                first = acb(0)
                powers = acb(0)
                for r, s in logs:
                    term = (-(1+z)*s).exp()
                    n, power = r, term
                    while n <= N:
                        if (n-a) % d == 0:
                            if n == r:
                                first += s*power
                            else:
                                powers += s*power
                        n *= r
                        power *= term
                # The remainder is at most phi(d) integral_N^inf log(x)/x^7 dx.
                tail = len(units)*(arb(N).log()+arb(1)/6)/(6*N**6)
                check(abs(v-len(units)*(first+powers)) < tail, "characters")
                count += 1
    print("character sums with prime-power subtraction:", count)


def differences():
    # On the support of the ramp difference all primes are enumerated.
    check(arb(8).exp() < N, "sieve coverage")
    count = 0
    for d, a, phi in ((1, 1, 1), (3, 2, 2), (5, 2, 4), (8, 3, 4)):
        for h, u in ((1, 2), (2, 3), (2, 4)):
            eps = arb(1)/8
            samples = [(s, phi*s/r*(-eps*s).exp()*(ramp(s, h)-ramp(s, u)))
                       for r, s in logs if (r-a) % d == 0]
            mass = sum(v for _, v in samples)
            area = kernel(eps, h)-kernel(eps, u)
            check(0 < area < arb(3)*(u-h)/2, "area difference")
            for t in (1, 3, -8, 17):
                z = eps+I*t
                v = sum(w*(-I*t*s).exp() for s, w in samples)
                v -= kernel(z, h)-kernel(z, u)
                check(abs(v) < mass-area+3*(u-h), "positive comparison")
                count += 1
    print("positive measure comparisons:", count)


def edge():
    # For s >= 40, -s^2/18+s/2 decreases with slope below -3.
    tail = 2*(2*pi).sqrt()*(20-arb(1600)/18).exp()/3
    err = arb(0, tail)
    count = 0
    for R in (1, 3):
        for e in (arb(1)/16, arb(1)/4):
            for x in (0, 1, -3):
                z = x+I*R*(arb(1)/2-e)
                ref = pi*R*(-z*z/2).exp()
                # f(x)=exp(-x^2/2), G(s/R)=sqrt(2*pi)*exp(-s^2/(2R^2))*cosh(s/2).
                def fn(s):
                    a = (-(e+I*x/R)*s).exp()+(-(1-e-I*x/R)*s).exp()
                    return ((2*pi).sqrt()*(-s*s/(2*R*R)).exp() *
                            (s/2).cosh()*a/(1+(-s).exp()))
                zero(quad(fn, 0, 40)-ref+acb(err, err), "edge normalization")
                count += 1
    print("Gaussian edge comparisons:", count)


def packet():
    count = 0
    for m in (4, 10, 20):
        def packet_value(z):
            return ((3*m*z).cos()/arb(3*m/2).cosh() *
                    (z.sinc()/(I/2).sinc())**(2*m))
        zero(packet_value(I/2)-1, "pole")
        for j in range(9):
            y = arb(j)/16
            for x in (y+arb(1)/8, arb(1), arb(3), arb(12)):
                v = packet_value(x+I*y)
                if j <= 4:
                    check(abs(v) < 2*arb(-3*m/4).exp(), "cosine")
                else:
                    check(abs(v) < (arb(99)/100)**(2*m), "sinc")
                count += 1
    print("packet normalizations and exterior points:", 3, count)


if __name__ == "__main__":
    kernels()
    arithmetic()
    differences()
    edge()
    packet()
