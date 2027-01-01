"""Finite interval checks for MissingSigns.md. Requires python-flint 0.9.0."""
from math import isqrt
from flint import acb, arb, ctx

ctx.prec = 192
I, pi = acb(0, 1), arb.pi()


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def close(z, label):
    check(z.contains(0) and abs(z) < arb(2)**-70, (label, z))


def quad(f, a, b):
    return acb.integral(lambda z, _: f(z), a, b, rel_tol=arb(2)**-119,
                        abs_tol=arb(2)**-126, eval_limit=500000)


def kernel(y, D, u):
    # On 0 <= y <= D, evaluate the convolution by the overlap formula.
    w = pi/D
    c = ((D-y)*(w*y).cos()+(w*y).sin()/w)/2
    return (w*y).sin()+(u*u-w*w)*c/w


def transform(s, D, u):
    # Entire at both removable points. This uses the transform of phi.
    w = pi/D
    c = D/2*(((s+w)*D/2).sinc()+((s-w)*D/2).sinc())
    return (u*u-s*s)*c*c/w


def shapes():
    count = deriv = 0
    for D in (arb(1)/2, arb(1), arb(3)/2):
        w = pi/D
        a = -2*quad(lambda y: y*(w*y).sin()**2, 0, D)
        close(a + D**2/2, 'endpoint derivative')
        deriv += 1
        for u in (w*7/8, w, w*9/8):
            for s in (arb(0), -w, w, u, 2*w, -3*w, w/4, 11*w/3):
                z = 2*quad(lambda y: kernel(y, D, u)*(s*y).cos(), 0, D)
                close(z-transform(s, D, u), 'cosine transform')
                count += 1
    print('cosine transforms', count, 'endpoint derivatives', deriv)


def lattices(A):
    # For |s| >= max(u,2w),
    # |transform(s)| <= 8w/s^2 by the rational formula for phi-hat.
    N = 4096
    L = 2*pi/A
    count = 0
    for D in (A, A*7/8):
        w = pi/D
        for u in (L*7/16, L/2, L*5/8):
            for t in (arb(0), L/3, 7*L/16):
                check((N+1)*L/2 > 2*w and 2*w > u, 'lattice tail range')
                z = sum(transform(t+n*L, D, u) for n in range(-N, N+1))
                bound = 64*w/(L**2*N)
                # Each omitted term is nonpositive.
                diff = z - (2*pi/L)*kernel(arb(0), D, u)
                check(diff > 0 and diff < bound, ('lattice', diff, bound))
                count += 1
    return count


def spatial(z, D, u, T):
    def gaussian(w):
        return (T/(4*pi)).sqrt()*quad(
            lambda y: kernel(y, D, u)*((-(w-y)**2*T/4).exp()
                                       + (-(w+y)**2*T/4).exp()), 0, D)
    return sum((-I*e*T*(z-I*e/2)).exp()*gaussian(z-I*e/2)
               for e in (-1, 1))


def spectral(z, D, u, T):
    Z = (240*T).sqrt()
    w = pi/D
    norm = 2*D*(1+abs(u*u-w*w)*D/(2*w))

    def half(e):
        def integrand(s):
            t = s+e*T
            return (I*s*z+e*s/2-t*t/T).exp()*transform(t, D, u)
        return quad(integrand, -e*T-Z, -e*T+Z)
    val = (half(1)+half(-1))/(2*pi)
    # For |Im z| <= 1/2 and t = s + eT the real exponent is
    # -Td + edt - t^2/T <= -t^2/(2T), with d = 1/2 - e Im z.
    tail = 4*norm*T/Z*(-Z**2/(2*T)).exp()/(2*pi)
    err = arb(0, tail.upper())
    return val + acb(err, err)


def edges():
    count = 0
    for D, u, T in [(arb(1), pi*9/8, arb(24)), (arb(3)/4, pi, arb(36))]:
        for z in (acb(0), I/2, (1+I)/2, 2+I/2, 1-I/4):
            x = spatial(z, D, u, T)
            close(x-spectral(z, D, u, T), 'edge inversion')
            count += 1
    print('two-way Gaussian checks including tails', count)


def slope():
    count = 0
    for A in (arb(1)/2, arb(1), arb(2)):
        tau = pi/A
        for j in (6, 10, 16, 22, -6, -10, -16, -22):
            delta = (1 if j > 0 else -1)*arb(2)**-abs(j)
            D, u = A-delta**2, tau-delta/2-delta**2
            w = pi/D
            value = -kernel(arb(0), D, u)
            high = 1 + abs(u*u-w*w)*D/(2*w)
            low = kernel(D/2, D, u)
            check(low > 0 and value/delta > 0, 'signed central value')
            check(value/(high*delta) > A/2-12*abs(delta) and
                  value/(low*delta) < A/2+12*abs(delta), 'slope bracket')
            count += 1
    print('slope brackets', count)


def samples():
    # For A = 2*pi the predicted length is one. Compare both sides
    # of that length at illustrative heights, with the actual prime weights.
    n = 500000
    sieve = bytearray([1])*(n+1)
    for k in range(2, isqrt(n)+1):
        if sieve[k]:
            sieve[k*k::k] = bytes((n-k*k)//k+1)
    logs = [(k, arb(k).log()) for k in range(2, n+1) if sieve[k]]
    count = 0
    for T in (8, 10, 12):
        for u in (arb(3)/8, arb(5)/8):
            check(T+u < arb(n).log(), 'sieve range')
            vals = [arb(0) for _ in range(3)]
            for p, s in logs:
                if abs(s-T) < u:
                    vals[0] += s/p
                    vals[p % 3] += 2*s/p
                else:
                    check(abs(s-T) > u, 'ambiguous membership')
            for v in vals:
                check(abs(v-2*u) < arb(1)/10, ('prime weight', T, u, v))
                count += 1
    print('prime masses, including both reduced classes mod 3', count)


if __name__ == '__main__':
    shapes()
    print('periodized sums with one-sided tail bounds',
          sum(lattices(a) for a in (arb(1)/2, arb(1), arb(2))))
    edges()
    slope()
    samples()
