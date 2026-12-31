"""Finite tests for SeparatedDedekind.md, with python-flint 0.9.0.

No zero database, files or network required. The tests use simulated
pole positions. They do not count zeros of a particular number field.
"""
from fractions import Fraction as Q

from flint import acb, acb_series, arb, ctx

ctx.prec = 512
ctx.cap = 3


def check(test, message):
    if not test:
        raise ArithmeticError(message)


def enclosure(z, bits, label):
    check(z.contains(0) and abs(z) < arb(2)**(-bits), label)


def ceil(x):
    result = x.ceil().unique_fmpz()
    check(result is not None, "unresolved integer ceiling")
    return int(result)


def parameters(t):
    a = t*(1-t)
    b = 1+t
    k = arb.pi()/(4*a)
    E = (-2*k*(b-arb(1)/2)).exp()
    r = (1-E)/(1+E)
    M = ceil(100*(-t.log())/E)
    check(E < t and E < arb(1)/64 and M > 100/t, "size")
    check(10**8 * t**-7 * (-M*E).exp() < arb(1)/32, "Cauchy error")
    check(2*k*(1+256*(4/a)**2)*(-M*E).exp() < arb(1)/1000, "left error")
    check(2*(E/3)/(1-E/3) < 7*E/10, "left displacement")
    check(1-r-7*E/10 > E and r/(1-7*E/10) < 1-E, "left ratio")
    return a, b, k, E, r, M


def scale(values):
    # p0 is normalized to 1.
    for i in range(2**19 * len(values) + 1):
        s = Q(1, 2**i)
        if sum((s/v for v in values if v > s), Q(0)) <= Q(1, 2**18):
            return i
    raise ArithmeticError("no scale")


def geometric(z, n):
    # Binary summation without division by 1-z. Valid also for z=1.
    value, power, block = 0, z, 1
    while n:
        if n & 1:
            value = block + power*value
        block = block*(1+power)
        power = power*power
        n //= 2
    return value


def B(rho, par, m):
    _, b, k, _, r, _ = par
    p = acb_series([rho, 1], 3)
    u = ((p-b)*(2*k)).exp()
    w = (1-u)/(1+u)
    return w + (1-w*w)/w*geometric(r/w, m)


def L(rho, par, m):
    series = B(rho, par, m)
    return par[2]*(256*series[2]-series[0])


def direct(par, rho, m):
    # Independently expand the original coth and its second s-derivative
    # in z. Compare with the jet in rho of the finite geometric sum.
    _, b, k, _, r, _ = par
    ctx.cap = m
    try:
        z = acb_series([0, 1], m)
        s = b-((1+z)/(1-z)).log()/(2*k)
        e = ((s-rho)*(2*k)).exp()
        coth = (e+1)/(e-1)
        corrected = k*(256*k*k*coth*(coth*coth-1)-coth)
        return sum(corrected[j]*r**j for j in range(m))
    finally:
        ctx.cap = 3


def identities():
    count = 0
    for den in [4, 6, 11]:
        t = arb(1)/den
        par = parameters(t)
        for x in [0, arb(1)/8, arb(1)/2, arb(7)/8, 1]:
            for y in [0, t/3000, t/2, -par[0], t]:
                rho = acb(x, y)
                for m in [1, 2, 9, 32]:
                    error = direct(par, rho, m)-L(rho, par, m)
                    enclosure(error, 260, "direct vs geometric")
                    count += 1
    print(count, "direct truncations")


def gamma_terms():
    # Compute log gamma directly and differentiate by shifting coefficients.
    ctx.cap = 35
    try:
        for den in [4, 16, 128, 256]:
            for mu in [0, 1]:
                s = acb_series([1+arb(1)/den+mu, 1], 35)
                log_gamma = (s/2).lgamma() - s*arb.pi().log()/2
                for j in range(32):
                    v = (-1)**j*(j+1)*(log_gamma[j+1] -
                                        128*(j+2)*(j+3)*log_gamma[j+3])
                    check(v.real > (1 if j == 0 else 0), "gamma coefficient")
    finally:
        ctx.cap = 3
    print("256 gamma coefficients")


def signs():
    count = 0
    for den in [4, 6, 9, 15, 24]:
        t = arb(1)/den
        a, b, k, E, r, M = par = parameters(t)
        for m in [M, M+1, 3*M]:
            for x in [0, a/2, a, arb(1)/3, arb(1)/2]:
                right = E*(2*k*x).exp()
                for y in [0, 1/(2*k*100*m*right), -1/(2*k*200*m*right)]:
                    rho = acb(arb(1)/2+x, y)
                    weight = (L(rho, par, m)+L(1-rho, par, m)).real/2
                    check(weight > 0, "near-real sign")
                    count += 1
    print(count, "paired signs at full lengths")


def multiply(a, b):
    out = {}
    for i, x in a.items():
        for j, y in b.items():
            out[i+j] = out.get(i+j, 0)+x*y
    return out


def weights(par, point):
    _, b, k, _, r, _ = par
    u = ((point-b)*(2*k)).exp()
    value = r*(1+u)/(1-u)
    theta = abs(value.arg())
    j = ceil(arb.pi()/theta)
    radius = abs(value)
    f = {0: theta.sin(), j-1: -(j*theta).sin()/radius**(j-1),
         j: ((j-1)*theta).sin()/radius**j}
    check(all(x > 0 for x in f.values()), "positive coefficients")
    factor = {l: v/sum(f.values()) for l, v in f.items()}
    q = multiply(multiply(factor, factor), factor)
    # Check cancellation of Taylor coefficients of order zero, one, two.
    z = acb_series([value, 1], 3)
    test = sum(v*z**l for l, v in q.items())
    for j in range(3):
        enclosure(test[j], 400, "triple root")
    return q


def weighted():
    # Directly sum the two reflected L's over the nonzero coefficients.
    # Do not use the reflected main term cancellation formula (16).
    with ctx.workprec(1536):
        t = arb(1)/4
        a, b, k, E, r, M = par = parameters(t)
        cases = [(arb(1)/16, arb(1)/16), (arb(1)/4, arb(11)/64)]
        for x, y in cases:
            rho = acb(arb(1)/2+x, y)
            q = weights(par, rho)
            if x <= a:
                q = multiply(q, weights(par, 1-rho))
            enclosure(sum(q.values())-1, 500, "normalization")
            check(max(q)*E*(2*k*x).exp()*(2*k*y) < 1024, "degree")
            check(abs(L(rho, par, M)) > 2**30, "trivial test case")
            avg = sum(v*(L(rho, par, M+l)+L(1-rho, par, M+l))
                      for l, v in q.items())/2
            if x <= a:
                enclosure(avg, 120, "weighted reflected cancellation")
            else:
                check(abs(avg) < arb(2)**-120, "left point estimate")
            print("M", M, "degree", max(q), "nonzero weights", len(q),
                  "reflected average below 2^-120")


if __name__ == "__main__":
    cases = [[], [0, 1, 2], [2]+[Q(1, 2**j) for j in range(120)],
             [2]+[Q(1, 2**(15*j)) for j in range(30)], [2]*512]
    indices = [scale(v) for v in cases]
    check(indices == [0, 19, 138, 454, 26], "dyadic indices")
    print("dyadic indices", indices)
    for den in range(4, 257):
        parameters(arb(1)/den)
    print("253 parameter checks")
    identities()
    gamma_terms()
    signs()
    weighted()
