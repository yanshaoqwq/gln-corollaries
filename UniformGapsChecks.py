"""Finite checks for UniformGaps.md using python-flint 0.9.0.

Run with python UniformGapsChecks.py. Only the scale selection uses
rational arithmetic. Interval enclosures test the other finite examples.
"""
from fractions import Fraction as Q

from flint import acb, acb_series, arb, ctx, dirichlet_char

ctx.prec = 192
pi = arb.pi()
I = acb(0, 1)


def check(ok, what):
    if not ok:
        raise ArithmeticError(what)


def scale(distances):
    for j in range(512 * len(distances) + 1):
        r = Q(1, 2**j)
        if sum(r / v for v in distances if 2*v > r) <= Q(1, 128):
            return j
    raise ArithmeticError("no admissible scale")


def product(z, points, t):
    p = acb(1)
    for a in points:
        for w in [z, -z]:
            p *= (w - a) / (w - a + 4*t*I)
            p *= (w - a.conjugate()) / (w - a.conjugate() - 4*t*I)
    return p


def kernel(z, points, t, a, B, b):
    return -(z*z + 4*b*b) * product(z, points, t) * (B * (pi*z/(2*a)).cosh()).exp()


def parameters(t, d):
    u = pi/(4*t)
    B = 128 * (d - t.log())
    b0 = t * (-u - 64 - 32*d).exp() / B
    logS = 3*B*u.exp()
    check((2*t/b0).log() + 512*d*arb(2).log() < logS, "disk radius")
    # Check the central subtraction using logs to include small t.
    loss = (6144 * (b0/t)**3).log() + B/2 + 24*d
    check(loss < -arb(2).log(), "central subtraction")
    check(t**-61/(1536*pi) > 10**6/t**2, "horizontal error margin")
    a = t*(1-t)
    for theta in [arb(0), arb(1)/3, arb(1)]:
        right = pi*(arb(1)/2 + theta + t)/(2*a)
        check(right.cosh() < 256*((1+2*theta)*u).exp(), "right exponential")
        lower = 2**17 * max(arb(d), -t.log()) * ((1+2*theta)*u).exp()
        check(logS - t.log() < lower/128, "packing radius")
    check((pi/(4*a)).cosh() < 3*u.exp(), "interior exponential")
    return B, b0


def disk_samples():
    # The proposed radius is so small that adding an offset to the
    # centre at the normal working precision would lose the offset.
    with ctx.workprec(33792):
        t = arb(1)/4
        a = t*(1-t)
        B = 128 * (1-t.log())
        u = arb.pi()
        S = (3*B*u.exp()).exp()
        tau = t/S
        b = t*(-u-96).exp()/B
        centre = acb(arb(3)/8, t/4)
        for direction in [I, -I, 1, -1, acb(3, 4)/5, acb(-4, 3)/5]:
            z = centre + direction*tau
            check(abs(z-centre) > tau/2, "offset lost")
            value = kernel(z, [centre], t, a, B, b)
            check(0 < abs(value) < arb(1)/2, "disk edge")
    print("6 disk boundary samples")


def sign_samples():
    n = 0
    for t in [arb(1)/4, arb(1)/16, arb(1)/27, arb(1)/100]:
        B, b0 = parameters(t, 3)
        # Two very different distances and a point inside the tiny band.
        b = b0/1024
        pts = [acb(arb(1)/2, -b0/2), acb(0, t/4)]
        check(b/(b0/2)+b/(t/4) < arb(1)/128, "charge")
        for a in [t*(1-t), t*(1-t/2)]:
            for x in [0, -arb(1)/8, arb(1)/8, -b, b, 2*b, 4*b, arb(1)/2, -arb(1)/2]:
                for y in [0, -b, b, b/2]:
                    k = kernel(acb(x, y), pts, t, a, B, b)
                    check(k.real < 0, "near-axis sign")
                    n += 1
            for p in pts:
                check(kernel(p, pts, t, a, B, b).contains(0), "selected pole")
            for x in [-1, 0, 1]:
                for y in [-1, 0, 1]:
                    check(abs(product(acb(x, t*y), pts, t)) < 1, "strip bound")
    print(n, "near-axis signs")


def completed_samples():
    n = 0
    for q, label in [(1, 1), (5, 2), (7, 2), (7, 3), (11, 2), (13, 4)]:
        chi = dirichlet_char(q, label)
        mu = chi.parity()
        if q != 1:
            check(chi.is_primitive() and not chi.is_real(), "character")

        def derivative(s):
            u = acb_series([s, 1], 2)
            value = u.zeta() if q == 1 else u.dirichlet_l(chi)
            poles = 1/s + 1/(s-1) if q == 1 else 0
            gamma = ((s+mu)/2).digamma()/2
            return (q/pi).log()/2 + poles + gamma + value[1]/value[0]

        for t in [-11, 0, 5, 14, 41]:
            W = (q*(3+abs(acb(mu, t)))).log()
            for T in [arb(1)/4, arb(1)/64]:
                for y in [-T, 0, T]:
                    right = derivative(acb(1+T, t+y))
                    left = derivative(acb(-T, t+y))
                    diff = left + right.conjugate()
                    check(diff.contains(0) and abs(diff) < arb(2)**-90, "reflection")
                    check(abs(right-W/2) < 10/T**2, "right edge")
                    check(abs(left+W/2) < 10/T**2, "left edge")
                    n += 1
    print(n, "completed logarithmic derivative pairs")


def contour():
    # A finite meromorphic model with reflection, no conjugation symmetry,
    # arbitrary multiplicities and an imaginary additive constant.
    # Use moderate parameters here to avoid catastrophic cancellation.
    t, a, D = arb(1)/4, arb(7)/32, arb(3)/8
    b, B, W = arb(1)/1024, arb(2), arb(13)
    p = acb(1, -1)/8
    points = [p]
    poles = [(acb(0), 4), (acb(0, -1)/16, 11)]
    for z, mult in [(p, 7), (acb(arb(1)/8, b/2), 5), (acb(3, 1)/16, 2)]:
        poles += [(z, mult), (-z.conjugate(), mult)]
    check(all(abs(z.real) < D and abs(z.imag) < a for z, _ in poles), "rectangle")

    def F(z):
        return 3*I + sum(mult/(z-pole) for pole, mult in poles)

    def K(z):
        return kernel(z, points, t, a, B, b)

    def integral(f, x, y):
        # All integrands here are meromorphic. Division by balls meeting
        # a pole yields nonfinite values, including in analytic mode.
        ans = acb.integral(lambda z, _: f(z), x, y, rel_tol=2.0**-90, abs_tol=2.0**-90)
        check(ans.is_finite(), "contour quadrature")
        return ans

    expected = sum(mult*K(z) for z, mult in poles)
    value = acb(0)
    shift = acb(0)
    for side in [1, -1]:
        lower, upper = side * (D-a*I), side * (D+a*I)
        value += integral(lambda z: F(z)*K(z), lower, upper)
        value += integral(lambda z: F(z)*K(z), upper, -lower)
        shift += side*W/2 * (integral(K, lower, upper)
                             + integral(K, upper, side*a*I)
                             + integral(K, -side*a*I, lower))
    rhs = W/(2*pi) * integral(lambda y: K(I*y), -a, a)
    check(rhs.real > 0 and not expected.real.contains(0) and expected.imag.contains(0), "nondegenerate test")
    for label, error in [("residue", value/(2*pi*I)-expected),
                         ("constant transfer", shift/(2*pi*I)-rhs)]:
        check(error.contains(0) and abs(error) < arb(2)**-60, label)
        print(label, "residual enclosed within 2^-60")


if __name__ == "__main__":
    cases = [[], [0, 1, 2], [2] + [Q(1, 2**j) for j in range(90)],
             [2] + [Q(1, 2**(6*j)) for j in range(45)], [2]*256]
    indices = [scale(v) for v in cases]
    check(indices == [0, 8, 97, 272, 14], "dyadic scales")
    print("dyadic indices", indices)
    for den in range(4, 257):
        for d in [0, 1, 2, 10, 100, 1000]:
            parameters(arb(1)/den, d)
    print("1518 parameter pairs")
    disk_samples()
    sign_samples()
    completed_samples()
    contour()
