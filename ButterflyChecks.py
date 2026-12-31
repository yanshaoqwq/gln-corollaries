"""Independent ball arithmetic examples for Butterfly.md (python-flint 0.9.0)."""

from flint import acb, acb_series, arb, ctx

ctx.prec = 192
I, pi = acb(0, 1), arb.pi()


def check(test, what):
    if not test:
        raise ArithmeticError(what)


def small(x, bits, what):
    check(x.contains(0) and abs(x) < arb(2)**(-bits), what)


def geometry(w, p):
    return (w/p).sinh() if p is not None else w


def exponent(w, p):
    lam = 1-1/p if p is not None else arb(1)/2
    return w.cosh() - (lam*w).cosh()/8


def upper(z, p, h, analytic=False):
    if p is not None:
        return (1-I*z).pow(-1-1/(8*p), analytic=analytic)
    return 1/((1-I*z)*(1-I*h*h*z/16))


def product(w, points, inverse=False):
    # Reflection in both axes, written without conjugating the variable.
    value = acb(1)
    for a in points:
        for t in (w, -w):
            e = (t-a.real).exp()
            r = (I*a.imag).exp()
            s = (-I*a.imag).exp()
            num, den = (e-r)*(e-s), (e+s)*(e+r)
            value *= den/num if inverse else num/den
    return value


def shapes():
    n = m = 0
    for p in [arb(101)/100, arb(11)/10, arb(3)/2, arb(2), arb(7)/2, arb(10), arb(50)]:
        theta = pi/(2*p)
        u0 = (32*pi*p/((1-1/p)*pi/2).cos()).log()
        for multiple in [1, 2, 3]:
            U = multiple*u0
            u = p*U
            # At v = pi/2 the boundary identity must hold even for large u.
            z = geometry(acb(u, pi/2), p)
            small(z.imag**2 - theta.sin()**2 - (theta.tan()*z.real)**2,
                  55, "boundary equation")
            # Bisect the active endpoint g=0 and test the straight wing
            # up to a point just beyond it.
            lo, hi = arb(0), pi/2
            for _ in range(120):
                v = (lo+hi)/2
                g = exponent(acb(u, v), p).real
                if g > 0:
                    lo = v
                else:
                    check(g < 0, "ambiguous bisection")
                    hi = v
            for sign in (-1, 1):
                for v in [lo, hi, hi/3, hi/10]:
                    z = geometry(acb(sign*u, v), p)
                    check(z.imag < abs(z.real)*theta.tan(), "straight wing")
                    n += 1
            for v in [arb(1)/2, arb(3)/4, pi/2]:
                z = geometry(acb(u, v), p)
                for eta in [z.imag, 2*z.imag, 100*z.imag]:
                    a = acb(z.real, eta)
                    check(upper(a, p, None).real*(1+abs(a)**2) > 1/(16*p),
                          "power background")
                    m += 1
    for inv in [4, 16, 128, 2**8, 2**32]:
        h = arb(1)/inv
        for x in [0, 1, inv, 2*inv, -2*inv]:
            for y in [0, 1, inv, inv**2, inv**3, inv**4]:
                a = acb(x, y)
                check(upper(a, None, h).real*(1+abs(a)**2) > arb(1)/4,
                      "rational background")
                m += 1
    print(n, "straight wing comparisons and", m, "background tests")


def factors():
    n = 0
    points = [acb(0), acb(0, 1)/5, acb(0, 1)/5, acb(2, -1)/3,
              acb(10, pi/2-arb(2)**-30), acb(12, -1), acb(-20, 1)]
    for a in points:
        for t in (a, -a, a.conjugate(), -a.conjugate()):
            small(product(t, points), 95, "zero of the product")
    for u in (-22, -12, -2, 0, 1, 6, 10, 12, 22):
        for v in [0, arb(1)/8, -arb(3)/4, 1, pi/2-arb(2)**-48]:
            t = acb(u, v)
            P = product(t, points)
            check(abs(P) < 1, "contractive product")
            small(P-product(-t, points), 100, "even")
            if u == 0 or v == 0:
                small(P.imag, 100, "axis imaginary part")
                check(P.real > 0 or (u == 0 and v == 0), "axis sign")
            n += 1
    # Many factors far from u=0. The discounted charge is tiny and the
    # imaginary-axis product is close to 1 even with repeated centres.
    for u in [14, 20, 40]:
        far = [acb(u, arb(1)/3)] * 2048
        d = 2048*arb(-u).exp()
        value = product(I/6, far)
        check(-value.real.log() < 16*d, "far repeated factors")
    print(n, "product samples and three lists of 2048 repeated centres")


def integral(func, a, b):
    result = acb.integral(func, a, b, rel_tol=2.0**-95, abs_tol=2.0**-95)
    check(result.is_finite(), "quadrature")
    return result


def jump():
    # Slide a horizontal transition past w. On the finite rectangle
    # retain both ends. The Cauchy transform of the jump must exactly
    # compensate the change in background. Each point is off the path.
    points = [acb(1, 1)/4, acb(-1, 0)/2]
    B, h = arb(6), arb(1)/16
    l, r, a, b = -arb(3)/4, arb(3)/4, arb(1)/2, arb(3)/4
    corners = [acb(l, a), acb(r, a), acb(r, b), acb(l, b), acb(l, a)]
    n = 0
    for p in [None, arb(3)/2, arb(7)/2]:
        def J(t):
            return (B*exponent(t, p)-t*t).exp()*product(t, points)

        def change(t, analytic=False):
            return upper(geometry(t, p), p, h, analytic)-1

        for w in [acb(0, 5)/8, acb(-4, 5)/8, acb(3, 3)/8]:
            def kernel(t, analytic):
                inverse = (t*t-B*exponent(t, p)).exp()*product(t, points, inverse=True)
                return change(t, analytic)*inverse/(w-t)

            total = sum(integral(kernel, s, t) for s, t in zip(corners, corners[1:]))
            predicted = change(w) if a < w.imag < b else acb(0)
            small(J(w)*I/(2*pi)*total-predicted, 65, "jump correction")
            n += 1
    print(n, "Cauchy jump residuals enclosed within 2^-65")


def axis():
    # Main quadratic integral over the interval in (14) with a double
    # representative on the interval. Force a sign change at the centre.
    B = arb(96)
    delta = (-B/16).exp()
    points = [acb(0, 1)/5]*2 + [acb(2, -1)/3]
    for p in [None, arb(6)/5, arb(7)/2]:
        def quadratic(v, _):
            w = I*v
            jacobian = (v/p).cos()/p if p is not None else 1
            return (B*exponent(w, p)+v*v-B/8).exp() * product(w, points) * (
                v*v-delta*delta)*jacobian

        pos = integral(quadratic, arb(1)/8, arb(1)/4)
        neg = integral(quadratic, 0, delta)
        check(pos.real > 0 and neg.real < 0 and pos.real > -1000*neg.real,
              "quadratic signs and margin")
        check(pos.imag.contains(0) and neg.imag.contains(0), "real quadratic")
    print("three positive and three negative quadratic integrals")


def green():
    # Nonholomorphic even test on |z| <= R, with dbar K = c*z.
    # Integrating z^2/(z^2-a^2) on concentric circles gives area
    # pi*(R^2-|a|^2) at an interior pole and zero at an exterior one.
    R, c = arb(2), arb(3)/8
    poles = [(acb(0), 9), (I/3, 2), (acb(5, -4)/4, 7),
             (acb(-1, 2)/2, 3), (acb(5, 1)/2, 4)]

    def test(z, zbar):
        return 1+z**2/7 + z**4/11 + c*z*zbar

    def odd(z):
        f = lambda t: 5*I + sum(m/(t-a) for a, m in poles)
        return (f(z)-f(-z))/2

    boundary = acb(0)
    constants = acb(0)
    for side in (1, -1):
        def integrand(t, _):
            z = side*R*(I*t).exp()
            return test(z, side*R*(-I*t).exp())*odd(z)*z/(2*pi)

        def shifted(t, _):
            z = side*R*(I*t).exp()
            return side*test(z, side*R*(-I*t).exp())*z/(2*pi)

        boundary += integral(integrand, -pi/2, pi/2)
        constants += integral(shifted, -pi/2, pi/2)

    residues = sum(m*test(a, a.conjugate()) for a, m in poles if abs(a) < R)
    area = c*sum(m*(R**2-abs(a)**2) for a, m in poles if abs(a) < R)
    axis_value = integral(lambda t, _: test(I*t, -I*t), -R, R)/pi
    small(boundary-area-residues, 65, "Cauchy-Green residues")
    small(constants-4*c*R**3/(3*pi)-axis_value, 65, "Cauchy-Green transfer")
    check(area > 1 and abs(residues) > 1, "nonzero terms")
    print("two Cauchy-Green residuals enclosed within 2^-65")


def zeta_samples():
    # Compare (5) at genuine heights to a finite partial fraction sum.
    # Bound the omitted terms via the real part at 3+it.
    def logder(s):
        series = acb_series([s, 1], 2).zeta()
        return (1/s+1/(s-1) + ((s/2).digamma()-pi.log())/2
                + series[1]/series[0])

    limit = arb(100)
    count = 29
    check(limit.zeta_nzeros() == count, "positive zero count")
    zeros = list(acb.zeta_zeros(1, count))
    check(zeros[-1].imag < limit, "last ordinate")
    zeros += [a.conjugate() for a in zeros]
    n = 0
    for t in [0, zeros[0].imag, zeros[11].imag, -zeros[2].imag, 75]:
        s0 = 3+I*t
        tail = (logder(s0)-sum(1/(s0-a) for a in zeros)).real
        check(0 < tail < 1, "tail reference")
        centre = acb(arb(1)/2, t)
        for h in (arb(1)/4, arb(1)/64):
            shifted = [(a-centre)/h for a in zeros]
            for z in [acb(1, 2)/4, acb(-3, 1)/4, acb(2, 1), acb(1)]:
                check(limit-abs(t) > 3+2*h*abs(z), "tail distance")
                F = h*(logder(centre+h*z)-logder(centre-h*z))/2
                partial = sum(z/(z*z-a*a) for a in shifted)
                check(abs(F-partial) < 4*h*h*abs(z)*tail, "zeta pair tail")
                n += 1
    print(n, "zeta comparisons using 58 zeros with bounded tails")


if __name__ == "__main__":
    shapes()
    factors()
    zeta_samples()
    jump()
    axis()
    green()
