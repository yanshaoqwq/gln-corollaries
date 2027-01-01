"""Ball arithmetic checks for SectorTests.md using python-flint 0.9.0."""

from math import comb, factorial

from flint import acb, arb, ctx

ctx.prec = 224
I, pi = acb(0, 1), arb.pi()
b, eps, a = arb(1)/1024, arb(1)/1024, arb(1)/64


def check(test, what):
    if not test:
        raise ArithmeticError(what)


def integral(fun, start, end):
    return acb.integral(fun, start, end, rel_tol=arb(2)**-136,
                        abs_tol=arb(2)**-154, eval_limit=500000)


def small(z, bits, what):
    check(z.contains(0) and abs(z) < arb(2)**(-bits), (what, z))


class Test:
    def __init__(self, q, k):
        # k is log S, possibly large. Only the combinations below are used.
        self.m, self.q, self.k = 1, q, k
        self.r = arb(q)-arb(1)/2
        self.phi = pi/(2*q)
        self.d = 1+(q+self.r)/2
        self.S = arb(k).exp()
        if q == 2:
            self.A, self.Y = arb(3)/2, arb(k)
            self.sign, self.sigma = 1, (-3*arb(k)/2).exp()
        elif q == 3:
            self.A, self.Y = 3-arb(1)/k, arb(k).log()
            self.sign, self.sigma = 1, arb(-1).exp()
        elif q == 4:
            self.A, self.Y = arb(7)/2, arb(1)
            self.sign, self.sigma = -1, arb(1)
        else:
            raise ValueError(q)

    def H(self, v, analytic):
        x = acb(1+v*v)
        return (x.pow(arb(self.q)/2, analytic=analytic)
                + x.pow(self.r/2, analytic=analytic)-2)

    def E(self, u, j, analytic):
        return (-j*self.Y*self.H(u/(j*self.Y), analytic)).exp()

    def G(self, u, analytic, power=None):
        if power is None:
            power = acb(u).pow(self.A-1, analytic=analytic)
        return ((b/self.S**(2*self.m)+(-1)**self.m*u**(2*self.m))
                * self.E(u, 2, analytic)
                + self.sign*eps*self.sigma*power*(1+self.d*u*u/self.Y)
                * self.E(u, 1, analytic))

    def vertical(self, w, analytic, t, power):
        return (power*(1-self.d*t*t/self.Y)*self.E(I*t, 1, analytic)
                * (-w*t).exp())

    def from_zero(self, end, fun):
        # On [0,1] with log S=4 the change u=end*x^m removes
        # every fractional power u^(A-1) at the initial endpoint.
        check(self.k == 4, "unexpected substitution")
        m = 4 if self.q == 3 else 2
        l = {2: 1, 3: 7, 4: 5}[self.q]
        p0 = acb(end).pow(self.A-1)
        return integral(lambda x, flag: fun(end*x**m, flag, p0*x**l)
                        * end*m*x**(m-1), 0, 1)

    def contour(self, w):
        # Compare the direct cosine integral with both displaced paths.
        # Include the return segments, making the comparison finite.
        end = 2*self.Y
        left = self.from_zero(end, lambda u, flag, power:
                              self.G(u, flag, power)*(w*u).cos())
        top = self.from_zero(a*self.Y, lambda t, flag, power:
                             self.vertical(w, flag, t, power))
        right = self.sign*eps*self.sigma*(pi*self.A/2).cos()*top
        for s in (1, -1):
            z0 = s*I*a*self.Y
            z1 = z0 + end*(s*I*self.phi).exp()

            def line(z, flag):
                return (s*I*w*z).exp()*self.G(z, flag)

            right += (integral(line, z0, z1)+integral(line, z1, end))/2
        small(left-right, 88, ("contour", self.q, w))
        return left

    def samples(self):
        S, Y = self.S, self.Y
        for i in range(241):
            t = arb(2).log()*(1+arb(i)/16)**3
            u = t/S
            check(self.G(u, False).real < -u*u*self.E(u, 2, False).real/2,
                  ("prime", self.q, self.k, t))
        # Integrate only the band [1,2] in the archimedean difference.
        for mu in (0, 1):
            def integrand(t, flag):
                j = 2*(-(arb(1)/2+mu)*t).exp()/(1-(-2*t).exp())
                return j*(b-self.G(t/S, flag)*S**2)
            term = integral(integrand, 1, 2)
            check(term.real > 10*b and term.imag.contains(0),
                  ("gamma band", self.q, self.k, mu, term))
        check(Y >= 1, "scale")

    def ray_bound(self):
        # All q used here have r=q-1/2. Split 0 <= v <= 64.
        # For v>64 use the estimate given in the verification record.
        rot = (I*self.phi).exp()
        n = 0
        for j in (1, 2):
            for k in range(4096):
                v = arb(2*k+1, 1)/128
                h = self.H((I*a+v*rot)/j, True)
                check(h.real > -5000, ("ray", self.q, j, k, h))
                n += 1
        return n

    def edge(self, angle):
        # Compute the full vertical part of (18) after the change t=v/B
        # up to a separately bounded integral tail. The very large k
        # example tests a boundary where the second term is essential.
        B = arb(2)**24
        w0 = (I*angle).exp()
        Y, A = self.Y, self.A
        c = self.sign*eps*self.sigma*(pi*A/2).cos()

        def piece(v, flag):
            power = v.pow(A-1, analytic=flag)
            return self.vertical(B*w0, flag, v/B, power)

        lo, hi = arb(2)**-160, arb(512)
        check(hi < a*Y*B, "length")
        val = integral(piece, lo, hi)
        first = A.gamma()*(-I*A*angle).exp()
        second = -(A+2).gamma()*(-I*(A+2)*angle).exp()/(Y*B**2)
        check(abs(val-first-second) < 10**6/(Y**2*B**4),
              ("expansion", self.q, self.k, angle, val))
        check((c*val).real < -arb(2)**-160, ("sector", self.q, self.k, val))
        if self.k == 2**64 and angle > 3*self.phi/4:
            check((val-first).real > 50*first.real > 0, "second term")
        return val


class Higher(Test):
    """A separate choice of parameters for all orders and the moving angle."""

    def __init__(self, m, shift, k):
        d = 2*m+1
        self.m, self.k, self.q = m, k, arb(d)+shift
        q = self.q
        self.S = arb(k).exp()
        self.phi = pi/(2*q)
        self.r = q-arb(1)/2
        self.d = 1+(q+self.r)/2
        check(q >= 2, "r formula")
        mass = arb(k) if shift.is_zero() else (-shift*k).expm1()/(-shift)
        self.Y = 1+mass.log1p()
        if shift <= -arb(1)/16:
            self.A = (1+q)/2 if q <= 3 else arb(2)
            self.sign = 1
        elif shift <= arb(1)/k:
            self.A = d+2*min(shift, arb(0))-arb(1)/k
            self.sign = (-1)**(m+1)
        else:
            self.A = d+min(arb(1), shift/2)
            self.sign = (-1)**m
        self.sigma = ((self.A-d)*k).exp() if self.A < d else arb(1)
        check(1 < self.A < q, "angular margin")
        check(self.sign*(pi*self.A/2).cos() < 0, "rotation factor")

    def difference(self):
        # Compute every sample independently, including the constant term.
        m = self.m
        total = acb(0)
        for j in range(-m, m+1):
            v = self.G(arb(abs(j))/self.S, False, arb(0) if not j else None)
            if j:
                check((-1)**m*v.real > 0, "sample sign")
            total += (-1 if j % 2 else 1)*comb(2*m, m+j)*v
        ratio = total*self.S**(2*m)/factorial(2*m)
        check(ratio.imag.contains(0) and abs(ratio-1) < arb(1)/50,
              ("difference", m, self.q, ratio))
        # Check the exact symbol independently of the test function.
        z = acb(m, 1)/7
        sym = sum((-1 if j % 2 else 1)*comb(2*m, m+j)*(I*j*z).exp()
                  for j in range(-m, m+1))
        small(sym/2**m-(1-z.cos())**m, 144, "symbol")

    def near_edge(self):
        # At a moving angle check the sign of each ray at a large v,
        # and compare the vertical integral with its two-term expansion.
        B = arb(2)**20
        A, Y = self.A, self.Y
        unit = (I*self.phi).exp()
        for j in (1, 2):
            h = self.H((I*a+2**12*unit)/j, True)
            check(h.real > 0, "displaced ray")
        vmin, vmax = arb(2)**-128, arb(768)

        def integrand(v, flag):
            return self.vertical(B*unit, flag, v/B, v.pow(A-1, analytic=flag))

        check(vmax < a*Y*B, "integration range")
        value = integral(integrand, vmin, vmax)/A.gamma()
        main = (-I*A*self.phi).exp()
        second = -A*(A+1)*(-I*(A+2)*self.phi).exp()/(Y*B**2)
        check(abs(value-main-second) < 10**8/(Y**2*B**4),
              ("moving edge", self.m, self.q, value))
        check(value.real > 0, "vertical sign")


def pole_comparisons(m):
    # For q = 2m+1, log S = 4 we have A = 2m+3/4.
    # Compare direct Fourier integrals, clearing powers at the origin.
    f = Higher(m, arb(0), 4)
    f.Y = arb(4).log()
    f.difference()

    def value(z):
        def head(t, flag):
            u = t**4
            return f.G(u, flag, t**(8*m-1))*(u*z).cos()*4*t**3

        def tail(u, flag):
            return f.G(u, flag)*(u*z).cos()

        return (integral(head, 0, 1)+sum(integral(tail, start, 2*start)
                for start in (1, 2, 4, 8, 16, 32, 64)))/pi

    y = f.S/2
    cost = (-1)**m*value(I*y)
    check(cost.real > 1 and cost.imag.contains(0), "pole")
    for z in (acb(0), 1+I*y, 3+I*y/2, acb(-2, 1)):
        check(abs(value(z)) < cost.real-1, ("comparison", m, z))


def high_orders():
    count = 0
    for m in (1, 2, 3, 5):
        for shift in (-1, -arb(1)/64, -arb(1)/256, 0,
                      arb(1)/256, arb(1)/64, 1, 3):
            f = Higher(m, arb(shift), 128)
            f.difference()
            f.near_edge()
            count += 1
    print("moving angles and differences:", count)
    for m in (1, 2, 3):
        pole_comparisons(m)
    print("pole comparisons:", 12)


def main():
    cases = [Test(2, 4), Test(3, 4), Test(4, 4)]
    count = 0
    for f in cases:
        for z in (acb(0), acb(0, 1), acb(1, -1)/2, 3*(I*f.phi).exp()):
            value = f.contour(z)
            if z.real.is_zero():
                check(value.real < 0, "truncated imaginary axis")
            count += 1
    print("closed contours:", count)
    print("displaced ray intervals:", sum(f.ray_bound() for f in cases))
    cases.extend([Test(3, 16), Test(3, 2**64)])
    for f in cases:
        f.samples()
        for t in (0, f.phi/2, f.phi):
            f.edge(t)
    print("frequency samples:", 241*len(cases))
    print("gamma subintegrals:", 2*len(cases))
    print("sector integrals:", 3*len(cases))
    high_orders()


if __name__ == "__main__":
    main()
