"""Finite interval checks for BesselLengths.md. Requires python-flint 0.9.0."""
from flint import arb, arb_poly, ctx

ctx.prec = 192
pi = arb.pi()
orders = [-255, -248, -192, -136, -129, -128, -127, -120, -64,
          0, 64, 120, 127, 128, 129, 136, 256, 768]


def check(test, tag):
    if not test:
        raise ArithmeticError(tag)


def zero(x, tag):
    check(x.contains(0) and abs(x) < arb(2)**-70, (tag, x))


def sign(y):
    if y > 0:
        return 1
    if y < 0:
        return -1
    raise ArithmeticError(("unresolved sign", y))


def bisect(f, a, b):
    s = sign(f(a))
    check(a < b and sign(f(b)) == -s, ("bracket", a, b))
    for _ in range(110):
        x = ((a+b)/2).mid()
        if sign(f(x)) == s:
            a = x
        else:
            b = x
    r = a.union(b)
    check(r.rad() < arb(2)**-100, ("radius", r))
    return r


def first_five(nu):
    """No zero up to x by the alternating series for A_nu.
    Between successive mesh points there is at most one by
    Wirtinger's inequality for sqrt(t) J_nu(t).
    """
    x, h = arb(1)/16, arb(1)/8
    check(nu > -1 and x*x < 4*(nu+1), "initial interval")
    check(h*h*(1+1/(4*x*x)) < pi*pi, "mesh width")

    def f(t):
        return t.bessel_j(nu)

    s, roots = sign(f(x)), []
    check(s == 1, "initial sign")
    while len(roots) < 5:
        y = x+h
        t = sign(f(y))
        if t != s:
            roots.append(bisect(f, x, y))
        s, x = t, y
        check(x < 40, "range")
    return roots


def check_gaps(j, a, q):
    # a and q are indexed starting at one, with q[0] = 0.
    for i in range(1, 6):
        check(q[i-1] < a[i] < q[i], "interlacing")
    central = 2*a[1]
    gaps = [a[i+1]-a[i] for i in range(1, 5)]
    odd = [q[i+1]-q[i] for i in range(5)]
    if j == 0:
        check(arb('3.11525') < gaps[0] < arb('3.11526'), 'example gap')
        check(arb('4.80965') < central < arb('4.80966'), 'example center')
    if j == -128:
        for d in [central]+gaps+odd:
            zero(d-pi, "flat")
    elif j < -128:
        check(central < odd[0], "crossing minimum")
        check(all(x < y < pi for x, y in zip(odd, odd[1:])), "odd gaps")
    else:
        check(central > odd[0] > gaps[0], "crossing maximum")
        if j == 128:
            for d in gaps:
                zero(d-pi, "lattice")
        elif j < 128:
            check(all(x < y < pi for x, y in zip(gaps, gaps[1:])), "increasing")
        else:
            check(all(x > y > pi for x, y in zip(gaps, gaps[1:])), "decreasing")


def slope(nu, x):
    # Differentiate the argument directly using adjacent orders.
    t = abs(x)
    a, b, c, d = (t.bessel_j(nu+k) for k in (-1, 0, 1, 2))
    return (b*(b-d)-c*(a-c))/(2*(b*b+c*c))


def rotated(nu, a, q):
    count = 0
    m = nu+arb(1)/2
    for h in (arb(1)/2, arb(1), arb(2)):
        # One root per indicated interval by the strict phase increase.
        def f(x):
            return x.bessel_j(nu+1)-h*x.bessel_j(nu)

        def reflected(x):
            return x.bessel_j(nu+1)+h*x.bessel_j(nu)

        # Use a tiny positive left endpoint for the first positive root.
        roots = [-bisect(reflected, a[1].upper(), q[1].lower())]
        for i in range(5):
            lo = q[i].upper() if i else arb(2)**-24
            roots.append(bisect(f, lo, a[i+1].lower()))
        for i, (x, y) in enumerate(zip(roots, roots[1:])):
            left = q[1] if i == 0 else q[i]-q[i-1]
            right = 2*a[1] if i == 0 else a[i+1]-a[i]
            d = y-x
            if m == 0:
                zero(d-pi, "rotated flat")
            else:
                check((left < d < right) or (right < d < left), "rotated gap")
            sx, sy = slope(nu, x), slope(nu, y)
            check(sx > 0 and sy > 0, "phase derivative")
            predicted = -m*(2*h/(1+h*h))*(1/x-1/y)/sx
            zero(1-sy/sx-predicted, "gap derivative")
            count += 1
    return count


def envelope(nu):
    """Large consecutive pairs near the A and B phases.
    The labels N are starting estimates. Only adjacency is needed.
    """
    m = nu+arb(1)/2
    count = 0
    for order, phase in [(nu, -1), (nu+1, 1)]:
        for n in (128, 512, 2048):
            points = []
            for k in (n-1, n):
                t = pi*(k+order/2-arb(1)/4)
                check(t > 300, "large location")
                points.append(bisect(lambda x: x.bessel_j(order),
                                     (t-arb(1)/8).mid(), (t+arb(1)/8).mid()))
            a, b = points
            # Two distinct gaps would have sum greater than 6.
            check(4 < pi*pi/(1+1/(4*a*a)), "single-root brackets")
            check(9 < pi*pi/(1+1/(4*a*a)) and 3 < b-a < 4, "adjacency")
            c = pi*m*(m+phase)/2
            check(abs((b-a-pi)*b*b-c) < 8*c/b, "scaled excess")
            count += 1
    return count


def series(nu, x):
    """A_nu(xt), B_nu(xt) on 0 <= t <= 1 with uniform tail bounds."""
    n = 60
    a, b = [], []
    c = arb(1)
    for k in range(n):
        a.extend([c, 0])
        b.extend([0, c*x/(2*(nu+k+1))])
        c *= -x*x/(4*(k+1)*(nu+k+1))
    ratio = x*x/(4*(n+1)*(nu+n+1))
    check(ratio < 1, "power series")
    err = abs(c)/(1-ratio)
    return ((arb_poly(a), err), (arb_poly(b), err*abs(x)/(2*(nu+n+1))))


def inner(f, g, p):
    """Enclose the integral of t^p times the product."""
    a, ea = f
    b, eb = g
    value = sum(c/(k+p+1) for k, c in enumerate((a*b).coeffs()))
    tail = (ea*sum(map(abs, b.coeffs()))+eb*sum(map(abs, a.coeffs()))+ea*eb)/(p+1)
    return value+arb(0, tail.upper())


def kernels(nu, a, q):
    # The integrated system has boundary term
    # t^(2*nu+1) * (A(xt)*B(yt) - B(xt)*A(yt)).
    p = 2*nu+1
    count = 0
    for x, y in [(arb(0), arb(2)), (arb(-3), arb(5)), (a[1], a[2]),
                 (-a[1], a[1]), (arb(0), q[1]), (a[1], q[1])]:
        ax, bx = series(nu, x)
        ay, by = series(nu, y)
        val = inner(ax, ay, p)+inner(bx, by, p)

        def pair(z):
            t = -z*z/4
            return (t.hypgeom_0f1(nu+1),
                    z*t.hypgeom_0f1(nu+2)/(2*(nu+1)))

        u, v = pair(x)
        r, s = pair(y)
        zero(val-(u*s-v*r)/(y-x), "kernel integral")
        if count in [2, 3, 4]:
            zero(val, "orthogonal nodes")
        count += 1
    return count


def components():
    for k in (5, 10, 20, 40, 60):
        h = arb(2)**-k
        # Numerator after multiplication by z(z-pi).
        discr = (2*h)**2+4*pi*(pi+h)
        u, v = -h-discr.sqrt()/2, -h+discr.sqrt()/2
        check(u < 0 < v < pi and h/3 < pi-v < 2*h/3, "second component")
        zero(-u+pi-v-(pi+2*h), "length")
        zero((pi-v)/h - pi/(v+2*h+pi), "root equation")
    return 5

def main():
    gaps = remote = integrals = 0
    for j in orders:
        nu = arb(j)/256
        a = [None]+first_five(nu)
        q = [arb(0)]+first_five(nu+1)
        check_gaps(j, a, q)
        gaps += rotated(nu, a, q)
        integrals += kernels(nu, a, q)
        if j > 128:
            remote += envelope(nu)
    print("orders", len(orders), "indexed positive zeros", 10*len(orders))
    print("rotated gaps and derivatives", gaps)
    print("large consecutive pairs", remote)
    print("kernel integrals", integrals, "two-component examples", components())


if __name__ == "__main__":
    main()
