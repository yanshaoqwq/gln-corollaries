"""Finite certificates for FirstHeights.md. Requires python-flint 0.9.0."""

from collections import Counter
from fractions import Fraction as Q
from math import gcd

from flint import acb, arb, ctx, dirichlet_char, fmpz_mpoly_ctx

ctx.prec = 112


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def polynomial_signs():
    h, v = fmpz_mpoly_ctx.get(("h", "v")).gens()

    # x is twice the horizontal distance. y is four times the squared height.
    def A(x, y):
        r = x * (x**4 + (180 - 10*y)*x**2 + 5*y**2 - 540*y + 5184)
        d = (x**2 + y) * ((x**2 + y + 36)**2 - 144*y)
        return r, d * ((x**2 + y + 144)**2 - 576*y)

    r, d = A(5+h, 144+v)
    s, e = A(5-h, 144+v)
    p = (r*e + s*d).to_dict()
    check(all(i % 2 == 0 and j <= 7 for i, j in p), "A degrees")
    margins = []
    for j in range(8):
        b = p.get((0, j), 0) + sum(min(c, 0) for (i, k), c in p.items() if k == j and i)
        check(b > 0, ("A tail", j, b))
        margins.append(int(b))
    print("A paired margins", margins)

    def J(x, y, m):
        w = x**2 + y
        return (x*w**3 + 4*m*(x**2-y)*w**2 + 52*m**2*x*(x**2-3*y)*w
                - 336*m**3*(x**4-6*x**2*y+y**2))

    # Coefficient of each v^j, bounding h^i by h for i >= 2.
    p = (-J(4-h, 36+v, 1)).to_dict()
    check(all(j <= 3 for i, j in p), "J degree")
    for j in range(4):
        b = p.get((1, j), 0) + sum(min(c, 0) for (i, k), c in p.items() if k == j and i > 1)
        check(p.get((0, j), 0) >= 0 and b >= 0, ("J tail", j))
    y = 1-v
    p = (-J(7-h, y, 2)*((7+h)**2+y)**4 - J(7+h, y, 2)*((7-h)**2+y)**4).to_dict()
    b = p[0, 0] + sum(min(c, 0) for c in p.values())
    check(b > 0, "J small heights")
    print("J paired margin", b)

    # Maximum principle on 3 <= Re z <= 4, after pairing J(z) with J(7-z).
    y = 3+v
    a, b = (9+y)**4, (16+y)**4
    poly = 9*a*b - 4*(J(3, y, 1)*b + J(4, y, 1)*a)
    c = [int(poly.to_dict()[0, j]) for j in range(9)]
    check(poly == sum(x*v**j for j, x in enumerate(c)), "cap expansion")
    check(c[0] > 0 > c[1] and min(c[2:]) > 0 and c[1]**2 < 4*c[2]*c[0], "cap above 3")
    check(all(c[j] > 3*c[j+1] for j in (2, 4, 6)), "cap below 3")


def constants():
    def A(t, x):
        return Q(3*t**4, x*(x*x+t*t)*(x*x+4*t*t))

    for s, t, m, delta, gain in [(4, 5, 1, Q(3, 1000), Q(1, 10)),
                                 (3, 3, 2, Q(1, 1000), Q(1, 16))]:
        u, w = [sum(A(t, s+mu+2*k) for k in range(6)) for mu in (0, 1)]
        check(u > w > gain and m*u+w-A(t, s)-A(t, s-1) > delta, ("A mass", s))

    for x, g_min, b_min in [(4, -361, -236), (5, -221, -481)]:
        check((arb(x)/2).digamma() - arb.pi().log() > arb(2*g_min)/1000, ("gamma", x))
        b = sum(-Q(4, k**2)-Q(52, k**3)+Q(336, k**4) for k in range(x, x+24, 2))
        r = x+24
        b -= Q(4, r**2)+Q(2, r)+Q(52, r**3)+Q(13, r**2)
        check(b > Q(b_min, 1000), ("gamma tail", x))

    def J(x):
        return Q(1, x)+Q(4, x**2)+Q(52, x**3)-Q(336, x**4)

    check(J(4)+J(3) == -Q(13, 9), "poles")
    check(arb(2).log() > arb(69)/100, "log 2")
    check(Q(13, 9)+Q(597+702, 1000) < Q(11, 4), "conductor threshold")

    # Comparison with BMOR Theorem 1.1, not used for the classification.
    t = arb(119)/20
    ell = (16*(t+2)/(2*arb.pi())).log()
    lower = (t/arb.pi()*((16*t/(2*arb.pi())).log()-1) + arb(1)/4
             - arb(22737)/100000*ell - 2*(1+ell).log())
    check(ell > 3 and lower > arb(4)/100, "BMOR comparison")


def completion(c, t):
    s = acb(arb(1)/2, t)
    return ((s+c.parity())/2).gamma() * (s*(arb(c.modulus())/arb.pi()).log()/2).exp() * c.l(s)


def opposite(a, b):
    # The functional equation puts both values on the same line through zero.
    w = a * b.conjugate()
    check(0 in w.imag and 0 not in w.real, "unresolved phase or sign")
    return w.real < 0


def small_conductors():
    # Share Hurwitz zeta values between characters at the same modulus.
    primitive = {1: 1, 2: 0}
    exceptions, hits = [], Counter()
    for q in range(3, 256):
        units = [a for a in range(1, q) if gcd(a, q) == 1]
        chars = [dirichlet_char(q, a) for a in units]
        chars = [c for c in chars if c.is_primitive()]
        primitive[q] = len(chars)
        check(sum(primitive[d] for d in range(1, q+1) if q % d == 0) == len(units), ("count", q))
        cache = {}

        def value(c, t, coeff):
            if t not in cache:
                s = acb(arb(1)/2, t)
                z = [s.zeta(arb(a)/q) for a in units]
                factors = [((s+j)/2).gamma() * (-s*(arb(q)*arb.pi()).log()/2).exp() for j in (0, 1)]
                cache[t] = z, factors
            z, f = cache[t]
            return f[c.parity()] * sum(x*y for x, y in zip(z, coeff))

        for c in chars:
            coeff = [c(a) for a in units]
            for e in (1, -1):
                u = value(c, e, coeff)
                k = next((j for j in range(2, 7) if opposite(u, value(c, e*j, coeff))), None)
                if k is not None:
                    hits[e*k] += 1
                    break
            else:
                exceptions.append((q, c.number()))
    check(exceptions == [(3, 2), (4, 3), (5, 4)], exceptions)
    check(sum(primitive.values())-1 == sum(hits.values())+len(exceptions) == 11998, "total")
    check(hits == {-5: 2, -4: 1, -3: 12, -2: 20, 2: 6705, 3: 4074, 4: 785, 5: 286, 6: 110}, hits)
    print("Primitive characters", sum(hits.values())+len(exceptions))
    print("Sign witnesses", sorted(hits.items()), "exceptions", exceptions)


def first_heights():
    # q, Conrey label, lower and upper endpoints, phase height, maximum count.
    cases = [(1, 1, None, "9", 10, 0),
             (3, 2, "8.03973715568", "8.03973715569", 9, 1),
             (5, 4, "6.64845334472", "6.64845334473", 8, 1),
             (4, 3, "6.02094890469", "6.02094890470", 7, 1)]
    for q, a, lo, hi, T, cap in cases:
        c, H = dirichlet_char(q, a), arb(hi)
        check(c.is_primitive() and c.is_real(), ("real primitive", q))
        if lo is not None:
            check(opposite(completion(c, arb(lo)), completion(c, H)), ("bracket", q))
        z = acb(2, T)
        theta = (T*(arb(q)/arb.pi()).log()/2 + ((z+c.parity())/2).lgamma().imag
                 + c.l(z).log().imag)
        if q == 1:
            theta += (arb(T)/2).atan()+arb(T).atan()
        m = ((T-H)*2/3).atan()+((T+H)*2/3).atan()
        check(T > H and m > 0 and theta < (cap+1)*m, ("phase", q))
        bound = {1: 419, 3: 1747, 5: 1864, 4: 1638}[q]
        check(theta/m < arb(bound)/1000, ("stated bound", q))
        print("q =", q, "phase / mass", theta/m)


if __name__ == "__main__":
    polynomial_signs()
    constants()
    first_heights()
    small_conductors()
    print("FirstHeightsChecks passed")
