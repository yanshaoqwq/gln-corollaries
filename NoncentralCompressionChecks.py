"""Exact finite checks for NoncentralCompression.md, using the standard library."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, prod

counts = Counter()


def check(ok, label, data=None):
    if not ok:
        raise ArithmeticError((label, data))
    counts[label] += 1


def conditional_moments(d, x, b, n):
    """Use the conditional rising factorial and Poisson moments, including centering."""
    if not x:
        return [factorial(j) * b**(j//2) / factorial(j//2) if j % 2 == 0
                else Q(0) for j in range(n + 1)]
    lam = b / x**2
    poisson = [Q(1)]
    for j in range(n):
        # E[J h(J)] = lambda E[h(J+1)].
        poisson.append(lam * sum(comb(j, k)*poisson[k] for k in range(j+1)))
    rising = [Q(1)]
    raw = [Q(1)]
    for j in range(n):
        # Multiply (d+J)_j by d+J+j, treating J as an indeterminate.
        rising = [a + (d+j)*c for a, c in zip([Q(0)]+rising, rising+[Q(0)])]
        raw.append(sum(c*p for c, p in zip(rising, poisson)))
    return [x**j * sum(comb(j, k)*raw[k]*(-d-lam)**(j-k) for k in range(j+1))
            for j in range(n+1)]


def moments():
    for d, x, b in product((Q(1, 2), Q(1), Q(3, 2)),
                           (Q(-2, 3), Q(-1, 4), Q(0), Q(2, 5)),
                           (Q(0), Q(1, 7), Q(5, 4))):
        m = conditional_moments(d, x, b, 12)
        check(m[:2] == [1, 0], "centering")
        cumulant = [Q(0)]
        for j in range(1, len(m)):
            cumulant.append(m[j] - sum(comb(j-1, k-1)*cumulant[k]*m[j-k]
                                        for k in range(1, j)))
            if j >= 2:
                check(cumulant[j] / factorial(j) == d*x**j/j + b*x**(j-2),
                      "Poisson to cumulant", (d, x, b, j))
    # A signed central pair and a single noncentral term with the same shape.
    for d in (Q(1, 2), Q(1), Q(3, 2), Q(7, 3)):
        a, b, u = [conditional_moments(d, x, z, 4) for x, z in
                   [(Q(1), Q(0)), (Q(-1, 2), Q(0)), (Q(1, 2), d/2)]]
        for j in range(5):
            v = sum(comb(j, k)*a[k]*b[j-k] for k in range(j+1))
            check((v == u[j]) == (j < 4), "one-term fit and obstruction")


def eliminate(rows, width):
    """Reduce the first width columns over Q, transforming any extra columns."""
    a = [list(map(Q, row)) for row in rows]
    rank = 0
    for k in range(width):
        pivot = next((j for j in range(rank, len(a)) if a[j][k]), None)
        if pivot is None:
            continue
        a[pivot], a[rank] = a[rank], a[pivot]
        p = a[rank][k]
        a[rank] = [c/p for c in a[rank]]
        for j, row in enumerate(a):
            if j != rank and row[k]:
                a[j] = [y-row[k]*x for x, y in zip(a[rank], row)]
        rank += 1
    return a, rank


def hermite(nodes):
    """Solve the full Hermite system for -[s^(2N+1)] g, then set g=s f."""
    size = 2*len(nodes)
    rows = []
    for j in range(size):
        row = []
        for x in nodes:
            row += [x**j, j*x**(j-1) if j else Q(0)]
        rows.append(row + [-int(j == size-1)])
    a, rank = eliminate(rows, size)
    check(rank == size, "Hermite systems")
    out = []
    for i, x in enumerate(nodes):
        delta = prod(x-y for y in nodes if y != x)
        c, e = a[2*i][-1], a[2*i+1][-1]
        check(e == -1/delta**2, "Hermite slope")
        out.append((c*x+e, e*x, delta))
    return out


def mul(p, q):
    """Multiplication modulo t^3."""
    return (p[0]*q[0], p[0]*q[1]+p[1]*q[0],
            p[0]*q[2]+p[1]*q[1]+p[2]*q[0])


def path(d, x, b, u, v, n):
    """Substitute the actual moving parameters into (6), retaining degrees 0,1,2."""
    y = (x, Q(0), u) if b else (x, -u, Q(0))
    z = (b, Q(0), v) if b else (b, d*x*u, v)
    powers = [(Q(1), Q(0), Q(0))]
    for _ in range(n+2):
        powers.append(mul(powers[-1], y))
    return [[d*c/(j+2)+e for c, e in zip(powers[j+2], mul(z, powers[j]))]
            for j in range(n+1)]


def path_data(i, x, noncentral, params, n):
    """Get the changes and exact Jacobian by centered differences of quadratics."""
    a, slope, delta = params
    d = Q(2*(i+1)**2)
    b = Q(i+2, i+4) if noncentral else Q(0)
    if b:
        u = slope/b
        v = a-d*x*u
    else:
        u = (1 if x > 0 else -1) / abs((i+1)*delta)
        v = a-d*u**2/2
    base = path(d, x, b, u, v, n)
    check(all(row[1] == 0 for row in base), "linear cancellation")
    check((x == 0 and b and not u) or (x*u < 0 if b else x*u > 0),
          "inward direction")
    cols = []
    for du, dv in ([(1, 0), (0, 1)] if x else [(0, 1)]):
        plus = path(d, x, b, u+du, v+dv, n)
        minus = path(d, x, b, u-du, v-dv, n)
        cols.append([(p[2]-m[2])/2 for p, m in zip(plus, minus)])
    return [row[2] for row in base], cols


def directions():
    for m in range(2, 8):
        n = 2*m-2
        pos = [Q(i+1, i+2) for i in range(m)]
        mixed = [(-1)**i*x for i, x in enumerate(pos)]
        for nodes in (pos, [-x for x in pos], mixed, [Q(0)]+mixed[1:]):
            ab = hermite(nodes)
            choices = [[path_data(i, x, b, ab[i], n) for b in
                        ((False, True) if x else (True,))]
                       for i, x in enumerate(nodes)]
            for data in product(*choices):
                changes = [sum(row) for row in zip(*(item[0] for item in data))]
                check(changes == [0]*n+[-1], "divided changes", nodes)
                cols = [col for _, group in data for col in group]
                _, rank = eliminate(zip(*cols), len(cols))
                check(rank == n+1, "divided Jacobian", nodes)


def poly_mul(p, q):
    out = [Q(0)]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] += a*b
    return out


def obstruction():
    for m in range(1, 13):
        src = [Q(i+1, i+2) for i in range(m+1)]
        for nodes in (src[:-1], [-x for x in src[:-1]],
                      [Q(0)]+src[1:-1], [(-1)**i*x for i, x in enumerate(src[:-1])]):
            p = [Q(1)]
            for x in nodes:
                p = poly_mul(p, [-x, 1])
            square = poly_mul(p, p)
            for b in (Q(0), Q(2, 7), Q(199)):
                test = sum(a*sum((x*x/2+(j+2)*b)*x**j for x in nodes)
                           for j, a in enumerate(square))
                source = sum(a*sum(x**(j+2)/2 for x in src)
                             for j, a in enumerate(square))
                check(len(square) == 2*m+1 and test == 0 < source,
                      "square obstruction")


def fourier():
    for i in range(1, 80):
        q = Q(i, 80)
        h = (1-q*q)/(1+q*q)
        y = 2*q/(1-q*q)
        check(h*h*(1+y*y) == 1 and y*y*h == 4*q*q/(1-q**4)
              and y*y/(1+y*y) >= q*q, "frequency conversion")
        for d in [Q(1, 2), Q(1), Q(3), Q(11, 7)]:
            a = 1/(1+2*d*q*q/(1-q**4))
            check(2*(1-a)/q == 4*d*a*q/(1-q**4), "stationary split")
    def cubic(r):
        return r**3+r*r+r-1
    check(cubic(Q(5436890126, 10**10)) < 0 < cubic(Q(5436890127, 10**10)),
          "Gaussian base bracket")
    # Multiply the real Chebyshev generating series by its quadratic denominator.
    # Substitution of i*q then gives the series used in (11).
    for i in range(-20, 21):
        s = Q(i, 20)
        tm, t = Q(1), s
        terms = [Q(1), 2*s]
        for j in range(2, 26):
            # Compute T_j independently via Re(s + i sqrt(1-s^2))^j.
            tj = sum(comb(j, 2*k)*s**(j-2*k)*(s*s-1)**k for k in range(j//2+1))
            terms.append(2*tj)
            tm, t = t, 2*s*t-tm
            check(tj == t, "Chebyshev powers")
        check(poly_mul(terms, [1, -2*s, 1])[:26] == [1, 0, -1]+[0]*23,
              "Chebyshev generating series")


if __name__ == "__main__":
    moments()
    directions()
    obstruction()
    fourier()
    for name, count in counts.items():
        print(f"{name}: {count}")
