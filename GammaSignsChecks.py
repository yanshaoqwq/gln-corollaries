"""Independent comparisons for GammaSigns.md. Requires python-flint 0.9.0."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement
from flint import arb, ctx, fmpq

ctx.prec = 320
cnt = Counter()


def check(label, condition):
    if not condition:
        raise ArithmeticError(label)
    cnt[label] += 1


def ball(x):
    if isinstance(x, F):
        return arb(fmpq(x.numerator, x.denominator))
    return arb(x)


def gamma(d, x):
    if x <= 0:
        return arb(1)
    if not x > 0:
        raise ArithmeticError("threshold too near zero")
    return x.gamma_upper(d, regularized=True)


def f(d):
    return d**(d-1)*(-d).exp()/d.gamma()


def skew(d, lam):
    return 2*(d+3*lam)/(d+2*lam)**arb("3/2")


def poisson(lam, bits=222):
    """Poisson weights with a bound on the omitted mass."""
    weights = []
    w = (-lam).exp()
    for k in range(512):
        weights.append(w)
        w *= lam/(k+1)
        if w < arb(2)**-bits and lam/(k+2) < arb(1)/2:
            return weights, 2*w
    raise ArithmeticError("Poisson truncation")


def mix(d, lam, z=0):
    x = d+lam+z*(d+2*lam).sqrt()
    weights, tail = poisson(lam)
    total = sum(w*gamma(d+j, x) for j, w in enumerate(weights))
    return total+arb(0, tail)


def single():
    last = arb(0)
    for ds in ("1/64", "1/20", "1/4", "1/2", "1", "9/8",
               "3/2", "2", "3", "25/4", "21", "107/2"):
        d = arb(ds)
        q = gamma(d, d)
        check("central order", last < q < arb(1)/2)
        last = q
        previous = q
        for ls in ("1/256", "1/8", "1", "2", "5", "10"):
            lam = arb(ls)
            prob = mix(d, lam)
            check("shift order", previous < prob < arb(1)/2)
            previous = prob
            if ds == "1/2":
                c = (2*lam).sqrt()
                r = (1+c*c).sqrt()
                exact = (((r+c)/arb(2).sqrt()).erfc()+((r-c)/arb(2).sqrt()).erfc())/2
                check("Gaussian formula", prob.overlaps(exact))
        lam = arb(2)**-49
        check("probability coefficient",
              abs((mix(d, lam)-q)/lam**2*2*d*(d+1)/f(d)-1) < arb(2)**-33)
        check("skewness coefficient",
              abs((skew(d, 0)-skew(d, lam))/lam**2*d**arb("5/2")/3-1) < arb(2)**-33)
        # An independent exponential with a small negative weight.
        # Condition on the leading gamma and integrate the exponential tail.
        t = arb(2)**-30
        h = d-t
        y = h*(1+1/t)
        result = gamma(d, h)-(h/t).exp()*(1+1/t)**(-d)*gamma(d, y)
        r = t*t/(d+t*t)
        check("residual coefficient", abs((result-q)*2/r/f(d)-1) < arb(2)**-18)


def cone_tail(p, q, l, m):
    """P((q+m)Y(p,l) > (p+l)Y(q,m)) by two Poisson mixtures."""
    x = (q+m)/(p+l+q+m)
    wl, tl = poisson(l, 166)
    wm, tm = poisson(m, 166)
    total = arb(0)
    for i, u in enumerate(wl):
        for j, v in enumerate(wm):
            total += u*v*x.beta_lower(q+j, p+i, regularized=True)
    return total+arb(0, tl+tm)


def cone_tests():
    for params in (("1/9", "1/6", "1/7", "1/9"),
                   ("1/5", "4/5", "1/8", "1/11"),
                   ("3/7", "4/7", "2/9", "1/3"),
                   ("2/3", "3/2", "1/6", "1/5"),
                   ("1/2", "1/2", "1/8", "1/13"),
                   ("1", "2", "1/2", "1/4"),
                   ("11/5", "4/3", "2/3", "1/2")):
        p, q, l, m = map(arb, params)
        prob = cone_tail(p, q, l, m)
        other = cone_tail(q, p, m, l)
        lo = gamma(min(p, q), min(p, q))
        check("two Poisson beta comparisons", lo < prob < 1-lo)
        check("cone reflection", abs(prob+other-1) < arb(2)**-144)

    # Marked density identities on the cone. Compare coefficients after
    # Poisson size bias. The radial integral on the raised shape is finite.
    for a, b, x in ((F(1, 4), F(1, 5), F(3, 5)),
                    (F(2, 3), F(1, 3), F(1, 2)),
                    (F(5, 3), F(7, 5), F(3, 8))):
        for i in range(8):
            for j in range(9):
                p, q, u = ball(a+i), ball(b+j), ball(x)
                v = 1-u
                def density(r, s):
                    return u**(r-1)*v**(s-1)*(r+s).gamma()/(r.gamma()*s.gamma())
                def right(r, s):
                    return v.beta_lower(s, r, regularized=True)
                gain = right(p+1, q)-right(p, q)
                mark = v*density(p+1, q)/(p+q)
                moment = u*v*density(p, q)/p
                check("Poisson raised-shape identities",
                      abs(gain-mark)+abs(gain-moment) < arb(2)**-245)
                if a+i+b+j > 1:
                    mu = density(p, q)/(p+q-1)
                    r1 = p*density(p+1, q)/(p+q)
                    r2 = q*density(p, q+1)/(p+q)
                    check("radial conditional means", abs((r1+r2)/mu-(p+q-1)) < arb(2)**-245)



def regular_tail(k, lam, a, other):
    """One positive scale a, negative scales -b, center h > 0."""
    x = k+lam-sum((b/a)*(d+l) for b, d, l in other)
    if not x > 0:
        raise ArithmeticError("regular cut")
    weights, omitted = poisson(lam)
    n = k+len(weights)
    # B[j] = E[exp(-V)*V^j/j!], where V=x+sum (b/a)*Y(d,l).
    # Generate from the Taylor series of log E[exp((z-1)V)].
    terms = [(b/(a+b), d, l) for b, d, l in other]
    B = [(-x+sum(d*(1-u).log()-l*u for u, d, l in terms)).exp()]
    L = [arb(0)]
    for j in range(1, n+1):
        L.append((x if j == 1 else 0)+sum(
            (d+j*l*(1-u))*u**j for u, d, l in terms))
        B.append(sum(L[i]*B[j-i] for i in range(1, j+1))/j)
    cdf = sum(B[:k-1])
    result = arb(0)
    curvature = arb(0)
    for i, w in enumerate(weights):
        j = k+i-1
        cdf += B[j]
        result += w*cdf
        curvature += w*(B[j]-2*B[j+1]+B[j+2])
    return result+arb(0, omitted), (curvature+arb(0, 4*omitted))/a**3


def regular():
    for k in (1, 2, 5, 12):
        for lam in (arb(1)/32, arb(1)/3, arb(3)):
            for scale in (arb(1)/16, arb(1)/4):
                others = [(scale, arb("1/6"), arb("2/3")),
                          (scale/2, arb("3/2"), arb("1/5")),
                          (scale/5, arb("2/7"), arb("7/10"))]
                v = k+2*lam
                prob, curv = regular_tail(k, lam, arb(1), others)
                lo = gamma(arb("1/6"), arb("1/6"))
                check("regular mixed signs", lo < prob < 1-lo)
                delta = arb(2)**-44
                def varied(t):
                    a = (v/(v+2*t)).sqrt()
                    return regular_tail(k, lam+t, a, others)[0]
                slope = (varied(delta)-varied(-delta))/(2*delta)
                check("fixed variance derivative", abs(slope+lam*curv/v) < arb(2)**-77)


def singular():
    """Bound the directional loss on an equal-shape cone at t=2^-64."""
    t = arb(2)**-64
    for d in (arb("1/8"), arb("1/4"), arb("3/8"), arb("1/2")):
        s = 2*d
        # H^2 ~ Beta(1/2,d), independent of sign. For H>0 the
        # conditional loss is Pr(R < ts/(t+H)). Use monotone bounds.
        half = arb(1)/2
        step = arb(2)**(arb(-1)/16)
        upper = arb(0)
        lower = arb(0)
        prev, right = half, arb(0)
        for j in range(16*76+1):
            h = step**j if j else arb(1)
            prob = (h*h).beta_lower(half, d, regularized=True)/2 if j else half
            loss = 1-gamma(s, t*s/(t+h))
            upper += (prev-prob)*loss
            lower += (prev-prob)*right
            prev, right = prob, loss
        upper += prev
        lower += prev*right
        # Any gain requires -t < H < 0.
        lower -= (t*t).beta_lower(half, d, regularized=True)/2
        norm = half.gamma()*d.gamma()/(d+half).gamma()
        if s < 1:
            c = (1-s)/2
            moment = c.gamma()*d.gamma()/(c+d).gamma()/(2*norm)
            leading = (s*t)**s*moment/(s+1).gamma()
        else:
            leading = t*(1/t).log()/norm
        check("singular directional losses",
              arb("0.90")*leading < lower < upper < arb("1.10")*leading)


def repeated():
    # Parallel perturbation of one coordinate, then a linear term
    # in the kernel, using exact truncated normal moments for the latter.
    for k in (1, 2, 3, 5, 8, 16, 32, 64):
        d = arb(k)
        m = 2*d
        q = gamma(d, d)
        lam = arb(2)**-32
        par = mix(d, lam)-q
        dist2 = 2*(1-(d/(d+2*lam)).sqrt())
        check("parallel distance coefficient",
              abs(par/dist2**2*8*(d+1)/(d*f(d))-1) < arb(2)**-27)
        # G_d + eps*Z > d. Exponential tilting shifts the truncated
        # moments to mean mu, with cutoff mu/eps.
        eps = arb(2)**-18
        mu = d-eps**2
        u = mu/eps
        moments = [(-u/arb(2).sqrt()).erfc()/2]
        moments.append(mu*moments[0]+eps*(-u*u/2).exp()/(2*arb.pi()).sqrt())
        for j in range(2, k):
            moments.append((mu*moments[-1]+eps**2*moments[-2])/j)
        perp = ((d/eps/arb(2).sqrt()).erfc()/2+
                (-d+eps**2/2).exp()*sum(moments[:k])-q)
        dist2 = 2*(1-(d/(d+eps**2)).sqrt())
        check("perpendicular distance coefficient",
              abs(perp/dist2*2/f(d)-1) < arb(2)**-28)
        for loss, v, lin in ((par, d+2*lam, 2*lam), (perp, d+eps**2, 0)):
            w = 1/(2*v.sqrt())
            third = 8*m*w**3+6*w*lin/v
            deficit = 2*arb(2).sqrt()-m.sqrt()*third
            dist = 2*(1-(2*m).sqrt()*w)
            check("sample comparison", dist**2/4 < deficit < 8*dist and
                  arb("0.01")*deficit < m.sqrt()*loss < arb("0.1")*deficit)


def infinite():
    # Scales 1, r, r^2, ... . The signed coefficient at scale a is
    # prod_{b != a} a/(a-b). Bound the omitted tail by Chebyshev.
    for ratio in (F(-1, 2), F(-1, 3), F(1, 4), F(1, 2)):
        size = 132
        scales = [ratio**j for j in range(size)]
        m = sum(scales)
        var = F(1)/(1-ratio**2)
        third = F(2)/(1-ratio**3)
        eps = F(1, 2**77)
        rem = ratio**(2*size)*var/eps**2
        check("geometric truncation", rem < F(1, 2**100))
        terms = []
        for a in scales:
            if a < 0:
                continue
            weight = F(1)
            for b in scales:
                if b != a:
                    weight *= a/(a-b)
            terms.append((a, weight))
        def finite(t):
            return sum(ball(c)*(-ball(t/a)).exp() for a, c in terms)
        lower = finite(m+eps)-ball(rem)
        upper = finite(m-eps)+ball(rem)
        base = arb(-1).exp()
        check("infinite sign enclosures", base < lower < upper < 1-base
              and upper-lower < arb(2)**-70)
        check("infinite skewness", abs(ball(third)/ball(var)**arb("3/2")) < 2)


def erlang_difference(d, pos, neg, z):
    """Variance one, integer d, standardized coefficients pos and -neg."""
    x = (d*(pos-neg)+z*arb(d).sqrt())/pos
    if x < 0:
        return 1-erlang_difference(d, neg, pos, -z)
    r = neg/pos
    weight = (1+r)**(-d)
    q = gamma(d, x)
    term = (-x).exp()*x**(d-1)/arb(d).gamma()
    total = arb(0)
    for j in range(d):
        total += weight*q
        q -= term
        if j+1 < d:
            term *= (d-1-j)/x
            weight *= (d+j)*r/((j+1)*(1+r))
    return total


def compare(d, title, moment, tail):
    n = arb(d)
    b = 1/n.sqrt()
    a, c, e = [moment(k) for k in (1, 2, 3)]
    g = 1-a
    coeff = (324*e-675*a*c+350*a**3+1)/(180*g)
    shift = (1+2*a*a-3*c)/(4*g)
    check("crossing shift constraints", g > 0 and shift < 1 and
          (shift > 2*arb(2).sqrt()-3 or
           (title == "opposite" and abs(shift-(2*arb(2).sqrt()-3)) < arb(2)**-220)))
    def gap(z):
        return tail(z)-gamma(n, n+z*n.sqrt())
    scaled = gap(arb(0))*3*(2*arb.pi()).sqrt()/(b*g)
    check("relative expansion", abs(scaled-1-b*b*coeff) < 12*b**4)
    for sign in (-1, 1):
        center = sign+b*shift
        check("crossing brackets", sign*gap(center-6*b*b) > 0 > sign*gap(center+6*b*b))
        check("remote tails", gap(arb(6*sign)) < 0)


def distance():
    # The extrema over allocations of the linear energy are at vertices.
    for k in range(1, 8):
        grid = [F(j, k) for j in range(-k, k+1)]
        for n in range(1, 5):
            for xs in combinations_with_replacement(grid, n):
                residual = 1-sum(x*x for x in xs)
                if residual < 0:
                    continue
                u = xs[-1]
                t2 = 1-u*u
                for y in (sorted(set(xs)) if residual else [u]):
                    g = 1-sum(x**3 for x in xs)-3*y*residual/2
                    if u >= 0:
                        check("positive distance envelope",
                              (1-u)**2*(2+u)/2 <= g and
                              max(0, g-1+u**3)**2 <= t2**3)
                    else:
                        s = -u
                        count = 1//(s*s)
                        check("negative distance envelope", n <= count and
                              1+(3*s-count*s**3)/2 <= g and
                              (g <= 1+(3*s-s**3)/2 or
                               max(0, g-1-s**3)**2 <= t2**3))
                    dsq = 2*(1-u)
                    check("global distance constants", dsq**2/8 <= g and
                          max(0, 8*g-9*dsq)**2 <= 27*dsq**2)
    for k in (64, 256, 1024):
        d = arb(k)
        base = gamma(d, d)
        root = arb(3).sqrt()
        u, v = root/2, arb(1)/2
        low = (2*d).sqrt()*(1-2*base)/16
        high = (2*d).sqrt()*(erlang_difference(k, u, v, 0)-base)/(2*(1-u))
        check("sharp large sample ratios",
              abs(low*24*arb.pi().sqrt()-1) < 1/d and
              abs(high*8*arb.pi().sqrt()/(3+root)-1) < 1/d)


def large():
    r = arb(2).sqrt()-1
    p, q = ((2-r*r).sqrt()+r)/2, ((2-r*r).sqrt()-r)/2
    for d in (64, 256, 1024):
        n = arb(d)
        compare(d, "normal", lambda k: arb(0), lambda z: (z/arb(2).sqrt()).erfc()/2)
        compare(d, "opposite", lambda k: p**(k+2)+(-q)**(k+2),
                lambda z: erlang_difference(d, p, q, z))
        a = n+arb(2)**-20
        compare(d, "shape", lambda k: (n/a).sqrt()**k,
                lambda z: gamma(a, a+z*a.sqrt()))
        for lam in (arb(2)**-17, arb(1)/4):
            x = (n/(n+2*lam)).sqrt()
            eta = lam/(n+2*lam)
            compare(d, "noncentral", lambda k: (1+k*eta)*x**k,
                    lambda z: mix(n, lam, z))


if __name__ == "__main__":
    single()
    cone_tests()
    regular()
    singular()
    repeated()
    distance()
    infinite()
    large()
    for test, number in sorted(cnt.items()):
        print(f"{test} = {number}")
