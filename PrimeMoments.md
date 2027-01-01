# A sharp tail weight for Fourier signs at primes

How much control of the tails on the real line is needed to
recover a maximum on a complex strip from signs at the logarithms
of primes?

For the sector tests below, a fixed zero-free half-plane for
$\zeta$ gives an exact answer among increasing weights of at
most logarithmic growth. The weight must eventually dominate
$\log\log t$. This works for the supremum of the **complex
modulus on the whole closed strip**, even though the sign
constraint in the strip is only on the real part. The converse
works even with signs at all integer logarithms and uses no
zero-free hypothesis.

With the same zero-free hypothesis uniformly for Dirichlet
$L$-functions, one reduced residue class of primes suffices.
The logarithm of the largest admissible modulus has the same
order as the logarithmic cost of the pole. A perturbation with
Fourier support in a gap gives the reverse bound.

We also give two unconditional improvements on the logarithmic
weight, one for the strip and a stronger one for the pole alone.

## 1. Definitions and results

Fix $0<\alpha<1$ and take $R$ large. Put

$$
 \theta=\pi\alpha/2,\quad B=R/2,\quad p=1/\alpha,\quad
 q=1/(1-\alpha),\quad
 E=R^p\left(1+\log\left(1+\int_1^R x^{2-q}\,dx\right)\right).
$$

Take a nonzero real even entire function $f$ integrable on the
real axis, with $F(u)=\int_{\mathbb R} f(x)e^{-iux}\,dx$. Put

$$
 \begin{aligned}
 P&=\max_{[-2,2]}|f|,\qquad M=\sup_{|\Im z|\le B}|f(z)|,\\
 N_w&=\int_{|x|\ge R}|f(x)|w(|x|/R)\,dx .
 \end{aligned}
$$

Our standing assumptions are

$$
 \begin{aligned}
 \Re f(x+iy)&\le0
 && (|y|\le B,\quad |x|\ge\max(1,|y|\tan\theta)),\\
 F(0)&\ge0,\qquad
 \int_1^R x^2|f(x)|\,dx\le C_* P .
 \end{aligned}
 \tag{1}
$$

Here $C_*$ is a sufficiently large fixed absolute constant.
One sign $F((\log 2)/R)\le0$ suffices for the moment, by testing
against $1-\cos((\log 2)x/R)$. In fact the positive part of $f$
is supported on $[-1,1]$, so $\|f\|_1\le4P$ and the positive
contribution to this test is $O(P/R^2)$. The moment also follows
from either nonnegative archimedean term of
[SampledPoles, (3)](SampledPoles.md#1-tests-and-statements).
Indeed the constant multiplying $F(0)$ there is negative.
Integrate the positive part in the spatial variable first and use
the same quadratic bound with $\log 2$ replaced by $t$. On the
negative part restrict the kernel to $1\le t\le2$ and use
$1-\cos(tx/R)\gg x^2/R^2$ for $1\le x\le R$.

We use the following functions of $t\ge0$,

$$
 \ell(t)=\log(e^e+t),\qquad l(t)=\log\ell(t),\qquad
 V_0(t)=\ell(t)^{2/3}l(t)^{1/3},\qquad W_0(t)=V_0(t)l(t).
$$

The hypothesis **Z** says that for some fixed $\eta>0$,
$\zeta$ is zero-free in $\Re s>1-\eta$. Hypothesis **D** says
the same for all Dirichlet $L$-functions with a common $\eta$.
Principal poles at one are allowed. Either statement can be
taken from [OpenAI, Theorem 1.1, p. 4](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Quasi-Riemann-Hypothesis-September-30-2026/paper.pdf#page=4)
with $\eta=1/8$. We label all uses of these inputs. Classical
RH suffices for **Z**.

For a reduced class $a\bmod d$ write
$\mathcal P_{d,a}=\{r:r\text{ prime},\ r\equiv a\bmod d\}$,
using $d=1$ for all primes. Define

$$
 S_{d,a}=-\frac{\varphi(d)}{\pi R}
 \sum_{r\in\mathcal P_{d,a}}\frac{\log r}{r}
       \cosh\left(\frac{\log r}{2}\right) F((\log r)/R).
 \tag{2}
$$

The following table specifies three versions of the estimate.

| Input | Moduli | $W$ | $J$ |
|---|---|---|---|
| Unconditional | $d=1$ | $W_0$ | $E^{3/5}/(\log E)^{1/5}$ |
| **Z** | $d=1$ | $l$ | $E$ |
| **D** | $\log d\le c_0 E$ | $l$ | $E$ |

**Theorem 1.** In any row suppose (1), $N_W<\infty$ and

$$
 F((\log r)/R)\le0\qquad
 (r\in\mathcal P_{d,a},\quad \log r\ge c_0 E).
 \tag{3}
$$

For sufficiently small fixed $c_0>0$, the series (2) converges
absolutely, $P\exp(c E)\le M<\infty$ and

$$
 \boxed{\displaystyle
 M+f(iB)+|S_{d,a}+f(iB)|
 \ll e^{-c J}M+\frac{N_W}{R}.}
 \tag{4}
$$

All constants can depend on $\alpha,C_*$ and, when used, $\eta$.
In particular if $N_W\le P$ then $-f(iB)$ and $S_{d,a}$ both
equal $M(1+O(e^{-c' J}))$. Any fixed multiple of $P$ works here.

Under **D**, if (3) holds at all large primes with the same
cutoff and $N_l\le P$, the weights in (2) are equidistributed
over reduced classes, uniformly for $d\le\exp(c_0 E)$. More
precisely $S_{d,a}/S_{1,1}=1+O(e^{-c' E})$. This conclusion
also holds on deleting all terms below the cutoff in both sums,
since their normalized absolute contribution is
$\ll d P (1+E)^2 e^{c_0 E/2}/R$ by $\|f\|_1\le4P$.

**Theorem 2.** For all primes ($d=1$), unconditionally, (1)
and (3) with $N_{V_0}<\infty$ imply

$$
 P\exp(c E)\le -f(iB)+C N_{V_0}/R .
 \tag{5}
$$

Here we make no claim about $M$ with this smaller weight.

**Theorem 3.** Let $1\le w(t)\ll\log(2+t)$ on $[1,\infty)$
be nondecreasing. Under **Z**, the following are equivalent.

* $\liminf_{t\to\infty}w(t)/l(t)>0$.
* There are $c,C>0$ such that every test (1) with $N_w<\infty$
  and the Fourier signs at **all primes** satisfies
  $P\exp(c E)\le -f(iB)+C N_w/R$ for all large $R$.

Necessity is unconditional. If the lower limit is zero we can
even require $F(0)>0$, all the signs at $(\log n)/R$ for
integers $n\ge2$, $N_w=O_w(P)$ and $f(iB)=0$.
At the endpoint $w=l$ there are such zero-pole tests with
$N_l\ll RM$. Under **Z** this cost is optimal up to constants.

**Theorem 4.** For every $d\ge\exp(C E)$, with $C$ sufficiently
large, there is a test (1) with $F(0)>0$, both archimedean terms
positive and $f(iB)=0$, satisfying the signs at $\log 2$ and
at all primes in the class $-1\bmod d$ (frequencies divided by
$R$). In fact the signs hold at every $s/R$ with $\log 2\le s\le1$
and at every $s/R$ with $s\ge C E/2$. This is unconditional. Thus under **D** the
scale $\log d\asymp E$ in Theorem 1 is sharp in order for a
uniform result over the classes. Even with $d=1$ the initial
interval of omitted samples in (3) cannot be arbitrarily enlarged.

## 2. The edge and its positive maximum

Set $D_0=5+\tan\theta$,
$g(x)=\Re f(x+iB)$, $G=\widehat g$ and $K=\max(0,\max g)$.
The positive part of $g$ is confined to $|x|\le(D_0-2)R$.
We will use

$$
 \begin{aligned}
 K&\ge P\exp(c_1 E),\qquad \|g\|_1\ll RK,\\
 G(u)&=F(u)\cosh(Bu),\qquad
 \int_{|x|\ge D_0 R}|g(x)|w(|x|/R)\,dx\ll N_w
 \quad(w=1,l,V_0,W_0).
 \end{aligned}
 \tag{6}
$$

Here and below the weight $1$ gives a tail bound $O(P)$.
For the second line use the
[rectangle argument in SampledPoles, §3](SampledPoles.md#3-transferring-a-logarithmic-moment-to-the-edge).
The only weight property needed there is comparability on each
interval $[t-R,t+R]$ for $t\ge D_0 R$, which holds for all four
weights. In particular $g$ is integrable before using any weighted
hypothesis. Its integral is $F(0)\ge0$, giving the norm bound
by twice the integral of its positive part.

On the rectangle $|x|\le D_0R$, $|y|\le B$ the maximum principle
gives $\Re f\le K$. Outside it within the strip we have the
exterior sign. Borel–Carathéodory on $|z|\le B$ now gives
$\max_{|z|\le B/2}|f(z)|\ll K+P$.
The [disk lower bound in SectorTests, §2](SectorTests.md#2-the-lower-bounds)
at scale $R/2$ and disk radius $R/4$ uses the Fourier hypothesis
only for the moment in (1). The corresponding $E(R/2)$ is
comparable to $E(R)$ by dilation. This proves (6).

For $0<\epsilon\le1/4$ and real $x$ we have

$$
 \pi R f(x+i(B-\epsilon R))
 =\int_0^\infty G(s/R)e^{-\epsilon s-isx/R}\,ds+O(P).
 \tag{7}
$$

Indeed $G$ is bounded, so $F$ has exponential decay and Fourier
inversion extends to the open strip. For the integral on the
right the exact multiplier in place of the exponential is

$$
 \frac{e^{-\epsilon s-isx/R}+e^{-(1-\epsilon)s+isx/R}}
      {1+e^{-s}} .
$$

The difference is $O(e^{-3s/4})$, while
$|G(s/R)|\le4P e^{s/2}$. At $x=0$ the integrated difference
tends to zero as $\epsilon\downarrow0$.

## 3. A smoothed comparison with the prime measure

The arithmetic step is a uniform bound on the error in replacing
an integral at high frequencies by a sum. Put

$$
 \begin{aligned}
 d\mu(s)&=\varphi(d)\sum_{r\in\mathcal P_{d,a}}
                    \frac{\log r}{r}\,\delta_{\log r}(ds),\\
 d\nu(s)&=d\mu(s)-ds\quad(s\ge0),\\
 \chi_H(s)&=\min(1,\max(0,s/H-1)),\\
 D_H(t)&=\int_0^\infty \chi_H(s)e^{-\epsilon s-its}\,d\nu(s).
 \end{aligned}
$$

The dependence on $\epsilon$ is suppressed. All estimates are
uniform for $0<\epsilon\le1/4$. In the first row of Theorem 1
put $V=V_0$, and in the other two rows put $V=1$, so $W=V l$.
For $\lambda\ge2+\log d$ define

$$
 \Phi(\lambda)=\lambda V(e^\lambda),\qquad
 h(T)=A\{\Phi(\lambda)+(\lambda+l(T))V(T)\}.
 \tag{8}
$$

**Lemma 5.** For a sufficiently large fixed $A$, one has

$$
 \begin{aligned}
 |D_H(t)|&\ll e^{-\lambda}
       &&(|t|\le T,\ H\ge h(T)),\\
 |D_H(t)|&\ll 1+W(|t|)
       &&(H\ge h(0)).
 \end{aligned}
 \tag{9}
$$

### The shifted integral

For $\Re z>0$ put $D(z)=\int_0^\infty e^{-zs}\,d\nu(s)$.
Character orthogonality gives

$$
 D(z)=-\sum_{\xi\bmod d}\overline{\xi(a)}
            \frac{L'}{L}(1+z,\xi)-\frac1z-Q(z),
 \tag{10}
$$

where $Q$ removes the terms at $r^k$, $k\ge2$, with
$r^k\equiv a\bmod d$. These terms cost $O(d)$ absolutely
in $\Re z\ge-1/8$, since $\sum_{n\ge2}(\log n)n^{-7/4}<\infty$.
The principal pole cancels at zero.

For a sufficiently small $b>0$ the right side is analytic in a
neighborhood of the region
$-b/V(|v|)\le\Re z\le1$, $v=\Im z$, with

$$
 |D(z)|\ll d\,(\log(3d)+\ell(|v|))^3 .
 \tag{11}
$$

For $d=1$ in the first row use the classical Vinogradov–Korobov
zero-free region, for instance
[Bellotti, Theorem 1.2](https://arxiv.org/pdf/2306.10680v1#page=2)
and nonvanishing on the one-line away from the pole. In the
other rows use the indicated hypothesis. Here are details of
the growth bound. For each character use the holomorphic
function $L(s,\xi)$, multiplied by $s-1$ for the principal
character. On $\Re s\ge1/2$, $\Re s\le3$ its modulus is
polynomially bounded in $d(3+|\Im s|)$. For a nonprincipal
character use partial summation with partial sums bounded by
$d$, and for the principal character use the elementary zeta
bound from subtracting the integral from its series and the
finite Euler factors. On the disk centred at
$1+2b/V(|v|)+iv$ of radius $4b/V(|v|)$ it has no zeros,
after decreasing $b$, since $V$ is comparable at heights
within one. At the centre its modulus is $\gg V(|v|)^{-2}$
by the Euler product and the possible factor $s-1$.
Normalize the function to have value one at the centre. Apply
Borel–Carathéodory to the logarithm vanishing there and then
Cauchy's estimate. This bounds its logarithmic derivative within
radius $3b/V(|v|)$ by $O(V(|v|)\log(d(3+|v|)))$.
Further right, absolute convergence and the pole estimate
$-\zeta'/\zeta(1+u)\ll1/u$ for $0<u\le1$ suffice.
This proves (11).

The Laplace transform of $\chi_H$ is
$k_H(w)=(e^{-Hw}-e^{-2Hw})/(Hw^2)$ for $\Re w>0$.
Inversion on $\Re w=\epsilon/2$ gives

$$
 D_H(t)=\frac1{2\pi i}\int_{(\epsilon/2)}
       k_H(w)D(\epsilon+it-w)\,dw .
 \tag{12}
$$

The transform is integrable on this line and the measure
damped by $e^{-\epsilon s/2}$ has finite total variation,
justifying the interchange. Move the line to the curve

$$
 w=\epsilon+b/V(|t-v|)+iv,\qquad -\infty<v<\infty .
$$

Its speed is bounded on both sides of $v=t$. The horizontal
segments at infinity disappear by (11) and the quadratic
denominator in $k_H$. On the new curve the integrand including
the length element is bounded by a constant times

$$
 d\,\frac{(\log(3d)+\ell(|t-v|))^5}{1+v^2}
       e^{-b H/V(|t-v|)}\,dv .
 \tag{13}
$$

Here we used $H\ge1$ and the lower bound for $\Re w$ when
$|v|\le1$.

Suppose $|t|\le T$. For $|v|>e^{6\lambda}(e^e+T)$
drop the exponential and use
$(\log(3d)+\ell(|t-v|))^5\ll |v|^{1/2}$. This costs
$O(e^{-2\lambda})$. On the remaining interval,
$\ell(|t-v|)\ll\lambda+\ell(T)$ and

$$
 V(|t-v|)\ll V(e^\lambda)+V(T).
$$

If $\ell(T)\le\lambda$, then $H\ge A\Phi(\lambda)$ suffices
to make $bH/V(|t-v|)\ge C\lambda$. Otherwise
$H\ge A(\lambda+l(T))V(T)$ makes the same quotient at least
$C(\lambda+l(T))$. Here $C$ can be taken arbitrarily large
by increasing $A$. This absorbs the polynomial in (13) and
$d\le e^\lambda$ and leaves $O(e^{-\lambda})$ after integration.
This proves the first line of (9).

### Positivity removes the modulus from the tail bound

For the second line one needs only the first line with
$\lambda_0=2+\log d$. In fact, for the original $\lambda$,
if $h(0)\le H<U=h(|t|)$, then $\chi_H-\chi_U\ge0$ and

$$
 \begin{aligned}
 |D_H(t)-D_U(t)|
 &\le \int_0^\infty(\chi_H-\chi_U)e^{-\epsilon s}(d\mu+ds)\\
 &\le |D_H(0)|+|D_U(0)|+3(U-H).
 \end{aligned}
 \tag{14}
$$

Indeed $\int_0^\infty(1-\chi_H)\,ds=3H/2$.
In the fixed half-plane rows $U-H\le A(l(|t|)-l(0))$.
In the unconditional row apply the argument with $\lambda_0=2$
and the corresponding smaller thresholds, for which
$U\ll 1+W_0(|t|)$. If $H\ge U$ the first line already
suffices. This proves the lemma.

## 4. Recovering the strip

Write $X=|x|/R$ and use the cutoff
$H_X=h(2X+2D_0)$. First take $\lambda\ge2+\log d$ with
$H_0\ge c_0 E$. Set

$$
 \mathcal E=e^{-\lambda} RK+e^{C_2\Phi(\lambda)}P+N_W .
$$

All bounds below hold with a sufficiently large fixed $C_2$,
independent of $x,\lambda,d,\epsilon,R,f$. We claim

$$
 \pi R f(x+i(B-\epsilon R))
   =\int_0^\infty \chi_{H_X}(s)G(s/R)
                e^{-\epsilon s-isx/R}\,d\mu(s)+O(\mathcal E).
 \tag{15}
$$

To see the role of the evaluation point in the cutoff,
consider the high part in (7). Replacing $ds$ by $d\mu$
changes it by

$$
 \int_{\mathbb R}g(y) D_{H_X}((x+y)/R)\,dy .
$$

For fixed $\epsilon>0$ Fubini applies by (6). For
$|y|/R\le X+2D_0$ use the first line of (9), at cost
$O(e^{-\lambda}RK)$. Otherwise $|x+y|/R\le2|y|/R$,
so the second line and (6) give $O(N_W)$.

For the low part in (7), when $X\le e^\lambda$ we have
$H_X\ll\Phi(\lambda)$. Integrating $4P e^{s/2}$ up to
$2H_X$ suffices. When $X>e^\lambda$ use instead

$$
 \left|\int_0^\infty (1-\chi_{H_X}(s))
      e^{-\epsilon s-its}\,ds\right|\ll\min(H_X,1/|t|),
 \tag{16}
$$

by monotonicity and integration by parts, taking the first
entry at zero. Increase the lower bound on $\lambda$ by a
fixed constant if needed so that $e^\lambda>2D_0$.
Integrate against $|g(y)|$ at $t=(x+y)/R$. For
$|y|\le |x|/2$ this costs $O(e^{-\lambda} RK)$.
For the rest use

$$
 H_X\ll e^{C\lambda}+W(|y|/R).
 \tag{17}
$$

Indeed $V(2X+2D_0)\ll V(|y|/R)$, and
$\lambda V(u)\le W(u)$ if $l(u)\ge\lambda$. If $l(u)<\lambda$,
then $\ell(u)<e^\lambda$ and $\lambda V(u)\ll e^{C\lambda}$.
Now (6) proves (15). In particular the argument controls
points arbitrarily far along the edge.

### The pole bounds every high sum

Since $\chi_{H_X}\le\chi_{H_0}$, the modulus of the prime
integral in (15) is at most

$$
 T_\epsilon=-\int_0^\infty \chi_{H_0}(s)G(s/R)e^{-\epsilon s}\,d\mu(s)
           =-\pi R f(i(B-\epsilon R))+O(\mathcal E)
 \tag{18}
$$

by (3) and (15) at zero. Monotone convergence as
$\epsilon\downarrow0$ and continuity at the pole give a finite
limit $T_0$. Restoring the finitely many low terms in (2) costs

$$
 |T_0-\pi R S_{d,a}|
 \ll d P e^{H_0}(1+H_0)^2\ll e^{C_2\Phi(\lambda)}P,
$$

after increasing $C_2$. We used the crude sum over all
integers up to $e^{2H_0}$. This proves absolute convergence.

The two lines at heights $\pm(B-\epsilon R)$ bound the
modulus throughout the strip between them. Indeed inversion
bounds $f$ there for each fixed $\epsilon>0$, so the bounded
strip maximum principle applies. Letting $\epsilon\downarrow0$
in (15) and (18) proves $M<\infty$ and

$$
 M+f(iB)+|S_{d,a}+f(iB)|\ll \mathcal E/R .
$$

Finally take $\lambda=\delta J$ for sufficiently small fixed
$\delta>0$. Then $\Phi(\lambda)\asymp_\delta E$, with
$C_2\Phi(\lambda)\le c_1 E/2$ for small enough $\delta$.
Choose $c_0$ last so that $H_0\ge c_0 E$ and
$\lambda\ge2+\log d$ in the indicated ranges.
By (6), $K\le M$ absorbs the $P$ term into the exponential
error. This proves Theorem 1.

## 5. A smaller unconditional weight for the pole

We now use only $d=1$. For $|t|\ge1$ we claim

$$
 -\Re\frac{\zeta'}{\zeta}(1+\epsilon+it)\ll V_0(|t|).
 \tag{19}
$$

This classical type of estimate is recorded here to distinguish
the sign needed from a bound on the absolute value. Let
$T=|t|$ be large and $r=(\log\log T/\log T)^{2/3}$.
For $\epsilon\ge r$ use absolute convergence with the real
logarithmic derivative at $1+\epsilon$. Otherwise take the disk
of radius $4r$ centred at $s_0=1+2r+it$. At the centre
$|\zeta(s_0)|\gg r$. Throughout the disk
$\log|\zeta|\ll\log\log T$ by the
[Vinogradov–Korobov growth estimate, Bellotti, Theorem 1.1](https://arxiv.org/pdf/2306.10680v1#page=2)
to the left of one and the bound $\ll\log T$ for the modulus
to its right. The latter follows by cutting the series with
its integral correction at $\lceil T\rceil$.

Within radius $2r$ one has, away from zeros,

$$
 \frac{\zeta'}{\zeta}(s)=
 \sum_{|\rho-s_0|\le3r}\frac1{s-\rho}
      +O((\log\log T)/r).
 \tag{20}
$$

For completeness scale the disk to the unit disk, normalize
the central value to one, and divide out the Blaschke factors
of the zeros within scaled radius $3/4$. Jensen's formula gives
$O(\log\log T)$ such zeros with multiplicity. The quotient still
has the same boundary modulus and has central modulus at least
one. Apply Borel–Carathéodory to a logarithm of the normalized
quotient inside radius $3/4$, then Cauchy's estimate up to
radius $1/2$. Each Blaschke logarithmic derivative contributes
its simple fraction and a bounded error in scaled coordinates.
Rescaling gives (20). At $s=1+\epsilon+it$ the real parts of
all displayed fractions are nonnegative, and
$(\log\log T)/r=V_0(T)(1+o(1))$. This proves (19), using
nonvanishing on the one-line for the remaining compact range.

Take $\lambda=\delta E^{3/5}/(\log E)^{1/5}$ and $H=H_0$
from §4. By (10), (19) and the elementary bound on the low
part of $\mu+ds$ we have for $|t|\ge1$

$$
 \Re D_H(t)\ll V_0(|t|)+(1+H)^2 .
 \tag{21}
$$

In (10) the real part of $-1/(\epsilon+it)$ is nonpositive.
Let $x_0$ satisfy $g(x_0)=K$, so $|x_0|\le(D_0-2)R$.
Integrate $\chi_H(s)G(s/R)e^{-\epsilon s}(1+\cos(sx_0/R))$
against $ds$. The integral against $d\mu$ is nonpositive.
Subtracting the discrepancy gives the upper bound

$$
 -\int_{\mathbb R}g(y)\Re\left(
 D_H(y/R)+\tfrac12D_H((y+x_0)/R)+\tfrac12D_H((y-x_0)/R)
 \right)\,dy .
$$

For $|y|\le D_0 R$ the first line of (9) bounds this part by
$O(e^{-\lambda} RK)$. On the rest, $-g(y)\ge0$ and all three
arguments have absolute value at least one and at most
$2|y|/R$. Thus (21) and (6) cost
$O(N_{V_0}+(1+H)^2 P)$. Restoring the low part against $ds$
costs $O(e^H P)$. By evenness and Poisson kernel inversion the
full integral tends to $\pi R(f(iB)+K)$ as
$\epsilon\downarrow0$. Consequently

$$
 f(iB)+K\ll e^{-\lambda}K+(N_{V_0}+e^{2H}P)/R .
$$

Choosing $\delta$ small, then $c_0$ small, and using (6)
gives (5). The one-sided estimate works here because the
three coefficients are positive and the spatial tail has fixed
sign.

## 6. The endpoint and irregular weights

If $w\gg l$ eventually, then $N_l\ll_w P+N_w$.
Equations (4) and (6) imply sufficiency in Theorem 3 under
**Z**.

For the converse use the
[translated kernels of SampledPoles, §5](SampledPoles.md#5-a-perturbation-invisible-to-the-sign-constraints).
We recall the quantitative details needed here. Start with
the strict test $f_0$ of
[SectorTests, Proposition 2](SectorTests.md#1-growth-on-a-disk-and-at-the-pole),
write $P_0=P(f_0)$, and set $b=-f_0(iB)>0$. It has positive
archimedean terms and $N_{\log(1+t)}(f_0)\ll P_0/R^2$ by
[SampledPoles, (9)](SampledPoles.md#2-what-the-archimedean-term-controls).
For fixed $R$ and all sufficiently large $U$ one can take

$$
 f=f_0+c_U(T_U-T_U(\,\cdot-X)-T_U(\,\cdot+X)),\qquad
 1\le X\le 6^{\lfloor e^{RU}\rfloor},\qquad c_U\to b,
 \tag{22}
$$

with $F(0)>0$, all integer sample signs, the exterior sign,
$f(iB)=0$ and $P\to P_0$. The kernel has nonnegative real
part throughout the strip, and on the real line

$$
 \int T_U=C_K/U,\qquad
 0\le T_U(x)\ll_{j,R}U^{-1}(1+|x|)^{-j}
 \qquad(j\ge1),
$$

where the mass constant $C_K$ is independent of $R$. The
transform of the perturbation is nonpositive at all samples
because the translation makes their cosines at least $1/2$
up to the bandwidth $U$.

Choose $T\to\infty$ along a sequence with $w(T)/l(T)\to0$,
and $U=(\log\log T)/(2R)$ for each fixed $R$. Then
$\log X\le(\log 6)\sqrt{\log T}$, so $X\le RT/2$ eventually.
For $R\le|x|\le RT$ the weighted perturbation costs at most
$3c_U C_K w(T)/U=o_R(1)$. Outside this range at $|x|>RT$ use
$j=3$ and the logarithmic majorant for $w$. This costs
$o_R(1)$ as well, since both translates are at distance
at least $|x|/2$. Thus $N_w(f)\ll_w P$ by taking $T$ large
for each $R$, contradicting the proposed bound. This argument
needs small ratios only along a subsequence.

For $w=l$ the same estimates give $N_l(f)\ll P_0+Rb$,
with an absolute kernel constant, by taking $T$ sufficiently
large for each $R$.
For fixed $R$, continuity gives some $x_*\ne0$ with
$|x_*|\le R$ and $\Re f_0(x_*+iB)<-b/2$. There the central
kernel is $o_R(1)$ in real part by (19) of SampledPoles.
The negative translates can only help. Hence $M\ge b/3$ for large $U$. Also $P_0\ll b$
by (5) applied to $f_0$. This proves $N_l\ll RM$,
and (4) gives the reverse inequality under **Z**.

## 7. A gap that hides the pole

Use the same $f_0$ and $b$ as in §6. The construction gives
$b\le e^{C_3 E}$, both archimedean terms $\gg R^{-2}$, and,
for some fixed $A_1,C_4>0$, throughout the exterior in (1),

$$
 \Re f_0(x+iy)\le -e^{-C_4 E/R^p}(1+|x|)^{-A_1}.
 \tag{23}
$$

For the uniform margin see the
[lower construction in SampledPoles, §7](SampledPoles.md#the-lower-bound-on-the-enlargement),
which uses the leading algebraic term of the sector construction.

Write $S(z)=\sin(z)/z$ with the removable value at zero, take
$m=\lceil C_5 E\rceil$ and put

$$
 h(z)=\frac{\cos(3mz/R)}{\cosh(3m/2)}
     \left(\frac{S(z/R)}{S(i/2)}\right)^{2m},
 \qquad f=f_0+b h.
 \tag{24}
$$

Here $C_5$ is a sufficiently large fixed constant.
Then $h(iB)=1$. Since $S(z)$ is the average of $e^{itz}$
over $-1\le t\le1$, the Fourier support of $h$ lies in

$$
 [-5m/R,-m/R]\ \cup\ [m/R,5m/R].
 \tag{25}
$$

Consequently $F(0)$ and the sample at $(\log 2)/R$ are
unchanged. For real $x$ we have $|S(x/R)|\le\min(1,R/|x|)$,
so $\|h\|_1\ll R e^{-3m/2}$. The change in either archimedean
term is $O(bR e^{-3m/2})$, since only $t\ge m$ contributes
in the integral with exponentially decreasing kernel. Both
terms remain positive.

We check the whole exterior, including the sloping boundary.
For $u=x/R$, $v=y/R$, $|v|\le1/2$ we have

$$
 |S(u+iv)|/S(i/2)\le1,\qquad
 |S(u+iv)|/S(i/2)\ll (1+|u|)^{-1}.
$$

The first follows by the integral representation, with strict
inequality for $u\ne0$, and the second by boundedness of the
sine in this strip. For $|v|\le1/4$ the cosine ratio in (24)
is at most $2e^{-3m/4}$ in modulus. When $1/4\le |v|\le1/2$,
the exterior requires $|u|\ge(\tan\theta)/4$. By strictness,
compactness and the decay just proved, the sinc ratio there
is bounded by some $\rho_\alpha<1$. Reserving any fixed
integer $j>A_1$ of the sinc factors for decay gives on the
whole exterior

$$
 |h(x+iy)|\ll_{j,\alpha} R^j e^{-c_\alpha m}(1+|x|)^{-j}.
$$

Choosing $C_5$ large makes $b|h|$ smaller than the margin
in (23). This proves (1). It also gives $N_l(f)\ll P/R^2$
by the positive archimedean terms and the tail estimate used
in §6. Now take $C$ so large that $5m< C E/2$.
Every prime in the indicated class is at least $d-1$, so all
the required samples miss the support in (25). This proves
Theorem 4.

## 8. Comparisons

[SampledPoles](SampledPoles.md) obtains a logarithmic weight
from exponentially small gaps. Its dyadic example prevents a
general improvement based on that mesh assumption alone.
Here an arithmetic comparison after a moving cutoff controls
the high frequencies, while a spatial estimate controls the
discarded frequencies even very far from the origin.

[Carneiro, Milinovich, Quesada-Herrera and Ramos](https://arxiv.org/abs/2404.08380)
use Fourier optimization under GRH to bound the least prime
in a progression. Our question is how many classes can be
omitted from the Fourier sign test and for what moduli.
[Aryan](https://arxiv.org/abs/2610.12853) studies a smooth
truncation of the logarithmic derivative through a zero-side
identity. In (12) we need a uniform estimate for the difference
between a prime measure and Lebesgue measure after a lower
cutoff. [Yang](https://arxiv.org/abs/2311.16371) gives omega
results on the one-line and recalls Littlewood's bound under RH.
The necessity in §6 comes from simultaneous translations, with
no large-value hypothesis on the logarithmic derivative.

See the [verification record](PrimeMomentsVerification.md)
for source checks, proof scope and reproducible tests.
