# Sampling Fourier signs at primes and the cost of the pole

The explicit formula for a Dedekind zeta function uses Fourier
values only at zero and at scaled logarithms of prime powers.
A sign on that discrete set looks much weaker than a sign on a
half-line. Does it still force the same large negative contribution
from the poles?

For the sector tests considered here, **yes if one archimedean
term is nonnegative**. The absolute value at the pole then asymptotically
attains the supremum of the modulus on the full closed strip.
Signs just at the primes suffice. If both archimedean conditions
are dropped, we can set the pole value to zero even with signs at
the logarithms of **all integers**. We can do this by an arbitrarily
small perturbation on the real axis. We also determine the
logarithmic scale of the extra strip width that prevents this
phenomenon in the absence of archimedean conditions.

## 1. Tests and statements

Fix $0<\alpha<1$, put $\theta=\pi\alpha/2$, $p=1/\alpha$,
$q=1/(1-\alpha)$ and let $R$ be large. Write

$$
 B=R/2,\qquad
 L(R)=1+\log\left(1+\int_1^R x^{2-q}\,dx\right),\qquad
 E(R)=R^p L(R).
$$

Take a nonzero real even entire function $f$ in $L^1(\mathbb R)$.
Here “real” refers to the real axis. Put

$$
 \begin{aligned}
 F(u)&=\int_{\mathbb R} f(x)e^{-iux}\,dx,\qquad
 P=\max_{[-2,2]}|f|,\qquad M=\sup_{|\Im z|\le B}|f(z)|,\\
 N&=\int_{|x|\ge R}|f(x)|\log(1+|x|/R)\,dx .
 \end{aligned}
$$

Our basic conditions are

$$
 \begin{aligned}
 \Re f(x+iy)&\le0 && (|y|\le B,\quad
         |x|\ge\max(1,|y|\tan\theta)),\\
 F(0)&\ge0,\qquad F(v/R)\le0 &&(v\in\Lambda),
 \end{aligned}
 \tag{1}
$$

where $\Lambda\subset(0,\infty)$ is locally finite with
$\log 2\in\Lambda$ and $\inf\Lambda=\log 2$. We will use the
following assumption on the gaps, with fixed $a,C,s_*>0$,

$$
 \operatorname{dist}(s,\Lambda)\le C e^{-as}\qquad(s\ge s_*).
 \tag{2}
$$

For $\Lambda=\{\log l:l\text{ prime}\}$, (2) follows by taking
$x=e^s$ in the
[Baker–Harman–Pintz prime interval theorem](https://api.zbmath.org/v1/document/1696343).
A prime in $[x-x^{0.525},x]$ gives a log gap at most
$2e^{-0.475s}$ for large $s$. Any fixed exponent below one
in that interval theorem suffices. All implied constants below
may depend on $\alpha$ and the gap parameters.

For $\mu=0,1$ put $b_\mu=(1/2+\mu)/2$ and

$$
 \begin{aligned}
 A_\mu&=(\psi(b_\mu)-\log\pi)F(0)\\
 &\quad+\int_0^\infty
 \frac{2e^{-(1/2+\mu)t}}{1-e^{-2t}}
        (F(0)-F(t/R))\,dt .
 \end{aligned}
 \tag{3}
$$

Here $\psi$ is the digamma function. We allow $A_\mu=-\infty$.
These are the two archimedean terms of the
[explicit formula with the test $f(Rt)$](SectorTests.md#5-applying-the-tests-to-number-fields).
Write $A_\mu^-=\max(0,-A_\mu)$.

**Theorem 1.** Assume (1), (2) and $N<\infty$. Then $M<\infty$
and for every $H\ge s_*$,

$$
 (1-C_1 e^{-aH})M\le -f(iB)+\frac{C_2}{R}(e^{H/2}P+N).
 \tag{4}
$$

For either $\mu$ one has $N\ll P/R^2+A_\mu^-$. If $A_0\ge0$
or $A_1\ge0$, there is a $c>0$ such that

$$
 0\le 1+\frac{f(iB)}M\ll e^{-c E(R)},\qquad
 \log\frac{-f(iB)}P\gg E(R).
 \tag{5}
$$

In fact for tests in (1) with $A_0,A_1,F(0)>0$,

$$
 \inf_f \log\frac{-f(iB)}{\min(F(0),A_0,A_1)}\asymp E(R).
 \tag{6}
$$

Thus even the discrete optimization problem has the transition
at $q=3$. The same lower bound in (5) holds if a fixed convex
combination of the two $A_\mu$ is nonnegative, since then at least
one is nonnegative. The estimates concern the pole term before
using any gain from the *sizes* of the nonpositive prime samples.

**Theorem 2.** Fix $R$ sufficiently large. For **any** locally
finite $\Lambda$ as in (1), there are tests satisfying (1) with
$F(0)>0$, $N<\infty$ and $f(iB)=0$. More generally, $f(iB)$
can be prescribed arbitrarily in $\mathbb R$. These tests decay
as $O_{f,T}((1+|x|)^{-1-\nu})$ on every fixed strip $|y|\le T$
for some $\nu>0$, and $F$ decays faster than any exponential.
For each prescribed strictly negative pole value sufficiently
close to zero the tests can also satisfy the inner sign

$$
 \Re f(x+iy)<0\qquad
 \left(|y|\le B,\quad
 |x|\le \frac{c_0}{L(R)(1+|y|)^{p-1}}\right).
 \tag{7}
$$

The construction starts at the same fixed test $f_0$ for all
prescribed values. The perturbation can be arbitrarily small in
$L^1(\mathbb R)$, uniformly on the real line and locally uniformly
in the open strip $|\Im z|<B$. In particular it leaves the
positive conductor coefficient arbitrarily close to its old value.
Under (2), taking $H$ a sufficiently large constant in (4) shows
why zero pole cost is possible only at a large loss elsewhere,

$$
 f(iB)=0\quad\Longrightarrow\quad
 A_\mu^-\gg R M\quad(\mu=0,1).
 \tag{8}
$$

## 2. What the archimedean term controls

By (1), $f$ is nonpositive outside $[-1,1]$ and $\|f\|_1\le4P$.
For real $t$,

$$
 F(0)-F(t/R)=\int_{\mathbb R} f(x)(1-\cos(tx/R))\,dx
                  \le C P t^2/R^2.
$$

Taking $t=\log 2$ gives $F(0)\ll P/R^2$. Write $J_\mu(t)$ for
the kernel in (3). The positive part of the double integral costs
$O(P/R^2)$ since $\int_0^\infty t^2 J_\mu(t)\,dt<\infty$.
For the negative part use Tonelli's theorem and
$J_\mu(t)\ge e^{-2t}/t$. The identity

$$
 \int_0^\infty e^{-2t}\frac{1-\cos(vt)}{t}\,dt
    =\tfrac12\log(1+v^2/4)
$$

follows by differentiating in $v$. For $|v|\ge1$ this is
$\gg\log(1+|v|)$. Hence

$$
 A_\mu\le C P/R^2-cN .
 \tag{9}
$$

In the other direction the kernel integrated against $1-\cos(vt)$
is $O(1+\log(1+|v|))$ by splitting at $1/(1+|v|)$ and at one.
Thus $N<\infty$ gives finite archimedean integrals.

We also need a bound for the modulus in the strip without any
further assumptions. Taking $t=\log 2$ above gives
$\int_1^R x^2 |f(x)|\,dx\ll P$ since
$1-\cos((\log 2)x/R)\asymp x^2/R^2$ on $[0,R]$.
The [disk lower bound](SectorTests.md#2-the-lower-bounds) at
radius $B$ for $m=1$ uses the Fourier condition only for this
moment estimate. It gives

$$
 M\ge\max_{|z|\le B}|f(z)|\ge P\exp(c_1 E(R)).
 \tag{10}
$$

## 3. Transferring a logarithmic moment to the edge

The central issue is to control the Fourier transform on the
edge $y=B$. We do not assume any decay there. Write
$g_y(x)=\Re f(x+iy)$, $g=g_B$ and fix
$D=5+\tan\theta$. We claim, uniformly for $|y|\le B$,

$$
 \int_{|x|\ge DR} |g_y(x)|\log(1+|x|/R)\,dx\ll N .
 \tag{11}
$$

Take $t\ge (D-1)R$ and use the harmonic function
$u(x,y)=-g_y(x)\ge0$ on $|x-t|\le R$, $|y|\le B$.
Let $k=\pi/(2R)$ and form

$$
 m(y)=\int_{t-R}^{t+R}\cos(k(x-t))u(x,y)\,dx.
$$

Two integrations by parts give
$m''(y)-k^2 m(y)=-k(u(t-R,y)+u(t+R,y))\le0$.
Since $m'(0)=0$, variation of constants gives
$m(y)\le m(0)\cosh(ky)$, first for $y\ge0$ and then by evenness.
In particular the integral of $|g_y|$ over $|x-t|\le R/2$ is
at most a constant times the integral of $|f|$ over $|x-t|\le R$.
Take $t=(D+j)R$ for integers $j\ge0$. The enlarged intervals
overlap at most three times, lie in $x\ge R$ and the weight is
comparable throughout each interval. Reflection proves (11).
The same argument without the weight bounds the unweighted tails
and gives a uniform $L^1$ bound on $g_y$ for each fixed $f,R$.

Consequently for all real $u$,

$$
 \widehat g_y(u)=F(u)\cosh(yu).
 \tag{12}
$$

For rigor, take an even smooth cutoff $\chi(x/T)$ equal to
one on $[-T,T]$ and zero outside $[-2T,2T]$. Integrate
$g_y(x)e^{-iux}$ against the cutoff. Its second derivative in $y$
equals $u^2$ times the integral up to an error
$O_{f,R}(|u|/T+1/T^2)$ by harmonicity and integration by parts.
The first derivative at zero vanishes. Solving this scalar equation
for fixed $u$ and letting $T\to\infty$ proves (12), including at
the endpoints. The case $u=0$ follows with the linear Green kernel.

## 4. From exponentially close samples to the pole

Put $G=\widehat g$ and $M_0=\max_{|x|\le DR}|g(x)|$, which is
finite by continuity. For $0\le u\le H/R$ use
$|G(u)|\le4P e^{Ru/2}$ from (12). For $u\ge H/R$ there is
$v\in\Lambda$ with $|u-v/R|\le C e^{-aRu}/R$.
Since $G(v/R)\le0$, Fourier subtraction gives

$$
 G(u)^+\le
 \int_{\mathbb R}|g(x)|\min(2,C |x|e^{-aRu}/R)\,dx .
 \tag{13}
$$

Inside $|x|\le DR$ integrate the second entry of the minimum.
The bound $\int_{-DR}^{DR}|x g(x)|\,dx\le D^2 R^2 M_0$
then gives $O(e^{-aH} M_0)$ after integration in $u$.
Outside use

$$
 \int_0^\infty \min(2,C |x|e^{-aRu}/R)\,du
 \ll R^{-1}\log(1+|x|/R)
$$

by splitting where the two entries agree if that point is
positive. Thus (11) gives

$$
 \int_0^\infty G(u)^+\,du
 \ll e^{-aH}M_0+R^{-1}(e^{H/2}P+N).
 \tag{14}
$$

We have not assumed absolute Fourier inversion on the edge.
Insert the factor $e^{-\lambda u^2}$, $\lambda>0$. Since
$g\in L^1$ is continuous and even, Gaussian inversion gives

$$
 \lim_{\lambda\downarrow0}\int_0^\infty
     G(u)e^{-\lambda u^2}\,du=\pi g(0)=\pi f(iB).
$$

By (14) and monotone convergence the negative part also has
finite integral. Now $G\in L^1$ and
$|F(u)\cos(uz)|\le |G(u)|$ throughout $|\Im z|\le B$.
Fourier inversion on the real line, analytic continuation in
the open strip and continuity up to its boundary give

$$
 M\le \frac1\pi\int_0^\infty |G(u)|\,du
    =-f(iB)+\frac2\pi\int_0^\infty G(u)^+\,du.
 \tag{15}
$$

This proves finiteness and, using $M_0\le M$, proves (4).
With one nonnegative $A_\mu$, combine (9), (10) and (4)
at $H=c_1 E(R)$ to get (5). For (6), (9) and the bound for
$F(0)$ give the lower bound. The tests of
[Proposition 2 of the sector paper](SectorTests.md#1-growth-on-a-disk-and-at-the-pole)
give the upper bound since their Fourier sign holds on the
whole half-line. Equation (8) follows from (4), (9) and (10).

## 5. A perturbation invisible to the sign constraints

We prove Theorem 2 with $R$ fixed. Start with the test $f_0$
from the construction just cited, using $m=1$. In addition
to (7) with a fixed strictly negative upper bound, its real
part satisfies the following strict exterior estimate for
some $A>1$ and $c_R>0$,

$$
 \Re f_0(x+iy)\le -c_R (1+|x|)^{-A}
 \qquad (|y|\le B,\quad |x|\ge\max(1,|y|\tan\theta)).
 \tag{16}
$$

Indeed in [the proof of the sector sign](SectorTests.md#4-the-sector-boundary)
the algebraic main term in (18) dominates the exponentially
small rays by a factor of at least two upon increasing the
fixed dilation. In the indicated sector $|x+iy|\ll_\alpha |x|$.

### A strip kernel

Choose a nonzero even nonnegative smooth bump $b$ supported in
$[-1/2,1/2]$ and let $K$ be the square of its inverse Fourier
transform, normalized by $K(0)=1$. Then $K$ is Schwartz,
$0\le K\le1$ on the real line and $\widehat K$ is nonnegative,
smooth and supported in $[-1,1]$. For $U\ge1$ define the real
even entire function

$$
 T_U(z)=\frac1{2\pi U}\int_{-U}^U
       \frac{\widehat K(u/U)}{\cosh(Bu)} e^{iuz}\,du .
 \tag{17}
$$

It is rapidly decreasing in $x$ on each fixed horizontal strip
for fixed $U$. Its real part on both edges is $K(Ux)$. The
maximum principle on expanding rectangles gives
$0\le\Re T_U\le1$ in the strip. For every $\tau>0$ we have

$$
 \sup_{|\Im z|\le B-\tau}|T_U(z)|\ll_\tau U^{-1},\qquad
 \int_{\mathbb R} T_U(x)\,dx=\widehat K(0)/U.
 \tag{18}
$$

We also need, for each integer $j\ge1$,

$$
 |\Re T_U(x+iy)|\ll_{j,B} U^{-1}|x|^{-j}
 \qquad (x\ne0,\ |y|\le B).
 \tag{19}
$$

In the Fourier integral for this real part the multiplier is
$\widehat K(u/U)\cosh(yu)/\cosh(Bu)$ before division by $U$.
Every positive-order derivative of the ratio has bounded
$L^1$ norm uniformly for $|y|\le B$. On $u\ge0$ write it as

$$
 \frac{e^{-(B-|y|)u}+e^{-(B+|y|)u}}{1+e^{-2Bu}} .
$$

An order $l\ge1$ derivative of $e^{-tu}$ costs $t^{l-1}$ in
$L^1$ for $t>0$ and zero for $t=0$. Positive-order derivatives
of the reciprocal denominator decay exponentially. The term
with all $j$ derivatives on the bump costs $O_j(U^{1-j})$.
Integration by parts proves (19). At $y=0$ the same argument
and (18) give $T_U(x)\ll_{j,B} U^{-1}(1+|x|)^{-j}$.

### Simultaneous translation

Choose $X\ge1$ such that

$$
 \cos(vX/R)\ge 1/2
 \quad(v\in\Lambda,\ v\le RU).
 \tag{20}
$$

This is a finite condition. Partition the unit cube of dimension
$n_U=\#(\Lambda\cap(0,RU])$ into $6^{n_U}$ equal boxes
of side $1/6$ and take two of the $6^{n_U}+1$ vectors of
fractional parts of $k v/(2\pi R)$, $0\le k\le6^{n_U}$,
in the same box. The positive difference of indices works and
satisfies $X\le 6^{n_U}$.

Put

$$
 V(z)=T_U(z)-T_U(z-X)-T_U(z+X).
$$

Its Fourier transform on the real line is

$$
 \widehat V(u)=\frac{\widehat K(u/U)}{U\cosh(Bu)}
                   (1-2\cos(Xu)).
 \tag{21}
$$

Thus $\widehat V(v/R)\le0$ at **every** sample, including
those above the support. Also
$V(iB)=1-2K(UX)=1+o(1)$ uniformly for $X\ge1$.
For a target $b_*>f_0(iB)$ take

$$
 f=f_0+c_U V,\qquad c_U=\frac{b_*-f_0(iB)}{1-2K(UX)}>0
$$

for all large $U$. This has the exact pole value $b_*$ and
keeps $F(0)>0$ since the change is $-c_U\widehat K(0)/U$.
The negative translates can only help the exterior sign.
Use (19) with $j>A$ to absorb the central summand in (16).
Convergence on the real line in both norms and on compact
subsets of the open strip follows from (18). The strip and
frequency decay follow from those of the original test and
the smooth compactly supported Fourier perturbation.

For $b_*<0$ in this range, (7) also survives. In sufficiently
small neighborhoods of $\pm iB$, continuity of $f_0$ and
$\Re V\le1$ give a strictly negative upper bound because
$c_U\to b_*-f_0(iB)$. Elsewhere in the inner region either
$|x|$ is bounded away from zero or $|y|\le B-\tau$ for
some fixed $\tau>0$. Apply (19) or (18), discarding the two
nonpositive translates.

For $b_*\le f_0(iB)$ use
$f=f_0-(f_0(iB)-b_*)T_U$ instead. Its Fourier perturbation
is nonpositive everywhere and its real part is nonpositive
throughout the strip. This completes the proof.

## 6. How much tail control is lost?

Here are two quantitative versions of the counterexample. Write

$$
 \|h\|_w=\int_{\mathbb R}|h(x)| w(|x|)\,dx
$$

for a nonnegative nondecreasing weight $w$. For fixed $R$ and
fixed target in Theorem 2 we can require $\|f-f_0\|_w\to0$ as
$U\to\infty$ in either of the following situations.

* For $\Lambda\subset\{\log n:n\ge2\}$ this works for every
  $w(t)=o(\log\log t)$ as $t\to\infty$.
* There is a set satisfying (2) for which this works for every
  $w(t)=o(\log t)$. Thus a smaller weight cannot replace the
  logarithmic weight in (4) for general sets with exponentially
  small gaps.

For the first assertion we have $n_U\le e^{RU}$, so the choice
in (20) gives $\log\log(e^e+X)\ll 1+RU$. In the second assertion
take $\log 2$ together with

$$
 \{j+k 2^{-j}: j\ge1,\quad k=0,\ldots,2^j-1\}.
$$

This satisfies (2) with $a=\log 2$. Set $J=\lceil RU\rceil$.
All grid phases are exact multiples of $2\pi$ at
$X=2\pi R\,2^J l$ for integral $l$. One of $1\le l\le6$
handles the remaining sample $\log 2$ by the same pigeonhole
argument. Thus $\log(2+X)\ll 1+RU+\log R$.

In either case let $W_0$ be $\log\log(e^e+t)$ or $\log(2+t)$,
respectively. The real-line bound after (19) gives

$$
 \int_{\mathbb R}T_U(x-X)W_0(|x|)\,dx
 \ll_R U^{-1}(1+W_0(X))\ll_R1
$$

by $W_0(|x|)\ll W_0(X)+W_0(|x-X|)$. For each $\epsilon>0$,
$w\le C_\epsilon+\epsilon W_0$. Use (18) and take first
$U\to\infty$, then $\epsilon\downarrow0$. The same bounds
hold for the other two translates. This proves the convergence. To see the obstruction to replacing
the weight in (4), take $b_*=0$ and then $U$ large for each $R$.
For the grid the weighted norm of $f_0$ is $O(P_0\log(2+R))$ by
(9) and $\|f_0\|_1\le4P_0$, where $P_0=\max_{[-2,2]}|f_0|$.
Here $P\to P_0$ for fixed $R$, so (10) rules out (4) with this
smaller weight even for fixed sufficiently large $H$.
We do not determine the weakest weight for the logarithms of
primes.

## 7. How far can the sign extend past the poles?

There is a second way to restore the lower bound, even with no
archimedean or moment constraint. Suppose (2) holds. Let $\Delta_R$
be the supremum of $0<\delta\le1$ for which (1) is possible with
$F(0)>0$, $f(iB)=0$ and the exterior sign extended to
$|y|\le B+\delta$ with the same cutoff $\max(1,|y|\tan\theta)$.

**Theorem 3.** For large $R$ we have

$$
 \log(1/\Delta_R)\asymp E(R).
 \tag{22}
$$

In particular a fixed enlargement of the strip rules out the
perturbation. The proof gives (5) without any hypothesis on the
$A_\mu$ if the enlargement is at least $\exp(-c_2 E(R))$ for a
sufficiently small $c_2>0$.

### The upper bound on the enlargement

Under the extended sign the unweighted argument in §3, with
$|y|\le B+\delta$, gives

$$
 \int_{|x|\ge DR}|g_y(x)|\,dx\ll P .
$$

The rectangles still lie in the sign region for large $R$ and
$\cosh(k(B+\delta))$ stays bounded. Take a smooth cutoff
$\chi(x/R)$ zero for $|x|\le (D+1)R$ and one for
$|x|\ge (D+2)R$. Put $g_1(x)=\chi(x/R)g(x)$ and
$g_0=g-g_1$. We claim

$$
 \|g_1\|_1\ll P,\qquad
 \|g_1''\|_1\ll P/\delta^2,\qquad
 \|\widehat g_1\|_1\ll P/\delta.
 \tag{23}
$$

Indeed convolve the harmonic function $\Re f$ with a smooth radial
bump of mass one supported in the disk of radius $\delta/2$.
The result equals $\Re f$ by the mean value property. Putting
$j$ horizontal derivatives on the bump costs $O_j(\delta^{-j})$
in its two-dimensional $L^1$ norm. Fubini and the horizontal
tail bound therefore give
$\int_{|x|\ge (D+1)R}|g^{(j)}(x)|\,dx\ll_j P\delta^{-j}$
for $j=0,1,2$. The product rule gives the first two estimates
of (23), and integration of
$|\widehat g_1(u)|\ll P\min(1,(\delta u)^{-2})$
gives the last.

At a sample $v/R$ we know
$\widehat g_0(v/R)\le-\widehat g_1(v/R)$.
To compare with $\widehat g_0(u)$ as in (13), use
$|\widehat g_1(v/R)|\ll P\min(1,(\delta u)^{-2})$
when $v/R\ge u/2$. This holds for $u\ge H/R$ if $H$ is
larger than a fixed constant. The difference for $g_0$ costs
$O(e^{-aH}\max_{|x|\le(D+2)R}|g(x)|)$ after integration,
as in §4. Adding the integral of $|\widehat g_1(u)|$ from (23)
and using the original low-frequency estimate for $G$ gives
(14) with $N/R$ replaced by $P/\delta$ and the enlarged compact
maximum. The unweighted proof of (12) and the argument of (15)
now give

$$
 (1-C_3 e^{-aH})M\le -f(iB)+C_4 P(e^{H/2}/R+1/\delta).
 \tag{24}
$$

Take $H=c_1 E(R)$ and use (10). This proves the assertion
about (5) and the upper bound $\Delta_R\le\exp(-c_2 E(R))$.

### The lower bound on the enlargement

In (17) use $B'=B+\delta$ instead of $B$, taking
$U=\exp(C_5 E(R))$, $\delta=1/U$. In (20) keep the same samples
$v/R$ and choose $X$ after $U$ as before. The estimate (19)
on $|y|\le B'$ has a constant $O_j((1+B')^j)$ by scaling
the argument in the derivative estimate, or by writing the
ratio as a function of $B'u$ with parameter $y/B'$. In
particular the two translates contribute $o(1)$ in total at
$iB$ by taking real parts and pairing. The central term satisfies

$$
 T_U(iB)=\frac1{2\pi U}\int_{-U}^U \widehat K(u/U)
               \frac{\cosh(Bu)}{\cosh(B'u)}\,du\ge e^{-1},
$$

since $\delta |u|\le1$ and $K(0)=1$. Hence $V(iB)$ stays
bounded below by a positive constant.

The original construction has $|f_0(iB)|\le\exp(C_6 E(R))$ and
$\widehat f_0(0)\gg R^{-2}$. The exterior estimate (16) holds
for all $y$ with $c_R\ge\exp(-C_7 L(R))$, by the bound for
the main term immediately before (20) of the sector paper and
its fixed dilation. Thus, for sufficiently large fixed $C_5$,
adding $-f_0(iB)V/V(iB)$ costs $o(R^{-2})$ at frequency zero
and at most

$$
 O_j\big((1+R)^j\exp((C_6-C_5)E(R))|x|^{-j}\big)
$$

in the upper bound for the exterior real part. Take $j$ fixed
above the possible values of $A$. The negative translates still
help throughout the larger strip. All sample signs survive by
(21) with $B'$ in the denominator. This produces the required
zero pole value and proves (22).

## 8. Scope

The upper construction and the disk lower bound are from
[Fourier tests on sectors](SectorTests.md). Its comparison at
the pole assumes the Fourier sign on a full half-line. Here a
strip moment estimate transfers discrete signs to an integrated
bound on their violations. The perturbation shows why the
archimedean terms matter even for a question about a single
point value.

[Carneiro, Milinovich and Soundararajan](https://arxiv.org/abs/1708.04122)
study Fourier optimization for bounding gaps between primes.
Here an unconditional prime gap bound supplies the sampling
mesh. [Omar](https://doi.org/10.1112/S1461157000000656) compares
the contributions of low zeros in explicit formulas for
discriminant bounds. Our optimization allows all tests in (1)
with the stated archimedean constraints. It does not bound the
net result of balancing the pole with weighted prime sums for a
particular number field.

See the [verification record](SampledPolesVerification.md) for
the scope of the formal proofs, computations and source checks.
