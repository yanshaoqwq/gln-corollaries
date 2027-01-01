# How many prime Fourier signs can be omitted?

For explicit-formula tests with a sign on two sectors, omitting an
initial range of prime samples and omitting samples at arbitrary
locations have very different costs. In the logarithmic variable a
single **fixed-length** interval, placed sufficiently high, can make
the pole value vanish. We determine the limiting length, even if the
missing samples are scattered and charged individually at weight
$(\log p)/p$.

We also determine the first-order loss of the pole bound on both
sides of the threshold. At the threshold there is rigidity both
in the location of the exceptions relative to one another and in
the complex values of the test along the edge of the strip.

## 1. Statements

Fix $0<\alpha<1$ and let $R$ tend to infinity. Put

$$
 \theta=\pi\alpha/2,\quad B=R/2,\quad A=\tfrac12\tan\theta,\quad
 \tau=\pi/A,\quad L=2\tau,\quad q=1/(1-\alpha),
$$

$$
 E=R^{1/\alpha}
 \left(1+\log\left(1+\int_1^R x^{2-q}\,dx\right)\right).
$$

Take a nonzero real even entire $f$ integrable on the real line.
Use the notation

$$
 \begin{aligned}
 F(u)&=\int_{\mathbb R}f(x)e^{-iux}\,dx,\quad
 P=\max_{[-2,2]}|f|,\quad M=\sup_{|\Im z|\le B}|f(z)|,\\
 N_W&=\int_{|x|\ge R}|f(x)|W(|x|/R)\,dx .
 \end{aligned}
$$

Our hypotheses are those of the
[prime moment problem](PrimeMoments.md#1-definitions-and-results)
with a small tail,

$$
 \begin{aligned}
 \Re f(x+iy)&\le0
 && (|y|\le B,\quad |x|\ge\max(1,|y|\tan\theta)),\\
 F(0)&\ge0,\qquad
 \int_1^R x^2|f(x)|\,dx\le C_* P,\qquad N_W\le P .
 \end{aligned}
 \tag{1}
$$

Here $C_*$ is a sufficiently large fixed absolute constant.
For example, either nonnegative archimedean coefficient in
[SampledPoles, (3)](SampledPoles.md#1-tests-and-statements)
implies both integral bounds for large $R$, by its §2 and the
moment argument in [PrimeMoments, §1](PrimeMoments.md#1-definitions-and-results).

Write $\ell(t)=\log(e^e+t)$ and $l(t)=\log\ell(t)$. For primes in
a reduced class $a\bmod d$ the sampling measure on $s\ge0$ is

$$
 \mu=\varphi(d)\sum_{p\equiv a\bmod d}
           \frac{\log p}{p}\,\delta_{\log p}
 \qquad (p\text{ prime}).
$$

For all primes use $d=1$. There is also a continuous version.

| Samples | Input | $W$ |
|---|---|---|
| All primes | Unconditional | $\ell^{2/3}l^{4/3}$ |
| All primes | **Z** | $l$ |
| One reduced class, $\log d\le c_0 E$ | **D** | $l$ |
| Lebesgue measure $d\mu=ds$ | Unconditional | $1$ |

**Z** requires a fixed zero-free half-plane $\Re s>1-\eta$ for
$\zeta$. **D** requires one such half-plane uniformly for all
Dirichlet $L$-functions, allowing principal poles at one.
These optional inputs are the respective clauses of
[OpenAI, The Quasi-Riemann Hypothesis, Theorem 1.1, p. 4](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Quasi-Riemann-Hypothesis-September-30-2026/paper.pdf#page=4)
with $\eta=1/8$. All results hold in each row with its stated input.

Take $c_0>0$ sufficiently small and write

$$
 \mathcal B=\{s\ge c_0 E:F(s/R)>0\},\qquad b(f)=\mu(\mathcal B).
 \tag{2}
$$

A bound on the weight of omitted samples suffices since only actual
positive values are charged. Any lower cutoff between $\log 2$ and
$c_0 E$ works as well. None of the lower bounds needs a restriction
on the number or location of the omitted intervals.

**Theorem 1 (threshold).** If $b(f)<\infty$ then
$P\exp(c E)\le M<\infty$. For each fixed $0\le b<L$ there is
a $\kappa_b>0$ such that, for large $R$,

$$
 b(f)\le b\quad\Longrightarrow\quad -f(iB)\ge\kappa_b M .
 \tag{3}
$$

For each fixed $b>L$, there are tests with $b(f)\le b$,
$F(0)>0$, both archimedean coefficients positive and $f(iB)=0$.
Their Fourier signs hold for every real $s\ge\log 2$ outside one
interval of length strictly less than $b$, with any prescribed
centre $T\ge C_b E$. In particular

$$
 \boxed{\displaystyle \inf_{f(iB)=0} b(f)=L+o(1)
       =\frac{4\pi}{\tan\theta}+o(1).}
 \tag{4}
$$

The infimum is over (1). It has the same asymptotic with the extra
positivity conditions above. All estimates are uniform over the
indicated classes and moduli.

**Theorem 2 (slope and rigidity).** Let $m_R(b)$ be the infimum
of $-f(iB)/M$ subject to (1) and $b(f)\le b$. Then

$$
 \boxed{\displaystyle
 \lim_{\delta\to0}\limsup_{R\to\infty}
 \left|\frac{m_R(L-\delta)}{\delta}-\frac{A}{2}\right|=0 .}
 \tag{5}
$$

Here $\delta$ may have either sign. In particular $m_R(L)\to0$.
We do not determine on which side of $L$ the infimum in (4)
lies at each finite $R$.

Suppose along a sequence $R\to\infty$ that

$$
 b(f)\le L+o(1),\qquad -f(iB)/M\le o(1).
 \tag{6}
$$

Then $f(iB)/M\to0$. There are centres $T\gg E$ such that, writing
$k(x)=\mathbf1_{[-A,A]}(x)\sin(\tau |x|)$,

$$
 \begin{aligned}
 \mu\big(\mathcal B\mathbin{\triangle}(T-\tau,T+\tau)\big)&=o(1),\\
 \sup_{x\in\mathbb R}
 \left|\frac{f(Rx+iB)}{M}-e^{-iTx}k(x)\right|&=o(1).
 \end{aligned}
 \tag{7}
$$

The same first line holds for any set of omitted samples of
weight at most $L+o(1)$ containing the violations up to a null set.
The centres need not be bounded above in terms of $R$.

## 2. Three facts about the edge

We derive the precise inputs needed from
[PrimeMoments, §§2–4](PrimeMoments.md#2-the-edge-and-its-positive-maximum).
Put $g(y)=\Re f(y+iB)$, $G=\widehat g$ and $K=\max(0,\max g)$.
By (6) of that paper,

$$
 K\ge P e^{c_1 E},\qquad
 \|g\|_1\ll RK,\qquad G(u)=F(u)\cosh(Bu).
 \tag{8}
$$

**Spatial confinement.** For any fixed $\varepsilon>0$,

$$
 \int_{|y|\ge (A+\varepsilon)R}|g(y)|\,dy\ll_\varepsilon P .
 \tag{9}
$$

Indeed the [rectangle calculation](SampledPoles.md#3-transferring-a-logarithmic-moment-to-the-edge)
works with horizontal half-width $r=R\min(\varepsilon/2,1)$.
At each centre $t\ge (A+\varepsilon)R$ the whole rectangle
$|y-t|\le r$, $|\Im z|\le B$ (with $y=\Re z$) lies in the
exterior in (1) for large $R$. The comparison costs at most
a constant times $\cosh(\pi B/(2r))$ between the integral of
$|g|$ on the middle half of the top and that of $|f|$ on the
whole base at height zero. Sum with spacing $r$, reflect and use
$\|f\|_1\le4P$. The exact endpoint $A$ of the limiting support
is important.

**An integral representation.** Let
$\chi_H(s)=\min(1,\max(0,s/H-1))$. There are thresholds
$H_X\ge H_0\asymp E$ for $X\ge0$, with
$H_0\ge c_0 E$ and $H_X\le c_1 E/8$ for $0\le X\le A+1$,
such that, with $X=|x|$,

$$
 \pi R f(Rx+i(B-\epsilon R))
  =\int_0^\infty \chi_{H_X}(s)G(s/R)e^{-\epsilon s-ixs}\,d\mu(s)
    +o(RK).
 \tag{10}
$$

This is uniform in real $x$ and $0<\epsilon\le1/4$.
For prime samples use (15) of PrimeMoments. In the choices
there take its parameter $\lambda$ to be a sufficiently small
fixed multiple of $E^{3/5}/(\log E)^{1/5}$ in the first row
and of $E$ in the other prime rows. Its error is
$O(e^{-\lambda}RK+e^{C_2\Phi(\lambda)}P+N_W)=o(RK)$
by (1) and (8). Here $\Phi(\lambda)=\lambda V(e^\lambda)$
with $V=\ell^{2/3}l^{1/3}$ or $1$ respectively. More precisely,
in the notation of [PrimeMoments, (8)](PrimeMoments.md#3-a-smoothed-comparison-with-the-prime-measure)
we take $H_X=h(2X+2D_0)$. Uniformly for $0\le X\le A+1$,
$H_X/H_0=1+o(1)$. Indeed the term depending on $X$ is
$O(\lambda)=o(\Phi(\lambda))$ in the first row, and its
variation is $O(1)$ in the other two. Decreasing the fixed
multiple gives the indicated upper bound on $H_X$. Choose
$c_0$ last so that $2+\log d\le\lambda$ and $c_0 E\le H_0$.
No sign on the samples was used in proving that representation.
For $d\mu=ds$ take $H_X=H_0=c_1 E/8$ throughout and use (7)
of PrimeMoments, discarding the low part by
$|G(s/R)|\le4P e^{s/2}$.

**The measure on translated intervals.** Uniformly for $T\ge H_0$,
$d\mu(T+t)$ converges locally weakly to $dt$. In particular
unit intervals starting above $H_0$ have uniformly bounded mass.
For the prime rows use the same paper's Lemma 5 with cutoff
$H_0/3$ and a sufficiently small fixed multiple of the previous
$\lambda$ as its new parameter. Its threshold $h(U)$ is then
below $H_0/3$ for every fixed $U$ and all sufficiently large $R$,
by the formula for $\Phi$ above. Decrease $c_0$ so that the
modulus condition on the new parameter still holds. For a smooth
compactly supported test $\phi(s-T)$, the new ramp is one on the
support. Integrate by Fourier inversion against the ramp times
$e^{-\epsilon s}(d\mu-ds)$. The discrepancy transform tends to
zero uniformly on each compact interval, is $O(1+W(|t|))$
elsewhere by that lemma, and the translation gives a phase of
modulus one. The rapid decay of $\widehat\phi$ gives $o(1)$
uniformly in $T,\epsilon$. Let $\epsilon$ tend to zero for each
test. Positivity gives the assertion for continuous compactly
supported functions and intervals with fixed finite endpoints by
approximation. This argument also works with any fixed factor
smaller than one in place of the lower bound $T/H_0\ge1$, after
adjusting $c_0$.

### Removing the damping

Assume $b(f)<\infty$. The positive part of the integral at $x=0$
in (10) is bounded by $O(RK b(f))$ by (8). Continuity at $iB$
and monotone convergence for the negative part give absolute
integrability with the ramp $\chi_{H_0}$, even without damping.
Since $\chi_{H_X}\le\chi_{H_0}$ this bounds both horizontal
edges of each inner strip uniformly. Fourier inversion with
$F=G/\cosh(B\,\cdot)$ bounds $f$ inside any fixed inner strip.
Apply the maximum principle for bounded holomorphic functions
on each inner strip, then pass to the closed strip by continuity.
This gives $M<\infty$. The same principle on the full strip
gives $M=\sup_x|f(Rx+iB)|$ by reflection.

Set
$$
 U(s)=G(s/R)/(RM),\qquad \chi=\chi_{H_0},\qquad
 \rho=-f(iB)/M .
$$
For bounded $b(f)$, (8) and (10) now give

$$
 \begin{aligned}
 \pi f(Rx+iB)/M
   &=\int_0^\infty \chi_{H_X}(s)U(s)e^{-ixs}\,d\mu(s)+o(1),\\
 \int\chi U\,d\mu&=-\pi\rho+o(1),\qquad
 \pi-o(1)\le\int\chi |U|\,d\mu\ll 1.
 \end{aligned}
 \tag{11}
$$

The lower bound follows by taking the supremum in the first line,
the upper bound by $\sup|U|\ll1$ and (2). Moreover $U=o(1)$
uniformly on $[0,4H_0]$ by (8) and $|G(s/R)|\le4P e^{s/2}$.

For later use let $V$ be an integrable function of the form
$V(t)=\int_{-A}^A v(y)e^{-ity}\,dy$ with $v$ bounded and
$V(t)=O((1+|t|)^{-2})$. For $T\ge4H_0$ we have, uniformly in $x$,

$$
 \int_0^\infty\chi_{H_X}(s)V(s-T)e^{-ixs}\,d\mu(s)
 =e^{-ixT}\chi_{H_X}(T)\widehat V(x)+o(1).
 \tag{12}
$$

Indeed replacing $d\mu$ by $ds$ costs $o(1)$ by the first line
of (9) of PrimeMoments at $x+y$, since $|x+y|\le X+A$ and its
choice of $H_X$ covers that range. First insert the damping, apply
Fubini to $v(y)e^{iTy}$ and then let the damping vanish using
the unit interval bound. For $ds$, extend the ramp by zero to
the left. Its Lipschitz constant is at most $1/H_0$, so replacing
it by its value at $T$ costs $o(1)$ by dominated convergence.
For $d\mu=ds$ this last step alone suffices.

## 3. The sign of a bandlimited limit

**Lemma 3.** Let $V$ be nonzero, real on the line, integrable
and of the form

$$
 V(t)=\int_{-A}^A v(y)e^{-ity}\,dy,\qquad v\in L^\infty.
$$

If $|\{V>0\}|\le L$ then $\int V\le0$. Equality is possible
only at length $L$ and only for a translate of a positive
multiple of

$$
 H(t)=\widehat k(t)=\frac{2\tau(1+\cos At)}{\tau^2-t^2}.
 \tag{13}
$$

The removable values are zero. This is Logan's function in the
normalization of [Gorbachev, Ivanov and Tikhonov, p. 1](https://arxiv.org/pdf/1904.11328v1#page=1).
Here $V$ need not be even or positive definite, and its positive
set may be unbounded.

**Proof.** Fourier inversion gives a continuous representative of
$v$ vanishing at $\pm A$. We have

$$
 \sum_{n\in\mathbb Z}V(t+nL)=L^{-1}\int_{\mathbb R}V,\qquad
 \sum_{n\in\mathbb Z}V'(t+nL)=0.
 \tag{14}
$$

To justify the identities, convolve $V$ with a Schwartz function
whose transform equals one on $[-A,A]$. For each compact interval
of $t$, the sum over $n$ of the suprema of the translated kernel,
or of its derivative, is bounded uniformly in the convolution
variable, by rapid decay. Thus the periodization converges
absolutely and locally uniformly, also after differentiation.
All its nonconstant Fourier coefficients vanish by support and
the endpoint values.

Suppose $\int V\ge0$. Almost every residue modulo $L$ meets
$\{V>0\}$, since otherwise all terms on a missed lattice must
vanish and the zeros of a nonzero entire function are isolated.
Consequently $|\{V>0\}|=L$. Distinct translates of this open set
by multiples of $L$ cannot overlap, since their multiplicity on
one period integrates to $L$ and is at least one almost everywhere.
At any boundary point $t$ of the positive set, no point of its
lattice can have positive value, by openness and disjointness.
There is such a boundary point because the positive set has
finite positive measure. Hence $\int V=0$ and the whole lattice
consists of zeros.

Two different boundary residues are impossible. In fact, if
$V(t+nL)=0$ for every $n$, Fourier series uniqueness on $(0,A)$
gives, almost everywhere there,

$$
 v(y)+e^{itA}v(y-A)=0.
$$

This follows by splitting the defining integral at zero, using
$LA=2\pi$ and cancelling $e^{-ity}$. Two different residues give
independent equations. Likewise values and derivatives vanishing
on one lattice force $V=0$, since the derivative inserts factors
$-iy$ and $-i(y-A)$ into the two terms.

There is therefore just one boundary residue. The positive set
must consist of a single interval between consecutive points of
its lattice, by its length. Centre it at zero. All the lattice
zeros other than $\pm\tau$ are local maxima and have zero
derivative. By (14) the two remaining derivatives sum to zero.
They cannot both vanish. Now (13), obtained by elementary
integration, has exactly these sign and zero properties and

$$
 H'(-\tau)=A^2/2,\qquad H'(\tau)=-A^2/2.
$$

Subtract a positive multiple to match the derivatives. The
value-and-derivative uniqueness just proved gives the result.
Conversely $H$ has integral $2\pi k(0)=0$. $\square$

## 4. Extracting the exceptional interval

Consider a sequence with $b(f)\to b\le L+1/2$ and $\rho\to r$.
We suppress sequence indices when taking subsequences.
Whenever $T\ge4H_0$, there is a subsequence on which
$U(T+t)$ converges uniformly on compact real intervals to

$$
 V(t)=\int_{-A}^A v(y)e^{-ity}\,dy,\qquad |v|\le1 .
 \tag{15}
$$

Indeed $U(T+t)$ is the transform at $t$ of
$g(Ry)e^{-iTy}/M$. Restrict the latter to $[-A-1,A+1]$,
take a weak-star subsequence in the unit ball of $L^\infty$
(the predual is separable) and use (9) for every fixed positive
margin. The discarded part is $o(1)$ in $L^1$, and the restricted
transforms have a common Lipschitz bound. This proves (15).
No assertion of differentiability of $U$ is needed.

Let $T_1,\ldots,T_j$ give such limits $V_i$, with pairwise
distances tending to infinity and with $T_i-2H_0\to\infty$.
In the applications they are at least $4H_0$. For fixed $D>0$
the integrals of $\chi U$, $\chi |U|$ and $\chi U^+$ over
$[T_i-D,T_i+D]$ converge to those of $V_i$, $|V_i|$ and $V_i^+$
over $[-D,D]$, by §2. We also have

$$
 \sum_{i\le j}\|V_i\|_1\le C,\qquad
 \sum_{i\le j}|\{V_i>0\}|\le b.
 \tag{16}
$$

For the second inequality first take finite unions of closed
subintervals of strict positivity. Uniform convergence makes
their translates exceptional. Exhaust the open sets and let
$D$ increase. The first inequality follows from (11).
In particular each $\int V_i\le0$ when $b\le L$, by Lemma 3.

**A signed bound for a single limit.** Whenever
$b-|\{V_1>0\}|\le L$,

$$
 -\pi r\le\int V_1 .
 \tag{17}
$$

Otherwise there is a fixed $\gamma>0$ with
$-\pi r-\int V_1>2\gamma$. By (16) every further
limit has positive set of length at most $L$, hence nonpositive
integral by Lemma 3 or trivially for the zero limit. Thus
$-\pi r-\sum_{i=1}^j\int V_i>2\gamma$ at every finite stage.
Outside the corresponding intervals of radius $D$ the integral of
$\chi U$ is at least $\gamma$ for sufficiently large fixed $D$
and then sufficiently far along the sequence. By taking $D$
to infinity slowly along a subsequence this remains true with
diverging radii. Since the positive set on the support of
$\chi$ has $\mu$-mass at most $L+1$ eventually, somewhere outside
we have $U\ge\gamma/(2(L+1))$ and $s\ge H_0$. This point lies
above $4H_0$ by the last estimate following (11). Taking it as
the next centre gives another limit with this positive lower
bound at zero. Every such limit has $|V'|\le A^2$ by (15),
so each costs a fixed positive amount in the first inequality
of (16). Arbitrarily many extractions contradict that bound.
This proves (17).

### The critical case

Under (6), pass to a subsequence with limits $b,r$ as above,
so $b\le L$ and $r\le0$. By (11),
$\int\chi U^+\,d\mu\ge\pi/2-o(1)$.
As in the preceding argument there is a centre with a limit
$V$ positive at zero. By (17) and Lemma 3 we must have
$r=0$, $b=L$ and $V$ a translate of $cH$ with $c>0$.
Absorb this fixed translation into the centre $T$.
In fact $T-4H_0\to\infty$, since a bounded distance from the
low range would make the nonzero limit vanish on a half-line.

Every compact subinterval of $(-\tau,\tau)$ translates into
$\mathcal B$ eventually. Its translated mass tends to its
length. Since $b=L$ this proves the first assertion of (7)
on the subsequence. We claim also that

$$
 \int\chi(s)|U(s)-cH(s-T)|\,d\mu(s)=o(1).
 \tag{18}
$$

On fixed neighbourhoods of $T$ this follows from compact
convergence. For radii $D>\tau$ the positive integral outside
is $o(1)$, by the first assertion and boundedness. The total
signed integral tends to zero and the signed integral inside
tends to $c\int_{-D}^D H$, which tends to zero as $D$ grows.
Thus the absolute tail is small in the same iterated limit.
For the translated $H$ itself this follows by the unit interval
bound and quadratic decay. This proves (18).

Apply (11), (18) and (12) with $V=cH$. Since
$\widehat H(x)=2\pi k(x)$ and $T\ge4H_0\ge 2H_X$ for
$X\le A$ and large $R$, uniformly on the full edge we get

$$
 f(Rx+iB)/M=2c e^{-ixT} k(x)+o(1).
$$

The supremum on the left is one, so $c=1/2$. This proves (7)
by the subsequence criterion (take the infimum of the sum of
the two errors over $T\ge4H_0$). The same argument precludes
any sequence with $b(f)\le b<L$ and $\rho\le o(1)$, proving
(3) and the lower bound in (4).

## 5. Both endpoints contribute to the slope

We prove the lower bound implicit in (5). If it failed, there
would be $\delta_j\ne0$ tending to zero and a fixed $\eta>0$ such that
for each $j$ a sequence $R\to\infty$ has

$$
 b(f)\le L-\delta_j,\qquad
 \rho\le(A/2)\delta_j-\eta|\delta_j|.
$$

Take limits $b_j,r_j$ of $b(f),\rho$ along a subsequence for
each $j$, discarding finitely many $j$ if necessary. We have
$r_j\to0$ by the critical case. Indeed, $\limsup r_j\le0$,
and a subsequence with $r_j\le-c$ for some fixed $c>0$ would
give a diagonal sequence satisfying (6) with a strictly negative
limiting fraction. The lower bound on $\int\chi U^+\,d\mu$
from (11) is now $\pi(1-r_j)/2-o(1)$. Choose one limit
$V_j$ as in (15) with $V_j(0)\ge c>0$ independent of $j$.
Since $|V_j'|\le A^2$, each such
positive set has length bounded below independently of $j$.
Consequently $b_j-|\{V_j>0\}|\le L$ for large $j$, even when
$\delta_j<0$. By (16) and (17),

$$
 |\{V_j>0\}|\le L-\delta_j,\qquad
 -\pi r_j\le\int V_j .
 \tag{19}
$$

Pass to a subsequence along which $V_j$ converges in $C^1$
on compact intervals, by (15) and weak-star compactness.
The limit must be a translate of $H/2$. To see this, take
one member from each defining sequence at $R\ge j$ sufficiently
far along that the translated $U$ differs from $V_j$ by
at most $1/j$ on $[-j,j]$ and $\rho$ differs from $r_j$
by at most $1/j$. Apply the critical-case argument to this
diagonal sequence with these very centres, where the limiting
value at zero is positive. This gives the asserted normalization
without passing derivatives through any prime sum.

After translating by a fixed amount, $V_j\to H/2$. Its central
positive component is $(a_j,b'_j)$ with $a_j\to-\tau$ and
$b'_j\to\tau$, by the simple zeros and compact convergence
with derivatives. Write
$h_j=b'_j-a_j-L$, the signed excess length. Then
$h_j\le-\delta_j$ and all other positive components together
have length at most $-\delta_j-h_j$.

Choose $t_j=a_j+L+v_j$ with
$0\le v_j\le2(|\delta_j|+|h_j|)$ so its lattice misses all
those other components. This is possible because their projection
modulo $L$ has length at most $|\delta_j|+|h_j|$ and the
search interval has twice that length, tending to zero.
Only $t_j-L$ and $t_j$ can contribute positively to (14).
Write $c=A^2/4$. By the derivative limits at the two endpoints,

$$
 \begin{aligned}
 V_j(t_j-L)&=c v_j+o(|\delta_j|+|h_j|),\\
 V_j(t_j)&=c(h_j-v_j)+o(|\delta_j|+|h_j|).
 \end{aligned}
$$

Their sum is at most $-c\delta_j+o(|\delta_j|)$. Indeed put
$w_j=-\delta_j-h_j\ge0$. The main term is
$-c\delta_j-cw_j$, and $|h_j|\le|\delta_j|+w_j$ allows us
to absorb the error proportional to $w_j$. Hence

$$
 \pi r_j\ge-\int V_j
   \ge L c\delta_j-o(|\delta_j|),
$$

contradicting $Lc/\pi=A/2$ and the assumed upper bound
for $r_j$. In particular scattered extra components cannot
improve the first-order bound on either side.

## 6. Placing the interval and attaining the slope

We construct a perturbation whose Fourier transform can be
positive only in a prescribed pair of intervals. Its negative
part outside them is essential to the construction.

### A function supported inside the edge

Fix $0<D<A$ and $u>0$, put $\sigma=\pi/D$, and define

$$
 \begin{aligned}
 \phi(y)&=\mathbf1_{[-D/2,D/2]}(y)\cos(\sigma y),\qquad
 C_D=\phi*\phi,\\
 k_{D,u}(y)&=\mathbf1_{[-D,D]}(y)\sin(\sigma|y|)
                 +\frac{u^2-\sigma^2}{\sigma} C_D(y).
 \end{aligned}
$$

As distributions, $\phi''+\sigma^2\phi$ consists of two
point masses of weight $\sigma$ at the endpoints. Convolving
with $\phi$ gives

$$
 \widehat{k_{D,u}}(s)
   =\frac{u^2-s^2}{\sigma}\widehat\phi(s)^2,\qquad
 k_{D,u}(0)=\frac{(u^2-\sigma^2)D}{2\sigma}.
 \tag{20}
$$

In particular the transform is nonpositive outside $(-u,u)$.
The central value is positive precisely when $u>\pi/D$.

### An entire function on the strip

Write $K=k_{D,u}$ in this construction only. For $T$ large put

$$
 \begin{aligned}
 Q_T(w)&=\sqrt{T/(4\pi)}\int_{-D}^D
               K(y)\exp(-T(w-y)^2/4)\,dy,\\
 h(z)&=\sum_{\epsilon=\pm1}
  \exp(-i\epsilon T(z/R-i\epsilon/2))Q_T(z/R-i\epsilon/2).
 \end{aligned}
 \tag{21}
$$

This is real even entire. On shifting the horizontal contours,
justified by Gaussian decay,

$$
 \widehat h(s/R)=R\sum_{\epsilon=\pm1}
    e^{\epsilon s/2}e^{-(s+\epsilon T)^2/T}
            \widehat K(s+\epsilon T).
 \tag{22}
$$

Thus for $s\ge0$ and $T>u$ it is nonpositive outside
$(T-u,T+u)$. On the upper edge, uniformly in $x$,

$$
 h(Rx+iB)=e^{-iTx}K(x)+o(1),\qquad
 \sup_{|\Im z|\le B}|h(z)|=\|K\|_\infty+o(1).
 \tag{23}
$$

Indeed the first summand uses the Gaussian approximate identity.
For the second, and for the exterior condition, write $z/R=x+iv$
and $d_\epsilon=1/2-\epsilon v\in[0,1]$. The corresponding
summand is bounded by

$$
 C\sqrt T \exp\left(-\frac T4
      \big(3d_\epsilon+\operatorname{dist}(x,[-D,D])^2\big)\right)
 \tag{24}
$$

because $-d_\epsilon+d_\epsilon^2/4\le-3d_\epsilon/4$.
This proves the edge estimate and permits the maximum principle
on expanding rectangles. In the exterior of (1) either
$d_\epsilon\ge(A-D)/(4A)$ or $|x|\ge(A+D)/2$ by the
slope of the boundary. Therefore, for any fixed $j$,

$$
 |h(z)|\ll_{D,u,j,\alpha} e^{-c_{D,\alpha}T}
                 (1+|\Re z|/R)^{-j}
 \qquad\text{in that exterior}.
 \tag{25}
$$

The same bound holds everywhere on the real line by (24).
In particular the change in $F(0)$ and in each archimedean
coefficient on adding $h$ is $O(R e^{-c_{D,\alpha}T})$.
For the integral in the coefficient formula use
$|1-\cos(tx/R)|\le t^2x^2/(2R^2)$, then (25) with $j>3$.

### Adding a background test

Use $f_0$ from [SectorTests, Proposition 2](SectorTests.md#1-growth-on-a-disk-and-at-the-pole).
It has $F_0(s/R)\le0$ for $s\ge\log 2$,
$F_0(0),A_0(f_0,R),A_1(f_0,R)\gg R^{-2}$ and
$\sup_{|\Im z|\le B}|f_0(z)|\le e^{C_1E}$.
Its pole value is negative. We use also the
[exterior margin (23) in PrimeMoments](PrimeMoments.md#7-a-gap-that-hides-the-pole),

$$
 \Re f_0(z)\le -e^{-C_2 E/R^{1/\alpha}}
                (1+|\Re z|)^{-C_3}.
$$

For fixed $D,u$ and $T\ge C_{D,u,\alpha} E$ with sufficiently
large constant, all tests

$$
 f=f_0+m h,\qquad 0\le m\le e^{(C_1+1)E}
 \tag{26}
$$

retain the exterior sign, positive coefficients and the Fourier
sign for $s\ge\log 2$ outside the specified interval. Indeed
choose $j>C_3+3$ in (25) and absorb $R^j$ in the exponential.
This proves (1) by §1. For each fixed $u$ the interval costs
$2u+o(1)$ uniformly in its centre by §2.

If $b>L$ take $\tau<u<b/2$ and $\pi/u<D<A$. Then $h(iB)$
is bounded below by a positive constant for large $R$ by
(20) and (23), and $m=-f_0(iB)/h(iB)$ is allowed in (26).
This proves the upper assertion in Theorem 1.

Finally let $0<|\delta|$ be small, fix

$$
 D=A-\delta^2,\qquad u=\tau-\delta/2-\delta^2,
$$

and use the largest $m$ in (26). For each fixed $\delta$ the
interval costs less than $L-\delta$ for all sufficiently large
$R$, and

$$
 \rho\longrightarrow-\frac{K(0)}{\|K\|_\infty}.
$$

Now $\sigma=\tau+O(\delta^2)$ and $\|C_D\|_\infty\le D/2$
by Cauchy–Schwarz. Thus $\|K\|_\infty=1+O(|\delta|)$ and
$-K(0)=A\delta/2+O(\delta^2)$ by (20). This proves the
matching bound in (5). Monotonicity from below gives $\limsup m_R(L)\le0$,
and the critical-case proof gives $\liminf m_R(L)\ge0$.

## 7. Comparisons

The [initial omission in PrimeMoments](PrimeMoments.md#7-a-gap-that-hides-the-pole)
has length of order $E$. Its perturbation has compact Fourier
support inside the omitted bands. Here the permitted interval
can lie arbitrarily far out, signs are still imposed outside it,
and the perturbation has negative Fourier values there. This
allows the fixed critical length in (4). In particular the cost
in (4) is for omitting sign constraints. We give no bound for
the resulting unsigned terms in an explicit formula.

[Logan's problem A as stated by Gorbachev, Ivanov and Tikhonov](https://arxiv.org/pdf/1904.11328v1#page=1)
gives the radius $\pi$ at type one under positive definiteness,
with exactly the function appearing in (13) after rescaling.
[Carneiro, Ismoilov and Ramos, EP1](https://arxiv.org/pdf/2408.01186v1#page=3)
study the last sign change with a measure in the integral
condition. [Ismoilov](https://arxiv.org/abs/2606.02299) treats a
radius for trigonometric polynomials, and
[Ismailov](https://arxiv.org/abs/2302.05308v4) gives measure
bounds for positivity sets of trigonometric polynomials and
almost periodic functions. We use the elementary lattice argument
of §3 for the limits of translated samples. The actual exceptional
sets in (2) are measured before translation, with discrete prime
weights in the arithmetic cases. The two endpoint contributions
and the uniform edge approximation are needed for (5) and (7).

See the [verification record](MissingSignsVerification.md)
for the proof scope, literature search and reproducible tests.
