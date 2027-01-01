# Skewness, tail crossings and stability for signed noncentral gamma sums

Consider a variance-one sum of independent centered noncentral
gamma variables with either sign of coefficient. Allow independent
normal noise and countably many terms. Among all such laws with
shapes at least $d_0>0$, a single positive central gamma of
shape $d_0$ minimizes the probability of exceeding the mean.
This is [Eriksson's centroid theorem](https://airr.science/papers/ARR-2026-1598PK68ZV86TVZ5/).

We compare the whole survival function with this extremizer.
For sufficiently large $d_0$, every other law crosses it
exactly twice. Both crossings approach one standard deviation
from the mean, on opposite sides. The first correction is the
same at both ends. Its sharp range in units of $1/\sqrt{d_0}$
is $[2\sqrt2-3,1)$. The comparison remains uniform as the
competitor approaches equality. [Sections 9–11](#9-a-comparison-uniform-up-to-equality)
give the relative expansion, the crossing locations and the
remote tail argument.

[An explicit crossing theorem](GammaCrossings.md) gives the
count for $d_0\ge5$, or $d_0\ge2$ in the central case, and
interlaces the two crossings with three density crossings.

At the mean the excess probability is comparable to the loss
of skewness, uniformly for $d_0$ bounded away from zero.
For repeated Gaussian measurements we also optimize skewness
at **each prescribed distance** from the family of rank-one
minimizers. [Section 13](#13-sharp-bounds-at-a-prescribed-distance)
gives the exact formulas and the resulting best large-sample
constants for the probability bounds.

## 1. Statements

For $d>0$, $\lambda\ge0$, let $Y(d,\lambda)$ be given by

$$
 N\sim\operatorname{Poisson}(\lambda),\qquad
 Y\mid N\sim \operatorname{Gamma}(d+N,1).
$$

We use rate one. Its mean is $m=d+\lambda$ and its variance
is $v=d+2\lambda$. Set

$$
 f_d(x)=\frac{x^{d-1}e^{-x}}{\Gamma(d)}\quad (x>0),\qquad
 q(d)=\Pr\{Y(d,0)>d\}.
$$

Take finitely or countably many independent pairs $(N_i,Y_i)$
of this kind and an independent standard normal $Z$. Fix a
lower bound $d_i\ge d_0>0$. Consider the normalized $L^2$ sum

$$
 F=\sigma Z+\sum_i a_i(Y_i-m_i),\qquad
 \sigma^2+\sum_i a_i^2 v_i=1.                                      \tag{1}
$$

All coefficients are real. Call an index active if $a_i\ne0$.

**Theorem 1.** The sharp bound and equality cases are those of
[Eriksson, Theorem 2](https://airr.science/papers/ARR-2026-1598PK68ZV86TVZ5/). We have

$$
 \Pr(F>0)\ \ge\ q(d_0).
$$

Equality holds exactly for a single active index with $d_i=d_0$,
$\lambda_i=0$, $a_i>0$ and $\sigma=0$. In fact

$$
 \Pr(F>0)-q(d_0)\ \asymp_{d_0}\
           \frac{2}{\sqrt{d_0}}-E F^3 .                             \tag{2}
$$

The comparison uses positive constants depending only on
$d_0$. No bound on the number of terms, the larger shape
parameters or the noncentralities enters. For fixed $d_0$ the proof of the
global comparison is by compactness. Section 7 gives the
leading terms at equality. Section 9 makes the constants
uniform for all $d_0\ge\delta>0$ and gives a relative
expansion as $d_0\to\infty$.

**Theorem 2.** For $X$ standard Gaussian in $\mathbb R^n$ write

$$
 F=X^\top A X-\operatorname{tr}A+b^\top X,
 \qquad A=A^\top,\qquad 2\operatorname{tr}(A^2)+\|b\|^2=1 .
$$

With $\Phi,\phi$ the standard normal cdf and density,

$$
 \Pr(F>0)-2\Phi(-1)\ \asymp\ 2\sqrt2-E F^3
 =2\sqrt2-8\operatorname{tr}(A^3)-6 b^\top A b .                   \tag{3}
$$

The only local minima of the probability are the elements of

$$
 \mathcal R=\left\{\frac{(u^\top X)^2-1}{\sqrt2}:\|u\|=1\right\}.
$$

If $D$ denotes $L^2$ distance to $\mathcal R$, the deficit
in probability lies between a positive absolute constant
times $D^4$ and another times $D^2$. Both powers are sharp
over all dimensions. More precisely, as the probability deficit tends
to zero through positive values, the smallest and largest
possible limits of the probability deficit divided by the
skewness deficit are

$$
 \frac{\phi(1)}{9\sqrt2},\qquad \frac{\phi(1)}{3\sqrt2}.
$$

Reversing the signs gives the upper bounds. The inequalities
on probabilities are invariant under positive rescaling after
standardization. For the corresponding halfspace depth, the
random vector $(X,XX^\top-I)$ has depth $2\Phi(-1)$ at zero.
We use symmetric coordinates for the matrix part.

**Relation to earlier results.**
[Eriksson, Lemmas 6–9, Theorem 10 and Corollary 11](https://airr.science/papers/ARR-2026-1598PK68ZV86TVZ5/)
give compactness, decoupling on the cutting plane, stability
for common shapes and the Gaussian minimum including equality.
His distance is to the cone of nonnegative multiples, and his
sharp local lower coefficient is unchanged when distance is
taken to the normalized family. His equation (16) already
gives the probability expansion at fixed common shape. Here
we include a proof of the underlying bound using the Poisson
counts on the slice. It also gives a directional expansion
at singular cuts and rules out other Gaussian local minima.
We use both shape and shift variations in the stability
analysis, compare with the third moment and track uniformity
as the shape bound grows.

For finite central variables without a normal, see also the
[Dirichlet argument](DirichletDepth.md#6-quadratic-forms-and-gamma-variables).
For common shapes at most one the limiting argument there
uses only [Paindaveine and Van Bever](https://arxiv.org/abs/1705.04974v2).
For identical central gamma laws and nonnegative weights see
[Roosta-Khorasani, Székely and Ascher, Theorem 2](https://arxiv.org/pdf/1404.0122v2#page=6).

[Eriksson's standardized upper envelope](https://airr.science/papers/ARR-2026-1AHZ4KQ8HJ8SYBHX/)
optimizes a positive-threshold probability over finite signed
central sums of a common shape. Here we count crossings
against one fixed law, allowing different shapes and
noncentralities. His [noncentral norm comparison](https://airr.science/papers/ARR-2026-6W48CJEYM39X7RT0/)
fixes the expectation of a nonnegative variable. The
centering and variance constraints in (1) give a different
optimization.

## 2. One variable and compactness

We first record three facts about a single summand.

**The central tail.** We have $q(d)<1/2$ and $q'(d)>0$ for
all $d>0$. Substitute $x=d e^t$ in the gamma integral and put
$h(t)=e^t-1-t$. The common weight is proportional to
$\exp(-d h(t))\,dt$. Since $h(t)>h(-t)$ for $t>0$, the positive
half has smaller mass. For $w>0$ let $t_-(w)<0<t_+(w)$ be
the inverse branches of $h$. Conditional on $h(t)=w$, the ratio
of the positive and negative branch weights is

$$
 R(w)=\frac{1-e^{t_-(w)}}{e^{t_+(w)}-1},\qquad
 (\log R)'(w)=
 \frac{e^{t_-}}{(1-e^{t_-})^2}-\frac{e^{t_+}}{(e^{t_+}-1)^2}<0.
$$

Indeed $|t_-|>t_+$ and $e^t/(e^t-1)^2$ is even and strictly
decreasing for $t>0$. Consequently
$q'(d)=-\operatorname{Cov}(w,R(w)/(1+R(w)))>0$ under the
normalized law. The strict sign follows by comparing two independent
copies of $w$. Differentiation is justified by exponential
integrability of $w$ at every rate less than $d$.

**Moments and Gaussian limits.** Direct conditioning gives, for
$|z|<1$,

$$
 \log E\exp(z(Y-m))
 =d[-\log(1-z)-z]+\lambda\frac{z^2}{1-z}.
$$

Thus for $T=(Y-m)/\sqrt v$,

$$
 \gamma(d,\lambda)=E T^3
  =\frac{2(d+3\lambda)}{(d+2\lambda)^{3/2}},\qquad
 E T^4=3+\frac{6(d+4\lambda)}{(d+2\lambda)^2}\le3+\frac6{d_0}.
                                                                    \tag{4}
$$

For (1) set $t_i=a_i\sqrt{v_i}$. Independence gives
$E F^3=\sum_i t_i^3\gamma(d_i,\lambda_i)$ and $E F^4\le3+6/d_0$.
For infinite series this follows by $L^4$ convergence, since
every tail satisfies the same bound multiplied by the square
of its variance. The standardized $T$ tends in law to a standard
normal if $d+\lambda\to\infty$, by substituting $z=iu/\sqrt v$
in the log transform at fixed real $u$. Its skewness tends to
zero. At finite parameter limits there is ordinary convergence
in law, for example by the same transform near zero.

**Compactness.** Every sequence of laws (1) admits a weakly
convergent subsequence with limit of the same form. Order by
decreasing $|t_i|$, add zeros as needed, and take a diagonal
subsequence with limits for every $t_i$ and every $d_i,\lambda_i$
in the extended ranges. In the first $J$ positions we have
independent limits, absorbing every Gaussian limit into the
normal term. In the remaining tail $|t_i|\le1/\sqrt{J}$.
By (4), the characteristic function of $t_iT_i$ at fixed $u$
has logarithm $-u^2t_i^2/2+O_{u,d_0}(|t_i|^3)$ uniformly for
large $J$. Hence the tail including the original independent
normal contributes its Gaussian factor with a log error
$O_{u,d_0}(J^{-1/2})$. Letting $J$ grow shows convergence to
the retained series with all missing variance supplied by an
independent normal. This also proves compactness with fixed
finite shapes and number of variables by keeping their original
order and allowing $\lambda_i\to\infty$.

Every law (1) has no atoms by conditioning on one nondegenerate
summand. Hence sign probabilities converge. The uniform fourth
moment bound also gives convergence of third moments.

## 3. First variations at a finite minimum

Fix a finite nonempty list of shapes. Minimize over all
noncentralities, real weights and the normal coefficient in (1).
Compactness gives a minimizer. A pure normal cannot minimize,
since a single central gamma has positive probability $q(d)<1/2$
of exceeding its mean. Remove inactive terms. Rescaling has
no effect on signs, so we use unnormalized variations.

Write $h=\sum_i a_i m_i$, $s=\sum_i d_i$. The regular cases are
$\sigma\ne0$ or $h\ne0$. For a polynomial $P$ in the variables
$N_i,Y_i,Z$, use the weighted density

$$
 p_P(x)\,dx=E[P\mathbf1_{\{F\in dx\}}],
 \qquad \mu=p_1(0),\qquad
 E_\nu P=\frac{p_P(0)}{\mu},\qquad L(P)=-\frac{p_P'(0)}{\mu}.        \tag{5}
$$

In the regular cases these densities are smooth near zero with
$\mu>0$. The conditional law $\nu$ has full support on the
interior of the slice, with $Y_i>0$. If $\sigma\ne0$, integrate
the normal density first. Otherwise assume $h>0$ by negating
the whole form for the density calculation if necessary. Given
all counts, split the gamma variables by the signs of $a_i$.
In the positive group condition on proportions and integrate
its independent total, a gamma variable with shape
$\sum_{a_i>0}(d_i+N_i)$. Its argument is

$$
 \frac{x+h+\sum_{a_i<0}|a_i|Y_i}{\sum_{a_i>0}a_i V_i},
$$

where $V$ is the positive group vector of proportions. Near
$x=0$ it stays bounded below and grows at most linearly in
the negative total. The denominator stays in a fixed compact
subinterval of $(0,\infty)$. The same bounds hold locally in
the active coefficients. Gamma densities with shapes $b+k$,
$b>0$ fixed, $k$ a nonnegative integer, and any fixed number
of their derivatives, are bounded on $[c,\infty)$ for $c>0$
by a polynomial in $1+k$. This follows by differentiating
the density and maximizing it, or by Stirling's formula.
The remaining gamma moments are polynomial in the counts,
and Poisson mixing permits these differentiations. Positivity
and full support follow from the positive densities and the
interior point $Y_i=m_i,Z=0$.

Varying weights in (1) gives

$$
 E_\nu Y_i=m_i,\qquad E_\nu Z=0\quad(\sigma\ne0).                   \tag{6}
$$

Indeed differentiating a tail with respect to a coefficient
with linear variation $F+\epsilon G$ gives $p_G(0)$ by
the same conditioning. To vary $\lambda_i>0$ we use

$$
 E[(N_i-\lambda_i)g(Y_i)]=E[N_i g'(Y_i)],\qquad
 E[(Y_i-d_i-N_i)g(Y_i)]=E[Y_i g'(Y_i)].                            \tag{7}
$$

For the first identity, Poisson size bias adds one count and
thus an independent rate-one exponential $E_1$ to $Y_i$.
Integrating over $E_1$ gives
$E[g(y+E_1)-g(y)]=E[g'(y+E_1)]$. The second identity is ordinary
gamma integration by parts given the count. Both identities
allow extra factors in all other coordinates. We use smooth
functions of at most polynomial growth with the same bound
on their derivatives.

Differentiating the Poisson probabilities and the centering
term, then applying (7) to a smoothed indicator and passing to
the limit, yields

$$
 \partial_{\lambda_i}\Pr(F>0)
 =E[(N_i/\lambda_i-1)\mathbf1_{\{F>0\}}]-a_i\mu
 =a_i\mu\left(\frac{E_\nu N_i}{\lambda_i}-1\right).
$$

Consequently

$$
 E_\nu N_i=\lambda_i.                                               \tag{8}
$$

This also holds automatically when $\lambda_i=0$.

**Singular cut.** Suppose $\sigma=h=0$. Both signs occur.
Put $K=\sum N_i$, $R=\sum Y_i$, $M=\sum m_i$, $D=Y/R$ and
$H=a\cdot D$. Conditional on all counts, $R$ is gamma of
shape $s+K$, independent of the Dirichlet vector $D$.
The conditional density of $H$ is continuous and positive
near zero and bounded there by $C^{1+K}$ for fixed $C$.
Indeed use the beta split in
[§2 of the Dirichlet argument](DirichletDepth.md#2-conditioning-on-a-cut).
On a common interval about zero the beta arguments stay away
from both endpoints. Increasing the two beta shapes $p,q$
by integers $k,l$ multiplies the normalization by at most an
exponential in $k+l$, since

$$
 \frac{(p+q)_{k+l}}{(p)_k(q)_l}\le C^{1+k+l}
$$

for rising factorials, by comparison with factorials and the
binomial bound. The same argument gives continuous angular
densities weighted by monomials in $D$.

If $s>1$, equations (6) for the gamma variables and (8)
still hold. For clarity, fix $R$ and the counts. In a variation
of a weight the conditional difference quotient for the sign
probability has absolute value at most $C^{1+K}(1+1/R)$,
by the angular estimate. This estimate also covers a large
change in the angular threshold by bounding the probability
by one. The pointwise derivative follows from the beta split.
The bound is integrable since
$E[1/R\mid N]=1/(s+K-1)$. For a moving noncentrality the
threshold term obeys the same estimate, and the Poisson
probabilities are differentiable in total variation at positive
parameters. The densities needed in (7) at zero are continuous
there. To see this, on $R\ge C_1 |x|$ use the angular estimate
for $H=x/R$ and dominated convergence, taking $C_1$ sufficiently
large. On $R<C_1|x|$ condition instead on $H$. Only $|H|>1/C_1$
contributes and the gamma density at $x/H$ divided by $|H|$
is $O(C_2^{1+K}|x|^{s-1})$ for $|x|$ small. Polynomial count
weights are harmless. Thus (5) defines $\nu$ without needing
$L$. Under $\nu$ the radial density given the counts is
multiplied by $1/R$ and renormalized. It has mean $s+K-1$.
Equations (6) and (8) now give the contradiction

$$
 M=E_\nu R=s-1+\sum_i E_\nu N_i=M-1.
$$

If $s\le1$, there is a quantitative obstruction. Replace each
active weight by $a_i+t b_i$, where $B=\sum_i b_i m_i>0$
(for instance take all $b_i=1$), and let $P(t)$ denote the new
sign probability. Write $\pi_0=\Pr(K=0)$ and let $\rho$ be the
density of $H$ given $K=0$. As $t\downarrow0$,

$$
 P(0)-P(t)=
 \begin{cases}
 \displaystyle\pi_0\frac{(t B)^s}{\Gamma(s+1)}
          \int_0^\infty u^{-s}\rho(u)\,du+O(t),&0<s<1,\\[6pt]
 \displaystyle\pi_0 B\rho(0)t\log(1/t)+O(t),&s=1 .
 \end{cases}
$$

Indeed the sign test becomes $H+t\, b\cdot D>t B/R$.
Dropping the angular perturbation costs $O(t)$ when $t B/R$
is in a fixed neighborhood of zero. For $K\ge1$ the full
change costs $O(t)$ after averaging, by the bound with
$1+1/R$ above. For $K=0$ we need to justify dropping the
perturbation also at large angular thresholds. On $R<Ct$ with
fixed large $C$, condition on $D$. The change is possible only
for $H\ge B/(2C)$ when $t$ is small. The radial endpoints
$tB/H$ and $tB/(H+t\, b\cdot D)$ then differ by $O(t^2)$
and both are comparable to $t$. The cost is $O(t^{s+1})$.
On $R\ge Ct$ the angular bound applies.

Thus, up to $O(t)$, the loss is

$$
 \pi_0\int_0^\infty \Pr\{Y(s,0)<t B/u\}\rho(u)\,du .
$$

The range $u<t$ contributes $O(t)$. For $u\ge t$ replace the
inner probability by $(t B/u)^s/\Gamma(s+1)$. The error
$O((t/u)^{s+1})$ integrates to $O(t)$ by local boundedness
at zero. For $s<1$ the leading integral extends down to
zero at the same cost. For $s=1$ use
$\rho(u)=\rho(0)+O(u)$ near zero, from the beta split on a
compact interior interval. The stated leading terms are
strictly positive and dominate $t$. Hence no singular cut is
a local minimum.

## 4. Different coefficients on a regular slice

The conclusion here parallels [Eriksson, Lemma 9](https://airr.science/papers/ARR-2026-1598PK68ZV86TVZ5/).
We work with the counts as well as the gamma variables.
At a regular stationary point, apply (7) to a smooth approximate
delta at $F=0$. By (5), after normalization the derivative of
the approximate delta integrates to $L$. For any polynomial $P$
in the other coordinates we get

$$
 \begin{aligned}
 \operatorname{Cov}_\nu(N_i,P)&=a_i L(N_iP),\\
 \operatorname{Cov}_\nu(Y_i,P)&=a_i L(Y_iP)+\operatorname{Cov}_\nu(N_i,P).
 \end{aligned}                                                      \tag{9}
$$

Here we used (6) and (8). Take $i,j$ with $a_i\ne a_j$.
Comparing the first identity for the two indices gives

$$
 \operatorname{Cov}_\nu(N_i,N_j)=
 a_i L(N_i N_j)=a_j L(N_i N_j)=0 .
$$

Use the second identity for $i$ with $P=N_j$ and the first
for $j$ with $P=Y_i$. The vanishing just proved gives
$\operatorname{Cov}_\nu(Y_i,N_j)=0$. Interchange $i,j$ and
repeat the comparison with the second identity on both sides.
This yields

$$
 \operatorname{Cov}_\nu(Y_i,Y_j)=0\qquad(a_i\ne a_j).               \tag{10}
$$

Also $L(Y_i)=0$ by (9) with $P=1$. If $\sigma\ne0$,
Gaussian integration by parts gives
$E_\nu[Z Y_i]=\sigma L(Y_i)=0$.

Let $S_g$ denote the sum of the $Y_i$ in each group of common
weight $a_g$. Under $\nu$ the sums are pairwise uncorrelated
and uncorrelated with any active normal. Their weighted sum
including the normal is constant. Its variance forces zero
variance for each active term. The slice contains a relatively
open neighborhood of $(Y,Z)=(m,0)$. With two or more active
groups or with both a gamma and a normal, one can trade value
between two terms in this neighborhood. Full support rules
out their being constant. Thus all active gamma coefficients
coincide and there is no normal part.

## 5. The one remaining group

Write $d,\lambda,m$ for the sums of the shapes,
noncentralities and means. The sum of the gamma variables
has distribution $Y(d,\lambda)$, coupled to the sum $N$ of
the Poisson variables. The slice is $Y=m$. If $\lambda>0$,
the posterior probabilities for $N=k$ on the slice are
proportional to

$$
 \frac{(\lambda m)^k}{k!\,\Gamma(d+k)}.
$$

Shifting the series by one and applying strict Jensen gives

$$
 E_\nu N=\lambda m\,E_\nu\frac1{d+N}
     >\frac{\lambda m}{d+E_\nu N}.
$$

The posterior is nondegenerate and $m=d+\lambda$, so
$E_\nu N>\lambda$, contradicting (8). In fact, by the
noncentrality derivative in §3 this proves that

$$
 G_d(\lambda)=\Pr\{Y(d,\lambda)>d+\lambda\}
$$

is strictly increasing for $\lambda>0$ and hence on $[0,\infty)$.

This one-variable fact can also be read from
[Segura, equations (15), (16) and (29)](https://arxiv.org/pdf/1406.6106v1#page=4).
In his notation $G_d(x)=Q_d(x,x+d)$. At $x>0$, $y=x+d$
the derivative along that line is $F_d(x,y)-F_{d-1}(x,y)$
with $F_\nu$ as in his (13). It is positive by the strict
lower bound in (29), since
$d+\sqrt{d^2+4xy}=2y$. The posterior proof above uses
only the Poisson mixture.

A negative central group cannot give a local minimum since
increasing one noncentrality makes $1-G_d(\lambda)$ smaller.

A positive central group has probability $q(d)$, strictly
increasing in its shape by §2. This proves the finite sharp
inequality and equality case. To classify local minima, suppose
the group contains two or more indices. Normalize the coefficients
to one and replace them by $1+t b_i$, where $b$ is nonzero
with $\sum_i b_i d_i=0$. Write $D$ for the Dirichlet proportions
and $V=b\cdot D$. The conditional probability given $D$ is the
central gamma tail of shape $d$ at $d/(1+t V)$. Since $E V=0$
and $f'_d(d)=-f_d(d)/d$, the second derivative at zero is

$$
 -d f_d(d)\, E V^2 <0.
$$

This excludes every positive central group with more than one
index from local minimality.

## 6. Infinite sums and limiting equality

The inequality passes to (1) by truncation and absence of atoms.
Equality with finitely many active indices is already classified,
including any Gaussian residual. Suppose there are infinitely many
active indices and equality holds. Every finite variation is
subject to the same sharp bound after standardization. In
particular the weight and noncentrality first variations still
vanish when taken in the interior of their ranges.

For any finite set $J$ write $F=F_J+Z_J$, retaining the normal
term in $F_J$. The independent remainder $Z_J$ has a smooth
density $p_J$ with bounded derivatives of every order. Indeed
the absolute characteristic function of a nonzero summand at
frequency $u$ is at most
$(1+a_i^2u^2)^{-d_i/2}$ by the gamma transform. Arbitrarily
many fixed factors remain, so Fourier inversion applies with
all polynomial weights. The full density at zero is strictly
positive. Split off any one active summand. It has positive
density in the interior of a half-line containing zero, and
the independent centered remainder has positive probability
in the reflected interior. The bounded continuous density of
the remainder justifies the convolution at zero.

For a polynomial $P$ depending only on retained coordinates use

$$
 \mu E_\nu P= E[P p_J(-F_J)],\qquad
 \mu L(P)=- E[P p'_J(-F_J)],\qquad \mu=p_F(0).
$$

These definitions are consistent by convolution. Differentiating
the tail of the smooth independent remainder proves (6) and
(8) using (7), and applying (7) directly to $p_J(-F_J)$ proves
(9). The same calculations give (10) and vanishing covariance
with the normal. These are all finite-coordinate identities.

Fix a group of common nonzero coefficient $a$, with sum $S$.
It is finite since $v_i\ge d_0$ and $\sum_i a_i^2 v_i<\infty$.
For increasing finite sets $J$ exhausting the indices and
containing this group, (10) gives

$$
 E_\nu[(S-E_\nu S) F_J]=a\operatorname{Var}_\nu S.                  \tag{11}
$$

The left side tends to zero. Indeed, reserve finitely many
fixed active indices outside the group with total shape
exceeding one. Their partial sum has a bounded density by the
same Fourier estimate. Once all are in $J$, the signed density
$g_J$ of $F_J$ weighted by $S-E_\nu S$ is uniformly bounded by
convolution, with bound the reserved density bound times
$E|S-E_\nu S|$. Hence

$$
 \left|\int x g_J(x) p_J(-x)\,dx\right|
      \le \|g_J\|_\infty E|Z_J|\longrightarrow0.
$$

The integral is $\mu$ times the left side of (11).
But the marginal law of the group under $\nu$ has a density
relative to its original law by the finite-coordinate formula.
The sum $S$ is atomless under the original law and cannot
be constant under this marginal. This contradiction proves
rigidity.

## 7. Uniform stability

Consider sequences of sums (1), allowing all parameters except
$d_0$ to vary. The probability deficit tends to zero precisely
when there is an index, labeled 1, for which

$$
 t_1\longrightarrow1,\qquad d_1\longrightarrow d_0,\qquad
 \lambda_1\longrightarrow0 .                                       \tag{12}
$$

Indeed, order the standardized coefficients by absolute value
as in §2. In a compactness limit at equality, §6 forces all
variance into one positive central term of shape $d_0$.
In the ordered list this must be the first term, since that term alone
must have limiting squared coefficient one. This applies to every
convergent subsequence extracted as in §2. The converse is
immediate by convergence in distribution.

The skewness deficit tends to zero under exactly the same
conditions. By (4) the individual skewness is bounded by
$2/\sqrt d$, strictly smaller if $\lambda>0$, by direct
differentiation in $\lambda$. Thus

$$
 E F^3\le \frac{2}{\sqrt{d_0}}\sup_i (t_i)_+\sum_i t_i^2 .
$$

Near the upper bound a positive coefficient tends to one,
forcing its individual skewness to tend to $2/\sqrt{d_0}$.
Formula (4) and its limit for diverging parameters imply (12).
The converse follows also from (4).

To compare rates put $d=d_1$, $\lambda=\lambda_1$,
$e=d-d_0$ and $r=1-t_1^2$. In the regime (12) one has

$$
 \begin{aligned}
 \Pr(F>0)-q(d_0)
 &=q'(d_0)e+\frac{f_{d_0}(d_0)}{2d_0(d_0+1)}\lambda^2
              +\frac{f_{d_0}(d_0)}2 r+o(e+\lambda^2+r),\\
 \frac2{\sqrt{d_0}}-E F^3
 &=\frac{e}{d_0^{3/2}}+\frac{3\lambda^2}{d_0^{5/2}}
              +\frac{3r}{\sqrt{d_0}}+o(e+\lambda^2+r).
 \end{aligned}                                                      \tag{13}
$$

For the second line expand $t_1^3\gamma(d,\lambda)$ in (4).
The other terms contribute $O_{d_0}(r^{3/2})$ by summability.
For the first line divide (1) by $a_1>0$ and write the result
as $Y_1-d-\lambda+U$ with independent centered $U$ of variance
$r(d+2\lambda)/(1-r)$. The function

$$
 H(z)=\Pr\{Y_1>d+\lambda-z\}
$$

has uniformly bounded first three derivatives near zero over
the parameters under consideration, by the Poisson mixture
away from the origin. Its second-order Taylor approximation
at zero has error $O(|z|^3)$ on the entire line. Outside the
fixed neighborhood this follows from boundedness of $H$ and
of the three coefficients. By (4), $E|U|^3=O_{d_0}(r^{3/2})$.
The linear term averages to zero and $H''(0)\to f_{d_0}(d_0)/d_0$.
It remains to expand $H(0)=G_d(\lambda)$. Write $Q(b,x)$ for
the central gamma tail at $x$ with shape $b$. Then

$$
 G_d(\lambda)= e^{-\lambda}\sum_{j\ge0}
        \frac{\lambda^j}{j!} Q(d+j,d+\lambda).
$$

Keeping the first three terms gives a uniform $O(\lambda^3)$
error for $d$ near $d_0$. Use
$Q(d+1,x)-Q(d,x)=x f_d(x)/d$. At $x=d$ its derivative in $x$
is zero. The second forward difference in shape equals
$-f_d(d)/(d+1)$ there and $Q_{xx}(d,d)=f_d(d)/d$.
Thus $G'_d(0)=0$ and $G''_d(0)=f_d(d)/(d(d+1))$, as required.

All coefficients of $e,\lambda^2,r$ in (13) are strictly
positive. The two deficits are bounded, vanish on exactly the
same laws, and along any sequence with one tending to zero
both have the expansions (13). An unbounded ratio or a ratio
tending to zero is therefore impossible. This proves (2).

## 8. Gaussian quadratics

Diagonalize $A$ with eigenvalues $w_i$, writing $b$ in the
same coordinates. For $w_i\ne0$ put $c_i=b_i/(2w_i)$. Then

$$
 w_i(X_i^2-1)+b_i X_i
   =2w_i\left(\frac{(X_i+c_i)^2}{2}-\frac{1+c_i^2}{2}\right).
$$

The square divided by two has the law $Y(1/2,c_i^2/2)$ by
its moment generating function. Linear coordinates in the
kernel give an independent normal. Thus $q(1/2)=2\Phi(-1)$
and (2), (4) yield (3).

To see the local statement, near any active $w_i$ we may vary
its nonzero weight at fixed shift by adjusting $b_i$, and vary
any positive $\lambda_i=c_i^2/2$ in either direction by varying
$c_i$. At zero shift we may increase $\lambda_i$. A nonzero
kernel linear part may be rescaled independently. All these
variations are continuous in the original coefficients and can
be normalized without changing signs. Hence §§3–5 exclude all
local minima with an active quadratic term except the stated
rank-one forms, which are global minima. A pure normalized
linear form is equivalent by rotation to $X_1$. The perturbation
$X_1+\epsilon(X_1^2-1)$ has negative first derivative of
positive probability at zero. For $\epsilon>0$ the near root
is $\epsilon+O(\epsilon^3)$ and the other is less than
$-1/\epsilon$, giving right derivative $-\phi(0)$. Reflection
of $X_1$ gives the same left derivative.

The distance to the orbit satisfies
$D^2=2-2\sqrt2\,\lambda_{\max}(A)$ by the Gaussian covariance
identity. Under (12) the distinguished positive eigenvalue is
largest for all sufficiently small deficits, since the remaining
variance tends to zero. There

$$
 \sqrt2\,w_1=\sqrt{\frac{1-r}{1+4\lambda}},\qquad
 D^2\asymp r+\lambda .
$$

Conversely, $D\to0$ implies (12), because $2w_1^2\to1$
forces every remaining variance contribution to zero. The
distance bounds now follow from (13) locally, and globally
by boundedness and the same sequence argument. For $d_0=1/2$
we have $e=0$ identically and $f_{d_0}(d_0)=2\phi(1)$.
Taking ratios of the corresponding $\lambda^2$ and $r$
coefficients in (13) gives the stated limiting endpoints.
They are attained respectively along the centered and
normalized forms proportional to $X_1^2-1+2cX_1$ as
$c\to0$ and $X_1^2-1+\epsilon X_2$ as $\epsilon\to0$.
These also show sharpness of both distance powers. Section 12
gives their leading constants.

## 9. A comparison uniform up to equality

The large-shape regime gives a more precise comparison, including
thresholds away from the mean. Put $b=1/\sqrt{d_0}$ in this and
the following section. Write $F_* = b(Y(d_0,0)-d_0)$,
$\Delta(z)=\Pr(F>z)-\Pr(F_*>z)$. Use the parameters

$$
 w_i=t_i^2,\qquad x_i=a_i/b,\qquad \eta_i=\lambda_i/v_i,\qquad
 M_j=\sum_i w_i(1+j\eta_i)x_i^j,\qquad g=1-M_1.
$$

Include the normal as an extra index with $w_i=\sigma^2$ and
$x_i=\eta_i=0$. Thus $\sum w_i=1$,
$0\le\eta_i<1/2$ and $x_i^2\le w_i(1-2\eta_i)$.
In particular $|x_i|(1+\eta_i)\le1$, and $2bg$ is the
skewness deficit in (2).

**Theorem 3.** As $b\to0$, uniformly over (1),

$$
 \Pr(F>0)-q(d_0)=\frac{\phi(0)b g}{3}
       \left(1+b^2 A+O(b^4)\right),\qquad
 A=\frac{324 M_3-675 M_1 M_2+350 M_1^3+1}{180g}.                 \tag{14}
$$

Here $A$ is uniformly bounded and we set it to zero at equality.
In particular the ratio in (2), for nonzero deficits, is
$1/(6\sqrt{2\pi})+O(1/d_0)$ even for competitors arbitrarily
close to equality. For $H_j=(-1)^j\phi^{(j)}/\phi$ we have

$$
 \begin{aligned}
 \Delta(z)=\phi(z)\left[
    \frac{b g}{3}(1-z^2)
   -b^2\left(\frac{1-M_2}{4}H_3(z)
                +\frac{1-M_1^2}{18}H_5(z)\right)\right]+O(g b^3).
 \end{aligned}                                                      \tag{15}
$$

The error bound in (15) holds on the whole real line, also
after one differentiation in $z$. All implied constants in
(14) and (15) are absolute.

**Proof.** Here a bound on the difference of the two remainders
is essential. Separate absolute error estimates can lose the
factor $g$. For $u\in\mathbb R$ let

$$
 B(y)=(iu)^2\int_0^1\frac{t}{1-iuty}\,dt,\qquad
 K(\tau)=\sum_i w_i\left[B(\tau x_i)+\eta_i\tau x_i B'(\tau x_i)\right],
 \qquad K_*(\tau)=B(\tau).
$$

The dependence on $u$ is suppressed. At $\tau=b$ these are
log characteristic functions of $F$ and $F_*$. Indeed $B(a)$
is $[-\log(1-iua)-iua]/a^2$ by integration, and
$2B(a)+aB'(a)=(iu)^2/(1-iua)$. This gives the log transform
of §2, with the continuous value at zero. For $0<|\tau|\le b$,
the same representation holds with $a_i$ replaced by
$(\tau/b)a_i$ and $(d_i,\lambda_i)$ multiplied by $b^2/\tau^2$.
In particular the new shapes are at least $1/\tau^2$.

We give two estimates. First, for $|\tau|\le b\le1/\sqrt{32}$,

$$
 \left|\exp K(\tau)\right|,\ \left|\exp K_*(\tau)\right|
       \ \le\ (1+u^2/32)^{-16}.                                   \tag{16}
$$

For a summand with the rescaled parameters $a,d,\lambda$ put
$y=a^2u^2$ and $w=a^2(d+2\lambda)$. Twice the negative real
part of its log transform satisfies

$$
 d\log(1+y)+\frac{2\lambda y}{1+y}
   \ \ge\ d\log(1+w u^2/d)
   \ \ge\ 32w\log(1+u^2/32).
$$

The first bound uses the tangent to the logarithm at $1+y$.
The second uses concavity and $32w/d\le1$.
The normal term satisfies the same inequality with left
side $wu^2$. This proves (16) also at $\tau=0$ and for the
exponential of any convex combination of the two logs.

Second, for any twice continuously differentiable complex
function $D$ on $[-1,1]$,

$$
 |D(x)+\eta x D'(x)-D(1)|
 \le [1-(1+\eta)x]\left(\|D'\|_\infty+\|D''\|_\infty\right)          \tag{17}
$$

when $x^2\le1-2\eta$, $\eta\ge0$. In fact
$(1-x)^2\le2[1-(1+\eta)x]$ since $2\eta x\le1-x^2$.
Apply Taylor's formula about $x$. In particular
$|1-M_j|\le j^2 g$ for integers $j\ge1$ by taking $D(x)=x^j$,
so $A$ is bounded.

Use (17) with $D(x)=\partial_\tau^j B(\tau x)=x^j B^{(j)}(\tau x)$.
From the integral,
$|B^{(j)}(y)|\le j! |u|^{j+2}/(j+2)$ on the real axis.
It follows that

$$
 \begin{aligned}
 |\partial_\tau^j(K-K_*)| &\le C_j g |u|^2(1+|u|)^{j+2},\\
 |\partial_\tau^j K|+|\partial_\tau^j K_*|
    &\le C_j |u|^2(1+|u|)^{j+1}.
 \end{aligned}
$$

The uniform bounds also justify differentiating the sums.
Use the identity

$$
 e^K-e^{K_*}=(K-K_*)\int_0^1\exp((1-t)K_*+tK)\,dt .
$$

By (16), each derivative of order $j\le5$ of this difference
is bounded by

$$
 C_j g |u|^2 (1+|u|)^{4j+2} (1+u^2/32)^{-16}.
$$

Indeed a log derivative of positive order $k$ in the
exponential costs at most $C_k(1+|u|)^{4k}$. These bounds
are integrable both as written and after division by $|u|$.
Fourier inversion therefore permits Taylor expansion through
degree four with integrated remainder $O(g b^5)$, for both
the density difference and the tail difference. For the
latter, invert $(e^K-e^{K_*})/(iu)$ with kernel
$e^{-iuz}/(2\pi)$. The derivative is the negative density
difference and the integral tends to zero at infinity.

For the coefficients, write $v=iu$. The expansion of $K$ starts

$$
 \frac{v^2}2+\tau\frac{M_1 v^3}3+\tau^2\frac{M_2 v^4}4
                    +\tau^3\frac{M_3 v^5}5 .
$$

For $K_*$ every $M_j=1$. Inverting $v^k e^{v^2/2}$ after
division by $v$ gives $\phi H_{k-1}$. Exponentiating
through order two yields (15). At zero the even powers of
$\tau$ contribute nothing since their coefficients involve
only even powers of $v$ before division. For order three,
$H_4(0)=3$, $H_6(0)=-15$ and $H_8(0)=105$ give the coefficient

$$
 \phi(0)\left(\frac35(M_3-1)-\frac54(M_1M_2-1)
                                  +\frac{35}{54}(M_1^3-1)\right).
$$

This proves (14).

Consequently the constants in (2) can be chosen uniformly
for **all** $d_0\ge\delta$, for each fixed $\delta>0$. For
large $d_0$ use (14). For $d_0$ in a compact subinterval of
$(0,\infty)$, take a subsequence with $d_0$ converging and
repeat §7. The compactness limit respects the limiting lower
bound, and (13) is uniform on such intervals by the same
derivative bounds and continuity of $q'$.

## 10. The two crossings near the mean

**Theorem 4.** Fix $R>1$. For $d_0$ sufficiently large in terms
of $R$, every competitor with $g>0$ has exactly two zeros
of $\Delta$ in $[-R,R]$. The difference is strictly positive
between them and strictly negative elsewhere in this interval
apart from the zeros. They satisfy, uniformly,

$$
 z_\pm=\pm1+b L+O(b^2),\qquad
 L=\frac{1+2M_1^2-3M_2}{4(1-M_1)},\qquad
 2\sqrt2-3\ \le\ L\ <\ 1.                                        \tag{18}
$$

Both endpoints are sharp. For central variables the sharp
upper endpoint drops to $1/2$.

**Proof.** On the compact interval divide (15) by
$\phi(z)b g/3$. The leading polynomial $1-z^2$ has two simple
zeros. By (17) the normalized perturbation and its derivative
are $O_R(b)$. This proves the count, the signs and an initial
$O(b)$ localization. Since $H_3(1)=-2$, $H_5(1)=6$, and these
polynomials are odd, the shift at either root is

$$
 b\left(\frac{3(1-M_2)}{4(1-M_1)}-\frac{1+M_1}{2}\right)+O(b^2),
$$

giving (18). The constants for the locations can be taken
absolute by doing the calculation first on $[-2,2]$.

For the upper bound put $a=M_1$, $c=M_2$,
$u_i=(1+\eta_i)x_i$, $v_i'=(1+2\eta_i)x_i^2$.
We have

$$
 3v_i'-2u_i^2-4u_i+3\ge0 ,
$$

with equality only at $x_i=1,\eta_i=0$. Indeed as a function
of $x_i$ the left side is
$(1+2\eta_i-2\eta_i^2)x_i^2-4(1+\eta_i)x_i+3$,
strictly decreasing on $[-1,1]$. At $y=\sqrt{1-2\eta_i}$
it equals

$$
 (1-y)^3(y^3+3y^2+6y+6)/2 .
$$

Averaging and using $\sum_i w_i u_i^2\ge a^2$ proves $L<1$.
A single summand of shape $d_0$ and positive coefficient has
$x=\sqrt{1-2\eta}$. As $\eta\downarrow0$, $1-a\sim3\eta^2/2$
and $1-c=4\eta^2$, so $L\to1$. In the central case $c\ge a^2$
gives $L\le(1+a)/4<1/2$. A single positive central term of
shape decreasing to $d_0$ from above gives the limiting value.

For the lower bound use $v_i'\le u_i^2\le w_i$. Given
$A=|a|\in[0,1]$, let $p\in[1/2,1]$ solve
$p^{3/2}-(1-p)^{3/2}=A$, uniquely by strict increase. Then

$$
 c\le p^2+(1-p)^2.                                                 \tag{19}
$$

To prove this, take $w$ to be a largest weight. If $w\le1/2$
then $c\le\sum w_i^2\le1/2$. For $1/2\le w\le p$, the same
sum is at most $w^2+(1-w)^2\le p^2+(1-p)^2$. For $w>p$
the other indices contribute at most $(1-w)^{3/2}$ to the
absolute first moment $\sum_i w_i|u_i|$. Thus

$$
 c\le\frac{(A+(1-w)^{3/2})^2}{w}+(1-w)^2.
$$

This is decreasing in $w$ and at $p$ gives (19).

If $A=1$ and $g>0$ we have $a=-1$ and $L\ge0$. Otherwise put
$s=\sqrt p-\sqrt{1-p}$, so $A=s(3-s^2)/2$. Substituting
(19) gives

$$
 L\ge -\frac{(1-s^2)^3}{8(1-A)}
      =-\frac{(1-s)(1+s)^3}{4(s+2)}
      \ge 2\sqrt2-3 .
$$

For the first inequality we used $1-a\ge1-A$ with a nonpositive
numerator bound. For the last one the difference from
$2\sqrt2-3$ factors as

$$
 \frac{(s+1-\sqrt2)^2\left(s^2+2\sqrt2\,s+5-2\sqrt2\right)}{4(s+2)} .
$$

Two independent central terms of shape $d_0$ with standardized
coefficients $\sqrt p,-\sqrt{1-p}$ give equality at
$s=\sqrt2-1$.

The range in (18) has no gaps. Each nonextremal example can
be joined to a standard normal by multiplying the gamma
coefficients by $t$ and supplying the missing variance by
independent normal noise, $0\le t\le1$. The moments vary
continuously and $g$ stays positive. Apply this to the pair
attaining the lower endpoint and to either family approaching
the relevant upper endpoint.

Thus the first-order range of the transition is already sharp
for two terms. At $z=1$ and at $z=-1$ both signs of the
difference occur for large $d_0$. The comparison concerns
standardized centered variables, with both signs of the weights
allowed. The single-crossing question for majorized positive
weight vectors of fixed sum uses a different normalization.
See [Yu](https://arxiv.org/abs/1607.02689v1) and
[Eriksson's crossing counts](https://airr.science/papers/ARR-2026-4N0DT1N5T795YA71/).

## 11. Excluding further sign changes

For all sufficiently large $d_0$ the two crossings in (18)
are the only sign changes on the **whole line**. More
precisely, for $g>0$ the difference is strictly negative
outside $[z_-,z_+]$ within $(-1/b,\infty)$ and strictly
positive on $(z_-,z_+)$. On $(-\infty,-1/b]$ we always
have $\Delta\le0$, with equality wherever both survival
probabilities are one. The qualification on the left matters
for sums with bounded support on that side.

The expansion in §9 gives absolute errors at remote thresholds.
To prove signs there we use a uniform curvature estimate
under exponential tilting. The transfer argument is related
to [the trace thresholds](TraceThresholds.md#4-transfers-and-the-sharp-first-order-constants).
Here we also need to change the noncentralities and treat
arbitrary independent summands and an infinite remainder.

**Curvature lemma.** Take any $F$ in (1), put

$$
 I_a=[\inf(\{0\}\cup\{a_i\}),\ \sup(\{0\}\cup\{a_i\})],
 \qquad W=F+c_1 E_1+c_2 E_2,\quad c_j\in I_a,
$$

where the $E_j$ are independent rate-one exponentials, also
independent of $F$. If $d_0$ is sufficiently large, the
density $p$ of $W$ has $p''(x)\ge0$ for $|x|\ge6$, strictly
at interior points of the support. The lower bound on $d_0$
is absolute.

Write $K(\theta)=\log E e^{\theta W}$, using real arguments
in the open interval where $1-\theta a_i>0$ for every $i$.
This is also the condition needed for the two extra scales.
Nonzero extremes of the scales are attained since
$\sum_i a_i^2<\infty$. The centered log transforms and their
derivatives of each fixed order converge locally uniformly
on the interval, by comparison in the tail with
$\sum_i a_i^2 v_i$. The log transform of the sum is given by
that series plus the normal and extra terms. For example, on
a compact subinterval the partial exponentials are uniformly
integrable by slightly enlarging the arguments within the
interval. Every interior support point $x$ has a unique tilt
with $K'(\theta)=x$. Indeed $K''>0$, a term at a finite
endpoint forces the tilted mean to diverge, and at an
infinite endpoint $K(\theta)/\theta$ tends to the corresponding
support extreme by bounding the integral on events of
positive probability. Convexity gives the same limit for
$K'$. The support is an interval, also seen by splitting
into independent summands with interval supports containing
zero and using $L^2$ convergence of the centered tail.

Tilting by $\exp(\theta W-K(\theta))$ and recentering gives
the same independent structure with parameters

$$
 a_i'=\frac{a_i}{1-\theta a_i},\qquad
 \lambda_i'=\frac{\lambda_i}{1-\theta a_i},\qquad
 c_j'=\frac{c_j}{1-\theta c_j}
$$

and with unchanged shapes and normal variance. This follows
by substitution in the transforms. Write $V=K''(\theta)$
and let $V_0$ be the tilted variance before the extra two
terms. Since the map of scales is increasing,

$$
 |c_j'|\le\sup_i |a_i'|\le b\sqrt{V_0},\qquad
 V_0\le V\le (1+2b^2)V_0,                                         \tag{20}
$$

where an empty supremum of magnitudes denotes zero.

Let $r$ be the density of $(W-x)/\sqrt V$ under this tilt.
As $b\to0$, uniformly in the tilt and the original data,
$r,r',r''$ converge uniformly to the standard normal density
and its first two derivatives. To verify this, the centered
base part standardized by $\sqrt{V_0}$ satisfies (1), so its
log characteristic function at fixed $u$ is
$-u^2/2+O_u(b)$ by the integral in §9. The extra terms have
vanishing standardized variance. By (16) and (20) the full
characteristic function is bounded by $(1+u^2/64)^{-16}$
for small $b$. Inversion and dominated convergence, also
with factors $u,u^2$, give the claim. In particular
$r(0)>1/4$, $|r'(0)|<1/4$, $|r''(0)|<1$ for small $b$.

Undoing the tilt, the sign of $p''(x)$ is the sign of

$$
 r''(0)-2T r'(0)+T^2r(0),\qquad T=\theta\sqrt V .
$$

This is positive for $|T|\ge4$. If $|T|<4$, (20) gives
$|\theta a_i|/(1-\theta a_i)\le4b$, and likewise for $c_j$.
Thus $|\theta a_i|,|\theta c_j|\le4b/(1-4b)$. On the segment
from zero to $\theta$ we have $K''=1+O(b)$ by the tilted
variance formula and the original normalization. This forces
$|\theta|\le4+O(b)$ and then $|x|\le4+O(b)$ since
$|K'(0)|\le2b$. This excludes $|x|\ge6$. Off the support
and at its endpoints nonnegativity follows from continuity
of $p''$, provided by (16). This proves the lemma.

**Increasing the remote survival probabilities.** Fix $|x|\ge6$.
Use $\zeta=iu$ and write $p_{c_1,c_2}$ for the density in
the lemma, always at the current parameters. In each of the
following variations the derivative of the log transform is
a multiple of $\zeta^3$ times the transform of the two added
terms, or an integral of such expressions. Hence the derivative
of the survival probability is the same multiple of
$p_{c_1,c_2}''(x)$. This follows from the inversion rule of
§9. Differentiating on compact interior segments is justified
by (16), since all the reciprocal factors have modulus at
most one and only a fixed polynomial in $u$ is added.

1. For a single active term vary $\lambda$ holding its variance
   contribution $w=a^2(d+2\lambda)$ and the sign of $a$ fixed.
   Its centered log transform has derivative

$$
 -\frac{\lambda a^3}{d+2\lambda}\,
                 \frac{\zeta^3}{(1-a\zeta)^2}.
$$

   Thus we can decrease $\lambda$ to zero at positive scales,
   or increase it to infinity at negative scales, without
   decreasing the survival probability. The latter limit
   gives a normal of the same variance by §2.
2. For two positive central scales $a\ge c$ transfer variance
   from $c$ to $a$ at unit speed. A normal donor is allowed,
   with $c=0$. The log derivative is

$$
 \frac{a-c}{2}\frac{\zeta^3}{(1-a\zeta)(1-c\zeta)}.
$$

   The survival probability increases weakly until the donor
   disappears. Endpoint comparisons follow by continuity.
3. For a single positive central standardized variable increase
   its scale $a$ to $b$, using shape $1/a^2$. The normal
   corresponds to $a=0$. The log derivative is

$$
 B'(a)=\zeta^3\int_0^1\frac{t^2}{(1-at\zeta)^2}\,dt .
$$

   Both added scales $at$ belong to $I_a$. Again the survival
   probability increases weakly.

For a finite sum these steps lead to $F_*$. After the first
step, transfer to a largest positive scale if one exists.
If only a normal remains, use step 3 directly. The conclusion
for infinite sums follows by finite truncation with the
missing variance assigned to a normal. Therefore
$\Delta(x)\le0$ for $|x|\ge6$.

Suppose equality holds with $0<\Pr(F_*>x)<1$. Then $x$ is
interior to the support of $F$, and remains so for small
continuous variations. Indeed the survival probability
stays strictly between zero and one. It is then interior
also for each augmented law, since zero is in the support
of the extra terms. Unless $F$ is the extremizer, some
step above increases its survival probability strictly over
a short interval. Use step 1 on any negative or noncentral
term, even starting at zero noncentrality for a negative term.
Otherwise use step 2 on a pair, or with a normal donor, if
available. For equal positive scales the factor becomes
strictly positive immediately after transfer starts. The
remaining cases use step 3. These local variations apply to
infinite sums as well, by keeping the other terms fixed.
Strict increase contradicts the weak bound just proved.
Combining with §10 on $[-6,6]$ finishes the proof.

## 12. Repeated Gaussian measurements

Let $X_1,\ldots,X_m$ be independent standard Gaussian vectors
in $\mathbb R^n$. Write

$$
 F=\sum_{j=1}^m(X_j^\top A X_j-\operatorname{tr}A+b_j^\top X_j),
 \qquad A=A^\top,\qquad 2m\operatorname{tr}(A^2)+\sum_j\|b_j\|^2=1.
$$

Set $d=m/2$ and let $D$ be the $L^2$ distance to the family

$$
 \left\{\frac{\sum_{j=1}^m ((u^\top X_j)^2-1)}{\sqrt{2m}}
                  :\|u\|=1\right\}.
$$

**Corollary 5.** The minimum of $\Pr(F>0)$ is $q(d)$ with
equality precisely on this family. With absolute constants,

$$
 D^4\ \ll\ \sqrt m\big(\Pr(F>0)-q(d)\big)
 \ \asymp\ 2\sqrt2-\sqrt m\left(8m\operatorname{tr}(A^3)
                     +6\sum_j b_j^\top A b_j\right)\ \ll\ D^2.      \tag{21}
$$

In particular the depth at zero of the vector consisting of
the $m$ observations and $\sum_j(X_jX_j^\top-I)$ equals $q(d)$.
One obtains the same depth by retaining only the sample mean
in place of the individual linear coordinates. We take each entry on or above
the matrix diagonal once.

Indeed, in a common eigenbasis each nonzero eigenvalue $w$
gives a block of shape $d$, coefficient $2w$, and noncentrality
$\sum_j b_{j,i}^2/(8w^2)$ where $i$ indexes that eigenvalue.
The kernel contributes a normal. Apply Theorem 1 and the
uniformity at the end of §9 with $\delta=1/2$. The moment in
parentheses is $E F^3$. As in §8,

$$
 D^2=2(1-u),\qquad u=\sqrt{2m}\,\lambda_{\max}(A).
$$

In the notation of §9, $\sqrt m(2/\sqrt d-E F^3)=2\sqrt2 g$.
The distance inequalities follow from (24) below.

The first local coefficient below is also the common-shape
coefficient of [Eriksson, Theorem 10](https://airr.science/papers/ARR-2026-1598PK68ZV86TVZ5/). For fixed $m$,
as $D\to0$ through positive values, the sharp
lower limit of the probability deficit divided by $D^4$ is
$d f_d(d)/(8(d+1))$, and the sharp upper limit after division
by $D^2$ is $f_d(d)/2$, allowing all dimensions. These follow
by substituting $D^2\sim r+2\lambda/d$ into (13). For example,
a bounded quotient with denominator $D^4$ requires
$r=O(D^4)$, whence $\lambda\sim d D^2/2$. The two limiting
directions add a small linear term parallel or perpendicular to the
rank-one direction. The latter requires $n\ge2$.

The crossings of §§10–11 also apply for sufficiently large
$m$. For the lower endpoint of (18) use two opposite
eigenvalues and no linear terms. For the upper endpoint
perturb a single positive eigenvalue with a small linear term
in its own direction.

## 13. Sharp bounds at a prescribed distance

The third moment in (21) can be optimized exactly, at every
distance and every sample size. Allow the dimension to vary.
Write $g=1-\sqrt m\,E F^3/(2\sqrt2)$ as above and fix
$u=1-D^2/2\in[-1,1]$.

**Theorem 6.** For $0\le u\le1$ the minimum and maximum of
$g$ are

$$
 \frac{(1-u)^2(2+u)}{2},\qquad 1-u^3+(1-u^2)^{3/2}.                 \tag{22}
$$

For $u=-s<0$ put $k=\lfloor s^{-2}\rfloor$. The extrema are

$$
 1+\frac{3s-k s^3}{2},\qquad
 1+\max\left\{\frac{3s-s^3}{2},\ s^3+(1-s^2)^{3/2}\right\}.        \tag{23}
$$

In particular we have the sharp inequalities

$$
 \frac18 D^4\ \le\ g\ \le\ \frac{9+3\sqrt3}{8}D^2.                \tag{24}
$$

Consequently, taking the infimum and supremum over all
admissible data of §12 with $D>0$ at each $m$, we have

$$
 \begin{aligned}
 \lim_{m\to\infty}\inf\frac{\sqrt m\,(\Pr(F>0)-q(d))}{D^4}
   &=\frac{1}{24\sqrt\pi},\\
 \lim_{m\to\infty}\sup\frac{\sqrt m\,(\Pr(F>0)-q(d))}{D^2}
   &=\frac{3+\sqrt3}{8\sqrt\pi}.
 \end{aligned}                                                     \tag{25}
$$

**Proof.** Let $x_i$ be the eigenvalues of $\sqrt{2m} A$,
including zeros, and put $l_i=\sum_j b_{j,i}^2$ in the same
basis. Write $w_i=x_i^2+l_i$. Thus $\sum w_i=1$ and

$$
 1-g=\sum_i (x_i^3+3x_i l_i/2),\qquad \max_i x_i=u .
$$

Every such list is realizable, for example by putting the
linear energy into the first observation. A group of total
weight $W$ contributes at most $W^{3/2}$ in absolute value,
since

$$
 w_i^3-(x_i^3+3x_i l_i/2)^2=l_i^2(3x_i^2+4l_i)/4\ge0.
$$

For $u\ge0$, the sum giving $1-g$ is at most
$u(1+\sum l_i/2)\le u(3-u^2)/2$, attained with a single
eigenvalue $u$ and $l_1=1-u^2$. On the other hand its
$u$ term is at least $u^3$ and the other weights total at
most $1-u^2$. Use the group estimate and attain the bound
with eigenvalues $u,-\sqrt{1-u^2}$ and no linear part.

For $u=-s<0$, write $y_i=-x_i\ge s$. We have $n\le k$ and

$$
 y_i^3+3y_i l_i/2-(3s w_i-s^3)/2
   = (y_i-s)^2(2y_i+s)/2+3(y_i-s)l_i/2 .
$$

Sum this identity for the lower bound in (23). Use $k$ copies
of $-s$ and distribute the remaining linear energy arbitrarily
to attain it. For the upper bound a single coordinate gives
the first expression in the maximum. With at least two
coordinates take $y_1=s$, write $r=\sqrt{1-w_1}$ and
$t=\sqrt{1-s^2}$. Then $s\le r\le t$. By the group estimate

$$
 g-1\le s^3+3s(t^2-r^2)/2+r^3\le s^3+t^3,
$$

since $r^3-3sr^2/2$ increases for $r\ge s$. Use the two
eigenvalues $-s,-t$ to attain this bound when $t\ge s$.
When $t<s$, the second expression inside the maximum
is no larger than the first, as $t^3\le3st^2/2$.

For $u\le0$ we have $1-u\le g\le2$ by the moment formula,
giving (24) with lower equality at $u=-1$. For $u\ge0$ the
lower bound follows at once from (22). If $u<1$, write
$v=\sqrt{1-u^2}$, $R=\sqrt3$. The maximum of $2g/D^2$ is

$$
 1+u+u^2+(1+u)v\le
 1+u+u^2+(1+u)(2-Ru)
 =\frac{9+3R}{4}-(R-1)(u-R/2)^2.
$$

Here $Ru+v\le2$ by Cauchy–Schwarz, with equality at
$u=R/2$, $v=1/2$. This proves the upper equality case for
(24). At $u=1$ both sides vanish. Finally (14) gives
$\sqrt m(\Pr(F>0)-q(d))=g(1+O(1/m))/(3\sqrt\pi)$ uniformly.
Taking extrema via (24) proves (25).

See the [verification record](GammaSignsVerification.md) for
the literature comparison and the scope of the independent
checks and Lean proofs.
