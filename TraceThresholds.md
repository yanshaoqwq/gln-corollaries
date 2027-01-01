# Modes, inflection points and thresholds for Gaussian trace estimation

[Colbrook](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/65c865e13754b1687ab3794ab22db9cd8550304c/references/colbrook-transfer-2026-09-11/manuscripts/04_gamma_auxiliary_counterexamples.tex) disproved the
upper bounds in [Hallman's Conjectures 1 and 2](https://arxiv.org/pdf/2411.15454v1#page=9).
Stepaniants proved [Conjecture 3](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/65c865e13754b1687ab3794ab22db9cd8550304c/randomized-and-low-rank-approximation/RA-12/solution.md) and
[Conjecture 4](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/65c865e13754b1687ab3794ab22db9cd8550304c/randomized-and-low-rank-approximation/RA-13/solution.md) at the stated trace thresholds.
These results and the key identities used below are recorded
in *Open Problems in NLA* on 11 September 2026.

We study the cutoffs for arbitrary augmented pairs. We give
replacement upper bounds with sharp first-order constants and
a counterexample using three exponentials of scales $1,1,1/2$.
We also give a path using small positive recipients for the
signed trace bound and show sharpness of the individual-tail
cutoffs along paths to the extremal spectra. See the
[detailed comparison](TraceThresholdsVerification.md#inputs-and-related-work).

## 1. The thresholds

Write $G_d$ for a gamma variable of shape $d>0$ and rate one,
$E$ for a rate-one exponential and $Z$ for a standard normal.
All summands are independent. Consider finite sums

$$
 Q=\sum_i a_i G_{d_i},\qquad
 m=\sum_i d_i a_i,\qquad v=\sum_i d_i a_i^2,\qquad
 |a_i|\le h,\quad v>0.
$$

Here $h$ bounds the **scales**. A coefficient $c$ on a variable
of rate $\beta$ becomes $a=c/\beta$. For any $j\ne k$ form

$$
 W=Q+a_j E+a_k E'.
$$

The two added exponentials are independent of the original
sum. We allow zero coefficients. We use the usual unimodal
version of a density, with the mode at the support endpoint
if it is decreasing from that endpoint. We count inflections
by changes of convexity. All curvature statements below also
hold in the distributional sense on the indicated open tails.

**Theorem 1.** The following bounds hold for every choice of
positive shapes.

* For nonnegative coefficients, the mode of $W$ lies in
  $[m-h,m+2h]$.
* For signed coefficients the density of $W-m$ is convex
  outside $[-T,T]$, where

$$
 T=3h+\sqrt{v+h^2}.                                                \tag{1}
$$

* For nonnegative coefficients the right tail is already
  convex beyond $2h+\sqrt{v+2h^2}$.

The coefficient $1$ in the mode lower bound and the coefficient
$2$ in its upper bound cannot be decreased. In (1), the
coefficient $3$ of $h$ is best possible as $h/\sqrt v\to0$,
and likewise $2$ for the nonnegative right tail. These sharpness
statements already hold for common shapes. They concern the
first-order term beyond $\sqrt v$ in the curvature bounds.
We do not determine the optimal cutoff for every fixed $v,h$.

In [Hallman's notation](https://arxiv.org/pdf/2411.15454v1#page=7),
the relative class has $m=1$, $h=1/\mu$, $a_i\ge0$.
The mode cutoffs in Conjecture 1 are $1\pm h$. The absolute
class has $v=\phi^2$, $h=\lambda$, and the proposed upper
inflection cutoff in Conjecture 2 is $h+\sqrt{v+h^2}$.
Sections 2 and 3 separate the failures from the valid bounds.
Sections 4 and 5 give the probability comparisons and
sharpness examples. Section 6 gives the trace inequalities.

## 2. A common counterexample

Let $Q=E_1+E_2+E_3/2$, and add the exponentials in the
first two positions. Then $m=5/2$, $v=9/4$, $h=1$ and
$W$ has the law of $G_4+E_3/2$. Its density on $x>0$ is

$$
 f(x)=\frac{e^{-x}}3\left(x^3-3x^2+6x-6+6e^{-x}\right).              \tag{2}
$$

Indeed convolving gives $e^{-2x}\int_0^x t^3 e^t\,dt/3$.
The derivatives satisfy

$$
 \begin{aligned}
 3e^x f'(x)&=-x^3+6x^2-12x+12-12e^{-x},\\
 3e^x f''(x)&=x^3-9x^2+24x-24+24e^{-x}.
 \end{aligned}                                                       \tag{3}
$$

At $x=7/2=m+h$ the first expression is $5/8-12e^{-7/2}>0$.
For example $e>8/3$ and $e^{1/2}>3/2$ suffice. The density
is unimodal, also immediate here from log concavity of the two
convolved densities. Thus the mode exceeds $7/2$. Divide all
scales by $5/2$. This gives $\alpha=\beta=1$, $\mu=5/2$,
with mode strictly above $1+1/\mu$ in Conjecture 1.

At $x=16/3$ the second expression is
$-8/27+24e^{-16/3}<0$, using $e^5>(8/3)^5>81$. But

$$
 x-m=\frac{17}6>1+\frac{\sqrt{13}}2=h+\sqrt{v+h^2}.
$$

Since $f''$ is eventually positive, there is an inflection
strictly beyond the proposed cutoff. This contradicts Conjecture 2
with $\alpha=\beta=1$, $\lambda=1$, $\phi=3/2$, without
rescaling. Both examples use the common shape corresponding to two
Gaussian probes.

## 3. Two derivative identities at an extremum

The mode argument uses the identity of
[Stepaniants, RA-12, Lemma 2](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/65c865e13754b1687ab3794ab22db9cd8550304c/randomized-and-low-rank-approximation/RA-12/solution.md).
Equation (7) is the finite-sum form of
[Stepaniants, RA-13, equation (6)](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/65c865e13754b1687ab3794ab22db9cd8550304c/randomized-and-low-rank-approximation/RA-13/solution.md).
We prove the estimates first with a small independent Gaussian
added. Let $X=\sum_i a_i G_{d_i}+\tau Z$ with $\tau>0$, dropping
zero terms. Denote its mean by $M$, its variance by $V$, its
density by $p$, and the density of $X+a_iE$ by $p_i$. In this
section the list includes any added gamma terms.

We use [Kwaśnicki, Corollary 1.2](https://arxiv.org/pdf/1710.11023v3#page=3).
The Lévy density $\nu$ of the gamma part satisfies for $x>0$

$$
 x\nu(\pm x)=\sum_{\pm a_i>0}d_i e^{-x/|a_i|},
$$

as follows by integrating the gamma log transform. Both functions
are completely monotone, and the integrability condition at
zero follows from their boundedness. We use the converse
in that corollary and its explicit consequence for infinitely
divisible distributions with a Gaussian part. Equivalently,
choose the drift and constant for the stated transform and
use uniqueness of Fourier transforms. Thus the smoothed law
is weakly bell-shaped. Its density is smooth and tends to
zero at both ends, so $p$ is bell-shaped. In particular
$p'$ has one sign change and $p''$
has two. The latter has signs $+,-,+$, with the transitions
at the global maximum and minimum of $p'$, in that order.
Indeed $p'$ vanishes at both ends, takes both signs, and a
change from increase to decrease and back is necessary.
The Gaussian convolution is real analytic, so no intervals
of zeros intervene.

Two elementary identities are

$$
 xp(x)=\sum_i d_i a_i p_i(x)-\tau^2p'(x),\qquad
 p_i+a_i p_i'=p.                                                    \tag{4}
$$

The first follows by weighting each gamma density by its
argument, which raises its shape by one with factor $d_i$,
and by differentiating the Gaussian kernel for the normal
term. The second follows by convolving with the signed scale
$a_i E$, or from its characteristic function. In particular

$$
 (x-M)p=-\sum_i d_i a_i^2 p_i'-\tau^2p'.                            \tag{5}
$$

**At a mode.** Set $D_i=1-p_i/p$ there. Since $p_i$ averages
translates of $p$, each $D_i\ge0$. From (4) and its derivative,

$$
 M-x=\sum_i d_i a_i D_i,\qquad
 \sum_i d_i D_i=1+\tau^2 p''/p\le1 .                               \tag{6}
$$

For $0\le a_i\le h$ this gives $M-h\le x\le M$. Applied to
$W+\tau Z$ it gives $m-h\le x\le m+2h$.

**At the right inflection.** Now $p'<0$, $p''=0$, $p'''\ge0$
at the global minimum of $p'$. Take $D_i=1-p_i'/p'$.
Again $D_i\ge0$, this time because $p_i'$ averages translates
of $p'$ and the denominator is negative. Differentiating (4)
twice gives

$$
 \sum_i d_i D_i=2+\tau^2p'''/p'\le2 .
$$

Put $u=x-M$, $y=-p/p'$. The first derivative of (4) and
equation (5) give, respectively,

$$
 y=u+\sum_i d_i a_iD_i,\qquad
 uy=V-\sum_i d_i a_i^2D_i .
$$

Eliminating $y$ yields

$$
 u^2+\sum_i d_i D_i\,a_i(u+a_i)=V.                                 \tag{7}
$$

When the scales are nonnegative this implies $u\le\sqrt V$
by considering $u>0$. For signed scales, if $u\ge 2h$ then
$a_i(u+a_i)\ge-h(u-h)$, since $(a_i+h)(u+a_i-h)\ge0$.
Thus $(u-h)^2\le V-h^2$. For $W+\tau Z$ we have
$V\le v+2h^2+\tau^2$, so in both cases $u\ge2h$ and $u<2h$
we obtain

$$
 x-m\le 3h+\sqrt{v+h^2+\tau^2}.
$$

Reflection gives the other tail. For nonnegative scales
$M-m\le2h$ and $u\le\sqrt V$ give the stated improvement.

Let $\tau$ decrease to zero. On every open tail strictly
beyond a claimed cutoff, the appropriate derivative sign
passes to the limit against nonnegative smooth tests of
compact support. This gives the monotonicity and convexity
assertions there. For the mode one can also take a subsequence
of the smoothed modes converging in the stated interval.
The density is nondecreasing to the left of the limit and
nonincreasing to the right. For a nonnegative gamma sum its
density on $(0,\infty)$ is real analytic and has no plateau.
Indeed conditional on the Dirichlet proportions it is a gamma
density with scale between the smallest and largest positive
scales, by the common-rate gamma representation. This includes
the possibility of an endpoint mode. Theorem 1 follows.

## 4. Transfers and the sharp first-order constants

Here we give the probability interpretation of Theorem 1.
For common shape $d$, write two of the scales as $a\ge b$.
In a **mean-preserving transfer** increase $a$ and decrease
$b$ at unit speed, starting with nonnegative scales and keeping
them nonnegative. In a **variance-preserving transfer** increase
$a^2$ and decrease $b^2$ at unit speed, keeping their signs and
$a\ge b$ on the path. The latter includes moving squared weight
from a negative scale to a positive one. Denote the transfer
parameter by $t$.

Let $P_t(x)$ denote the cdf of the current sum, uncentered
in the first case, centered by its current mean in the second.
Let $p_t$ be the density with the independent extra terms
$aE+bE'$ added to that same random variable. Then

$$
 \begin{aligned}
 \partial_t P_t(x)&=d(a-b)p_t'(x) &&\text{at fixed mean},\\
 \partial_t P_t(x)&=-\frac d2(a-b)p_t''(x) &&\text{at fixed variance}.
 \end{aligned}                                                       \tag{8}
$$

These are the transform identities of
[Hallman, Appendices A.1 and A.2](https://arxiv.org/pdf/2411.15454v1#page=13).
For the first see also
[Roosta-Khorasani and Székely](https://arxiv.org/abs/1601.04731v1).
To check them take $z$ purely imaginary. The derivatives of
the log transforms are respectively

$$
 \frac{d(a-b)z^2}{(1-az)(1-bz)},\qquad
 \frac{d(a-b)z^3}{2(1-az)(1-bz)}.
$$

The denominators supply the two exponentials. In the convention
$E e^{zX}$ a density derivative gives the multiplier $-z$.
Integrating the density identities once gives (8).

For precision, these calculations always hold with an independent
$\tau Z$ included on both sides. Fourier inversion and
differentiation on compact subintervals of the path interior are
then justified by Gaussian decay. In applying Theorem 1, first
take strict thresholds with the smoothing correction in §3.
Integrate (8), extend to endpoints by continuity in distribution,
and let $\tau\downarrow0$. The sums have no atoms, so the
comparison extends to the boundary thresholds.

It follows that at fixed mean the upper tail increases weakly
above $m+2h$ and the lower tail increases weakly below $m-h$.
At fixed variance the upper tail increases weakly beyond (1),
and already beyond $2h+\sqrt{v+2h^2}$ for nonnegative scales.
The same cdf direction holds at the far negative end in the
signed case. These apply to every chain of the stated transfers
with a common cap. They give sufficient cutoffs for the
majorization comparisons by
[Hallman's Lemmas 1 and 2](https://arxiv.org/pdf/2411.15454v1#page=5).
The extremal comparisons in §5 below use explicit paths.

**Actual reversals.** In §2, deform the equal pair to
$(1+t,1-t)$ at fixed mean, or to
$(\sqrt{1+t},\sqrt{1-t})$ at fixed variance. At a threshold
slightly above $7/2$ in the first case and at $17/6$ after
centering in the second, the respective signs $p_t'>0$ and
$p_t''<0$ persist for all small $t>0$. Here the unsmoothed
identities apply directly by the gamma density formula on the
interior of its support. In either case (8) gives a strictly
**decreasing upper tail** under the transfer. The threshold
remains strictly above the proposed cutoff even with the
slightly increased cap. This refutes using the proposed upper
cutoffs for all pairwise comparisons.

**Sharpness.** For the lower mode bound take equal positive
scales $h$, total shape greater than one, and two added zero
scales. The mode is $m-h$.

For the other assertions fix a finite vector $c$ of scales of
absolute value at most one with $c_1=c_2=1$. Use common shape
$n$ tending through the positive integers to infinity and
augment at positions 1 and 2. Write

$$
 B=\sum_i c_i^2,\qquad R=\frac{\sum_i c_i^3}{B},\qquad
 s=\sqrt{nB},\qquad m=n\sum_i c_i .
$$

The mode and the right inflection of the augmented law satisfy

$$
 x_{\rm mode}=m+2-R+O_c(1/s),\qquad
 x_{\rm right}=m+s+2-R+O_c(1/s).                                  \tag{9}
$$

For a direct proof let $\varphi$ denote the standard normal
density and $H_j=(-1)^j\varphi^{(j)}/\varphi$. The density
of $(W-m)/s$ is

$$
 \varphi(z)\left[1+\frac{2 H_1(z)+(R/3) H_3(z)}s\right]+O_c(s^{-2}),
$$

also through three derivatives. Indeed, at frequency $u$ the
log characteristic function on $|u|\le s^{1/8}$ is

$$
 -u^2/2+\big(2iu+R(iu)^3/3\big)/s
     +O_c((u^2+u^4)/s^2).
$$

After exponentiating, the remainder is bounded by a constant
times $s^{-2}(u^2+u^4+u^6)e^{-u^2/2}$. Outside that range
the two unit scales alone bound the modulus by
$(1+u^2/s^2)^{-n}$. Up to $s$ this is bounded by
$e^{-u^2/(2B)}$. Beyond $s$ use $1+y^2\ge 2y$ for $y\ge1$
with $y=|u|/s$. These bounds give the expansion by inversion
with the stated derivatives. The zeros of the first and
second density derivatives near $0$ and $1$ are simple.
The shifts in standardized units are $(2-R)/s+O_c(s^{-2})$
in both cases, using $H_2(0)=-1$, $H_4(0)=3$, $H_3(1)=-2$
and $H_5(1)=6$. The sign patterns follow also by taking the
Gaussian smoothing limit in §3. This proves (9).

With $k^3$ further scales $1/k$ we have $R=3/(2+k)\to0$.
With $k$ further scales $-1$ we have $R=(2-k)/(2+k)\to-1$.
First fix $k$, then let $n$ grow. This proves all the asserted
upper sharpness statements. The same examples prove sharpness
of the upper first-order constants for general transfers.
Choose a threshold with a smaller shift strictly below the
mode or the right inflection in (9), and perturb the equal
pair as in the reversals above. The derivative signs used
there persist by Fourier inversion for large fixed $n$.
The cap of the perturbed pair tends to one.

## 5. Smaller cutoffs along paths to the extremizer

The failures in §2 do not propagate to
[Hallman's Conjectures 3 and 4](https://arxiv.org/pdf/2411.15454v1#page=11).
We give proofs of both results of Stepaniants. We use his
choice of a smallest positive donor in the positive part of
the argument. For signed spectra we first divide the negative
variance among arbitrarily small positive scales.

**Lemma 2.** Suppose every active scale is positive and the
transfer takes weight from a smallest active scale $b$ to a
scale $a\ge b$. Then the augmented mode is at most $m+a$.
The right inflection of the augmented law after subtracting
$m$ is at most

$$
 a+\sqrt{v+a^2}.                                                     \tag{10}
$$

**Proof.** Here no Gaussian smoothing is needed in the
identities. The augmented shape sum is greater than two.
The density and its first derivative tend to zero at the
left endpoint, by the conditional gamma representation of
§3. The density is analytic in the interior, and all
derivatives decay exponentially at infinity. Its first and
second derivatives have at most one and two sign changes
there, respectively, since the smoothed derivatives converge
at interior points. This last convergence follows by
localizing with a smooth cutoff about each point and bounding
the contribution away from it by Gaussian kernel derivatives.
The endpoint values force the full sign patterns. Hence the
mode and the minimum of the first derivative are interior
and the latter gives the right change to convexity.

In (6) the sum of the $d_i D_i$ now equals one, so
$M-x\ge b$ at the mode, where $M=m+a+b$. In (7) that sum is
two. At the right inflection, if $u=x-M\ge0$, each term
$a_i(u+a_i)$ is at least $b(u+b)$. Therefore

$$
 (u+b)^2\le V-b^2=v+a^2.
$$

For $u<0$ the conclusion also follows since $b\le a$.
This proves the lemma.

Along positive transfers the unsmoothed formulas (8) hold
on the support interior by differentiating the conditional
gamma formula, locally in the nonzero scales. Equivalently
pass from the smoothed identities on compact interior path
segments by the localization just used. The density formulas
and their derivatives are uniform on such segments since
the positive scales stay in a compact subinterval of
$(0,\infty)$. At or below the lower endpoint the uncentered
cdf is zero. For the centered right-tail applications the
evaluation point is always interior.

**Theorem 3.** For fixed common shape $d$, let $C_1$ be the
nonnegative capped sum filled to total mean $m>0$, and $C_2$
the nonnegative capped sum filled to variance $v>0$. More
explicitly, for $r=1,2$ put $B_1=m/d$, $B_2=v/d$ and
$k_r=\lfloor B_r/h^r\rfloor$. Use $k_r$ scales $h$ and one
remaining scale $(B_r-k_r h^r)^{1/r}$, dropping a zero.

For nonnegative $Q$ of mean $m$, and $t\ge h$,

$$
 \Pr(|Q-m|\ge t)\le\Pr(|C_1-m|\ge t)
             \le\Pr(|hG_{m/h}-m|\ge t).                           \tag{11}
$$

Each inequality holds on the two tails separately. For
signed $Q$ of variance $v$ and $t\ge h+\sqrt{v+h^2}$,

$$
 \Pr(Q-m\ge t)\le\Pr(C_2-E C_2\ge t)
           \le\Pr(hG_{v/h^2}-v/h\ge t).                           \tag{12}
$$

The same bounds hold for $\Pr(m-Q\ge t)$. In (11) and (12)
the direct comparisons with a single gamma variable hold
even for arbitrary positive shapes.

**Proof.** First take a nonnegative vector. While two or more
interior scales remain, take from a smallest positive scale
and give to a largest scale strictly below $h$. Stop each
step when the donor reaches zero or the recipient reaches
$h$. This is a finite procedure, for either ordinary or squared
scales. Lemma 2 and (8) show that the upper tails increase
weakly at the stated thresholds. For the lower tail in (11)
use (6) or Theorem 1. This proves the first comparisons for
nonnegative vectors.

Now allow negative scales in (12). Fix $t>h+\sqrt{v+h^2}$
and choose $0<\epsilon<h$ with
$t>\epsilon+h+\sqrt{v+h^2}$. Transfer the square of each
negative scale to fresh initially zero positions in portions
of at most $\epsilon^2$, until the negative scale vanishes.
Use a positive recipient in each transfer. This takes only
finitely many steps. In every step the two added scales have
sum at most $\epsilon$, so the proof of (7) gives the right
convexity cutoff

$$
 \epsilon+h+\sqrt{v+h^2+\tau^2}
$$

for the smoothed centered sum with the two extra terms.
For sufficiently small $\tau$ this is below $t$. Hence
(8) and passage to the limit compare the original sum to
a nonnegative sum at the same variance. Compress the latter
as before. Continuity gives the assertion at the threshold.
Apply the result to $-Q$ for the opposite tail.

Finally, split each gamma variable in $C_r$ into $N$ independent
variables of common shape $d/N$ and compress again. Each
compression increases the relevant tail weakly. In the limit
the full scales $h$ give total shape $m/h$ or $v/h^2$,
respectively. The possible remaining scale is bounded by $h$
and its mean and variance tend to zero. This proves the second
comparisons by convergence in law. For arbitrary shapes first
approximate the finite list by positive rational shapes,
split into a common shape and use the direct comparisons.
Pass to the limit with strict thresholds first, then use
continuity. This proves Theorem 3.

**Sharpness for the individual tails.** The smaller cutoffs in
(11) and (12) are also sharp in a uniform sense. Keep $d,h$
fixed and take an integer $r\ge3$ with $rd>2$. Start with $r$
scales $h$, except for two scales $h-\delta,h-\delta$. For
small $\delta>0$ a single transfer fills one of those scales
to $h$, giving exactly $C_1$ or $C_2$, according to the
constraint. The maximum scale stays $h$ throughout. As
$\delta\downarrow0$ the entire augmented path tends to
$h G_{rd+2}$. Its limiting mode and right inflection, relative
to the original mean $rdh$, are

$$
 h,\qquad h+\sqrt{rdh^2+h^2}.
$$

Indeed for a gamma density of shape $q>2$ and scale $h$
the mode is $(q-1)h$ and the right inflection is
$(q-1+\sqrt{q-1})h$. At any fixed threshold sufficiently
close to, but strictly below, the corresponding limit, the
slope is positive or the curvature negative, respectively.
The signs persist uniformly along the short path by the
conditional gamma formula. Thus the original upper tail
strictly exceeds the capped upper tail there, by (8).

For the lower tail of (11) use $r$ full scales and append
two scales $\delta,\delta$, to be combined into $2\delta$.
The augmented path tends to $hG_{rd}$, whose mode is
$rdh-h$. At distance just below $h$ to the left of the
original mean the density derivative is negative throughout
the path for small $\delta$. Indeed it is the convolution
of the bounded continuous derivative of the $hG_{rd}$
density with laws tending uniformly to a point mass at
zero. Now (8) gives a strictly smaller capped lower tail.
These examples rule out reducing either individual-tail
threshold by a fixed positive multiple of $h$ uniformly.
They do not address optimality of the two-sided cutoffs.

## 6. Trace estimation

For a nonzero real symmetric $A$ and $n\ge1$ independent
standard Gaussian probes $Z_j$, put

$$
 T_n(A)=\frac1n\sum_{j=1}^n Z_j^\top A Z_j .
$$

Its scales are $2\lambda_i(A)/n$ with common shape $n/2$.
The following statements use Hallman's two extremal matrices
[(2) and (3)](https://arxiv.org/pdf/2411.15454v1#page=3).

**Relative error.** Let $A$ be positive semidefinite and
$r=\operatorname{tr}A/\|A\|_{\rm op}$. Let $B$ have
$\lfloor r\rfloor$ eigenvalues $1/r$ and the possible
remaining eigenvalue $(r-\lfloor r\rfloor)/r$. Then for
$\epsilon\ge 2/(nr)$,

$$
 \Pr\left(\left|\frac{T_n(A)}{\operatorname{tr} A}-1\right|
       \ge\epsilon\right)
 \le \Pr(|T_n(B)-1|\ge\epsilon)
 \le \Pr\left(\left|\frac{2G_{nr/2}}{nr}-1\right|\ge\epsilon\right).
$$

Indeed apply (11) with mean one and $h=2/(nr)$.
This proves Conjecture 3.

**Absolute error.** Write $L=\|A\|_{\rm op}$,
$S=\|A\|_{\rm F}$, $\rho=S^2/L^2$. Let $C$ have
$\lfloor\rho\rfloor$ eigenvalues $L$ and the possible
remaining eigenvalue $L\sqrt{\rho-\lfloor\rho\rfloor}$.
For

$$
 \epsilon\ge\frac{2L}n+\sqrt{\frac{2S^2}n+\frac{4L^2}{n^2}}
$$

we have

$$
 \begin{aligned}
 \Pr(|T_n(A)-\operatorname{tr}A|\ge\epsilon)
 &\le 2\Pr(T_n(C)-\operatorname{tr}C\ge\epsilon)\\
 &\le 2\Pr\left(\frac{2L}n(G_{n\rho/2}-n\rho/2)\ge\epsilon\right).
 \end{aligned}
$$

Apply (12) to $A$ and $-A$ with $h=2L/n$, $v=2S^2/n$,
and add the bounds. This proves Conjecture 4.

The intermediate matrices realize the worst individual tails
in their respective capped classes, with reflection for the
lower tail in the absolute case. The factor of two above
comes from bounding two tails separately. We make no claim
that the two-sided absolute error is maximized by $C$.

See the [verification record](TraceThresholdsVerification.md)
for comparisons, the scope of the Lean proofs and independent
finite checks.
