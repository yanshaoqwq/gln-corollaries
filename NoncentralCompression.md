# Matching $2N+1$ moments with $N$ noncentral gamma terms

**yanshao**  ·  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

> All contributions to these manuscripts and their accompanying original code were made by GPT-6.3 Astra. No human has reviewed the work. yanshao is listed as author in name only.
>
> 声明：均由gpt6.3astra贡献，未经人工审核，作者仅挂名。

[Index](README.md) · [Original file](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/NoncentralCompression.md) · [PDF](papers/14-NoncentralCompression.pdf)

Every centered Gaussian quadratic polynomial has a fit with at most
$N$ distinct scales matching its moments through order $2N+1$.
We count a residual linear Gaussian as one scale. The fit can use
the original Gaussian coordinates and keep each eigenvalue between
zero and its original value. Matching one more moment can require
another scale, even for positive quadratic forms after centering.

We prove this for sums of independent noncentral gamma variables.
The main step is a second-order variation at a **central** term.
It supplies the missing interpolation direction with a prescribed
sign. A Hermite interpolation identity gives exactly that sign
on both sides of zero.

## 1. Laws and results

Let $J$ have the Poisson law of mean $\lambda\ge0$. Conditionally on
$J$, let $Y(d,\lambda)$ have the rate-one gamma law of shape $d+J$.
For $d>0$, a real scale $x\ne0$ and $b\ge0$, set

$$
 X(d,x,b)=x\big(Y(d,b/x^2)-d-b/x^2\big).
$$

Define $X(d,0,b)$ to be centered normal of variance $2b$, including
the zero variable when $b=0$. Conditioning on $J$ gives the log
moment generating function near zero, valid also at $x=0$,

$$
 K_{d,x,b}(z)=d[-\log(1-xz)-xz]+\frac{bz^2}{1-xz}.                 \tag{1}
$$

Take independent terms in
$F=\sum_i X(d_i,x_i,b_i)$, where

$$
 d_i\ge D>0,\qquad b_i\ge0,\qquad
 V=\sum_i(d_i x_i^2+2b_i)<\infty.                                \tag{2}
$$

The sum can be finite or countable, with convergence in $L^2$.
An independent normal is represented by one zero scale. At equal
scales add the shapes and $b$ parameters. Ignore zero variables.
After combining, let $C$ count nonzero scales with $b=0$, $T$
nonzero scales with $b>0$, and $g$ be one if the normal variance
is positive and zero otherwise. Our term count is $C+T+g$.

**Theorem 1 (sharp moment order).** For every integer $N\ge1$
there is a fit $U$ of the same kind with

$$
 C+T+g\le N,\qquad
 \mathbb E U^j=\mathbb E F^j\quad(0\le j\le2N+1).                 \tag{3}
$$

Use only finitely many original summands, with their original
shapes before combining equal scales. Each retained scale $x_i$
can be replaced by a point on the closed segment from $0$ to $x_i$.
The parameters $b_i$ may change. In particular, one-sided and
two-sided scale caps, the shape floor and any common shape lattice
$D\mathbb N$ are preserved.

For each $N$, a sum of $N+1$ central terms at distinct positive
scales has **no** fit with $N$ terms matching through order
$2N+2$, even with arbitrary positive fitted shapes and signs.

**Theorem 2 (weighted count).** For an integer $n\ge1$, matching
through order $n+2$ is possible with both

$$
 C+T+g\le\left\lceil\frac{n+1}{2}\right\rceil,\qquad
 C+2T+g\le n+1.                                                   \tag{4}
$$

Here the output scales may move freely on the real line. The
fixed-shape assertion still holds. The first bound is best possible
even with unrestricted positive fitted shapes. The second is best
possible when the fits have shapes in $D\mathbb N$.

For instance, two terms suffice through the fifth moment. If the
fit must be central, [three can be necessary](GammaFifth.md#7-a-quantitative-obstruction-to-fitting-only-two-terms).
The additional freedom to introduce noncentrality is essential.

**Theorem 3 (uniform approximation).** Define $H(q)=(1-q^2)/(1+q^2)$
and let $q_*\in(0,1)$ be the unique solution of
$q_*^2=H(q_*)^D$. Put

$$
 \rho_D=q_*^2,\qquad
 \alpha=\left(1+\frac{2Dq_*^2}{1-q_*^4}\right)^{-1}.
$$

The fit in (3) at variance one has
$d_{\rm TV}(F,U)\le C_D e^{-c_D N}$, where
$d_{\rm TV}(F,U)=\sup_E|\Pr(F\in E)-\Pr(U\in E)|$ over Borel sets.
Alternatively, for $L=\lfloor\alpha N\rfloor$ there is an $N$-term
fit with the same scale and shape restrictions as in Theorem 1 and

$$
 d_{\rm TV}(F,U)\le C_D\rho_D^N,\qquad
 \mathbb E U^j=\mathbb E F^j\quad (0\le j\le 2(N-L)+1).            \tag{5}
$$

For $D=1/2$, $\rho_D$ is the positive root of
$\rho^3+\rho^2+\rho=1$, about $0.543689$. Exponential order in
$N$ is necessary in the worst case. We do not claim the optimal
base. The constructions use extrema on finite-dimensional compact
sets and give no algorithmic complexity bound.

### Gaussian coordinates

Diagonalize the quadratic part of a centered Gaussian polynomial
of degree at most two. For a standard normal $Z$,

$$
 \frac{x}{2}(Z^2-1)+aZ\ \stackrel{\rm law}{=}\ X(1/2,x,a^2/2).
$$

For $x\ne0$ this follows by completing the square, with Poisson
mean $a^2/(2x^2)$. At zero it is the normal convention. Hence
(3) can retain individual coordinates, even when an eigenvalue
has multiplicity greater than one. The bound concerns distinct
scales. It gives no bound in terms of $N$ alone on the number of
coordinates, and a homogeneous input can acquire linear terms.

## 2. Moment coordinates and the finite problem

Write $p_j(F)=\kappa_{j+2}(F)/(j+2)!$ for $j\ge0$. By (1),

$$
 p_j(F)=\sum_i\left(\frac{d_i x_i^{j+2}}{j+2}+b_i x_i^j\right),
 \qquad 0^0=1.                                                    \tag{6}
$$

In particular $p_0=V/2$. If $V>0$, all scales have modulus at most
$\sqrt{V/D}$. On any closed disk of radius less than $\sqrt{D/V}$,
the summands in (1) are bounded by a constant times
$|z|^2(d_i x_i^2+b_i)$. This gives local uniform convergence.
For small real $z$, the same bound with $2z$ gives uniform
integrability of the exponentials of the partial sums. Thus (6)
holds for countable sums. The zero-variance case is immediate.
The triangular moment-cumulant relations for centered laws identify
matching $p_0,\ldots,p_n$ with ordinary matching through $n+2$.

For example, take two independent central terms of common shape
$d$ at $1$ and $-1/2$. The single term $X(d,1/2,d/2)$ has the
same $p_0=5d/8$ and $p_1=7d/24$. The fourth cumulants differ,
since $p_2$ is $17d/64$ for the pair and $9d/64$ for the fit.

For a polynomial $f$ use the linear functional

$$
 A_{d,x,b}(f)=d\int_0^x s f(s)\,ds+b f(x).
$$

Its value on $s^j$ is one summand in (6), for either sign of $x$.
In particular it is positive on nonnegative polynomials, since
the oriented integral uses density $|s|$ on the segment.

First suppose the input is finite. Hold all $d_i$ fixed, constrain
each scale to its own segment, and vary $b_i\ge0$. The fiber fixing
$p_0,\ldots,p_{2N-1}$ is nonempty and compact. Indeed the constraints
are polynomial and $p_0$ bounds every $b_i$. Minimize $p_{2N}$
on it. We show that this minimizer uses at most $N$ terms.

## 3. The second-order descent

Suppose the minimizer has at least $N+1$ distinct active locations.
Select a set $S$ of exactly $N+1$ of them, possibly including zero.
At each selected location choose one active summand and leave all
other summands fixed. Even at a repeated scale we can move this
single summand. Write $x,d,b$ for its current parameters, and put

$$
 \Delta_x=\prod_{y\in S\setminus\{x\}}(x-y).
$$

### Interpolation with the required signs

There are real $a_x$ such that for all $\deg f\le2N$,

$$
 -[s^{2N}]f=\sum_{x\in S}
      \left(a_x f(x)-\frac{x}{\Delta_x^2}f'(x)\right).           \tag{7}
$$

Indeed, on degree at most $2N+1$, values and derivatives at $S$
give an isomorphism. A kernel polynomial would have $2N+2$ roots
counted with multiplicity. In the formula for the coefficient of
$s^{2N+1}$, the multiplier of derivative evaluation at $x$ is
$1/\Delta_x^2$, as seen by testing on

$$
 (s-x)\prod_{y\in S\setminus\{x\}}\left(\frac{s-y}{x-y}\right)^2 .
$$

Apply this coefficient formula to $-s f(s)$ to get (7).
In particular no derivative at zero is required.

### Realizing the direction

Use time $t>0$ small. We list the coefficient of $t^2$ in the
change of $A_{d,x,b}(f)$. In all cases the coefficient of $t$
vanishes.

* At $x\ne0$, $b>0$, use $(x+t^2 u,b+t^2 v)$. The coefficient is
  $(v+dxu)f(x)+bu f'(x)$. Take $u=-x/(b\Delta_x^2)$ and
  $v=a_x-dxu$. The scale moves strictly toward zero.
* At $x\ne0$, $b=0$, use $(x-tu,dxut+t^2 v)$. Direct expansion
  of the integral and the point mass gives

  $$
       (v+du^2/2)f(x)-(dxu^2/2)f'(x).                            \tag{8}
  $$

  Take $u$ of the same sign as $x$, with $du^2/2=1/\Delta_x^2$,
  and $v=a_x-1/\Delta_x^2$. Now $dxu>0$. The new noncentral
  parameter is positive for small $t>0$ and the scale again moves
  strictly toward zero.
* At $x=0$ we have $b>0$. Keep the scale zero and use
  $b+t^2 v$ with $v=a_0$.

To check (8), the integral contributes
$-tdxu f(x)+t^2du^2(f(x)+xf'(x))/2+O(t^3)$.
The point mass contributes
$tdxu f(x)+t^2(v f(x)-dxu^2 f'(x))+O(t^3)$.
The cancellation gives the derivative sign in (7).

### Exact constraints

Regard all $u,v$ above as variables, using only $v$ at zero.
Divide the changes of $p_0,\ldots,p_{2N}$ by $t^2$. This map
extends polynomially through $t=0$, since the two lowest
coefficients vanish identically in the variables. Its value at
zero at the chosen parameters is $(0,\ldots,0,-1)$ by (7).

Its parameter Jacobian there has row rank $2N+1$. Indeed the
map from $(u,v)$ to the two coefficients of $f(x),f'(x)$ is
locally invertible at each nonzero location. The $v$ derivative
is $(1,0)$ and the slope coefficient has $u$ derivative $b$ or
$-dxu$, both nonzero in their respective cases. At zero we have
just evaluation. These evaluations and derivatives span the
dual on degree at most $2N$, since even with zero selected the
root count is at least $2N+1$.

Fix the parameters outside a nonsingular square minor. The
implicit function theorem gives parameters depending smoothly
on $t$ near zero for which the divided changes stay **exactly**
$(0,\ldots,0,-1)$. All strict signs used for feasibility persist.
For small positive $t$, the new scales remain on their individual
segments, all $b$ values stay nonnegative and the objective
decreases by $t^2$ with all constraints preserved. This contradicts
minimality and proves (3) for finite input.

## 4. Countable sums and the two sharp bounds

### Passing to infinitely many input coordinates

For an infinite list apply the finite construction to successive
truncations, padding omitted slots with scale and $b$ both zero.
Write $y_{ik},b_{ik}$ for the fitted parameters in truncation $k$.
Pass to a diagonal subsequence with limits $y_i,b'_i$ in every
slot. This is possible since $y_{ik}$ lies on the original segment
and $0\le b_{ik}\le V/2$. Fatou's lemma gives

$$
 W=\sum_i(d_i y_i^2+2b'_i)\le V .
$$

For every $j\ge1$ the tail of (6) after slot $m$ is bounded in
absolute value by $(V/2)\sup_{i>m}|x_i|^j$, uniformly in $k$,
and likewise in the limit. This tends to zero by (2). Thus all
the required positive-index coordinates pass to the limit.
For $p_0$ use an independent normal of variance $V-W$, combined
with any normal already present.

There are at most $N$ distinct nonzero limiting locations, since
disjoint neighborhoods of any finite selection must eventually
be occupied. Only finitely many input slots can reach any one
of these locations by (2) and the segment constraint. If exactly
$N$ nonzero locations occur, choose their disjoint neighborhoods
bounded away from zero. Eventually **every** active slot lies
in their union, since all $N$ places are used. Only a fixed finite
set of slots can reach this union. Hence $W=V$ and there is no
normal term in this case. Otherwise there is room for one normal.
Combine all its variance into a single unused original slot at
scale zero, available since the original list is infinite.
This proves all the upper assertions of Theorem 1.

### A polynomial obstruction with arbitrary fitted shapes

Let $\mathcal L_F$ be the linear functional on polynomials specified
by $\mathcal L_F(s^j)=(j+2)p_j(F)$. Formula (6) gives

$$
 \mathcal L_F(f)=\sum_i\big[(d_i x_i^2+2b_i)f(x_i)+b_i x_i f'(x_i)\big].
                                                                    \tag{9}
$$

Take a central input at $N+1$ distinct positive scales and suppose
a fit has active set $S$ of size at most $N$, including zero for a
normal. Put $P(s)=\prod_{x\in S}(s-x)$. Then $\mathcal L_U(P^2)=0$,
since both the value and derivative vanish at every fitted scale.
But $\mathcal L_F(P^2)>0$, since at least one input scale is
outside $S$ and all its weights are positive. The test has degree
at most $2N$, so matching through $2N+2$ is impossible. This
proves sharpness in Theorem 1. Equivalently the worst-case minimum
number of terms for order $n+2$ is $\lceil(n+1)/2\rceil$, by using
the obstruction with one fewer term and noting that positive
variance requires at least one term.

### The weighted assertion

For odd $n$, (4) follows directly from (3). For even $n=2r-2$
first use (3) with $N=r$. The only pattern violating (4) is
$r$ nonzero noncentral scales. In that case combine equal scales,
fix the $r$ resulting shapes and minimize $p_{2r-1}$ subject
to the prescribed $p_0,\ldots,p_{2r-2}$, now allowing arbitrary
real scales. The bound from $p_0$ gives compactness again. If the
minimizer still has $r$ distinct nonzero scales with $b>0$, the
differentials of $A_{d,x,b}(f)$ in $b,x$ are

$$
                 f(x),\qquad dx f(x)+b f'(x).
$$

These give an invertible Jacobian for $p_0,\ldots,p_{2r-1}$ by
the double-root count. The inverse function theorem lets us
decrease just the last coordinate, a contradiction. The $r$
groups can be split back into original shapes by giving each
member the common new scale and distributing $b$ nonnegatively.
This proves the simultaneous bounds. The even-order second step
does not impose individual scale segments.

To see sharpness of the weighted bound on the lattice, start with
$n+1$ distinct positive central scales of shape $D$. The Jacobian
of $p_0,\ldots,p_n$ in these locations has entries $D x_i^{j+1}$.
The Vandermonde determinant is nonzero, so the image contains
an open set in $\mathbb R^{n+1}$. With a fixed pattern and fixed
lattice shapes, outputs of cost $C+2T+g\le n$ give polynomial
images of at most $n$ real parameters. Such images are null by
local Lipschitz continuity on bounded boxes. There are only
countably many choices of pattern and lattice shapes. Their images
cannot cover the open set. Rescaling gives obstructions at any
prescribed positive variance, since a fit could be scaled back.

## 5. Total variation and an explicit rate

The first assertion of Theorem 3 follows from
[GammaStability, Theorem 1](GammaStability.md) at zero error with
$n=2N-1$. Both laws belong to its variance-one class by (1)–(3).
For (5) we give the argument below, adapting the common convolution
and Fourier estimate of [GammaCompression, §§4–5](GammaCompression.md).
The key change is to approximate the log transform directly using
the positive measure associated with $A$, which includes the
noncentral masses.

### A capped remainder

Assume $N$ large enough that $L\ge1$. Retain the $L$ largest
distinct nonzero scales in modulus, keeping all terms at them.
If there are at most $L$ such scales, use $U=F$. Otherwise the
largest remaining modulus $R$ exists by (2). Apply (3) with
$N-L$ to the remainder. Its fitted scales still have modulus
at most $R$. Independence gives the required moment matching.

Each retained term contains as a convolution factor a centered
gamma of shape $D$ and the same sign with modulus $R$.
Indeed the noncentral part in (1) is a centered compound Poisson
term with signed exponential jumps. Remove it and the excess
shape. For a positive scale $a\ge R$ the log transform difference
at shape $D$ is the centered compound Poisson exponent with
finite positive measure
$D(e^{-s/a}-e^{-s/R})\,ds/s$ on $s>0$, by differentiation in
$z$ and evaluation at zero. Reflect for the negative sign.

Discard the common surplus by contraction of total variation
under convolution, and divide by $R$. It suffices to compare
$V_0+X$ and $V_0+Y$ where $V_0$ is the sum of the $L$ retained
shape-$D$ factors of modulus one, independent of each remainder.
The remainders have scales of modulus at most one, have the same
variance $h$ and match $p_j$ for $0\le j<k=2(N-L)$. We can
assume $h>0$.

Write $B_X(y)=\log\mathbb E e^{iyX}$ with the continuous branch
starting at zero. Let $\mu_X$ be the sum over slots of density
$d|s|$ on the segment between $0$ and $x$ and mass $b$ at $x$.
Then $\mu_X([-1,1])=h/2$ and

$$
 B_X(y)=-y^2\int\frac{d\mu_X(s)}{1-iys},\qquad
 |B'_X(y)|\le h|y|,\qquad
 \Re B_X(y)\le-\frac{hy^2}{2(1+y^2)}.                             \tag{10}
$$

The identity follows by integrating (1), or expanding at zero
and continuing along the real $y$ axis. The derivative bound
uses $|2-iu|/(1+u^2)\le2$ for real $u$. Taking real parts gives
the last bound. The same holds for $Y$.

### Factoring the Fourier difference

For $y>0$ put $q=y/(1+\sqrt{1+y^2})$, so
$y=2q/(1-q^2)$ and $H(q)=(1+y^2)^{-1/2}$. The Chebyshev series
obtained by summing two geometric series at $s=\cos\theta$ is

$$
 (1-iys)^{-1}
    =H(q)\left(1+2\sum_{j\ge1}(iq)^j T_j(s)\right).
$$

Let $m_j=h^{-1}\int T_j\,d(\mu_X-\mu_Y)$, so $|m_j|\le1$ and
$m_j=0$ for $j<k$ by (6). It follows that

$$
 B_X(y)-B_Y(y)=h q^{k+2} A(q),\qquad
 A(q)=-\frac{8}{1-q^4}\sum_{j\ge k}i^j m_j q^{j-k}.
$$

In particular $|A|\le C(1-q)^{-2}$ and $|A'|\le C(1-q)^{-3}$
by absolute convergence and termwise differentiation on compact
subintervals. Put $M=DL$, let $b_0$ be $D$ times the excess of
positive over negative retained factors, and set
$\theta(y)=\arctan y-y$. The characteristic function difference
of the two convolutions is

$$
 \begin{aligned}
 \Delta(y)&=e^{ib_0\theta(y)}G(q)P(q),\qquad G(q)=q^k H(q)^M,\\
 P(q)&=h q^2 A(q)\int_0^1
          \exp\big(uB_X(y)+(1-u)B_Y(y)\big)\,du .
 \end{aligned}                                                     \tag{11}
$$

By (10) the integral is bounded in modulus by $e^{-hq^2/2}$,
using $y^2/(1+y^2)=4q^2/(1+q^2)^2\ge q^2$. Its $q$ derivative
has the extra factor at most $hy(dy/dq)\le8hq/(1-q)^3$.
Since $v e^{-v/2}$ and $v^2 e^{-v/2}$ are bounded for $v\ge0$,
the product rule gives, uniformly in $h$,

$$
 |P(q)|\le\frac{C}{(1-q)^2},\qquad
 |P'(q)|\le\frac{C}{q(1-q)^5}.                                    \tag{12}
$$

### Optimizing the split

The equation for $q_*$ has a unique solution by opposite strict
monotonicity. With $\beta=1-\alpha$, set
$f(q)=2\beta\log q+D\alpha\log H(q)$. Then

$$
 f'(q_*)=0,\qquad f(q_*)=\log\rho_D,\qquad f''(q)\le-2\beta,
$$

using $(\log H)'=-4q/(1-q^4)$. Thus for some $c_D>0$,

$$
 \begin{aligned}
 G(q)&\le C_D\rho_D^N q^3(1-q)^9 e^{-c_D N(q-q_*)^2},\\
 |G'(q)|&\le C_D\frac{1+N|q-q_*|}{q(1-q)}G(q).
 \end{aligned}                                                     \tag{13}
$$

For the first estimate reserve a fixed integer $J$ large enough
that $k-2\beta(N-J)\ge3$ and $M-D\alpha(N-J)\ge9$ despite
rounding. Use $H(q)\le2(1-q)$ on the reserved powers and apply
Taylor's bound to $(N-J)f$ for $N\ge2J$. For the second estimate,
$q(1-q)G'/G=k(1-q)-4Mq^2/((1+q)(1+q^2))$ has bounded value
at $q_*$ and derivative $O_D(N)$ on $[0,1]$.

Set $y_*=2q_* /(1-q_*^2)$ and translate both laws so the
Fourier difference becomes $g(y)=e^{-ib_0\theta'(y_*)y}\Delta(y)$.
Since $\theta'(y)=-4q^2/(1+q^2)^2$, the remaining phase derivative
is $O_D(N|q-q_*|)$. By (11)–(13) and $0<dq/dy\le1$,

$$
 \begin{aligned}
 |g(y)|&\le B_N(q),\qquad
 |g'(y)|\le(1+N|q-q_*|)B_N(q),\\
 B_N(q)&=C_D\rho_D^N(1-q)^2 e^{-c_D N(q-q_*)^2}.
 \end{aligned}
$$

Using conjugation on the negative half-line and
$dy/dq\le4/(1-q)^2$ gives
$\|g\|_2\le C_D\rho_D^N N^{-1/4}$ and
$\|g'\|_2\le C_D\rho_D^N N^{1/4}$. By Plancherel the signed
difference has a density $p$ with $p,xp\in L^2$. Cauchy–Schwarz
with weight $1+x^2/s^2$ and optimization in $s>0$ give
$\|p\|_1\le C\sqrt{\|g\|_2\|g'\|_2}$. This proves (5), enlarging
$C_D$ for the finitely many small $N$ where (3) alone suffices.

Finally [GammaCompression, Theorem 3 and §6](GammaCompression.md)
applied at weighted budget $2N$ gives a central input for which
every $N$-term fit has total variation error at least $e^{-C'_D N}$.
The cited lower bound even allows translations and unrestricted
positive fitted shapes. This lower bound concerns approximation
without moment constraints. The test in (9) concerns exact matching.

## 6. Related work and verification

For a central input with no restrictions on fitted shapes, ordinary
Gaussian quadrature on the variance-weighted scale measure already
matches the degrees $0,\ldots,2N-1$ of (9). This yields the same
moment order. Quadrature weights need not respect the shape floor
or the original multiplicities. With noncentral input, (9) can
even be negative on a square. At a single noncentral scale $x$,
choose a linear polynomial with value one at $x$ and derivative of
sufficiently large magnitude opposite in sign to $x$.

[Clark](https://arxiv.org/abs/2610.19233v2) uses Gaussian quadrature
to match $2N$ cumulants of an uncentered Bessel exit time by $N$
positive gamma factors. The count in (3) starts with a fixed zero
mean. The [spectral approximation project](https://github.com/satoof2/gaussian-quadratic-compression/blob/cedf3300821be2b1d54d004644dad2ae651b6283/docs/proof.md)
uses positive real degrees of freedom for simultaneous projections
of a squared norm and a positive quadratic form. We treat a single
centered law, allow linear terms and keep individual shapes.
Our argument uses the extremal approach familiar from
[Riener's degree principle](https://arxiv.org/abs/1409.0699v2).
The second-order movement in (8) supplies the signed directions
needed for (7) at the boundary $b=0$.

See the [verification record](NoncentralCompressionVerification.md)
for further comparisons, the scope of the [Lean proofs](NoncentralCompression.lean)
and the [exact finite checks](NoncentralCompressionChecks.py).
