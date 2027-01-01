# Compressing gamma sums with exponentially small total variation error

**yanshao**  ·  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

> All contributions to these manuscripts and their accompanying original code were made by GPT-6.3 Astra. No human has reviewed the work. yanshao is listed as author in name only.
>
> 声明：均由gpt6.3astra贡献，未经人工审核，作者仅挂名。

[Index](README.md) · [Original file](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/GammaCompression.md) · [PDF](papers/12-GammaCompression.pdf)

A centered sum of independent gamma variables can have infinitely
many different scales, of either sign. Suppose the shapes are at
least $D>0$, the variance is one and we allow an independent
normal term. We approximate the law by at most $N$ terms with
total variation error

$$
                 O_D(q_D^N/N),\qquad
      q_D=\left(\frac{1-q_D^2}{1+q_D^2}\right)^D,\quad 0<q_D<1.
$$

The approximation also matches a positive fraction of $N$ moments
exactly. It keeps the lower bound on the shapes and can preserve
integer multiplicities. For a centered Gaussian quadratic form
one may use weighted centered chi-squares with **integer** degrees
of freedom. In this case $q_D=\sqrt{\sqrt 2-1}$ and we match
through order $\lceil N/2\rceil-1$.

The exponential scale of the error is necessary in the worst case.
We give explicit examples with $N+1$ positive scales for which
every translated $N$-term gamma and normal fit has error
at least $\exp(-C_D N)$, even with no lower bound on the fitted
shapes and no constraint on the fitted variance. The upper
and lower bounds have different exponential bases.

## 1. Setting and results

Let $G_d$ have shape $d$ and rate one, let $Z$ be standard normal
and take all terms independent. Consider

$$
 F=\sigma Z+\sum_i a_i(G_{d_i}-d_i),\qquad
 d_i\ge D,\qquad \sigma^2+\sum_i d_i a_i^2=1 .                    \tag{1}
$$

The scales $a_i$ are real. The sum can be finite or countable,
with convergence in $L^2$. Combine equal nonzero scales by adding
their shapes and ignore zero scales. We count the number of
distinct nonzero scales, plus one if the normal term is present.
The normal law by itself belongs to the class. Write
$d_{\rm TV}(X,Y)=\sup_E|\Pr(X\in E)-\Pr(Y\in E)|$ over Borel sets.

We distinguish two ways to fit the law. With **variable shapes**
we impose just the original lower bound. With **fixed shapes**
we keep the normal variance and change only scales, allowing
deletion by setting scales to zero. In the latter case we may
combine terms *after* the change. In particular a common input
shape $D$ gives output shapes that are integer multiples of $D$.
If $D=1/2$, a term of shape $k/2$ is a multiple of a centered
chi-square with $k$ degrees of freedom.

**Theorem 1 (exact matching).** Fix an integer $n\ge1$.
There are fits matching the moments of $F$ through order $n+2$
with the following bounds. A cap means that all input and output
scales have absolute value at most a given $R>0$.

| Fit | No cap | Cap on both signs | Cap and nonnegative scales |
|---|---:|---:|---:|
| Variable shapes, including a possible normal | $n$ | $n+2$ | $n+1$ |
| Fixed shapes, counting only nonzero scales | $n+1$ | $n+2$ | $n+1$ |

For odd $n$ the signed cap in the second row also allows $n+1$.
The one-sided bounds apply to a one-sided input, with reflection
if necessary. In the uncapped case one can likewise keep a
one-sided input on its original side.

For integer multiples of a fixed shape, with no normal term,
all three bounds in the second row (including the odd improvement)
are best possible. This holds even allowing arbitrary new integer
multiplicities, with the cap fixed in the capped problems.
For variable shapes even the first row can require three terms
when $n=3$, by [the fifth moment obstruction](GammaFifth.md#7-a-quantitative-obstruction-to-fitting-only-two-terms).

**Theorem 2 (uniform approximation).** Put

$$
 H(q)=\frac{1-q^2}{1+q^2},\quad q_*=q_D,\qquad
 \alpha=\frac{1}{1+4D q_*^2/(1-q_*^4)},\quad \beta=1-\alpha .       \tag{2}
$$

The equation $q_*=H(q_*)^D$ has exactly one solution in $(0,1)$
by strict monotonicity. For all sufficiently large $N$ depending
only on $D$, every $F$ in (1) admits a fixed-shape fit $U$ with
at most $N$ terms, including the normal if present, such that

$$
 \mathbb E U^j=\mathbb E F^j\quad (0\le j\le N-\lfloor\alpha N\rfloor-1),
 \qquad d_{\rm TV}(F,U)\le C_D q_*^N/N .                          \tag{3}
$$

All bounds are independent of the input length, the scales and
the sizes of the shapes above the floor. For $D=1/2$ one gets
$\alpha=1/2$. The construction preserves any specified common
lattice of shapes. It does not impose a bound on the sum of
the multiplicities. For instance, to match the second and fourth
moments of a normalized sum of $m$ equal centered squares by
centered Gaussian quadratic forms takes at least $m$ nonzero
coordinates, by Cauchy's inequality on the squared coefficients.

**Theorem 3 (lower bound).** For every $N\ge1$ there is an input
$F_N$ with $N+1$ positive scales and all shapes equal to $D$ such
that

$$
                    d_{\rm TV}(F_N,U)\ge e^{-C'_D N}              \tag{4}
$$

for every translation $U$ of a sum of at most $N$ terms as in
(1), allowing arbitrary positive fitted shapes and arbitrary
variance. The conclusion holds even for noncentral gamma terms
if a noncentral scale counts twice. See Section 6 for the convention.

These results concern existence and give a selection by
finite-dimensional extrema for finite input. They do not give
a complexity estimate for finding such extrema.

### The scale measure

Use the actual gamma scales in this paper. The probability measure

$$
 \mu_F=\sigma^2\delta_0+\sum_i d_i a_i^2\delta_{a_i}
$$

satisfies $\mu_F\{a\}\ge D a^2$ at every nonzero atom.
Conversely any discrete probability measure satisfying this
inequality gives (1), by assigning shape $\mu_F\{a\}/a^2$.
Its support is in $[-1/\sqrt D,1/\sqrt D]$. With
$K_F(z)=\log\mathbb E e^{zF}$ near zero we have

$$
 K'_F(z)=z\int\frac{d\mu_F(a)}{1-az},\qquad
 \kappa_{j+2}(F)=(j+1)!\int a^j\,d\mu_F(a),\quad j\ge0.           \tag{5}
$$

The identities follow by summing the centered gamma logarithms
$d_i(-\log(1-a_i z)-a_i z)$ and the normal logarithm.
The variance sum bounds the series locally uniformly on
$|z|<\sqrt D$ and gives uniform integrability of the exponentials
on smaller real intervals. The derivative identity also holds
along the entire imaginary axis, by the same local convergence
there and the continuous logarithm starting at zero. In particular
matching moments through $n+2$ in (1) is equivalent to matching
the scale measures through degree $n$. The same formulas work
with any total variance $W$ in place of one.

## 2. Exact compression with variable shapes

Allow total mass $W>0$. For an uncapped problem take
$R>\sqrt{W/D}$ so the artificial endpoints cannot carry mass.
Work on $[-R,R]$ or $[0,R]$. Let $b$ be the number of allowed
nonzero cap endpoints, so $b=0,1$ or $2$.

The admissible measures of mass $W$ with the given moments through
degree $n$ are weakly compact. For closedness, if $a\ne0$ belongs
to the support of a weak limit, there are atoms $a_j\to a$
of the approximating measures, by considering successively
smaller open neighborhoods. Each closed neighborhood of $a$ has
limiting mass at least $D a^2$ by the closed-set inequality.
Shrinking it proves the atom condition. Thus all nonzero support
points are atoms and the limit is discrete.

Minimize the mass off zero, a lower semicontinuous function.
There can be at most $n$ distinct nonzero atoms away from the
cap endpoints. Indeed, if $n+1$ such atoms $x_i$ are available,
hold their shapes $c_i=\mu\{x_i\}/x_i^2$ fixed and vary their
locations. For the moments of these atoms the Jacobian is

$$
             \big((j+2)c_i x_i^{j+1}\big)_{0\le j\le n}.           \tag{6}
$$

This is invertible by the Vandermonde determinant. We can decrease
their total mass a little, keeping their moments of degrees
$1,\ldots,n$, and move the difference to zero. This is a
contradiction.

### Saving the last term

Restrict to the compact nonempty set of fits with at most $n$
distinct nonzero atoms away from the caps. Closedness of the
extra restriction follows by taking disjoint open neighborhoods
of any $n+1$ such support points. Suppose no fit uses at most
$n+b$ terms in total. Every fit in the restricted set must then
have $n$ movable nonzero atoms, all $b$ cap atoms and positive
mass at zero. On this set the mass at zero is continuous. Indeed
the $n+b$ nonzero atoms of any limit require as many disjoint
neighborhoods away from zero to be occupied eventually, leaving
no other nonzero atoms. One can integrate a continuous cutoff
supported near zero to recover its mass.

Take a fit minimizing that mass. Fix the cap terms and choose a
movable $x_i$ nearest zero. Increase its shape $c_i$ by a small
amount, adjusting the $n$ movable locations to keep moments
$1,\ldots,n$. The Jacobian now uses these rows of (6), again
invertible since all locations are nonzero. To track the total
mass use the polynomial

$$
   P(0)=0,\qquad P'(x)=2x\prod_{j=1}^n(1-x/x_j),
   \qquad P(x)=x^2+\sum_{j=1}^n \lambda_j x^{j+2}.                 \tag{7}
$$

Freeze it at the initial configuration. The derivative of
$\sum_j c_jP(x_j)$ with respect to the selected shape along
this variation is $P(x_i)$, since $P'(x_j)=0$. It is also the
derivative of the mass off zero by the constraints. Now
$P(x_i)>0$ by integration from zero, since all factors in the
product are positive on the open segment. Thus the mass at zero
can be reduced, remaining positive, a contradiction. This proves
the first row of Theorem 1.

## 3. Fixed shapes and integer multiplicities

For finite input write $p_j=\sum_i d_i a_i^j$. Hold constant

$$
                      p_2,p_3,\ldots,p_{n+2}.                    \tag{8}
$$

The normal variance is fixed. Minimize $p_{n+3}$ on this
compact fiber, with any prescribed cap and one-sided restrictions.
The second power sum alone bounds all coordinates. We prove
the second row by giving a descent direction.

Suppose we can select $m=n+2$ distinct nonzero scales
$x_1<\cdots<x_m$. Vary one coordinate of shape $c_i$ at each,
keeping the others fixed. With $P(x)=\prod_i(x-x_i)$ put

$$
                       v_i=-\frac1{c_i x_i P'(x_i)}.              \tag{9}
$$

By comparing leading coefficients in Lagrange interpolation,

$$
 \sum_i\frac{x_i^k}{P'(x_i)}=
 \begin{cases}0&0\le k\le m-2,\\1&k=m-1.\end{cases}
$$

Thus (9) annihilates the differentials of (8) and gives derivative
$-(n+3)$ for the objective. Any $n+1$ of the selected columns
give a nonsingular constraint Jacobian by (6). The implicit
function theorem therefore realizes the direction by a smooth
curve of exact fits, using the remaining coordinate as parameter.

At a selected positive cap $x_m=R$ the velocity is negative.
At a selected negative cap $x_1=-R$ it is positive for odd $n$,
since $P'(x_1)$ has sign $(-1)^{m-1}$. So the curve for small
positive time is feasible in the uncapped, nonnegative or
odd-$n$ cases. For even $n$ with a signed cap, if there are
at least $n+3$ distinct nonzero scales, omit the negative cap
in the selection. In every case where the asserted count is
exceeded we obtain a contradiction.

For infinitely many nonzero coordinates, every fixed nonzero
scale occurs only finitely often by the shape floor. Select
$n+1$ distinct nonzero coordinates strictly inside the permitted
bounds. Truncate to a finite list including these coordinates.
As the truncation grows, the omitted contributions to (8) tend
to zero. The selected coordinates have a fixed nonsingular
Jacobian, so for a sufficiently large truncation we can restore
(8) exactly by small changes to these coordinates alone. Apply
the finite argument. No part of the tail needs to be converted
to normal noise.

### Sharpness for integer multiplicities

Use $n+1$ distinct positive scales, each of shape $D$.
Their vector (8) ranges over an open set in $\mathbb R^{n+1}$
by the same determinant. At most $n$ distinct scales with
shapes in $D\mathbb N$ give a countable union of polynomial
images of spaces of dimension at most $n$. These images have
Lebesgue measure zero, for example by local Lipschitz continuity
on bounded boxes. Choose a vector outside their union. Scaling
all the original coordinates to variance one preserves the
obstruction, since any alternative fit could be rescaled back.
This concerns the second row of the theorem with zero normal
variance.

### Why the two caps can cost an extra scale

For every even $n\ge2$, we now show that $n+2$ is sharp for the
signed cap with integer multiplicities. We work before variance
normalization, with cap one and power sums divided by $D$.

Choose $n$ distinct positive $y_i$ whose power sums in degrees
$2,\ldots,n+1$ cannot be realized using at most $n-1$ terms of
the following types. A nonzero location has a positive integer
multiplicity, and one may use a term contributing an arbitrary
nonnegative number to degree two alone. The same open-image
and measure-zero argument applies since each term has only
one real parameter once the integer data are specified.

Use one copy each of $-1,1,\epsilon y_1,\ldots,\epsilon y_n$.
Suppose along some sequence $\epsilon\downarrow0$ there are
fits with at most $n+1$ nonzero locations and positive integer
multiplicities inside the cap, with no normal term. Count
multiplicity in every sum. Since

$$
           \sum_x x^2(1-x^2)=O(\epsilon^2),
      \qquad \sum_x x^2=2+O(\epsilon^2),\qquad
              \sum_x x^3=O(\epsilon^3),
$$

the locations with $|x|\le1/2$ have total squared mass
$O(\epsilon^2)$ and each other coordinate has modulus
$1-O(\epsilon^2)$. Thus there are exactly two large coordinates,
one of each sign. The small coordinates have maximum modulus
$O(\epsilon)$, so their power sum of degree $n+2$ is
$O(\epsilon^{n+2})$. This degree is even. Its matching and
the cap imply that the deficit from modulus one of **each**
large coordinate is $O(\epsilon^{n+2})$.

Divide the small coordinates by $\epsilon$. Their power sums
through degrees $2,\ldots,n+1$ converge to those of the $y_i$.
They use at most $n-1$ locations, stay bounded and have bounded
total squared mass. Pass to a subsequence so that all locations
and their individual squared masses converge, padding with zeros.
Nonzero limits have bounded integer multiplicities, which can
be taken constant. Locations tending to zero can contribute
only to degree two, together using at most one term of the
second type. This contradicts the choice of the $y_i$.

Thus all sufficiently small positive $\epsilon$ give examples.
Scale the cap along with the law to return to variance one.
For odd $n$ or for the one-sided cap the uncapped obstruction
already gives sharpness, taking a cap containing the input.

### Four necessary scales for four moments

For a numerical example of the cap obstruction take $n=2$,
$\epsilon=1/1000$ and scales $-1,1,\epsilon,2\epsilon$,
each of shape $D$, before normalization. The power sums
divided by $D$ are $2+5\epsilon^2,9\epsilon^3,2+17\epsilon^4$.
In a capped fit of the same kind let $S_j$ count the small
coordinates ($|x|\le1/2$), with multiplicity. Then
$S_2\le(4/3)(p_2-p_4)<7\epsilon^2$, writing $p_j$ here for
the divided sums. Every other coordinate has $1-x^2<20\epsilon^2$
by its contribution to $p_2-p_4$. There are exactly two of them
by $p_2$ and they have opposite signs by $p_3$, since
$|S_3|\le S_2/2$.

Their total deficit in fourth powers is
$S_4-17\epsilon^4\le S_2^2\le49\epsilon^4$.
It bounds the deficit in squares and the absolute value of
the sum of their cubes. Therefore

$$
 5\le S_2/\epsilon^2\le 5+49\epsilon^2,\qquad
 9-49\epsilon\le S_3/\epsilon^3\le9+49\epsilon.
$$

If there were just one small location, its multiplicity would
be $S_2^3/S_3^2$, strictly between one and two. This rules out
every fit with at most three distinct nonzero locations,
including fits with more than four coordinates.

## 4. Keeping the large scales

We now prove (3). Set

$$
 L=\lfloor\alpha N\rfloor,\qquad n=N-L-3,\qquad k=n+1.            \tag{10}
$$

Assume $N$ large enough that $L,n\ge1$. Retain the $L$ largest
distinct nonzero scales in modulus, keeping their full terms.
Break ties arbitrarily. If there are at most $L$ such scales,
take $U=F$. Otherwise the largest remaining modulus $R$ exists
since only finitely many scales can lie outside any neighborhood
of zero. Apply the fixed-shape capped result of §3 to the
remainder, preserving the normal variance. This uses at most
$n+2$ more distinct nonzero scales. Counting the possible normal
gives at most $L+n+3=N$ terms. We have matched through $n+2$
as required.

### A common convolution

Each retained term of modulus $a\ge R$ and shape $d\ge D$
contains, as an independent summand, a centered gamma of the
same sign, modulus $R$ and shape $D$. For a positive sign first
remove any surplus shape $d-D$ at $a$. The remaining difference
between the two centered log transforms of shape $D$ is the
centered compound Poisson exponent with finite positive measure

$$
         D\big(e^{-x/a}-e^{-x/R}\big)\frac{dx}{x},\qquad x>0 .
$$

Indeed integrate $e^{zx}-1-zx$ against this measure, or
differentiate the integral and use the value at zero. Reflect
for the negative sign. This is the elementary gamma
self-decomposition. We discard the common surplus convolution
in a total variation upper bound and divide both sums by $R$.

It remains to compare the laws of

$$
                  V+X,\qquad V+Y ,                              \tag{11}
$$

where $V$ consists of $L$ signed centered gamma terms of modulus
one and shape $D$. It is independent of each remainder.
The centered remainders $X,Y$ have scales of modulus at most
one, equal variance $h$ (the original residual variance divided
by $R^2$) and equal scale moments through $n$. Their shapes
need no further restrictions in the analysis of (11).
The case $h=0$ is immediate.

Write $\varphi_X(y)=\mathbb E e^{iyX}=\exp B_X(y)$, with $B_X(0)=0$,
and similarly for $Y$. Formula (5) gives

$$
 B'_X(y)=-y\int\frac{d\mu_X(a)}{1-iay},\qquad
 |B'_X(y)|\le h |y|,\qquad
 |\varphi_X(y)|\le(1+y^2)^{-h/2}.                                \tag{12}
$$

For the last bound use $\log(1+a^2 y^2)\ge a^2\log(1+y^2)$
for $|a|\le1$, and the normal bound
$y^2\ge\log(1+y^2)$. Control of the remainder by its **own**
variance $h$ will be important for uniformity.

For $y>0$ use

$$
 q=\frac{y}{1+\sqrt{1+y^2}},\qquad
 y=\frac{2q}{1-q^2},\qquad H(q)=(1+y^2)^{-1/2}.
$$

If $M=DL$ and $b$ is $D$ times the number of positive terms
in $V$ minus $D$ times the number of negative terms, then

$$
       \varphi_V(y)=H(q)^M e^{ib\theta(y)},\qquad
       \theta(y)=\arctan y-y,\qquad |b|\le M .                   \tag{13}
$$

### Factoring the transform difference

Let $T_j$ be the Chebyshev polynomials of the first kind.
For $|a|\le1$, sum the geometric series at $a=\cos t$ to get

$$
 \frac1{1-iay}=H(q)\left(1+2\sum_{j\ge1}(iq)^j T_j(a)\right).
$$

Put $m_j=h^{-1}\int T_j\,d(\mu_X-\mu_Y)$. Then $|m_j|\le2$
and $m_j=0$ for $j<k$. Integrate the difference of the
derivatives in (12), using $y H(q)\,dy=4q\,dq/(1-q^2)^2$.
This gives

$$
 \begin{aligned}
 B_X(y)-B_Y(y)&=h q^{k+2} A_k(q),\\
 A_k(q)&=-8\sum_{j\ge k} i^j m_j q^{j-k}
             \int_0^1\frac{s^{j+1}}{(1-q^2s^2)^2}\,ds .
 \end{aligned}                                                   \tag{14}
$$

The series and its derivative converge uniformly on compact
subintervals of $(0,1)$. Bounding the integral by
$1/((j+2)(1-q)^2)$ and its derivative by
$4/((j+2)(1-q)^3)$ yields

$$
 |A_k(q)|\le\frac{C}{k(1-q)^3},\qquad
 |A'_k(q)|\le\frac{C}{k(1-q)^4}.
$$

Write $\Delta(y)=\varphi_V(y)(\varphi_X(y)-\varphi_Y(y))$.
We have the exact factorization

$$
 \begin{aligned}
 \Delta(y)&=e^{ib\theta(y)}\,G(q)\,P(q),\qquad G(q)=q^k H(q)^M,\\
 P(q)&=h q^2 A_k(q)\int_0^1
     \exp\big(sB_X(y)+(1-s)B_Y(y)\big)\,ds .                      \tag{15}
 \end{aligned}
$$

Uniformly in $h$,

$$
 |P(q)|\le\frac{C}{k(1-q)^3},\qquad
 |P'(q)|\le\frac{C}{kq(1-q)^6}.                                  \tag{16}
$$

In fact the integral in (15) is bounded in modulus by $H(q)^h$,
and its $q$ derivative by $h y (dy/dq) H(q)^h$, by (12).
Here $y(dy/dq)\le 8q/(1-q)^3$. The bounds follow by the
product rule since $H(q)^h\le e^{-2h q^2}$ and both
$h q^2 e^{-2h q^2}$ and $(h q^2)^2 e^{-2h q^2}$ are bounded.

## 5. A uniform Fourier estimate

The choice of $L$ places the maximum of the leading exponential
factor at a fixed interior point. Indeed put

$$
               f(q)=\beta\log q+D\alpha\log H(q).
$$

By (2),

$$
 f'(q_*)=0,\qquad f(q_*)=\log q_*,\qquad f''(q)\le-\beta .
$$

The derivative of $\log H$ is $-4q/(1-q^4)$. Thus (10) implies

$$
 \begin{aligned}
 G(q)&\le C_D q_*^N q^3(1-q)^9
                     e^{-c_D N(q-q_*)^2},\\
 |G'(q)|&\le C_D\frac{1+N|q-q_*|}{q(1-q)}G(q).
 \end{aligned}                                                   \tag{17}
$$

For the first bound reserve a fixed number $J=J(D)$ so large
that $k-\beta(N-J)\ge3$ and $M-D\alpha(N-J)\ge9$, possible
since both rounding errors are bounded. Apply Taylor's inequality
to $(N-J)f$ and use $H(q)\le2(1-q)$ on the reserved powers,
taking $N\ge2J$. For the second bound multiply
$G'/G=k/q-4Mq/(1-q^4)$ by $q(1-q)$. The result at $q_*$ is
bounded in terms of $D$, and its derivative is $O_D(N)$
on $[0,1]$ since the singular denominator cancels.

We may translate the two laws by the same amount. Put
$y_*=2q_* /(1-q_*^2)$ and take

$$
                  g(y)=e^{-ib\theta'(y_*) y}\Delta(y).
$$

This removes the linear part of the phase at the maximum.
Since $\theta'(y)=-4q^2/(1+q^2)^2$, the derivative of the
remaining phase is $O_D(N|q-q_*|)$. Combining (15)–(17),
$k\gg_D N$ and $0<dq/dy\le1$ gives

$$
 \begin{aligned}
 |g(y)|&\le B_N(q),\qquad
 |g'(y)|\le(1+N|q-q_*|)B_N(q),\\
 B_N(q)&=C_D N^{-1}q_*^N (1-q)^2 e^{-c_D N(q-q_*)^2}.
 \end{aligned}
$$

The negative half-line follows by conjugation. With
$dy/dq\le4/(1-q)^2$, integrating the squares gives

$$
       \|g\|_2\le C_D q_*^N N^{-5/4},\qquad
       \|g'\|_2\le C_D q_*^N N^{-3/4}.                            \tag{18}
$$

For a finite signed measure with Fourier transform $g$ and
$g,g'\in L^2$, Plancherel gives a density $p$ with
$p,xp\in L^2$. Cauchy's inequality with weight $1+x^2/s^2$
and optimization over $s>0$ give

$$
                  \|p\|_1\le C\sqrt{\|g\|_2\|g'\|_2}.
$$

Apply this to the translated difference in (11). Half its
$L^1$ norm bounds the desired total variation and (18) proves
Theorem 2.

### Local transforms with a different choice of the split

For comparison, keep any $L$ with $n=N-L-3\ge1$ in §4.
On a fixed disk $|z|\le T<\sqrt D$, (5) gives

$$
 |K_F(z)-K_U(z)|
 \le \frac{2|z|^2 (R|z|)^{n+1}}{(n+3)(1-R|z|)} .
$$

Indeed the retained contributions cancel and both residual scale
measures have mass at most one. We have $R\le(DL)^{-1/2}$
for $L>0$. Taking $L=\lfloor N/\log N\rfloor$ therefore gives
a uniform bound $\exp(-(\tfrac12-o(1))N\log N)$ on this disk,
also for the moment generating functions by their uniform
boundedness there. The total variation estimate (3) uses the
linear split (10).

## 6. Why a superexponential uniform error is impossible

The general strategy of separating a full-rank matrix from
matrices of discrete approximants has precedents for mixtures,
including [Ma, Wu and Yang, §4.1.1](https://arxiv.org/abs/2404.08913v2).
Here we use logarithmic derivatives of the characteristic
functions of **sums**. We will only need their values on a
finite real interval. The approximating law can have arbitrary
mean and variance.

We prove a slightly stronger version. Give cost one to each
distinct nonzero central scale and to a normal component if
present. Also allow a noncentral gamma scale at cost two.
At such a scale replace $G_d$ by $G_{d+J}$ with an independent
Poisson mixing variable $J$ of mean $\lambda>0$. Use fresh
randomness for every term. At a repeated scale add the shapes
and Poisson means first. Allow an arbitrary translation at no
cost. In particular we can use the lower bound with budget $2N$
against $N$ noncentral terms.

Let $m=N+1$, $u_j=1+j/N$ for $0\le j\le N$, and
$r^2=D\sum_j u_j^2$. Take

$$
                   F_N=\sum_{j=0}^N \frac{u_j}r(G_{D,j}-D)         \tag{19}
$$

with independent gammas of shape $D$. For $X=F_N$ or a fit $U$
of cost at most $N$, write $\varphi_X(t)=\mathbb E e^{itX}$
and let $B_X(s)$ be a continuous logarithm of $\varphi_X(rs)$.
Set $R_a(s)=(1-\mathrm i r a s)^{-1}$. With $c_X=\mathbb E X$,
direct differentiation gives

$$
 \begin{aligned}
 B'_X(s)&=\mathrm i r c_X-r^2 s f_X(s),\\
 f_X(s)&=\sigma_X^2+\sum_a a^2
         \left((d_a+\lambda_a)R_a(s)+\lambda_a R_a(s)^2\right).
 \end{aligned}
$$

Indeed the extra log transform before centering is
$\lambda_a((1-az)^{-1}-1)$ at argument $z$. For a central
scale take $\lambda_a=0$.

### Recovering the logarithmic derivatives

Write
$$
 \eta=\sup_{1\le s\le2}|\varphi_{F_N}(rs)-\varphi_U(rs)|,\qquad
 \varepsilon=17^{Dm/2}\eta .
$$

On this interval $|\varphi_{F_N}(rs)|\ge17^{-Dm/2}$ since
$su_j\le4$. Suppose $\varepsilon<1/2$. By taking the logarithm
of the ratio in the disk of radius $1/2$ about one, we may
choose the constants in the logarithms so that
$\|B_{F_N}-B_U\|_\infty\le2\varepsilon$. We claim that

$$
              S=\|B'_{F_N}-B'_U\|_\infty
                    \le 800m^3\varepsilon .                      \tag{20}
$$

In fact the derivative difference is $P/Q$, where $Q$ is the
product of the linear denominators on both sides, twice for
each noncentral scale. Hence $\deg Q\le2m-1$, $\deg P\le2m$
and $|Q'/Q|\le2m$ on $[1,2]$, since each factor contributes
at most $1/s$. On any subinterval of length $1/(2m)$ the
maximum of $|Q|$ is at most $e$ times its minimum. The polynomial
Markov inequality on that subinterval gives
$\sup|P'|\le16m^3\sup|P|$. For complex coefficients apply the
real inequality to a rotated real part at each point. Thus on
the full interval

$$
                |(P/Q)'|\le (16 e m^3+2m)S\le50m^3 S .
$$

From a maximizer of $|P/Q|$ one can go a distance $1/(100m^3)$
in at least one direction inside the interval. On that segment
the projection of $P/Q$ on its initial direction is at least
$S/2$ if $S>0$. The integral has modulus at most $4\varepsilon$
by the bound on the logarithms, proving (20).

### The rank test

Take $s_i=1+i/N$ for $0\le i\le N$. Associate to $X$ the matrix

$$
 \mathcal G_{il}(X)
 =-\frac{B'_X(s_i)+\overline{B'_X(s_l)}}{r^2(s_i+s_l)}
 =\frac{s_i f_X(s_i)+s_l\overline{f_X(s_l)}}{s_i+s_l}.            \tag{21}
$$

Translation cancels. For a scale $a$ put $v_i=R_a(s_i)$,
$w_i=v_i^2$. Its contribution to (21) is

$$
              a^2\left(d_a vv^*+\lambda_a(wv^*+vw^*)\right).
$$

Indeed for $x=R_a(s), y=\overline{R_a(t)}$ we have
$(sx+ty)/(s+t)=xy$ and
$(sx^2+ty^2)/(s+t)=x^2y+xy^2-xy$.
The normal component adds a constant matrix. Hence the rank
is at most the cost, even though the matrix need not be
positive for a noncentral fit. For (19) it is the Gram matrix
$B\operatorname{diag}(p_j)B^*$ with

$$
 B_{ij}=(1-\mathrm i s_i u_j)^{-1},\qquad
 p_j=D u_j^2/r^2\ge 1/(4m).
$$

### An explicit smallest eigenvalue bound

For $v\in\mathbb C^m$ consider the polynomial of degree at most $N$

$$
 P(s)=\prod_j(1-\mathrm i s u_j)
                    \sum_j\frac{v_j}{1-\mathrm i s u_j}.
$$

At $s_i$ its modulus is at most $17^{m/2}\|Bv\|_\infty$.
Interpolate there and evaluate at $-\mathrm i/u_j$.
Each numerator in the Lagrange formula is bounded by $5^{N/2}$,
and the sum of the reciprocal absolute denominators is

$$
                  \sum_{i=0}^N\frac{N^N}{i!(N-i)!}
                     =\frac{(2N)^N}{N!}\le(2e)^N .
$$

At the evaluation point all summands of $P$ except the $j$th
vanish. The multiplier of $v_j$ has modulus

$$
 \prod_{l\ne j}|1-u_l/u_j|
      =\frac{j!(N-j)!}{N^N u_j^N}\ge(4e)^{-N}.
$$

Consequently $\|v\|_\infty\le\sqrt{17}\,C^N\|Bv\|_\infty$
with $C=8e^2\sqrt{85}$. Passing to Euclidean norms and using
the minimum weight gives

$$
          \lambda_{\min}(\mathcal G(F_N))
             \ge\frac1{68 m^2 C^{2N}}.                           \tag{22}
$$

For $U$ of cost at most $N$ the matrix in (21) has a unit
null vector. Testing on this vector bounds (22) from above
by the operator norm of the matrix difference, at most
$m S/r^2\le S/D$. Combining with (20), and including the
case $\varepsilon\ge1/2$, gives

$$
  2d_{\rm TV}(F_N,U)\ge\eta\ge
    17^{-Dm/2}\min\left\{\frac12,\frac{D}{54400m^5 C^{2N}}\right\}.
$$

This proves (4). The obstruction already holds for uniform
characteristic function error on $[r,2r]$. It also gives
a lower bound on the first Wasserstein distance of $\eta/(2r)$,
by testing a rotated real part of $e^{itx}$.

See the [verification record](GammaCompressionVerification.md)
for literature, the scope of the [Lean proofs](GammaCompression.lean)
and [independent finite checks](GammaCompressionChecks.py).
