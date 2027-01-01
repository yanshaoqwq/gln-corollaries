# Two tail crossings and three density crossings for signed gamma sums

A centered gamma law of variance one can serve as a fixed reference for
a whole class of quadratic forms. Under an explicit condition on the
positive coefficients we prove a strict sequence of five crossings.
Three are crossings of densities. The other two are crossings of
survival functions, one in each gap between consecutive density
crossings. The theorem includes noncentralities, both signs of
coefficient, normal noise and countably many terms.

For the [comparison with the centroid minimizer](GammaSigns.md)
the result applies from shape **five** on, and from shape **two**
for central variables. In particular ten repeated real Gaussian
measurements suffice with a linear term, and four suffice without
it. The argument also identifies the exact order-three total
nonnegativity range of the translation kernel of a noncentral
gamma density. No asymptotic expansion enters the crossing count.

## 1. The comparison

Write $G_s$ for a gamma variable of shape $s>0$ and rate one, and
$Y(d,\lambda)$ for the law of $G_{d+N}$ with $N$ Poisson of mean
$\lambda\ge0$. For independent terms, including a standard normal
$Z$, take the finite or countable $L^2$ sum

$$
 F=\sigma Z+\sum_i a_i(Y(d_i,\lambda_i)-m_i),\qquad
 m_i=d_i+\lambda_i,\quad v_i=d_i+2\lambda_i,\quad
 \sigma^2+\sum_i a_i^2v_i=1.                                      \tag{1}
$$

Omit zero coefficients. For $b>0$ put

$$
 D=b^{-2},\quad \ell=-1/b,\quad F_b=b(G_D-D),\quad
 \Delta(x)=\Pr(F>x)-\Pr(F_b>x).
$$

Denote the densities of $F,F_b$ by $p,q$. Our scale condition is

$$
 a_i\le b(1-\eta_i),\qquad \eta_i=\lambda_i/v_i .                  \tag{2}
$$

Only positive coefficients constrain $b$. In particular (2) holds
whenever $d_i\ge D$ for all $i$, since

$$
 \frac{a_i^2}{b^2}\le 1-2\eta_i\le(1-\eta_i)^2 .
$$

**Theorem 1.** Suppose $D>1$, (2) holds, and one of the following
conditions is satisfied.

* All terms are central and $d_i\ge2$.
* Each term has $d_i\ge5$ or is central of shape $3$ or $4$.

Here central means $\lambda_i=0$. A normal component is always
allowed. Exclude the case $\sigma=0$ with every term central and
every $a_i=b$, which gives $F_b$ itself. Then on $(\ell,\infty)$
there are exactly three solutions $r_1,r_2,r_3$ to $p=q$ and
exactly two solutions $z_-,z_+$ to $\Delta=0$. They satisfy

$$
 \ell<r_1<z_-<r_2<z_+<r_3<\infty .                                \tag{3}
$$

The successive strict signs of $p-q$ are $+,-,+,-$, and those
of $\Delta$ are $-,+,-$. In particular both survival crossings
are simple. On $(-\infty,\ell]$ we have $\Delta\le0$, with equality
where both tails are one. On the common open support the ratio
$p/q$ strictly decreases, strictly increases and strictly decreases,
in that order.

If $d_i\ge D$ for all $i$, then $z_-<0<z_+$ by
[Eriksson's centroid theorem, Theorem 2](https://airr.science/papers/ARR-2026-1598PK68ZV86TVZ5/).
The count and interlacing in (3) are independent of this input.
We give sufficient shape bounds for (3). We do not know the least
ones.

**A second range.** If $0<D\le1$ and all $d_i\ge1$, again excluding
equality, the same conclusions about the two survival crossings,
their simplicity and their positions around zero hold. Here the
ratio is log-concave on the common open support. We make no
three-density-crossing assertion in this range.

**Application.** Let $Q=X^\top A X-\operatorname{tr}A+c^\top X$,
where $X$ is standard real Gaussian, $A$ is symmetric, and
$s^2=2\operatorname{tr}(A^2)+\|c\|^2>0$. Standardize a sum of $n$
independent copies by $s\sqrt n$. In an eigenbasis the terms in
(1) have, for $\theta_i\ne0$,

$$
 a_i=\frac{2\theta_i}{s\sqrt n},\qquad d_i=\frac n2,\qquad
 \lambda_i=\frac{n c_i^2}{8\theta_i^2}.
$$

Coordinates with $\theta_i=0$ contribute normal noise. Thus (3)
applies with $D=n/2$ for every $n\ge10$, or every $n\ge4$ when
$c=0$, subject to the equality exception. The second range covers the survival comparisons
for $n=2$. One may also use any $D>1$ satisfying (2) under the shape
conditions of Theorem 1. For instance, with $c=0$ and a positive
largest eigenvalue one can compare with shape
$n\operatorname{tr}(A^2)/(2\theta_{\max}^2)$, even for indefinite $A$.
Central terms at a common scale may first be merged.

For the asymptotic positions and their sharp first corrections at
the shape floor see [the relative expansion](GammaSigns.md#10-the-two-crossings-near-the-mean).
The present statement gives an explicit range for the count, including
comparisons where $D$ exceeds the smallest shape. For spectral-cap
probability bounds at prescribed large thresholds see
[Hallman](https://arxiv.org/abs/2411.15454v1),
[Stepaniants, RA-13](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/65c865e13754b1687ab3794ab22db9cd8550304c/randomized-and-low-rank-approximation/RA-13/solution.md)
and the
[threshold comparison](TraceThresholds.md). Upper envelopes over
all signed spectra are studied in
[Eriksson's paper on standardized quadratic forms](https://airr.science/papers/ARR-2026-1AHZ4KQ8HJ8SYBHX/).

## 2. A positive remainder in the gamma density equation

Put $w_i=a_i^2v_i$. Let $E_{a,j}$ be the law of $aG_j$ for
$j=1,2$. Define a measure

$$
 \mu=b\sigma^2\delta_0+
 \sum_i w_i\left[(b-a_i-b\eta_i)E_{a_i,1}
                    +\eta_i(b-a_i)E_{a_i,2}\right].                 \tag{4}
$$

It is positive by (2) and finite since the scales are bounded.
Its mass is $b-\sum_i w_i(1+\eta_i)a_i=b-EF^3/2$. Both coefficients
at an active index vanish exactly when $a_i=b,\lambda_i=0$.
Thus the measure is nonzero in all cases under consideration.

Write $\partial$ for the distributional derivative. With $h=p*\mu$,

$$
 \partial[(1+bx)p]+xp=-\partial^2 h.                               \tag{5}
$$

Indeed use the transform $\phi(z)=E e^{zF}$ for $z$ near zero.
From the Poisson representation,

$$
 \frac{\phi'(z)}{\phi(z)}=
 z\left(\sigma^2+\sum_i w_i
      \left[\frac{1-\eta_i}{1-a_i z}
                 +\frac{\eta_i}{(1-a_i z)^2}\right]\right).
$$

The centered log transforms converge locally uniformly, by
integrating this absolutely convergent series from zero. On a
smaller real interval the partial exponentials are uniformly
integrable by the same bound with the argument doubled. The
formula also holds along the imaginary axis by integration on
compact segments. The transform of the left side of (5) is
$(1-bz)\phi'(z)-z\phi(z)$. Clearing the two denominators at
each index and using (1) gives $-z^2\phi(z)\widehat\mu(z)$.

On $(\ell,\infty)$ the gamma density solves the homogeneous
equation, so

$$
 (1+bx)q(x)(p/q)'(x)=-h''(x).                                     \tag{6}
$$

We will prove a $+,-,+$ sign bound for $h''$. The important
feature of (4) is the occurrence of **at most two** extra
exponentials at one of the original scales.

## 3. Translation kernels of noncentral gamma laws

We use $\mathrm{TN}_3$ to mean nonnegative determinants of sizes
one, two and three of $[f(x_i-y_j)]$, with both lists strictly
increasing. For one-sided laws take the density zero at the support
endpoint. Call a right-sided kernel beginning at $c$ strict on
its support if the determinants are positive whenever
$x_i>y_i+c$ for every $i$. Use reflection for left-sided kernels.

**Proposition 2.** The density of $Y(d,\lambda)$ has a
$\mathrm{TN}_3$ translation kernel exactly when $d\ge2$ or
$d=1,\lambda=0$. For $d\ge2$ it is strict on its support
unless $d=2,\lambda=0$.

The central case belongs to the classical theory of gamma kernels.
See [Khare, Theorem 1.2 and Theorem A](https://arxiv.org/abs/2008.05121v2).
For the general order-three characterization problem see
[Weinberger](https://api.crossref.org/works/10.1080/00036818308839439).
Here is a direct proof for this family.

On $t>0$ the density is

$$
 f(t)=C t^{d-1}e^{-t}\prod_{j\ge1}(1+t/\beta_j),\qquad
 \beta_j=\frac{j_{d-1,j}^2}{4\lambda}
 \quad(\lambda>0).
$$

The product is empty for $\lambda=0$. Here $j_{\nu,j}$ is the
$j$th positive zero of $J_\nu$. Sum the Poisson series and use
[DLMF 10.2.2](https://dlmf.nist.gov/10.2#E2) and
[10.21.15](https://dlmf.nist.gov/10.21#E15) at imaginary argument.
The reciprocals $1/\beta_j$ are summable by
[10.21.19](https://dlmf.nist.gov/10.21#E19), justifying the
logarithmic differentiations on compact subintervals.

Let $L=(\log f)'$, $A=-L'$ and $R(L)=f''/f=L^2-A$ whenever
$A>0$. Write

$$
 U_k=d-1+\sum_j\left(\frac{t}{t+\beta_j}\right)^k,\qquad
 U=U_2,\quad V=U_3,\quad W=U_4.
$$

Then $A=U/t^2$, $A'=-2V/t^3$, $A''=6W/t^4$, so

$$
 \frac{d^2 R}{dL^2}=2-\frac{A A''-(A')^2}{A^3}
            =\frac{2(U^3-3UW+2V^2)}{U^3}.
$$

For $d\ge2$ we have $U\ge V\ge W\ge1$. The numerator inside
parentheses equals

$$
 V^2(V-1)+3V(V-1)(U-V)+3V(U-V)^2+(U-V)^3+3U(V-W).
$$

This is positive when $V>1$, and nonnegative throughout.

Fix $y_1<y_2<y_3$ and put $f_j(x)=f(x-y_j)$. For $x>y_3$
the Wronskian with rows of orders $0,1,2$ has the sign of the
determinant with rows $1,L,R(L)$ at three increasing values of
$L$. This determinant is nonnegative by convexity. Thus $f_3/f_1$
is convex as a function of $f_2/f_1$, since the latter has strictly
positive derivative for $x>y_2$. Indeed the numerator for the
second derivative of this graph is the Wronskian up to a positive
factor. Extend the graph to the left by zero for $y_2<x\le y_3$.
Continuity at $y_3$, nonnegativity and convexity give a convex
extension. For $y_1<x\le y_2$ we just get the origin, and rows
at $x\le y_1$ are zero. This proves the determinant assertion
of order three. The increasing first ratio gives order two.
Under the stated strict hypothesis the graph is strictly convex
on its positive part. For $x_i>y_i$ its three abscissae are
distinct and the last ordinate is positive, giving strictness.

If $1<d<2$, the expression $U^3-3UW+2V^2$ tends to
$(d-1)^2(d-2)<0$ at zero. Choosing three arguments there gives
a strictly negative Wronskian, hence a negative minor by nearby
rows. If $d<1$, log-concavity fails near zero, excluding order
two. For $d=1,\lambda>0$, $L$ is strictly decreasing but the
same graph has a jump at the interior abscissa for $x=y_3$.
Convexity is impossible. Finally the exponential kernel reduces
by row and column factors to $[\mathbf1_{\{x_i>y_j\}}]$, whose
ordered minors are zero or one.

The Gaussian is strict on the whole line by the same graph
argument with $A$ constant. Reflection, translation and changes
of scale preserve total nonnegativity. Convolution preserves it
by the determinant identity

$$
 \det[(f*k)(x_i-y_j)] =
 \int_{t_1<\cdots<t_m}
    \det[f(x_i-t_j)]\det[k(t_i-y_j)]\,dt_1\cdots dt_m .            \tag{7}
$$

Expand the determinants and permute the variables. We use bounded
integrable densities, so the absolute integrals of the expanded
terms are finite. For a countable sum retain one bounded continuous
density and let the other partial laws converge weakly. This
preserves every minor. A Gaussian convolution of any such kernel
is strict on the whole line. Indeed the translates of an integrable
probability density by distinct shifts are linearly independent,
by Fourier transformation on a neighborhood of zero and independence
of the exponentials there. Hence the second determinant in (7)
is nonzero on a set of positive measure. Otherwise its row
vectors would lie almost everywhere in a proper subspace, by
successive selection of independent rows and Fubini. Ordering the
rows then gives a positive integral. A point mass as the entire
second factor is just a translation.

## 4. Two sign changes under convolution

Say that an integrable function has sign pattern $+,-,+$ in the
weak sense if there are cuts $u<v$ with those weak signs almost
everywhere. A continuous function taking the three signs in order
has this property if it never takes the signs $-,+,-$ in order.
Use the infimum and supremum of the negative set for the cuts.
For a nonzero nonnegative twice continuously differentiable
integrable function tending to zero with its first derivative
at both ends, its second derivative takes the three signs
$+,-,+$ somewhere in order. Apply the mean value theorem first
to get a positive slope followed by a negative slope, then to
the slope itself.

Suppose $g$ has the weak pattern with both signs present. Let $k$
be a bounded continuous kernel strict on the whole line as in §3.
Then $k*g$ has at most two distinct zeros. At three proposed
zeros $x_1<x_2<x_3$, integrate

$$
 \det[k(x_i-y),\,k(x_i-u),\,k(x_i-v)]_{i=1}^3\,g(y)\,dy             \tag{8}
$$

over the line. Permuting columns shows that the integrand is
positive wherever $g\ne0$ away from the cuts, up to null sets.
The integral vanishes by its first column, a contradiction.
For a second derivative as above this gives two zeros, with
strict signs elsewhere.

We will also use a one-sided version. Suppose $g=H''$ with $H$
a smooth density positive in the interior of its interval of
support, whose lower endpoint is $d$ (possibly $-\infty$).
Assume $H$ and $H'$ vanish at infinity and $g$ is integrable
with the weak pattern. If $k$ is strict on its right-sided
support beginning at $c$, then $k*g$ has at most two zeros
inside the support of $k*H$. Indeed $g$ has positive mass
below each $s$ with $d<s\le u$. Otherwise $H$ would be affine
there, hence zero by the boundary conditions. Thus a first
zero requires $x_1>c+u$. For two zeros we must have $x_2>c+v$.
Otherwise use just the columns at $y,u$ in (8) and rows $1,2$.
The part $y>v$ gives zero, and the rest is nonnegative with a
strict contribution from $d<y<u$. At three zeros (8) would
again be strictly positive, using the same interval. Reflection
handles a left-sided kernel.

For the central case of Theorem 1 the measure (4) consists only
of exponentials and possibly an atom at zero. Its convolution
with any centered Gaussian of positive variance has second
derivative with the weak pattern, by
[Kwaśnicki, Theorem 3.7](https://arxiv.org/abs/1710.11023v3).
Here is the short second-derivative argument of
[Eriksson, Lemma 3](https://airr.science/papers/ARR-2026-1AHZ4KQ8HJ8SYBHX/).
With $\varphi_s$ the Gaussian density of variance $s>0$,
$e^{x^2/(2s)}(\mu*\varphi_s)''(x)$ is strictly convex. Its
second derivative is a positive constant times

$$
 \left\langle y^2\partial^2\mu,\,
                   e^{xy/s-y^2/(2s)}\right\rangle .
$$

For an exponential term of scale $a$ the distribution
$y^2\partial^2 E_{a,1}$ equals $y^2 E_{a,1}/a^2$ by two
integrations by parts. For the atom the result is twice that
atom. The test functions with the needed derivatives are
bounded on compact $x$-ranges, so the calculation passes to
mixtures. Strict convexity and the three signs prove the claim.
Use half the Gaussian variance here and convolve with $p$ and
the other half via (7)–(8). This proves the strict two-zero
conclusion for $h''$ after any positive Gaussian smoothing
in the central case.

For the other case we first handle any pair of summands in
(4), with arbitrary positive mixing weights, allowing the
atom and also a single summand. We can split an independent
central $G_3$ at each required scale out of (1), keeping the
translation in the remainder. Indeed the residual shape
$d_i-3$ is at least two, or the remainder at this index is an
exponential or a constant. Its kernel is therefore admissible
in (7). It suffices to produce the weak pattern before convolving
with the remaining terms. Then (7)–(8) give exactly two zeros
after Gaussian smoothing. A pair consisting only of atoms
is immediate by smoothing and §3.

## 5. Two increments on the same side

Reflect and rescale. Use one $G_3$ at the larger of the two
positive scales, now one. A single exponential at a scale
$s$ is a uniform mixture of $E_{ts,2}$ over $0<t<1$, as seen
from $\int_0^1(1-tsz)^{-2}\,dt=(1-sz)^{-1}$. Thus we may even
use an arbitrary positive mixture of $E_{s,2}$ on $0\le s\le1$,
where $s=0$ means an atom at zero.

On $x>0$ the second derivative of the $G_3$ density is
$e^{-x}P(x)/2$, where $P=x^2-4x+2$. Its value and first
derivative before differentiation vanish at the support
endpoint, so no boundary terms occur in this second derivative.
After removing $e^{-x}/2$ the second derivative for a shift of
scale $s>0$ is $s^{-2}K(x)$ with

$$
 K(x)=\int_0^x (x-t)e^{-\rho(x-t)}P(t)\,dt,\qquad \rho=1/s-1.
$$

We claim $PK'-P'K>0$ for every $x>0$. Expand after multiplying
by $e^{\rho x}$. Put

$$
 \begin{aligned}
 N_j&=(j+1)(j+2)(j+3)(j+4),\\
 A_j&=x^2(j+1)(j+2)-4x(j+1)(j+4)+2(j+3)(j+4),\\
 B_j&=2x(j+1)(j+4)-4(j+3)(j+4).
 \end{aligned}
$$

In $e^{\rho x}K$ the coefficient of $\rho^j/j!$ is
$x^{j+2}A_j/N_j$ by integrating $(x-t)t^jP(t)$. For
$e^{\rho x}K'$ replace $A_j$ by $B_j$ and add $2x$ to
the coefficient at $j=0$, by differentiating the integral written as
$\int_0^x y e^{-\rho y}P(x-y)\,dy$. The series converge absolutely. The sign
at $j=0$ in the Wronskian follows from

$$
 P(x)(x B_0+48)-xP'(x)A_0
 =4\left((x^2-5x+4)^2+3(x-4/3)^2+8/3\right).
$$

For $j\ge1$ we get

$$
 PB_j-P'A_j
 =4x\left((j-1)((x-2)^2+2)+2(x-7/2)^2+11/2\right)>0.              \tag{9}
$$

Let $J$ denote the resulting mixture after removing the same
common factor. Differentiation under this mixture is valid
locally on $x>0$. The shifted gamma densities integrate to
one and their densities at $x$ are uniformly bounded there,
controlling the endpoint term in $J'$. Unless only the atom
is used, $PJ'-P'J>0$. Thus $J$ is nonzero at the two roots
of $P$ and at every zero of $J$ its derivative has the sign
of $P$. It is positive before the first root of $P$, since
the integral uses only earlier arguments. This gives at
most one downward zero between the roots and at most one
upward zero after them. Both changes occur by the three-sign
argument of §4, or directly from the integrability and decay
of the density and its first derivative. In the atom-only
case use $P$ itself. The weak pattern follows.

## 6. Two increments on opposite sides

Split off independent central variables at both scales.
After rescaling take the base $G_3-cG_3'$ with $c>0$, where
the prime denotes an independent copy. The two increments
add $a\in\{1,2\}$ exponential stages to the negative side or
$j\in\{1,2\}$ stages to the positive side. Put $q_0=c/(1+c)$. We compare the densities of

$$
 G_3-cG_{3+a}',\qquad G_{3+j}-cG_3'.
$$

For $x>0$ the density of $G_m-cG_n'$ is a positive constant
times $e^{-x}H_{m,n}(t)$, where $t=x/q_0$ and

$$
 H_{m,n}(t)=\sum_{k=0}^{m-1}\binom{m-1}{k}
                 (n)_k\, t^{m-1-k},\qquad
 (n)_k=n(n+1)\cdots(n+k-1),\quad(n)_0=1 .
$$

Indeed the convolution uses $(x+y)^{m-1}$ against a gamma
weight on $y$ of scale $q_0$. Use derivatives in $t$ and put

$$
 U=(\partial_t-q_0)^2H_{3,3+a},\qquad
 V=(\partial_t-q_0)^2H_{3+j,3}.
$$

If $f,g$ are the two densities in the displayed order, the
Wronskian $f''g'''-f'''g''$ has the sign of $UV'-U'V$.
We prove this last polynomial is positive for $t>0$ and
**every real** $q_0$.

Here are small integer certificates. Write

$$
 (UV'-U'V)/j=Aq_0^4+Bq_0^3+Cq_0^2+Eq_0+L.
$$

For the indicated polynomial $h_0$ form

$$
 \begin{aligned}
 M&=4A(C-2h_0)-B^2,\\
 J&=L M-AE^2+2BEh_0-4h_0^2(C-2h_0).
 \end{aligned}
$$

The table lists $h_0$ and the ranges of powers of $t$ with
positive coefficients. All unlisted coefficients are zero.

| $a$ | $j$ | $h_0$ | $A$ | $M$ | $J$ |
|---:|---:|---|:---:|:---:|:---:|
| 1 | 1 | $3t^2+24t+40$ | 0–4 | 0–6 | 0–6 |
| 1 | 2 | $4t^3+48t^2+192t+240$ | 0–5 | 0–8 | 0–9 |
| 2 | 1 | $3t^2+30t+60$ | 0–4 | 0–6 | 0–6 |
| 2 | 2 | $4t^3+48t^2+240t+360$ | 0–5 | 2–8 | 5–9 |

These entries follow by polynomial multiplication using the
formula for $H$. For example, in the last row

$$
 J=32t^5(t^4+27t^3+252t^2+972t+1440).
$$

The [Lean file](GammaCrossings.lean) proves the four inequalities
by expansion. The identity used in each case is

$$
 \frac{4AM}{j}(UV'-U'V)
 =M(2Aq_0^2+Bq_0+2h_0)^2+
    (Mq_0+2(AE-Bh_0))^2+4AJ.                                     \tag{10}
$$

Reflection interchanges $a,j$ and the order of the columns,
so the original Wronskian is positive also on $x<0$. The
densities have continuous derivatives through order three
by the decay of their Fourier transforms. At zero the same
assertion follows from the table except in the last row,
where $(UV'-U'V)/j=72(5q_0^2-5q_0+1)^2$ at $t=0$.

First avoid those two exceptional ratios. Every convex
combination of $f''$ and $g''$ has only simple zeros by the
positive Wronskian. Both second derivatives are positive in
both remote tails by their polynomial formulas, so the zeros
stay in one compact interval for the whole interpolation.
Their number is locally constant by simplicity and compactness.
It is two at the first endpoint. Indeed we start from the
$G_3$ second derivative and convolve successively with
negative exponentials. Each step preserves the weak pattern.
For a positive exponential of scale $u$ the transformed output
after removing a positive factor is
$\int_{-\infty}^x e^{y/u}g_0(y)\,dy$ for input $g_0$. It first
increases from zero, then decreases, then increases, in the
weak sense. The three-sign argument for densities supplies the
required signs, and reflection handles negative exponentials.
Simplicity excludes any additional zeros at the endpoint.
This proves the assertion throughout the interpolation. At
the two exceptional ratios pass to the limit. Three strictly
alternating signs $-,+,-$ would persist under approximation,
which is impossible. The three-sign argument completes the
weak pattern there as well.

**Why three stages were separated.** Replacing both base
shapes three by two in this arbitrary-mixture argument can
fail. Take
$G_2-G_2'/2$ and add, independently, a variable of law
$(E_{-1/2,2}+2E_{1,2})/3$. Using $H_{m,n}$ as above, the
resulting density $k$ satisfies

$$
 k''(x)=\frac{4}{243}e^{-x}x(3x^2-12x+4)\qquad (x>0).
$$

There are two positive simple roots. Also $k''(0)=0$ and
$k'''(0)>0$ by continuity, while $k''$ is positive far to
the left. This gives at least four changes of sign. The
example concerns arbitrary increment weights. It does not
refute (3) at smaller shapes.

## 7. From pairs to arbitrary mixtures

The following observation is useful because the two scales
removed in §§5–6 may depend on the pair.

Let $g_i$ be continuous functions on an open interval $I$. Assume
that each one, and every positive combination of any two, has
exactly two zeros in $I$, with strict signs $+,-,+$ elsewhere.
Write $(l_i,r_i)$ for the negative intervals. They intersect pairwise. Otherwise
as the weight runs from zero to one, having a negative value
in the first interval and having one in the second would
give disjoint nonempty relatively open sets covering $[0,1]$.
They are disjoint since the combination is nonnegative between
the intervals, even if their closures touch.

For finitely many indices choose a common interior point $c$.
For countably many indices the closed intervals have a common
point $c\in I$, by compactness of any one of them. Take a
positive weighted sum $g=\sum_i w_i' g_i$ converging absolutely
at each point, with a continuous sum. If $g(x)=0$ for $x\ne c$, then

$$
                 g(y)<0 \quad\text{strictly between }x\text{ and }c. \tag{11}
$$

Indeed put $u_i=g_i(x)$, $v_i=g_i(y)$. If $u_i=0$ then $v_i<0$.
If $u_i<0<u_j$, the function $u_j g_i-u_i g_j$ vanishes at $x$
and is nonpositive at $c$. Hence $u_j v_i-u_i v_j<0$. Sum this
inequality with weights $w_i'w_j'$ over all such pairs. If both
signs occur, the sum on the left is

$$
 \left(\sum_{u_j>0}w_j'u_j\right)
               \left(\sum_{u_k\ne0} w_k' v_k\right),
$$

using $g(x)=0$. This proves (11), including the case in which
all $u_i=0$ by the single-index assertion.

Thus $g$ has at most one zero on each side of $c$. If $g(c)=0$,
all the individual intervals have $c$ as an endpoint. Pairwise
intersection forces them to lie on the same side of $c$, and
there are no zeros on the other side. In all cases there are at
most two zeros. Whenever the three signs are known to occur,
this proves exactly two zeros with strict signs.

Apply this argument on the whole line to the second derivatives
of the densities obtained from $p$ by a single increment in (4)
and a Gaussian smoothing of positive variance. Include the
unshifted term for the atom. Sections 4–6 prove the pair condition
under the second shape hypothesis of Theorem 1. Uniform absolute convergence
follows from boundedness of the Gaussian derivatives and finiteness
of (4). The three signs occur by §4. Consequently under **either**
shape hypothesis, the Gaussian smoothings of $h$ have second
derivatives with exactly two zeros and strict signs $+,-,+$.

## 8. Passing to the original densities

For clarity we justify support, smoothness and the absence of
constant pieces in the density ratio.

The open support $I$ of $F$ is an interval and $p>0$ there.
With a nonzero normal component or both signs it is the whole
line. With positive scales only and no normal it has lower
endpoint $-\sum_i a_i m_i$, possibly $-\infty$, and no upper
bound. Reflect for negative scales. For the one-sided assertion,
each interior point lies in the support by taking a sufficiently
large finite sum and an independent remainder concentrated near
zero by $L^2$ convergence. A finite lower bound holds almost
surely by a subsequential limit of the partial sums. Positivity
inside follows by convolution, retaining a finite block with
positive density on a neighborhood of the point and taking the
remainder small. All increments in (4) preserve the same open
support.

For finitely many terms the densities are continuous and locally
absolutely continuous under the hypotheses of Theorem 1. This
follows already from one gamma factor with integrable first
derivative, or a normal. With a normal the density is real
analytic everywhere. Without a normal it is real analytic on
each side of the vertex $v=-\sum_i a_i m_i$ inside $I$.
Here are details for the latter fact. For a positive uncentered
block substitute the total $t$ and proportions $z_i$ in the
convolution. Up to a constant the result is

$$
 t^{\sum d_i-1}\int_{\sum z_i=1,\ z_i>0}
  \prod_i\left[z_i^{d_i-1} e^{-t z_i/a_i}
  {}_0F_1(d_i;\lambda_i t z_i/a_i)\right]\,dz ,
$$

where $dz$ uses all but one coordinate with the last fixed by the total.
The entire series is $\sum_{k\ge0}u^k/(k!(d_i)_k)$ in its
second argument $u$. For $d_i\ge1$ its absolute value is at most
$e^{2\sqrt{|u|}}$ by the binomial bound on $(2k)!/(k!)^2$.
This gives a holomorphic extension to $\Re t>0$ decaying
exponentially as $\Re t\to\infty$ in fixed horizontal strips.
For a difference of two blocks integrate the positive density
at $t+y$ against the law of the subtracted block at $y$.
The bound just proved permits holomorphic integration. Reflect
to treat the other side.

By (5), $h''$ is locally integrable, in fact integrable since
$p'$ is integrable with a finite first absolute moment. For
this last statement retain one component with such a derivative
and use convolution and (1). For a gamma component the bound
follows by the Poisson mixture, or by its behavior at zero and
exponential decay of the differentiated series. Gaussian
approximation at Lebesgue points excludes any ordered triple
$-,+,-$ of values of $h''$ at such points by §7.
Thus (6) gives three successive weak monotonicity intervals
for $p/q$ on the common support, decreasing, increasing,
decreasing, with empty intervals allowed for now. Indeed the
positive values of $(p/q)'$ at Lebesgue points span an interval
on which negative values are excluded almost everywhere.
Local absolute continuity gives the assertion.

For infinitely many terms we record a strictness argument.
Every derivative of $p$ is bounded, continuous, integrable
and vanishes at both infinities. For any fixed order convolve
enough independent densities with integrable first derivatives,
placing one derivative on each and retaining another bounded
continuous factor vanishing at infinity. Convolution with the
remaining probability law preserves the assertions.

For each pair of increments, including equal increments or the
atom, reserve a strict kernel from unused indices. If any
unused index is strict in Proposition 2, take that one.
Otherwise choose two unused central shape-two terms of the
same sign. Their convolution is strict on its support. To
see this, orient both to the right and suppress translations.
The order-three determinant of a single such kernel is positive
if $x_i>y_i$ and $x_1<y_3$, by the graph proof in §3. In that
proof the graph is flat up to the abscissa at $y_3$, then
linear with positive slope. For (7) choose $t_1$ just above
$y_1$, $t_3$ just below $x_3$ and $t_2$ between $y_2,x_2$
so they are ordered. Both determinants are then positive
on an open set. The lower orders follow directly.

Before convolving back the reserved kernel, the remaining
infinite sum with the specified increments has a smooth density
$H$. Its second derivative has the weak pattern by §§4–6 and
Gaussian approximation. The proof uses only the selected
increments and the kernel hypotheses on the remaining terms,
so removal of unused indices and the resulting change of
variance are harmless. Section 4 now gives exactly two zeros
with strict signs on $I$ after convolution with the reserved
kernel. Use §7 on $I$ with the actual weights of (4).
Convergence is uniformly absolute by boundedness of $p''$. This proves
strict signs away from two points for $h''$ inside $I$ in
the infinite case. In particular the ratio has no constant
interval there on the common support.

## 9. Endpoint comparisons and interlacing

First suppose Theorem 1 applies. At the left of the comparison
interval, $p/q\to\infty$, and $\Delta$ is strictly negative
just to the right of $\ell$. Indeed if $\ell\in I$ we have
$p(\ell)>0$, $q(\ell+)=0$ and positive mass below $\ell$.
In the remaining case all coefficients are positive with no
normal. By (2),

$$
 \sum_i a_i m_i=\sum_i w_i(1-\eta_i)/a_i\ge 1/b.
$$

Only equality needs attention. Then $a_i=b(1-\eta_i)>b/2$
at every index, so the sum is finite. Now

$$
 D=\sum_i m_i^2/v_i=\sum_i(d_i+\lambda_i^2/v_i)>\sum_i d_i
$$

by the equality exception in Theorem 1. The density at distance
$t$ from the common left endpoint is asymptotic to a positive
constant times $t^{\sum d_i-1}$ by the simplex integral of §8.
This proves the ratio claim, and integrating the two densities
proves the claim on $\Delta$.

At the right, $\Delta$ is strictly negative for all sufficiently
large $x$. If no positive scale equals $b$, the moment generating
function is finite at some point above $1/b$. Indeed the scales
tend to zero in an infinite list and the centered log series
converges up to any such point below the first positive singularity, by the
same estimate as in §2. Use exponential Markov and the gamma
tail. If some scales equal $b$, their terms are central by
(2) and combine to $b(G_r-r)$ for $r<D$ by (1) and exclusion
of equality. The remainder $T$ has an exponential moment past
$1/b$. The density for large positive $x$ is a positive
constant times

$$
 e^{-x/b} E\left[e^{T/b}(x+br-T)_+^{r-1}\right]
             =O(e^{-x/b}x^{r-1}).
$$

Here $r\ge2$. Comparison with $q$ gives the strict tail
inequality in this case too. In both cases the ratio of the
two survival functions tends to zero.

For a finite sum a constant positive ratio on an interval
would extend by analyticity either to $\ell$ from the right
or to the whole right tail, contradicting one of these endpoint
comparisons. In the case of an upper-bounded support the only
analytic piece in the common support extends to $\ell$.
This settles the remaining strictness issue in §8.

There is a point with $\Delta>0$, since $\int_{\mathbb R}\Delta=0$
by equality of means. As $\Delta'=q-p$, the strict signs of
$\Delta$ near the ends, its positive value and its limit zero
on the right require points with $p/q<1$, then $p/q>1$, then
$p/q<1$. The last point may initially be outside $I$ if $I$
is bounded above, in which case use continuity up to its upper
endpoint. Together with $p/q\to\infty$ on the left and §8
this forces all three strict monotonicity intervals and the
three density crossings. Thus $\Delta$ decreases, increases,
decreases and increases between its successive critical points.
It starts nonpositive, is positive somewhere and ends by
increasing strictly to zero. This gives precisely (3) and
the two nonzero derivatives asserted there.

Finally let $0<D\le1$ and $d_i\ge1$. Each density in (1) is
log-concave by the product in §3, also for the exponential.
Convolution and weak convergence preserve log-concavity, by
[Saumard and Wellner, Propositions 3.5–3.6](https://arxiv.org/abs/1404.5886v1).
As $q$ is log-convex on $(\ell,\infty)$, the ratio is
log-concave there, extended by zero off the support of $p$.
The left endpoint lies inside $I$ since equality in the
left support estimate requires $a_i=b(1-\eta_i)$ and
$a_i^2/b^2\le1-2\eta_i$, forcing a single central term of
shape $D$. Likewise the right tail has the strict exponential
advantage for $F_b$ since $a_i=b$ would force equality in
(1). Consequently $\Delta$ is negative near the ends, positive
somewhere, and $\{p/q>1\}$ is an interval. Log-concavity gives
strict inequality $p/q<1$ outside its closure on the comparison
interval, since there is a point with ratio greater than one.
The two survival zeros are therefore on the strictly increasing
and strictly decreasing parts, respectively. They are interior
to $I$ since $\Delta<0$ at and beyond any finite upper endpoint.
Continuity of the density inside $I$ gives simplicity.
The centroid theorem supplies the strict sign at zero as before.

See the [verification record](GammaCrossingsVerification.md) for
the scope of the formal results, finite tests and literature checks.
