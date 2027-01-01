# Halfspace depth at the mean of a Dirichlet law

For a Dirichlet vector with arbitrary positive parameters, the
shallowest halfspace through the mean cuts off one vertex. The
vertex must have a smallest parameter. Every vertex gives a strict
local minimum, and we determine the other stationary cuts away
from the vertices. For equal parameters this proves the extension
to parameters above one asked about by
[Paindaveine and Van Bever, §4](https://arxiv.org/pdf/1705.04974v2#page=10).
For unequal parameters the mean is never a deepest point.

The proof uses the first two moments on the cutting hyperplane.
It gives sharp bounds with prescribed signs, including bounds
for quadratic spherical harmonics with prescribed inertia.
A separate calculation gives the second-order expansion of depth
at the mean and describes the Tukey median near equal parameters.

## 1. Results

Write $D=(D_1,\ldots,D_n)$ for a Dirichlet vector with parameters
$\alpha_i>0$, where $n\ge2$. It has density proportional to
$\prod_i x_i^{\alpha_i-1}$ on the open probability simplex.
Put $s=\sum_i\alpha_i$, $\mu_i=\alpha_i/s$ and
$\alpha_*=\min_i\alpha_i$. Write

$$
 B(p,q)=\Pr\!\left\{\operatorname{Beta}(p,q)>\frac{p}{p+q}\right\},
 \qquad p,q>0.
$$

Here $B$ denotes a probability. All halfspaces are taken relative
to the affine hull of the simplex. The halfspace depth $H(x)$
is the least probability of a closed halfspace containing $x$.
One can take the boundary through $x$, and a proper hyperplane
has probability zero. At $\mu$ the problem is to minimize

$$
 P(a)=\Pr\{a\cdot D>0\},\qquad
 a\ne0,\qquad a\cdot\alpha=0.                                      \tag{1}
$$

Indeed $a_i$ is the value of the affine functional at vertex $i$.
We identify positive multiples of $a$. The space of directions
is compact after normalization, and $P$ is continuous by dominated
convergence.

**Theorem 1.** The depth at the mean is

$$
 H(\mu)=B(\alpha_*,s-\alpha_*).
$$

The only minimizing cuts are $D_i>\mu_i$ for $\alpha_i=\alpha_*$.
All $n$ cuts $D_i>\mu_i$ are strict local minima and there are no
others. The mean is a deepest point if and only if the parameters
are all equal. In that case it is the unique deepest point.

More precisely, at a cut with every $a_i\ne0$, stationarity in
(1) holds exactly when the coefficients have two distinct values.
On the space of directions the Hessian there has one negative
eigenvalue for each positive coefficient after the first and one
positive eigenvalue for each negative coefficient after the first.
A cut with a zero coefficient has both larger and smaller values
arbitrarily near it.

**Theorem 2.** Fix disjoint nonempty sets $I,J$ of allowed positive
and negative indices. Impose $a_i\ge0$ on $I$, $a_j\le0$ on $J$
and $a_k=0$ elsewhere. Put $s_I=\sum_{i\in I}\alpha_i$ and
$m_I=\min_{i\in I}\alpha_i$, and likewise for $J$. Then

$$
 B(m_I,s_J)\ \le\ P(a)\ \le\ B(s_I,m_J).                           \tag{2}
$$

Equality on the left holds exactly when a single $i\in I$
is active, $\alpha_i=m_I$, and all coefficients on $J$ are
equal and negative. Reverse the signs and interchange $I,J$
for equality on the right.

For example, with parameters $(2,2,2)$ the answer is
$B(2,4)=112/243$. With parameters $(1,2,3)$ the answer at the
mean is $B(1,5)=(5/6)^5$, attained only at the first vertex.

[Paindaveine and Van Bever, Theorems 1 and 2](https://arxiv.org/pdf/1705.04974v2#page=4)
determine the median and its depth for normalized iid positive
variables with a concave distribution function. This includes
symmetric Dirichlet laws with parameter at most one. They also
give the median for all symmetric Dirichlet laws. Their final
discussion reports numerical evidence for the depth formula
above one and points out why their stochastic ordering fails
there. We use the gamma structure throughout. The argument does
not extend the ordering to arbitrary iid variables.

## 2. Conditioning on a cut

We may drop zero coefficients when computing $P$. Indeed, take
independent $Y_i\sim\operatorname{Gamma}(\alpha_i,1)$ with rate
one. With $R=\sum_iY_i$, the direction $Y/R$ has law $D$ and
is independent of $R\sim\operatorname{Gamma}(s,1)$, by a change
of variables. The sign depends only on the active $Y_i$.

Call a coefficient active when it is nonzero.
For now all coefficients are active. Split the indices by sign
into $I,J$ and put $p=s_I$, $q=s_J$. Write

$$
 D=(U V,(1-U)W),\qquad U\sim\operatorname{Beta}(p,q).
$$

The two vectors $V,W$ have Dirichlet laws with the corresponding
parameters. A singleton gives a constant coordinate one.
All three variables are independent. Set
$A=\sum_{i\in I}a_i V_i$ and $C=-\sum_{j\in J}a_j W_j$.
Then $a\cdot D=(A+C)U-C$. Both $A,C$ stay bounded above and away
from zero on a neighborhood of our coefficients.

Write $f$ for the beta density, $u=C/(A+C)$ and
$\rho=E[f(u)/(A+C)]>0$. Define the probability $\nu$ by taking
$U=u$ and weighting the law of $(V,W)$ by $f(u)/(\rho(A+C))$.
This conditional law at $a\cdot D=0$ has full support on the
relative interior of the cut. Integrating the beta tail and
differentiating gives

$$
 \partial_b P(a)=\rho\,E_\nu[b\cdot D].                             \tag{3}
$$

In fact $P$ is smooth here since the threshold stays in a compact
subinterval of $(0,1)$. At a stationary cut, (3) vanishes for
$b\cdot\alpha=0$. As the coordinates sum to one,

$$
 E_\nu D_i=\alpha_i/s\quad\text{for every }i.                       \tag{4}
$$

**Slice identity.** For $i\ne j$, with no stationarity assumption,

$$
 s(a_i-a_j)E_\nu[D_iD_j]
   =a_i\alpha_j E_\nu D_i-a_j\alpha_i E_\nu D_j .                   \tag{5}
$$

To prove it, let $g$ be the product gamma density. With $e_i$
the coordinate vectors, the field
$T=y_i y_j(a_j e_i-a_i e_j)$ is tangent to $a\cdot y=0$ and
every parallel plane. Take a nonnegative nonzero smooth $h$
compactly supported in $(0,\infty)$. Multiply
$\operatorname{div}(g h(R) T)$ by a smooth approximate delta
at $a\cdot y=0$ and integrate over the positive orthant. The
integral is zero by tangency. The boundary terms vanish since
the normal component includes $y_i$ or $y_j$ on the corresponding
face. More explicitly, integration in each of those two
coordinates has endpoint factors $y_k^{\alpha_k}$ and the
differentiated density is integrable even for $\alpha_k<1$.

Dividing the divergence by $g$ gives

$$
 h(R)(a_j\alpha_i y_j-a_i\alpha_j y_i)
    +(a_i-a_j)(h(R)-h'(R))y_i y_j .
$$

Substitute $y=RD$. In the limit the approximate delta contributes
$\rho/R$ and the direction law $\nu$, by the beta conditioning
above. The support of $h$ keeps $R$ in a compact interval away
from zero, so the limiting integral follows by bounded
convergence after integration in $U$. The radial identity

$$
 E[R(h(R)-h'(R))]=s E[h(R)]
$$

follows by one integration by parts. Cancellation proves (5).
In particular there is no integrability condition such as $s>1$.

## 3. Stationary cuts and their Hessians

By (4) and (5), coordinates with **different** coefficients have
zero covariance under $\nu$. Group the coordinates with a common
coefficient and let $S_g$ be the sum in group $g$. The $S_g$
are pairwise uncorrelated and sum to one. Therefore each has
variance zero. If the coefficient values were three or more in
number, the equations

$$
 \sum_g S_g=1,\qquad \sum_g a_g S_g=0
$$

would admit a point supported on just two opposite groups.
Indeed, for values $a_i>0>a_j$ put masses
$-a_j/(a_i-a_j)$ and $a_i/(a_i-a_j)$ there. Lift to the original
coordinates in the proportions of $\mu$ within each group.
The open segment from $\mu$ to this point is in the relative
interior of the cut and varies every other group mass.
This contradicts full support of $\nu$.
There are exactly two values. Conversely, in this case $U$ is
fixed at $u=p/(p+q)$ on the cut, with unchanged $V,W$, so (4)
holds and the cut is stationary.

Rescale the two coefficients to $1-u$ and $-u$. A tangent
direction $b$ modulo scaling has a unique representative with
$\sum_I\alpha_i b_i=\sum_J\alpha_j b_j=0$. Indeed the total
is zero and the first partial sum of the base direction is
positive. Put $L=\sum_I b_i V_i$, $M=\sum_J b_j W_j$. These
are independent with mean zero. The event under perturbation
by $t b$ is

$$
 U>\frac{u-tM}{1+t(L-M)} .
$$

Put $K=uL+(1-u)M$. The threshold has first two derivatives
$-K$ and $2K(L-M)$ at zero. Since

$$
 \frac{f'(u)}{f(u)}
 =\frac{p-1}{u}-\frac{q-1}{1-u}=\frac{2u-1}{u(1-u)},
$$

the second variation of $t\mapsto P(a+t b)$ is

$$
 \begin{aligned}
 P''(0)&=-f'(u)E K^2-2 f(u)E[K(L-M)]\\
 &= f(u)\left(-\frac{u}{1-u}E L^2+\frac{1-u}{u}E M^2\right).        \tag{6}
 \end{aligned}
$$

A nonzero direction within either block has positive second moment
there by full support. This proves the asserted signature,
including the zero-dimensional case of two coordinates.

## 4. Strict comparisons and faces

We need that $B(p,q)$ is strictly increasing in $p$ and strictly
decreasing in $q$. The monotonicity is known from
[Arab, Oliveira and Wiklund, Corollary 7](https://arxiv.org/pdf/2005.08204v4#page=8).
We give a proof by moving just three coefficients. It also gives
strict improvement along a path away from a face.

Take shapes $p,q,r$ and coefficients

$$
 a(t)=\left(1,-\frac{p}{q+r}(1+t r/q),
                   -\frac{p}{q+r}(1-t)\right),\qquad 0\le t\le1.
$$

This path satisfies (1). At zero, (6) gives a strictly positive
second derivative after rescaling the path by the constant
$(q+r)/(p+q+r)$. On $0<t<1$ the three coefficients are
nonzero and distinct. If the derivative vanished, the cut
would be stationary, since the path direction and the scaling
direction span the plane of centered coefficients. This
contradicts §3. The derivative stays positive, and continuity
at the endpoint gives $B(p,q+r)<B(p,q)$. The identity
$B(p,q)=1-B(q,p)$ gives the other strict comparison.

To minimize on the closed sign pattern of Theorem 2, take
a minimizing direction and restrict to its active coordinates.
It is an interior local minimum in this smaller sign pattern.
Sections 2 and 3 force a single positive coefficient and equal
negative coefficients. Its probability is $B(\alpha_i,q')$ with
$q'$ the sum of active negative parameters. Both comparisons are
strict, so equality requires $\alpha_i=m_I$ and $q'=s_J$.
The displayed cuts realize the bound. Negating gives the upper
bound.

In the unrestricted problem a local minimum with an inactive
index would again have just one positive and equal active
negative coefficients. Give the inactive index a small negative
coefficient using the path above near $t=1$, with the old
negative group aggregated into shape $q$. This strictly reduces
$P$. Negation excludes local maxima there as well. Thus the
local minima are exactly those in Theorem 1. Comparing their
values $B(\alpha_i,s-\alpha_i)$ finishes the depth formula.

If the parameters are equal, any other point of the simplex
has some $x_i>\mu_i$, so that $\Pr(D_i\ge x_i)<H(\mu)$.
Points outside the simplex have depth zero. If the parameters
are unequal, choose a displacement $z$ of sum zero with $z_i<0$
at every smallest parameter. For each minimizing cut $D_i>\mu_i$
the probability of the parallel cut through $\mu+t z$ has
positive derivative at zero. By the smoothness in §2 this
persists uniformly for nearby directions and small positive $t$.
Outside these neighborhoods the compact space of directions
has a strict gap at $\mu$, which persists by joint continuity
in the direction and the point. Thus $H(\mu+t z)>H(\mu)$,
proving the last assertion of Theorem 1.

## 5. Moving the point

[Section 4 of the simplex paper](https://arxiv.org/pdf/1705.04974v2#page=10)
also asks about depth away from the center. Here is a local
answer for Dirichlet laws. We use $\|\,\cdot\,\|$ for Euclidean
length and write $z=x-\mu$, with $\sum_i z_i=0$.

**Theorem 3.** Near $\mu$ there are real analytic functions $H_i$
giving the locally minimal mass near the cut $D_i>\mu_i$.
For each $i$, put $p=\alpha_i$, $q=s-p$, $u=p/s$, let $f$
be the density of $\operatorname{Beta}(p,q)$ and write $f_0=f(u)$.
Then

$$
 \begin{aligned}
 H_i(\mu+z)={}&B(p,q)-f_0 z_i-\tfrac12 f'(u) z_i^2\\
 &-\frac{f_0 p(q+1)}{2}
 \left(\sum_{j\ne i}\frac{z_j^2}{\alpha_j}-\frac{z_i^2}{q}\right)
 +O(\|z\|^3).                                                       \tag{7}
 \end{aligned}
$$

The depth is the least of the $H_i$ for $\alpha_i=\alpha_*$.
Among those indices exactly the ones with largest $x_i$ give
the minimum. Each such index gives a unique minimizing direction
near its original cut, and these are all the minimizing directions.

For fixed $n$ and parameters close to any common positive value,
the unique deepest point depends real analytically on the
parameters. It is the nearby solution of $H_1=\cdots=H_n$.
In this last statement the branches are taken jointly in
the point and parameters.

**Proof.** Use the following coordinates for a direction near
the cut at $i$,

$$
 D_i+\sum_{j\ne i}b_j D_j>x_i+\sum_{j\ne i}b_j x_j,\qquad
 \sum_{j\ne i}\alpha_j b_j=0.
$$

Subtracting a common value and rescaling positively fixes this
normalization uniquely. Set $W_j=D_j/(1-D_i)$ for $j\ne i$
and $M=\sum_{j\ne i} b_j W_j$. The threshold for $D_i$ is

$$
 T=\frac{u+z_i+\sum_{j\ne i} b_j z_j-M}{1-M}.
$$

The cut mass $F_i(b,z)$ is the expectation over $W$ of the beta
tail at $T$. It is real analytic jointly in $b,z,\alpha$ near
$b=z=0$ and any fixed positive parameters. Indeed, the threshold
stays in a compact subinterval of $(0,1)$. The beta tail has a
holomorphic extension locally in that interval and in both
shape parameters, by integrating first to a fixed interior
point and then along a short segment. For the Dirichlet integral
the real parts of nearby parameters stay above fixed positive
bounds, giving an integrable majorant on the simplex. One can
eliminate a $b_j$ using the displayed constraint.

We have $E M=0$ and $E M^2=\sum_{j\ne i}\alpha_j b_j^2/(q(q+1))$
by the Dirichlet moments, obtained by increasing the corresponding
exponents in the density. Expand $T-u$ as

$$
 z_i-(1-u)M+\sum_{j\ne i} b_j z_j+z_i M-(1-u)M^2
 +O((\|z\|+\|b\|)^3).
$$

Taylor expansion of the tail gives, through degree two,

$$
 B(p,q)-f_0 z_i-\tfrac12 f'(u)z_i^2+
 f_0\left(\frac{\sum_{j\ne i}\alpha_j b_j^2}{2p(q+1)}
                 -\sum_{j\ne i} b_j z_j\right).                    \tag{8}
$$

The Hessian in $b$ is positive definite. The analytic implicit
function theorem applied to the first derivatives in $b$ gives
a unique nearby stationary direction, a strict local minimum.
Completing the square in (8) gives its coefficients

$$
 b_j=p(q+1)\left(\frac{z_j}{\alpha_j}+\frac{z_i}{q}\right)
       +O(\|z\|^2)\quad(j\ne i),                                    \tag{9}
$$

and inserting them gives (7). For $n=2$ there is no free $b$
and the quadratic expression in parentheses in (7) vanishes.

By compactness all global minima stay near the minimizing cuts
at $z=0$. For two least parameters $i,j$, symmetry makes the
branch difference $H_i-H_j$ vanish on $z_i=z_j$. Its analytic
quotient by $z_i-z_j$ equals $-f_0$ at zero by (7) and stays
negative nearby. This proves the selection rule.

At equal parameters, the differential in $x$ of
$(H_i-H_n)_{i<n}$ on the tangent space is
$z\mapsto-f_0(z_i-z_n)_{i<n}$, an isomorphism. Solve the
$n-1$ equations near this point by the analytic implicit function
theorem. At the resulting point all $n$ branches attain the
depth, since compactness at the symmetric law again excludes
all other directions. Joint continuity here follows by dominated
convergence, using a common integrable majorant for nearby
Dirichlet densities.

To see global uniqueness, at equality of the parameters the
$n$ oriented normals can be taken to be the coordinate
functionals. Every unit tangent vector has a strictly positive
coordinate, uniformly by compactness. This property persists
for the $n$ perturbed normals. Given any other
point, some minimizing normal takes a strictly larger value there.
Translating its cut to the new point strictly decreases the mass,
since the original hyperplane passes through an interior point
with positive density. This proves the assertion
about the deepest point.

## 6. Quadratic forms and gamma variables

Let $X$ be uniform on the real unit sphere in $\mathbb R^n$.
For a nonzero real symmetric trace-zero matrix $A$, write $k$
and $\ell$ for its positive and negative inertia. Normalize
surface area to one. Theorem 2 gives

$$
 B(1/2,\ell/2)\ \le\ \Pr(X^\top A X>0)\
 \le\ B(k/2,1/2).                                                  \tag{10}
$$

Indeed, after orthogonal diagonalization the squared coordinates
are Dirichlet with all parameters $1/2$, by normalizing independent
standard normal variables. For equality on the left one needs
$k=1$ and identical negative eigenvalues. Equality on the right
is the reversed condition. For prescribed $k,\ell$ both bounds
are sharp as infimum and supremum. One may approach a missing
positive eigenvalue by a small positive value and decrease
the main positive eigenvalue to preserve the trace, and likewise
with the signs reversed.

The unrestricted minimum is $B(1/2,(n-1)/2)$, and every local
minimum is given by

$$
 X^\top A X=c\big((v\cdot X)^2-1/n\big),
 \qquad c>0,\quad \|v\|=1.
$$

For the local statement restrict variations to a fixed eigenbasis
and use Theorem 1. For complex Hermitian matrices on the complex
unit sphere the same argument uses parameter one, giving for
example the lower bound $(\ell/(\ell+1))^\ell$. Grouping squared
real coordinates into blocks of arbitrary dimensions gives
parameters equal to half the block dimensions.

The real minimum itself follows already from
[Paindaveine and Van Bever, Theorem 2](https://arxiv.org/abs/1705.04974v2)
and appears in their
[Tyler shape depth, Theorem 3.5](https://arxiv.org/abs/1706.00666v4).
For $n=3$ it equals $1-1/\sqrt3$, as in
[Andreev and Yudin, Theorem 2](https://www.mathnet.ru/eng/tm419).
These are degree-two spherical harmonics. A polynomial on the
sphere with both linear and quadratic terms presents a different
problem, even when the mean is zero. See the
[local analysis of zonal candidates](SphericalCaps.md).

Finally, let $Y_i$ be independent rate-one gamma variables of
shapes $\alpha_i$, and $c_i$ arbitrary real coefficients,
not all zero. Then

$$
 \Pr\left\{\sum_i c_i(Y_i-\alpha_i)>0\right\}
 \ \ge\ \Pr\{\operatorname{Gamma}(\alpha_*,1)>\alpha_*\}.           \tag{11}
$$

Add an independent rate-one gamma variable of shape $r>\max_i\alpha_i$
with coefficient $-\sum_i c_i\alpha_i/r$. The extended homogeneous
form is centered, so Theorem 1 applies to its sign. Let $r$ tend
to infinity. The added variable divided by $r$ tends to one in
probability and $B(\alpha_*,s+r-\alpha_*)$ tends to the right
side of (11) by the gamma representation. There are no atoms at
the thresholds. One positive coefficient at a smallest shape
attains the bound.

For equal shapes at most one, the same limiting argument works
with many extra variables of that shape using the earlier
simplex theorem. For equal shapes and nonnegative coefficients,
[Roosta-Khorasani, Székely and Ascher, Theorem 2](https://arxiv.org/pdf/1404.0122v2#page=6)
already gives the bound by taking the threshold up to the mean.

See the [verification record](DirichletDepthVerification.md)
for the literature comparison, the exact scope of the Lean
companion and reproducible finite checks.
