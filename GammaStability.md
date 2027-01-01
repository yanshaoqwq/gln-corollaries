# How much do finitely many moments tell us about a Gaussian quadratic polynomial?

**yanshao**  ·  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

> All contributions to these manuscripts and their accompanying original code were made by GPT-6.3 Astra. No human has reviewed the work. yanshao is listed as author in name only.
>
> 声明：均由gpt6.3astra贡献，未经人工审核，作者仅挂名。

[Index](README.md) · [Original file](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/GammaStability.md) · [PDF](papers/13-GammaStability.pdf)

Two centered Gaussian quadratic polynomials of variance one
with matching moments through order $n+2$ have total variation
distance at most $C e^{-cn}$. The number of variables, the
multiplicities and spacings of the eigenvalues and the linear
terms are unrestricted. The exponential order is sharp, even
for two homogeneous quadratic forms after centering.

The conclusion changes when the moments are known to finite
precision. For a specified normalization, error $\delta$ in
each of the first $n+2$ moments gives worst-case distance

$$
             \exp\!\left[-\Theta\!\left(
                \min\{n,\sqrt{\log(1/\delta)}\}\right)\right].
$$

In particular an exponential guarantee in $n$ requires order
$n^2$ bits of absolute precision per entry under a common error
budget. Even observing the entire characteristic function on
a fixed interval around zero gives the same square-root
dependence on the logarithm of the precision.

The amount of Gaussian noise changes this conclusion.
For any fixed positive lower bound on the independent normal
variance, up to $1/2$, order $n\log n$ bits suffice and are
necessary for exponential accuracy. Theorem 3 gives the
transition uniformly as the required variance goes to zero.

We prove these statements for signed noncentral gamma sums.
The key is to approximate a resolvent separately at each
frequency. Every scale too large for polynomial approximation
there has already reduced the characteristic function by a
definite factor. We can afford to interpolate at all such scales
of **both** laws until the two characteristic functions are small.
The proof works without shared factors or a fixed target law.

## 1. Laws and observations

Fix $D>0$. Write $Y(d,\lambda)$ for a rate-one gamma of shape
$d+J$ mixed over an independent Poisson variable $J$ of mean
$\lambda\ge0$. Let $\mathcal F_D$ consist of the laws of

$$
 F=\sigma Z+\sum_a a\big(Y(d_a,\lambda_a)-d_a-\lambda_a\big),
 \qquad d_a\ge D,\qquad
 \sigma^2+\sum_a a^2(d_a+2\lambda_a)=1.                            \tag{1}
$$

Use independent terms, with $Z$ standard normal and real
nonzero scales $a$ of either sign. The sum may be finite or
countable, with convergence in $L^2$. Combine equal scales
by adding shapes and Poisson means. Call the subclass with
all $\lambda_a=0$ central.

For $D=1/2$ the class contains all centered variance-one
polynomials of degree at most two in independent standard
normals. Diagonalize the quadratic part. Each term
$\alpha(X^2-1)+bX$ with $\alpha\ne0$ has scale $2\alpha$,
shape $1/2$ and Poisson mean $b^2/(8\alpha^2)$ by completing
the square. Combine the remaining linear terms into the normal.

Use $d_{\rm TV}(F,G)=\sup_E|\Pr(F\in E)-\Pr(G\in E)|$
over Borel sets, and write $\varphi_F(t)=\mathbb E e^{itF}$.
For an integer $n\ge1$ we consider two lists of data,

$$
 \begin{aligned}
 M_j(F)&=D^{j/2}\frac{\kappa_{j+2}(F)}{(j+1)!},&&0\le j\le n,\\
 A_j(F)&=\left(\frac{\sqrt D}{2}\right)^j
               \frac{\mathbb E F^j}{j!},&&0\le j\le n+2 .
 \end{aligned}                                                     \tag{2}
$$

Here $\kappa_j$ denotes the cumulant of order $j$.
The third observation consists of all values of $\varphi_F$
on $[-\sqrt D/8,\sqrt D/8]$. For each observation let the
diameter at error $\delta$ be the supremum of $d_{\rm TV}(F,G)$
over pairs in (1) whose observations differ by at most $\delta$
in supremum norm. Denote these diameters by
$\omega_M(n,\delta),\omega_A(n,\delta),\omega_\varphi(\delta)$.

**Theorem 1 (precision and moment order).** Let
$0\le\delta\le e^{-1}$, $L=\log(1/\delta)$ with $L=\infty$
at zero, and let $R=\min\{n,\sqrt L\}$. There are positive
constants $c_D,C_D$ depending only on $D$ such that

$$
 \begin{aligned}
 c_D e^{-C_D R}&\le\omega_M(n,\delta),\ \omega_A(n,\delta)
                                  \le C_D e^{-c_D R},\\
 c_D e^{-C_D\sqrt L}&\le\omega_\varphi(\delta)
                                  \le C_D e^{-c_D\sqrt L}.
 \end{aligned}                                                      \tag{3}
$$

Each bound in the first line applies to each diameter separately.
The lower examples use only finitely many central terms of
shape $D$. For the precision lower bounds they work even for
the infinite lists in (2). If $D=1/2$ they are centered Gaussian
quadratic forms. At zero error, equality of either finite list
means equality of the ordinary moments through order $n+2$.

For deterministic recovery with observations corrupted by up
to $\delta/2$, the worst possible error of an optimal rule lies
between half the diameter in (3) and the diameter itself.
Indeed two observations within $\delta$ have a common midpoint
within the noise budget. Conversely choose any law consistent
with the data whenever one exists. This is an information bound.
It gives no complexity estimate for constructing a fit.

**Theorem 2 (constants for exact and accurate matching).**
Use $p=1$ for two central laws and $p=2$ in general. For $u>0$
define

$$
 \begin{aligned}
 A&=\operatorname{arsinh}(1/u),\qquad B=\tfrac12\log(1+u^2),
       \qquad K=\frac{2p(A+B)}{D B},\\
 c_0&=A\min\{1,1/K\}.
 \end{aligned}                                                       \tag{4}
$$

For every $0<c<c_0$, exact matching gives
$d_{\rm TV}(F,G)\le C_{D,u,c}e^{-cn}$. The same conclusion
holds for either finite list in (2) with error at most
$e^{-\gamma n^2}$ whenever $\gamma>c/D$, with a constant
also depending on $\gamma$. In the opposite direction exact
matching allows distances at least

$$
     c_D\left(\frac{(2D)^D}{(1+2D)^{D+1/2}}\right)^n.               \tag{5}
$$

For instance, take $D=1/2$ and $u=3/2$. Then (4) allows
$c=0.0758$ for centered quadratic forms and $c=0.0379$
also in the presence of arbitrary linear terms. We do not
claim the best exponential base. The example for
(5) uses two cosine grids. A shrunken copy behind one common
gamma gives the precision obstruction in (3).

## 2. Cumulants and the decay of the characteristic function

Let $B_F(t)$ denote the continuous logarithm of $\varphi_F(t)$
with $B_F(0)=0$, and put $H_F(t)=-\Re B_F(t)$. The centered
log moment generating function at $z$ is

$$
 \frac{\sigma^2 z^2}{2}
   +\sum_a\left[d_a(-\log(1-az)-az)
                   +\lambda_a\frac{(az)^2}{1-az}\right].          \tag{6}
$$

This follows by conditioning on $J$. We have $|a|\le1/\sqrt D$.
The sum converges locally uniformly on the strip
$|\Re z|<\sqrt D$ by (1), expanding the small scales first.
The same estimates give uniform integrability for the
exponentials on smaller real intervals, by increasing the
absolute argument a little. Thus (6) works also for infinite
sums. On every disk $|z|\le b\sqrt D$ with $0<b<1$ the
logarithm is bounded by a constant depending only on $b,D$.

For a continuously differentiable function $f$ on the scale interval put

$$
 \mathcal L_F(f)=\sigma^2 f(0)
     +\sum_a a^2\big((d_a+2\lambda_a)f(a)+\lambda_a a f'(a)\big).
$$

Then, writing $x$ for the argument of $f$,

$$
 \begin{aligned}
 M_j(F)&=\mathcal L_F((\sqrt D x)^j),\\
 B'_F(t)&=-t\mathcal L_F((1-itx)^{-1}),\\
 H_F(t)&=\tfrac12\sigma^2 t^2+
      \sum_a\left[\tfrac12 d_a\log(1+t^2a^2)+
                     \lambda_a\frac{t^2a^2}{1+t^2a^2}\right].
 \end{aligned}                                                       \tag{7}
$$

In particular $M_0=1$ and $|M_j|\le1$. To see the latter
write $w=a^2(d_a+2\lambda_a)$ and $v=Da^2\le w\le1$.
Then $2\lambda_a a^2\le w-v\le w(1-v)$ and
$v^{j/2}(1+\tfrac j2(1-v))\le1$ by the tangent inequality
for $v^{-j/2}$ at one. The derivative term in $\mathcal L_F$
is why noncentral scales will use double interpolation.

For $t\ge0$, $H_F$ is strictly increasing and

$$
          \frac D2\log(1+t^2/D)\le H_F(t)\le t^2/2 .              \tag{8}
$$

Indeed the contribution at $a$ is at least
$(D/2)\log(1+w t^2/D)$ by the upper tangent bound for the
logarithm at $1+a^2t^2$ and
$\log(1+v)\ge v/(1+v)$ for $v\ge0$. The corresponding normal
bound is immediate. Add and use
$\prod(1+v_j)\ge1+\sum v_j$ for nonnegative $v_j$.
The upper bound follows directly from (7).

## 3. Interpolating the two logarithmic derivatives

Fix $u>0$ and use (4). We give the argument for the $M$ list
with error $\delta$. Put $h(t)=\max(H_F(t),H_G(t))$ and write
$\Delta$ for the first quantity minus the second. All constants
in this section may depend on $D,u$. Take $t>0$. Call a scale
large when $|ta|>u$. If there are $l$ distinct large scales
in the union of the two lists, put $k=pl$. Each such scale costs
at least $D B$ in one of the logarithmic decays in (7). Thus

$$
                     k\le\frac{2p h(t)}{D B}.                    \tag{9}
$$

Assume $k\le n$. In the variable $y=tx$ form

$$
 P(y)=T_{n-k}(y/u)\prod_{\text{large }a}(y-ta)^p,\quad
 E(y)=\frac{P(y)}{P(-i)},\qquad Q(y)=\frac{1-E(y)}{1-iy}.         \tag{10}
$$

Here $T_j$ is the Chebyshev polynomial of the first kind.
$Q$ is a polynomial of degree at most $n-1$ by cancellation at
$-i$. The error for the kernel in (7) is $E(y)/(1-iy)$.
At every large scale it vanishes with its derivative if $p=2$.
For $p=1$ only the value is needed.

At $-i/u$ the modulus of $T_j$ is $\cosh(jA)$ for even $j$
and $\sinh(jA)$ for odd $j$, by the cosine formula. Thus it
is at least $c_u e^{j A}$ for all $j\ge0$. On $[-u,u]$ we
have $|y-ta|/|-i-ta|\le\sqrt{1+u^2}$ by Cauchy's inequality.
Consequently

$$
 \max_{|y|\le u}|E(y)|
      \le C_u e^{-nA+k(A+B)}
      \le C_u e^{-nA+K h(t)}.                                     \tag{11}
$$

Markov's polynomial inequality, applied to a rotated real part,
bounds the derivative on the same interval by $n^2/u$ times
this bound. For either law the sum of the small-scale weights
$w=a^2(d_a+2\lambda_a)$, including the normal variance, when
multiplied by $t^2$ is at most $C_u H(t)$ for that law. Indeed
for $0\le v\le u^2$, both $\log(1+v)$ and $v/(1+v)$ are at
least $v/(1+u^2)$. Also $|\lambda_a a^2|\le w/2$, and the
derivative in the functional occurs as $y\,d/dy$.

For the error in the data we need an estimate in the monomial
basis. The sum of absolute coefficients of each normalized
linear factor in (10) is at most $\sqrt2$. For the Chebyshev
factor the recurrence $T_{j+1}=2xT_j-T_{j-1}$ gives at most
$C_u^{j+1}$ after scaling and normalization. The division
in (10) costs at most a factor $n+1$ in coefficient sum,
by expanding $(1-iy)^{-1}$ at zero through degree $n-1$.
Substitute $y=(t/\sqrt D)(\sqrt D x)$. Applying the two
functionals to $Q$ now costs at most
$\delta C_u^{n+1}\max(1,t/\sqrt D)^n$ in their difference.
Increasing constants, we have shown

$$
 |t\Delta B'(t)|
 \le C n^2 h(t)e^{-nA+K h(t)}
          +\delta t^2 C^{n+1}\max(1,t/\sqrt D)^n.                \tag{12}
$$

The first term also holds for exact data. The estimate uses
only the functionals in (7), including their possible
derivatives at atoms. It requires no lower bound on the
distance between scales.

## 4. From interpolation to total variation

Fix $c<c_0$ positive and take $d$ with
$c<d<c_0$, and $d<D\gamma$ when using noisy data.
Take $n$ sufficiently large and let $T$ be the unique point
where $h(T)=dn$. From (8),

$$
               \sqrt{2dn}\le T\le\sqrt D\, e^{dn/D}.             \tag{13}
$$

For $t\le T$, (9) gives $k(A+B)\le Kdn<An$, so (12) applies.
Put $\rho=A-Kd>0$. In the noisy case the last term in (12)
is at most $\min(t^2,1)e^{-(\gamma-d/D)n^2+O(n)}$ by (13).
By monotonicity of $h$ and $h(t)\le\min(t^2/2,dn)$, integration
of (12) from zero gives

$$
 |\Delta B(t)|+|t\Delta B'(t)|
       \le C n^4\min(t^2,1)e^{-nA+K h(t)},\qquad 0<t\le T .       \tag{14}
$$

Indeed the integral with measure $ds/s$ up to $\min(t,1)$
uses the factor $s^2$. Above one its logarithmic length is
$O(n)$ by (13). The data error decays faster than $e^{-nA}$.
The right hand side of (14) is uniformly at most
$C n^4 e^{-\rho n}$.

In particular the two decays differ by at most one up to $T$,
and at $T$ both are at least $dn-1$. On this low-frequency
interval the difference of exponentials has modulus at most
$e^{1-h(t)}|\Delta B(t)|$. The resulting exponent satisfies

$$
       nA-(K-1)h(t)\ge n\min\{A,A-(K-1)d\}\ge dn .                \tag{15}
$$

For $K\ge1$ the last inequality uses $A>Kd$, and for $K<1$
it uses $A>d$. Retaining the decay in this step is useful
for the rate.

### A frequency band estimate

For any $s>0$, write

$$
              b_F(s)=\sum_{|sa|>1}a(d_a+\lambda_a).
$$

Only finitely many terms occur. On $s\le|t|\le4s$ we have

$$
             |t(B'_F(t)+i b_F(s))|\le C H_F(s).                  \tag{16}
$$

For $|sa|\le1$ the bound follows from (7), since
$|(1-ita)^{-1}|\le1$ and
$|ita/(1-ita)^2|\le1$. For a large term the linear centering
phase has been canceled. Its remaining logarithmic derivative
times $t$ is
$ita(d_a/(1-ita)+\lambda_a/(1-ita)^2)$, of modulus at most
$d_a+\lambda_a$. The corresponding decay at $s$ is at least
$(d_a/2)\log2+\lambda_a/2$. This proves (16).

Let $\psi$ be a smooth cutoff supported in $s\le|t|\le4s$,
with $|\psi|+|t\psi'|\le L_0$. If a transform $g$ satisfies

$$
             |g(t)|+|t(g'(t)+ibg(t))|\le W
$$

on the support, with a real constant $b$, the inverse Fourier
transform of $\psi g$ has $L^1$ norm at most $C L_0 W$.
Indeed modulate by $e^{ibt}$ and rescale $t=sz$. Translation
and dilation preserve the inverse transform's $L^1$ norm.
On the fixed band both the product and its first derivative
are bounded by $C L_0 W$. Apply Plancherel and Cauchy's
inequality with the integrable weight $(1+x^2)^{-1}$.

On a low band restricted to $|t|\le T$, use $g=\Delta\varphi$
and $b=b_F(s)$. Differentiate the difference as

$$
 g'+ibg=(B'_F+ib)g+\varphi_G\,\Delta B'.
$$

By (14)–(16), and conjugation at negative frequencies, we may
take $W=C n^5\min(s^2,1)e^{-dn}$. On a high band we instead
apply (16) separately to each law, using for each its own
phase and $W=C(1+H(s))e^{-H(s)}$.

### Summation without a density assumption

Set $S=T/(1+1/n)$. From (7),
$H(\lambda t)\le\lambda^2 H(t)$ for $\lambda\ge1$, so both
decays at $S$ are at least $dn-O(1)$. Take a smooth even cutoff
equal to one up to $S$ in modulus and zero beyond $T$, with
$|t\psi'|\le Cn$. This is possible by scaling a fixed smooth
transition on $[S,T]$.

Multiply this cutoff and its complement by a smooth dyadic
partition of unity off zero. For example take the differences
$\chi(t/2^{j+1})-\chi(t/2^j)$ for integers $j$, with $\chi$
smooth, even, one on $[-1,1]$ and zero outside $[-2,2]$.
The products cost $L_0=O(n)$. On a low piece use $s=2^j$.
Since $\sum_{2^j\le T}\min(2^{2j},1)=O(1+\log T)$, the low
pieces have summed inverse $L^1$ norm $O(n^7 e^{-dn})$.

For each nonempty high piece use $s=\max(S,2^j)$. We have
$H(s)\ge dn-O(1)$, and also $H(s)\ge D\log s-O_D(1)$ by (8).
Only $O_D(1+n)$ bands can start between $S$ and $e^{dn/D}$.
The later bounds sum geometrically with a linear factor,
since $(1+x)e^{-x}$ is decreasing for $x\ge0$. Thus the sum
of the high norms is $O(n^3 e^{-dn})$.

The inverse transforms converge absolutely in $L^1$ and their
Fourier transforms sum to $\Delta\varphi$ off zero, hence
everywhere by continuity. Uniqueness for finite measures
identifies the resulting density with the difference of laws.
Taking half its $L^1$ norm and using $c<d$ proves the upper
estimate in Theorem 2 for the $M$ list.

## 5. Changing the observation and choosing the order

**Ordinary moments.** Write
$U_F(z)=\mathbb E e^{z\sqrt D F/2}=\sum A_j(F)z^j$ near zero.
The functions $U_F$, $1/U_F$ and $U'_F$ are uniformly bounded
on $|z|\le1$ by (6) and Cauchy's estimate on a larger circle.
If the $A$ data differ by at most $\delta$, the coefficients
through degree $n+1$ of

$$
       (\log U_F)'-(\log U_G)'
      =\frac{U'_F-U'_G}{U_F}
         -\frac{U'_G(U_F-U_G)}{U_F U_G}
$$

are bounded by $C_D(n+3)^2\delta$, by multiplying Taylor
coefficients. The coefficient of degree $j+1$ on the left
is $D\,2^{-j-2}\Delta M_j$. Thus conversion from $A$ to $M$
loses at most a factor $C_D(n+3)^2 2^{n+2}$, absorbed by
decreasing $\gamma$ slightly in Theorem 2.

For either list, fix any admissible $u,c,\gamma$ in that theorem,
using $p=2$. Use the first $\min(n,\lfloor\sqrt{L/\gamma}\rfloor)$
orders in place of $n$. The trivial bound one handles any
bounded values of this minimum, proving the first upper bound
of (3).

**A frequency interval.** Let $V(z)=U_F(iz/4)-U_G(iz/4)$.
It is bounded by $C_D$ on the disk $|z|\le4$ and by $\delta$
on the real interval $[-1,1]$. Its Taylor polynomial of degree
$m$ has supremum norm there at most $\delta+C_D 4^{-m}$.
A polynomial of degree $m$ bounded by $b$ on $[-1,1]$ has
all coefficients bounded by $C b\,3^m$. Indeed the cosine
integrals give Chebyshev coefficients bounded by $2b$, and
the monomial coefficient sum of $T_j$ is at most $3^j$ by
the recurrence. Choose $m=\lfloor L/\log4\rfloor$. For $j\le m$,

$$
         |\Delta A_j|\le C_D 4^j e^{-\theta L},
   \qquad \theta=1-\frac{\log3}{\log4}>0.
$$

Take $n=\lfloor\sqrt L\rfloor$ for large $L$. The first
$n+2$ orders now have error at most $e^{-\theta L/2}$.
The upper bound just proved for $A$ gives the second one
in (3). At $\delta=0$ use continuity of the bound from above.

## 6. Cosine grids and small scales

Let $m$ be a positive multiple of four. Use the two grids

$$
 \theta_j^\pm=\frac{2\pi j+\tau_\pm}{m},
 \quad \tau_+=0,\quad \tau_-=\pi,\quad
 r=\sqrt{Dm/2},\qquad
 X_\pm=\sum_{j=0}^{m-1}\frac{\cos\theta_j^\pm}{r}(G_{D,j}-D),
                                                                    \tag{17}
$$

where the $G_{D,j}$ are independent rate-one gammas of shape
$D$. The sum of any nonconstant Fourier mode of absolute index
below $m$ vanishes on each grid. In particular the center
corrections sum to zero, the sum of the squares of the cosines
is $m/2$, and all scale powers through degree $m-1$ agree.
Thus these are variance-one laws with matching moments through
order $m-1$ by (6).

For $0<q<1$ put $s=2q/(1-q^2)$. The two factors
$1-iq e^{\pm i\theta}$ have product
$(1-q^2)(1-is\cos\theta)$. Multiplying over the grid and
using $i^m=1$ gives

$$
 \prod_j (1-is\cos\theta_j^\pm)
               =(1-q^2)^{-m}(1\mp q^m)^2.
$$

Pairing opposite cosines shows there is no ambiguity in taking
the power $-D$. At frequency $rs$ the two characteristic
functions therefore differ by at least

$$
                   4D\,[q(1-q^2)^D]^m .                           \tag{18}
$$

Indeed $(1-x)^{-2D}-(1+x)^{-2D}\ge4Dx$ for $0<x<1$
by the binomial expansion. Total variation is at least half
the modulus of the difference. Set $q=(1+2D)^{-1/2}$ and take
the least multiple of four strictly larger than $n+2$.
This proves (5).

**Small errors at every order.** Keep the optimizing $q$.
For $\epsilon=e^{-m}$ use

$$
       F_\pm=\sqrt{1-\epsilon^2}\,\frac{G_D-D}{\sqrt D}
                                  +\epsilon X_\pm                \tag{19}
$$

with an independent common gamma law. These laws also belong
to (1). All $M$ entries through $m-3$ coincide. Thereafter
their differences are bounded by $2\epsilon^{j+2}\le2e^{-m^2}$,
since the common term cancels in cumulants and $|M_j(X_\pm)|\le1$.
Likewise in the $A$ list for $\epsilon X_\pm$ the differences
vanish through $m-1$, and are at most $C_D\epsilon^j$ later
by (6). For the common factor the sum of absolute Taylor
coefficients of its $U$ function is bounded uniformly by
Cauchy's estimate on the circle of radius $3/2$. Multiplying
the series gives $|\Delta A_j|\le C_D e^{-m^2}$ for every $j$
of (19). Evaluating at $|z|\le1/4$ gives the same bound for
the characteristic functions on the specified interval.

At the much higher frequency $rs/\epsilon$, (18) is multiplied by

$$
      \left(1+(1-\epsilon^2)r^2 s^2/(D\epsilon^2)\right)^{-D/2}
                         \ge c_D m^{-D/2} e^{-Dm}.
$$

The distance is thus at least $c_D e^{-C_D m}$. For $\delta>0$
take the least positive multiple of four with
$C_D e^{-m^2}\le\delta$ using a common constant $C_D\ge2$
for the three observations. Then $m=O_D(\sqrt L)$.
Combining with (5) proves all the remaining bounds in (3).

The gap in (19) comes from scale separation. In particular no
uniform inequality with a positive power of the observation
error can hold here, even with an infinite list in (2).

## 7. The transition with a prescribed normal variance

Let $0\le v\le1/2$ and restrict (1) to laws having
$\sigma^2\ge v$. Use a superscript $v$ on each diameter.
For $1\le L<\infty$ put

$$
 V=\log(1/v),\qquad
 R_v(L)=\frac{L}{\log(2+L)+\min\{V,\sqrt L\}},                   \tag{20}
$$

with $V=\infty$ at $v=0$ and $R_v(\infty)=\infty$.
The cutoff $1/2$ leaves room for a fixed amount of gamma
variance in the lower examples.

**Theorem 3.** The bounds (3) hold for the three restricted
diameters with every $\sqrt L$ in the rates replaced by
$R_v(L)$, with constants uniform in $v\in[0,1/2]$.
For any fixed positive $v$ the precision rate is therefore
$\exp[-\Theta_{D,v}(L/\log(2+L))]$. The lower examples can
have precisely the required normal variance on both sides.

**Upper bound.** For finite lists of order $n$ it suffices that

$$
             L\ge C_0 n\big(\log(2+n)+\min(V,n)\big)              \tag{21}
$$

to get $C_D e^{-c_D n}$, for some sufficiently large $C_0$
depending only on $D$. In fact repeat §§3–5 with fixed $u,c,d$.
When $v>0$ we also have $T\le\sqrt{2dn/v}$ in (13) from the
normal term. Thus

$$
 \log\max(1,T/\sqrt D)
    \le C_D+\tfrac12\log(2+n)+\min\{dn/D,V/2\}.
$$

In (12) the noise term is at most
$\min(t^2,1)\exp[-L+O_D(n(\log(2+n)+\min(V,n)))]$.
This absorbs the conversion cost from $A$ as well, so (21)
suffices for (14) and the rest of the argument.

Take $n$ down to the lesser of the available order and
$\lfloor b R_v(L)\rfloor$ for a sufficiently small fixed
$b>0$. This order satisfies (21) when positive. Indeed it
is at most $L$, and either $V\le\sqrt L$ or
$b R_v(L)\le\sqrt L$. Bounded values of the rate can again
be handled trivially. For the characteristic function observation
take $\lfloor b R_v(L)\rfloor$ in §5. For large $L$ this is
$o(L)$ uniformly in $v$, so the coefficient estimate there
still gives error at most $e^{-\theta L/2}$. Decrease $b$ to
cover this change. The zero error case follows as before.

**Lower bound.** In (17) use an independent normal $Z$ and
a common gamma $G_D$. Put

$$
 \epsilon=\max(e^{-m},\sqrt{v/2}),\qquad
 Y_\pm=\sqrt v Z+\sqrt{1-v-\epsilon^2}\,\frac{G_D-D}{\sqrt D}
                                      +\epsilon X_\pm .           \tag{22}
$$

Then $v/\epsilon^2\le2$ and $\epsilon\le1/2$.
At $rs/\epsilon$ the normal attenuation is at least
$e^{-r^2s^2}$ and the gamma attenuation is at least
$c_D m^{-D/2}e^{-Dm}$, as in §6. We retain a lower bound
$c_D e^{-C_Dm}$ for total variation. Taking the least multiple
of four greater than $n+2$ handles exact matching, uniformly
even in the presence of the normal component.

All three data differences in (22), including the infinite
lists, are at most

$$
                     (C_D\epsilon/\sqrt m)^m .                    \tag{23}
$$

Indeed the $M$ entry at $j$ differs by at most
$2\epsilon^{j+2}(2/m)^{j/2}$ for $j+2\ge m$ by the largest
scale in (17), and vanishes below that range. For the ordinary
moments first take $X_\pm$ alone. On $|z|=\sqrt{m/2}$ every
scale times $\sqrt D z/2$ has modulus at most $1/2$, so
$|U_{X_\pm}(z)|\le e^{C_D m}$ by (6). Cauchy's estimate gives
$|A_j(\epsilon X_\pm)|\le e^{C_D m}(\epsilon\sqrt{2/m})^j$.
The difference starts at $j=m$. Multiplication by the common
factor costs a bounded coefficient sum as in §6. This also
proves (23) on the observed frequency interval.

For large enough $m$ the negative logarithm in (23) is at
least $c m(\log m+\min(V,m))$, by the choice of $\epsilon$.
Take $m$ to be the next multiple of four above $C R_v(L)$
for a large constant $C=C_D$. Indeed $R_v(L)\gtrsim\sqrt L$,
so for large $L$ we can ensure $m\ge\sqrt L$, which implies
$\log m\gtrsim\log(2+L)$ and
$\min(V,m)\ge\min(V,\sqrt L)$. Increasing $C$ also covers
bounded $L$. This proves Theorem 3.

See the [verification record](GammaStabilityVerification.md)
for comparisons, the scope of the [Lean proofs](GammaStability.lean)
and the [finite checks](GammaStabilityChecks.py).
