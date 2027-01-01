# Sharp fourth-order comparisons at fixed skewness

**yanshao**  ·  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

> All contributions to these manuscripts and their accompanying original code were made by GPT-6.3 Astra. No human has reviewed the work. yanshao is listed as author in name only.
>
> 声明：均由gpt6.3astra贡献，未经人工审核，作者仅挂名。

[Index](README.md) · [Original file](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/GammaOrder.md)

Fix the variance and third moment of a centered quadratic polynomial
of independent standard normals. A polynomial in one normal variable
minimizes the expectation of every test function with convex second
derivative. A weighted difference of two centered squares maximizes
these expectations. Both bounds are attained in
dimension two. In particular, at zero skewness the two laws are a
standard normal and a product of two independent standard normals.

We prove this for signed sums of noncentral gamma variables with an
arbitrary positive lower bound on the shapes. The same two optimizers
give the exact diameter in the fourth Zolotarev metric. A family of
two-term sums connects them, preserving skewness and increasing in
fourth convex order. This also determines the whole region of third
and fourth moments.

## 1. Two laws with the prescribed moments

Write $G_s$ for a gamma variable of shape $s>0$ and rate one, and
$Y(d,\lambda)$ for $G_{d+N}$ mixed over a Poisson variable $N$ of
mean $\lambda\ge0$. Fix $D>0$ and put $b=D^{-1/2}$. Consider
independent terms in the finite or countable $L^2$ sum

$$
 F=\sigma Z+\sum_i a_i\big(Y(d_i,\lambda_i)-d_i-\lambda_i\big),
 \qquad d_i\ge D,\qquad
 \sigma^2+\sum_i a_i^2(d_i+2\lambda_i)=1.                         \tag{1}
$$

Here $Z$ is standard normal and the $a_i$ have either sign. Omit
terms with zero variance. Write

$$
 m=\frac{\mathbb E F^3}{2b},\qquad
 h=\frac{\mathbb E F^4-3}{6b^2},\qquad
 f(y)=\frac{y(3-y^2)}2 .
$$

We will see that $|m|\le1$. Define $y$ by $f(y)=m$ on $[-1,1]$,
where $f$ is strictly increasing. Put

$$
 A=\frac{\sqrt{2-y^2}+y}{2},\qquad B=\frac{\sqrt{2-y^2}-y}{2}.
$$

Thus $A,B\ge0$, $A^2+B^2=1$, $A-B=y$ and $A^3-B^3=m$.
Take independent copies for the two terms of $F_+$ and define

$$
 \begin{aligned}
 F_-&=by\big(Y(D,\lambda_*)-D-\lambda_*\big),
   &\lambda_*&=\frac D2(y^{-2}-1) \quad (y\ne0),\\
 F_-&=Z &&(y=0),\\
 F_+&=b\big[A(G_D-D)-B(G'_D-D)\big].
 \end{aligned}                                                    \tag{2}
$$

Both belong to (1) with the prescribed $m$. Write $L\preceq_4 U$
if $\mathbb E g(L)\le\mathbb E g(U)$ for every $C^2$ function $g$
with convex $g''$ for which both expectations are finite.

**Theorem 1.** For every sum (1),

$$
 F_-\preceq_4 F\preceq_4 F_+ .                                    \tag{3}
$$

For either comparison of distinct laws, equality for a particular
test holds exactly when it agrees with a polynomial of degree at
most three on the union of their supports. In particular the bounds
are sharp simultaneously for all $(x-t)_+^3$, $|x-t|^p$ for real
$p\ge3$, and all real exponentials with finite expectations. For
the cubic tests strictness holds precisely at strikes in the interior
of that union. For $p>3$ or a nonconstant exponential it holds for
every distinct pair in (3).

The normalized fourth cumulant has the exact range

$$
 \ell(y)=1-(1-y^2)^2\ \le h\le\
 H(y)=1-\tfrac12(1-y^2)^2 .                                     \tag{4}
$$

Equality on the left requires the single term in (2), or the normal
at zero. Equality on the right requires the two indicated central
terms, omitting any zero coefficient. The descriptions allow
permutation and combination of normal noise. At $|m|=1$ the class
consists of one law. Every intermediate $h$ is achieved with at most
two terms of shape $D$, allowing the normal convention in (2).

**Gaussian polynomials.** Take $D=1/2$ and a centered polynomial
$X^\top M X-\operatorname{tr}M+v^\top X$ of variance one, with $M$
real symmetric and $X$ a standard normal vector. In an eigenbasis
a summand $\theta(X_i^2-1)+v_i X_i$ with $\theta\ne0$ has
$a_i=2\theta$ and $\lambda_i=v_i^2/(8\theta^2)$ by completion of
the square. Directions in the kernel give the normal part. The
two laws in (2) now take the simple forms

$$
 \frac{y}{\sqrt2}(X_1^2-1)+\sqrt{1-y^2}\,X_1,\qquad
 \frac{A(X_1^2-1)-B(X_2^2-1)}{\sqrt2}.                           \tag{5}
$$

Thus in each fixed dimension $n\ge2$ the complete region is
$\mathbb EF^3=2\sqrt2 f(y)$, $\mathbb EF^4\in[3+12\ell(y),3+12H(y)]$.
For $n=1$ only the lower curve occurs. For the standardized sum of
$k$ independent copies of the same polynomial, take $D=k/2$.
Adding independent Poisson and gamma parameters gives (1), and
the same one- and two-coordinate constructions realize (2) and
the interpolation in §6 after repetition.

At $m=0$, orthogonal rotation turns $(X_1^2-X_2^2)/2$ into a product.
With $\mu_p=\mathbb E|Z|^p$, this gives the sharp bounds
$\mu_p\le\mathbb E|F|^p\le\mu_p^2$ for $p\ge3$ at zero skewness,
without requiring symmetry of $F$.

**Relation to earlier bounds.**
[Pang, Theorem 2.1 and (12)](https://arxiv.org/abs/2609.05914v1)
gives an upper comparison for real central Gaussian quadratics
against a gamma difference matching the first three moments. It
assumes polynomial growth of the test and its first two derivatives,
which includes the cubic calls.
In the normalization here its scales are $\pm b$ with shapes
$D(1\pm m)/2$ at $D=1/2$. At interior $m$ these shapes fall
below the imposed bound. In the central case the upper estimate
in (3) follows by using Pang's chord on the shorter interval proved
in §3. The upper bound on $h$ alone already appears in
[the skewness paper, (19)](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/GammaSigns.md#10-the-two-crossings-near-the-mean).
The lower law, the comparison allowing linear terms and the ordered
path require further arguments. We give the proofs below.

## 2. A mixture with two Erlang shapes

Introduce the coordinates

$$
 v_i=d_i+2\lambda_i,\quad w_i=a_i^2v_i,\quad
 x_i=a_i/b,\quad e_i=\lambda_i/v_i,\quad c_i=x_i(1+e_i).
$$

For the normal component put $w_i=\sigma^2$ and $x_i=e_i=c_i=0$.
Then $\sum_i w_i=1$ and

$$
 0\le e_i<1/2,\qquad x_i^2\le w_i(1-2e_i),\qquad
 c_i^2\le w_i .                                                   \tag{6}
$$

Indeed $(1-2e)(1+e)^2=1-e^2(3+2e)$. The following random variable
$J_F$ is the rescaled variance measure in the infinitely divisible
representation. Select $i$ with probabilities $w_i$, then use

$$
 J_F\mid i \ \sim\
 \begin{cases}
 x_iG_2 &\text{with probability }1-2e_i,\\
 x_iG_3 &\text{with probability }2e_i .
 \end{cases}                                                      \tag{7}
$$

For the log moment generating function $K_F(z)=\log\mathbb E e^{zF}$,

$$
 K_F''(z)=\mathbb E e^{bzJ_F},\qquad
 m=\sum_i w_i c_i,\qquad h=\sum_i w_i x_i(2c_i-x_i).              \tag{8}
$$

In fact a gamma term contributes
$-d_i\log(1-a_i z)+\lambda_i a_i z/(1-a_i z)-a_i z(d_i+\lambda_i)$
to $K_F$. Two differentiations give (7). Thus $\mathbb E J_F=2m$
and $\mathbb E J_F^2=6h$. This proves $|m|\le1$ and checks (2)
and its values in (4). On every closed real interval $|bz|\le r<1$
the second derivatives are bounded by $w_i(1-r)^{-3}$. Integration
twice gives locally uniform convergence of the log transforms.
Uniform integrability of the exponentials follows by slightly
increasing $r$, so the transforms are those of the $L^2$ limit.

**Proposition 2.** The mixtures themselves satisfy

$$
 J_{F_-}\preceq_{\rm cx} J_F\preceq_{\rm cx} J_{F_+},             \tag{9}
$$

where ordinary convex order means comparison for all convex tests
with finite expectations. It suffices to compare the calls
$\mathbb E(J-t)_+$ for $t\ge0$ and their reflections
$\mathbb E(-J-t)_+$ for $t\ge0$. Indeed the means agree, and the
claim follows by integrating the second derivative measure of a
convex function on either side of zero.

## 3. Proof of the two mixture bounds

Fix a strike $t\ge0$. For an individual term write $x=x_i$, $c=c_i$.
The conditional call vanishes if $x\le0$. For $x>0$, put $v=t/x$.
Integrating the two Erlang survival functions gives respectively
$x(2+v)e^{-v}$ and $x(3+2v+v^2/2)e^{-v}$. Their mixture is

$$
 C_t(x,c)=\big[c(2+2v+v^2)-t(1+v)\big]e^{-v},
 \qquad
 \partial_x C_t(x,c)=(c/x-1)v^3e^{-v}.                          \tag{10}
$$

Both bounds use the increase in $x$ at fixed $c$ for $0<x\le c$.

**Upper bound.** All effective scales satisfy $-B\le c_i\le A$.
For if $c_i>A$, then $w_i\ge c_i^2>A^2$ and the remaining mass
is less than $B^2$. Each remaining $c_j$ is at least $-B$ by (6).
It follows that $m\ge w_i c_i-(1-w_i)B>A^3-B^3$, a contradiction.
Reflection proves the other side.

Increase $x$ to $c$ in (10). This bounds each conditional call by
$\psi(c)=\mathbb E(cG_2-t)_+$, also valid when $x\le0$.
The function $\psi$ is convex. Its chord on $[-B,A]$ gives

$$
 \sum_i w_i\psi(c_i)\le A^2\psi(A)+B^2\psi(-B),
$$

since the barycenter of these endpoints with these probabilities
is $m$. The right side is the call for $J_{F_+}$.

**Lower bound.** By (6), for $x>0$ one has
$x\le c\le x(3-x^2)/2=f(x)$. Decrease $x$ to $u=f^{-1}(c)$
in (10). The resulting lower bound depends only on $c$,

$$
 P_t(c)=
 \begin{cases}
 C_t(u,c),\quad u=f^{-1}(c),&0<c\le1,\\
 0,&-1\le c\le0 .
 \end{cases}
$$

For $0<c<1$, put $v=t/u$. Because $f'(u)=3(1-u^2)/2$,
the derivative simplifies to

$$
 P_t'(c)=(2+2v+v^2+v^3/3)e^{-v},\qquad
 \frac{d}{du}P_t'(f(u))=\frac{v^4}{3u}e^{-v}\ge0.               \tag{11}
$$

The extension is continuous at both ends of the positive interval,
and its right derivative at zero is nonnegative. For $t=0$ it is
simply $2c_+$. Thus $P_t$ is convex. Jensen gives
$\sum_iw_iP_t(c_i)\ge P_t(m)$, the call for $J_{F_-}$.
Replacing $F$ by $-F$ replaces $y$ by $-y$ and swaps $A,B$,
so both reflected inequalities follow. This proves (9).

**Gaps.** For the upper endpoint we have the identity

$$
 H(y)-h=\sum_i w_i\big[(A-c_i)(c_i+B)+(c_i-x_i)^2\big].           \tag{12}
$$

For the lower one set $u_i=f^{-1}(c_i)$ and
$L(c)=\ell(f^{-1}(c))$. Then

$$
 \begin{aligned}
 h-\ell(y)
  &=\sum_i w_i(x_i-u_i)(2c_i-x_i-u_i)
     +\sum_i w_i\big[L(c_i)-L(m)-\tfrac83 y(c_i-m)\big]\\
  &\ge\sum_i w_i\big[(x_i-u_i)^2+\tfrac89(c_i-m)^2\big].
 \end{aligned}                                                    \tag{13}
$$

Indeed $u_i,x_i,c_i$ occur in that order or its reverse.
Also $L'(f(u))=8u/3$ has finite one-sided limits and
$L''(f(u))=16/[9(1-u^2)]$ in the interior. This proves the
quadratic remainder estimate up to the endpoints by continuity.

Both coefficients in (13) are sharp with the other held fixed.
Take a single central term of scale $bx$ and shape $D/x^2$ as
$x\downarrow0$. Then $c=m=x$, $u=f^{-1}(x)\sim2x/3$ and
$h-\ell(u)=(x-u)^2$. For the second coefficient use two central
terms of scales $\pm bx$ and shapes $D/(2x^2)$, with
$0<x\le1/\sqrt2$. Now $m=0$ and subtracting the first sum of
squares from the gap $x^2$ leaves $x^2-(x-u)^2\sim8x^2/9$.

A zero gap in (12) requires $x_i=c_i\in\{-B,A\}$. The total variance
weights there must be $B^2,A^2$. At each nonzero endpoint one index
already uses at least its full allotment by (6), hence is central of
shape $D$. A zero endpoint has weight zero. A zero gap in (13) forces
$x_i=y$ and $c_i=m$ throughout. At zero this leaves only normal
noise. Otherwise $y^2=1-2e_i$ forces $w_i=1$ and $d_i=D$ in (6),
giving exactly (2).

## 4. Passing from calls to cubic calls

Here is the transfer argument, with the kernel kept explicit.
Let $L,U$ be two sums (1) of the same $m$ and suppose
$J_L\preceq_{\rm cx} J_U$. Put

$$
 D_1(t)=\mathbb E(J_U-t)_+-\mathbb E(J_L-t)_+,\qquad
 D_3(t)=\frac{\mathbb E(U-t)_+^3-\mathbb E(L-t)_+^3}{6}.
$$

Both functions are continuous with exponentially decreasing tails.
For the left tails use equality of the respective moments through
degrees one and three to replace right powers by left powers. For a
function $D_j$ write $\widehat D_j(z)=\int e^{zt}D_j(t)\,dt$.
For small real $z$,

$$
 \begin{aligned}
 K_U''(z)-K_L''(z)&=(bz)^2\widehat D_1(bz),\\
 e^{K_U(z)}-e^{K_L(z)}&=z^4\widehat D_3(z).
 \end{aligned}                                                     \tag{14}
$$

For $z>0$ these follow by integrating each call separately, using
$\int_{-\infty}^x e^{zt}(x-t)^j\,dt=j!e^{zx}/z^{j+1}$. Analyticity
gives the extension across zero. In particular,

$$
 \int D_1=3(h_U-h_L),\qquad
 \int D_3=\frac{b^2}4(h_U-h_L)=\frac{\mathbb E U^4-\mathbb E L^4}{24}.
                                                                    \tag{15}
$$

Integrate the first equation of (14) twice and use the integral
formula for a difference of exponentials. This yields

$$
 \widehat D_3(z)=b^2
 \int_0^1 s^2(1-s)\widehat D_1(bsz)\,ds
 \int_0^1\exp\{rK_U(z)+(1-r)K_L(z)\}\,dr .                         \tag{16}
$$

For $0\le r\le1$ let $U_r$ have log transform $rK_U$.
Multiply every shape, Poisson mean and normal variance by $r$,
leaving scales unchanged and adjusting the center. Use zero at
$r=0$. Define $L_r$ likewise. These laws depend weakly continuously
on $r$, by their transforms near zero.

By assumption $D_1\ge0$. If $\int D_1=0$, (14) implies equality
of laws. Otherwise take $W$ of density $D_1/\int D_1$,
$S$ of density $12s^2(1-s)$ on $(0,1)$ and $R$ uniform there,
independently. Use independent fractional laws conditional on $R$,
independent also of $W,S$. Uniqueness of the bilateral Laplace
transform of finite signed measures with exponential tails gives

$$
 D_3(t)\,dt=\frac{b^2}4(h_U-h_L)\,
  \mathcal L\big(U_R+L_{1-R}+bSW\big).                              \tag{17}
$$

In particular $D_3\ge0$ everywhere. This proves fourth convex order
by the [truncated moment characterization of Denuit, Lefèvre and
Shaked, Theorem 3.2](https://files.ele-math.com/articles/mia-01-56.pdf).
For clarity, if $\nu=g^{(4)}$ is the nonnegative distributional
derivative measure of a test as in §1, then

$$
 \mathbb E g(U)-\mathbb E g(L)=\int D_3(t)\,\nu(dt).                 \tag{18}
$$

Indeed, integrate the right cubic kernels divided by six over
$t\ge0$ and the left cubic kernels over $t<0$ against $\nu$.
These integrals are finite for fixed argument and reproduce $g$
up to a cubic, since the fourth derivatives agree. Tonelli applies
to each nonnegative part and the cubics cancel. This proves (18)
even for nonsmooth $g''$. Applying (17) to (9) proves (3).

## 5. Strictness and the diameter

Each nonzero fractional law $U_r$ has interval support with endpoints
$r$ times those of $U$, and its density is bounded below by a positive
constant locally inside this support. Here and below the bound holds
almost everywhere on a neighborhood. To check this, a normal component
or two opposite signs already give the bound on every compact interval,
by convolution with a remaining law restricted to a bounded interval
of positive mass. A single gamma variable has the bound on its open
half-line by the Poisson term of index zero. With all signs positive
the lower endpoint is $-r\sum_i a_i(d_i+\lambda_i)$, possibly
$-\infty$. In the finite-endpoint case the lower bound on the
variable follows by passage to the limit. For any interior point
choose a finite partial sum whose endpoint is strictly to its left
by a fixed margin and whose independent remainder has sufficiently
small variance. With positive probability this remainder lies within
half the margin of zero. The finite convolution has the claimed local
bound on the necessary compact subinterval. This proves both assertions.
Reflect to treat all negative signs.

Suppose now that the laws differ. For any interior point $t$ of the
support of $U$, split off an independent $U_{1/2}$ in (17) for
$R>1/2$. Its density has a positive lower bound near $t/2$. As
$r\to1$ and $s\to0$, the remaining law conditional on $R=r,S=s$
converges weakly to another $U_{1/2}$. Its mass in a sufficiently
small open neighborhood of $t/2$ therefore stays bounded away from
zero. Integrating over a rectangle of such parameters gives a positive
density lower bound near $t$ in (17). Continuity implies $D_3(t)>0$.
The same proof near $r=0$ works for $L$. Both support intervals contain
zero in their interiors, and outside the open union $D_3$ vanishes by
moment matching. Equation (18) proves exactly the stated equality
criterion. A continuous function which is cubic on the interior
agrees with that cubic at the finite endpoints as well.

Define $\zeta_4(X,Y)$ as the supremum of the absolute expectation
difference over $C^3$ tests with $1$-Lipschitz third derivative.
For an ordered pair as above,

$$
 \zeta_4(L,U)=\int D_3=\frac{b^2}4(h_U-h_L).                        \tag{19}
$$

Indeed $x^4/24\pm g(x)$ have convex second derivatives for every
such test $g$, and $x^4/24$ attains the bound.

**Theorem 3.** At fixed $m$ the diameter in $\zeta_4$ is

$$
 \frac{b^2}{8}(1-y^2)^2.                                          \tag{20}
$$

For $|m|<1$ only the pair in (2), up to exchange, attains it.

To see this, (19) shows that the distances from any member to the
two endpoints sum to (20). For two members the triangle inequality
through either endpoint bounds their distance by the smaller of two
numbers averaging (20). For uniqueness, put
$C_X(t)=\mathbb E(X-t)_+^3/6$. For a test in the definition of $\zeta_4$,
its fourth derivative is a density bounded in absolute value by one.
The calculation in (18), or its application to $x^4/24\pm g$,
bounds the distance by $\int |C_X-C_Y|$. This is at most
$\int(C_{F_+}-C_{F_-})$. The inequality is strict on a neighborhood
of zero unless the pair consists of the two endpoints, by the
strictness just proved.

## 6. A shortest path with two coordinates

Assume $0\le m<1$. Reflect the whole construction for $m<0$.
Let $q$ increase from $0$ to $B^2$ and set

$$
 p=1-q,\qquad k=m+q^{3/2},\qquad r(3p-r^2)/2=k,\qquad
 0\le r\le\sqrt p .
$$

There is a unique continuous choice of $r$, since the left side
increases strictly from zero to $p^{3/2}$ and $k\le p^{3/2}$.
Use a positive term of variance $p$, scale $br$, shape $D$ and
Poisson mean $D(p/r^2-1)/2$. Use a normal of variance $p$ if $r=0$.
Add an independent negative central term of scale $-b\sqrt q$
and shape $D$, omitting it at zero. Call the sum $F(q)$. Its
normalized third moment is $k-q^{3/2}=m$, and

$$
 h(q)=p^2-(p-r^2)^2+q^2 .                                        \tag{21}
$$

At $q=0$ and $q=B^2$ these are precisely $F_-$ and $F_+$.
In the polynomial realization the two coordinates before repetition
are
$r(X_1^2-1)/\sqrt2+\sqrt{p-r^2}\,X_1-\sqrt{q/2}(X_2^2-1)$.

**Theorem 4.** This path increases in fourth convex order. The
function $h(q)$ is strictly increasing, so reparametrization by
$b^2 h(q)/4$ is an isometry from a real interval for $\zeta_4$.

For $t\ge0$ the reflected call for $J_{F(q)}$ is
$q\,\mathbb E(\sqrt q G_2-t)_+$, strictly increasing. For
$0<q<B^2$ the positive call, with $v=t/r$, is

$$
 \big[k(2+2v+v^2)-pt(1+v)\big]e^{-v}.
$$

In the open interval $r<\sqrt p$, so implicit differentiation is
valid. Use $k'=3\sqrt q/2$, $p'=-1$ and
$3(p-r^2)r'=2k'+3r$. By (10) the coefficient of $r'$ is
$(p-r^2)v^3e^{-v}/2$. The derivative of the call is therefore

$$
 \left[k'(2+2v+v^2+v^3/3)+t(1+v+v^2/2)\right]e^{-v}>0.           \tag{22}
$$

Continuity of the calls includes both endpoints, also when $m=0$
and $r\to0$. The reflected and positive calls compare the mixtures
in convex order, with strictly positive integrated difference.
Equations (15)–(19) give the result and finish the attainability
claim of Theorem 1.

## 7. Matching four moments with variable shapes

In this section the shapes can vary continuously above the floor
$D$. The resulting laws need not come from a fixed Gaussian dimension.
The usual three-moment fit by a centered and scaled chi-square law
and the four-moment condition for a noncentral fit are discussed in
[Zhang, Shen and Wu, §§2.2–2.3](https://arxiv.org/abs/2005.00905v2).
Here is an ordered construction that respects the floor and continues
through the region where a single noncentral fit fails.

**Proposition 5.** Assume $0\le m<1$, reflecting for negative $m$.
In the class (1) a single term, allowing the normal convention,
matches a prescribed $h$ exactly for $\ell(y)\le h\le m^2$.
The central subclass, including normal noise, realizes precisely
$m^2\le h\le H(y)$, using at most two terms. The two constructions
join in a second shortest path from $F_-$ to $F_+$. Its joining
point is the least law of the central subclass in fourth convex order.

For a single term with $m>0$ we must have $c=m$. Its scale $bx$,
shape and Poisson parameter are determined by

$$
 x=m-\sqrt{m^2-h},\qquad
 d=\frac{D}{x^2}(3-2m/x),\qquad
 \lambda=\frac{D}{x^2}(m/x-1).                                    \tag{23}
$$

Indeed $h=x(2m-x)$ and $x\le m$. The floor $d\ge D$ is exactly
$m\le f(x)$, so $x$ ranges from $y$ to $m$. Formula (10) increases
along the path, with reflected calls zero. At $m=0$ this part
consists only of the normal law.

For central terms $h-m^2=\sum_i w_i(x_i-m)^2$. Jensen on $\psi$
in §3 and its reflection gives the least law at common scale $bm$,
namely $bm(G_{D/m^2}-D/m^2)$ when $m>0$, and the normal at zero.
This is the end of the single-term construction. To continue,
take variance weights $p=1-q,q$ and central scales $ba,-b\sqrt q$ with

$$
 0\le q\le B^2,\qquad a=\frac{m+q^{3/2}}{1-q},\qquad
 h=m^2+\frac{q}{1-q}(m+\sqrt q)^2 .                               \tag{24}
$$

The first shape is $Dp/a^2\ge D$ because $m+q^{3/2}\le p^{3/2}$.
The second is $D$. Use a normal if $a=0$ and omit the second term
at $q=0$. The scale distribution has mean $m$ and second moment
given in (24). Its two endpoints move apart monotonically, so the
chord inequality compares these distributions in convex order.
Multiplying by an independent $G_2$ preserves that order, giving
the required comparison of the mixtures. At $q=B^2$ we reach
$F_+$. The fourth moment increases continuously and strictly along
the combined path, so (19) proves the assertion about distance.

## 8. An obstruction below exponent three

For any distinct ordered pair $L,U$ above
and $2<p<3$ one has, as $t\to+\infty$,

$$
 \mathbb E|U-t|^p-\mathbb E|L-t|^p
 =\binom p4 t^{p-4}(\mathbb E U^4-\mathbb E L^4)+O(t^{p-5}).
$$

Expand through degree four for $|x|\le t/2$ and use exponential
tails on the complement. The leading coefficient is negative.
Consequently an extension to these powers at **all shifts** is
impossible. This argument does not settle the unshifted extremum
in this range.

See the [verification record](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/GammaOrderVerification.md) for the
literature comparison, the scope of the [Lean file](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/GammaOrder.lean)
and the [independent finite checks](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/GammaOrderChecks.py).
