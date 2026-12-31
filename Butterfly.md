# Zeros in butterfly regions and the error term in Littlewood's gap bound

Let $X=\log C(t)/m$, where $C(t)$ is the analytic conductor
and $m$ the degree. We give unconditional estimates as $X\to\infty$, with
no further restriction on the degree or height.

* For fixed $0<\alpha<1$ the central half-width of a butterfly
  region can be taken of order $(\log X)^{-\alpha}$ with wing
  slope $\tan(\pi\alpha/2)$. We can use the **maximum** of the
  half-width and the wing term. At half-width $(\log X)^{-\kappa}$
  with $0<\kappa<\alpha$, the region contains
  $\gg_\alpha(\log X)^{1-\kappa/\alpha}$ separated zeros.
* For a horizontal strip put $v=\log\log X$ and
  $A=\pi(1+2\vartheta)/4$, where the local roots are bounded by
  $p^\vartheta$ at a prime $p$. We obtain a zero at distance in
  height less than $A/(v-\log\log\log v-O(1))$ from the centre.

Both estimates exclude the central ordinate. Both allow disk deletions
with the cost of a disk decreasing as its centre moves away from the
critical line. See [§8](#8-comparisons) for the specific comparisons
with Hall–Hayman, Zhao and the earlier short-interval estimate.

## 1. Results

Use the [hypotheses in §1 of the short-interval paper](UniformGaps.md#1-setting-and-statements).
Explicitly, the Euler product

$$
 L(s)=\prod_p\prod_{j=1}^m (1-\alpha_j(p)p^{-s})^{-1}
 \qquad (\Re s>1)
$$

converges absolutely there, with $|\alpha_j(p)|\le p^\vartheta$,
$0\le\vartheta\le1$. Suppose

$$
 \Xi(s)=[s(s-1)]^r N^{s/2} L(s)
       \prod_{j=1}^m\Gamma_{\mathbb R}(s+\mu_j),\qquad
 \Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)
$$

is entire of order one and satisfies
$\Xi(s)=\epsilon\overline{\Xi(1-\bar s)}$, $|\epsilon|=1$.
Here $m\ge1$, $N\ge1$, $\Re\mu_j>-1$, and $0\le r\le m$ is
the common order of the poles removed at $0,1$, zero if regular.
The points counted are zeros $\rho=\beta+i\gamma$ of $\Xi$.
They have $0\le\beta\le1$ by the Euler product and reflection.
Let $t$ be real and put

$$
 c_t=1/2+it,\quad C(t)=N\prod_j(3+|\mu_j+it|),\quad
 W=\log C(t),\quad X=W/m,\quad x=\beta-1/2,\quad y=\gamma-t .
$$

Fix $0<\varepsilon<1$. Consider the following two choices for
the outer height bound $H_T$, the weight $q_T$, the count parameter
$Y$ and the minimum size $L_T$. In the first row fix $0<\alpha<1$
and put $p=1/\alpha$ (from now on $p$ is a real parameter),
$\theta=\pi/(2p)$. In the second put $A=\pi(1+2\vartheta)/4$.

$$
\begin{array}{c|c|c|c|c}
 & H_T(x) & q_T(x) & Y & L_T\\ \hline
 \text{butterfly} & \max(T,|x|\tan\theta)
  &(1+|x|/T)^{-p} & T^p\log X & 1\\
 \text{strip} & T & e^{-\pi |x|/(2T)}
  & e^{-A/T}\log X & 1+\log\log(e/T)
\end{array}
\tag{1}
$$

**Theorem 1.** There are constants $c>0$ and $C_0>0$, depending
only on $\varepsilon$ and in the first row also on $\alpha$, with the
following properties. Take $0<T\le1/4$, $X$ sufficiently large and
$Y\ge C_0 L_T$. There is a set of zeros satisfying

$$
 X^{-\varepsilon}<|y|<H_T(x),\qquad
 |\rho-\rho'|>X^{-\varepsilon}\quad(\rho\ne\rho'),\qquad
 \sum_\rho q_T(x)\ge cY .
 \tag{2}
$$

More precisely, delete any finite collection of closed disks of radius
$X^{-\varepsilon}$ about points $s_j$ with

$$
 \sum_j q_T(\Re s_j-1/2)\le cY .
 \tag{3}
$$

The total multiplicity remaining in $X^{-\varepsilon}<|y|<H_T(x)$
is at least $m X^{1-\varepsilon}$. Distances in (2) are Euclidean
in the complex plane. Different points may have the same ordinate.

For example, the butterfly bound implies a separated set of size
$\gg Y$ since $q_T\le1$. If all the zeros counted lie at horizontal
distance at least some fixed $a>0$ from the line, it forces
$\gg_a\log X$ such points, even for shrinking $T$. In this example
the constant may also depend on $\varepsilon,\alpha$.

**Corollary 2.** With sufficiently large constants depending only on
$\varepsilon$ and, for the butterfly, on $\alpha$, the theorem applies at

$$
 T_b=C_1(\log X)^{-\alpha},\qquad
 T_s=\frac{A}{v-\log\log\log v-C_2},\qquad v=\log\log X .
 \tag{4}
$$

Without deletions, at $T_b$ one can require
$|y|>c_1/\log X$ in the multiplicity bound, for some $c_1>0$.
At $T_s$ the separated set has size $\gg_\varepsilon\log\log v$.

Indeed $Y=C_1^p$ at $T_b$. At $T_s$ we have $Y=e^{C_2}\log\log v$
and $L_{T_s}=\log\log v+O(1)$ uniformly for $\pi/4\le A\le3\pi/4$.
We prove the stronger inner bound at $T_b$ in §7.

For $\zeta(s)$ one has $X=\log(3+|t|)$. For a primitive nonprincipal
Dirichlet character of conductor $q$, $X=\log(q(3+|\mu+it|))$
where $\mu=0$ or $1$. Thus (4) applies at $t=0$ as $q\to\infty$,
including for nonreal characters. The inequalities use both signs
of $y$ together.

## 2. Why use an almost holomorphic test?

In the strip, an exponential of a hyperbolic cosine is large on the
central segment and much larger at the right edge. Its value on the
horizontal boundary, though small by comparison, has to compete with
poles of arbitrary multiplicity. Estimating the boundary integral
absolutely against the whole zero count costs powers of $1/T$.
This leads to a $\log(1/T)$ threshold for $Y$ in the
[earlier estimate](UniformGaps.md).

Here we put a **negative real part** on the exterior and keep a
negative allowance even at each suppressed point. We smooth the test
near the boundary. An area error from the smoothing can be charged
to each individual zero against its own allowance. A Cauchy integral
solves a second problem inside the contour, where a change of analytic
formula would otherwise introduce too large an error. The correction
uses the same zero factors as the main term.

Use a scale $0<h\le1/4$ and coordinates

$$
 s=c_t+h z,\quad z=\xi+i\eta,\quad
 a_\rho=(\rho-c_t)/h,\quad D=1/2+\vartheta+h,\quad
 \Omega=\{z:|\xi|<D/h\}.
$$

Define

$$
 R=\begin{cases} h^{-p} &\text{butterfly},\\
             \exp((1/2+\vartheta)/h)&\text{strip},
    \end{cases}
 \qquad
 L_h^*=\begin{cases} 1 &\text{butterfly},\\
             1+\log\log(e/h)&\text{strip}.
    \end{cases}
$$

In estimates below, constants can depend on $p$ in the butterfly
case and are absolute in the strip case. Write $dA$ for planar area,
$\bar\partial=(\partial_\xi+i\partial_\eta)/2$ and
$\omega(z)=(1+|z|^2)^{-1}$.

Let $K$ be an even smooth function on the closed strip, holomorphic
for $|\eta|$ sufficiently large, with
$K(z)=O_h((1+|\eta|)^{-1-\nu})$ there for some $\nu>0$.
The symmetrized logarithmic derivative is

$$
 F(z)=\frac h2\left(\frac{\Xi'}{\Xi}(c_t+hz)
                    -\frac{\Xi'}{\Xi}(c_t-hz)\right)
     =\sum_\rho\frac{z}{z^2-a_\rho^2}.
 \tag{5}
$$

This is Hadamard factorization with the constant cancelled. The
series converges absolutely locally off the poles and counts
multiplicities. A zero with $a_\rho=0$ contributes $1/z$ per copy.
There is no assumption of symmetry about height $t$.

On the vertical lines one has

$$
 F(\pm D/h+i\eta)=\pm hW/2+
 O\big(hm(h^{-2}+\log(2+h|\eta|))\big).
 \tag{6}
$$

In fact for $\Re s=1+\vartheta+h$ the Euler logarithmic derivative
is $O(m/h^2)$ by absolute majorization by
$m\sum_{n\ge2}(\log n)n^{-1-h}$. Pole factors cost $O(m/h)$.
The digamma bound $|\psi(w)-\log w|\le1/\Re w$ for $\Re w>0$
and comparison of $3+|\mu_j+it|$ with $|s+\mu_j|$ give an error
$O(h^{-1}+\log(2+|\Im s-t|))$ per gamma factor. For this comparison
$|s+\mu_j|\ge h$ and the two quantities differ by at most
$6+|\Im s-t|$. Reflection gives the left edge. See also
[the derivation at bounded height offset](UniformGaps.md#2-bounds-for-the-completed-logarithmic-derivative).

Cauchy–Green and evenness give

$$
 \sum_\rho K(a_\rho)=
 \frac{1}{2\pi i}\int_{\partial\Omega} K F\,dz
 -\frac1\pi\int_\Omega F\,\bar\partial K\,dA .
 \tag{7}
$$

The right edge is traversed upwards. To justify the limit, the
Hadamard estimate at real part $3$ gives
$O(W+m\log(2+|u-t|))$ zeros in $|\gamma-u|\le1$.
The same bound holds for the area integral of $|\Xi'/\Xi|$ on
$-2\le\Re s\le3$, $|\Im s-u|\le1$. Indeed subtract its value
at $3+iu$. Terms with $|\gamma-u|>2$ then cost
$O((1+|\gamma-u|^2)^{-1})$ each and the remaining singularities
are locally integrable with a uniform bound. The weighted sum is
bounded by the real part at $3+iu$, as in
[(8) of the previous paper](UniformGaps.md#2-bounds-for-the-completed-logarithmic-derivative).
These estimates give absolute convergence on the left and, by
averaging over unit intervals of $|\eta|$ for fixed $h$, a sequence
of truncations on which both horizontal integrals tend to zero.

Suppose
$|\bar\partial K(z)|\le E(1+|z|)^{-6}$. The area term in (7)
is bounded in modulus by

$$
 C E\sum_\rho\omega(a_\rho).
 \tag{8}
$$

Indeed the integral over the plane of
$(1+|z|)^{-6}|z/(z^2-a^2)|$ is $O(\omega(a))$.
For $|a|\ge2$ use $O(|z|/|a|^2)$ up to $|a|/2$. Outside,
extract $O(|a|^{-2})$ from the weight and use
$\tfrac12(|z-a|^{-1}+|z+a|^{-1})$, whose integral against
$(1+|z|)^{-4}$ is bounded uniformly by splitting at distance one
from each pole. The latter argument also suffices for bounded $a$.

Finally the constants in (6) contribute

$$
 \frac{hW}{2\pi}\int_{\mathbb R}K(i\eta)\,d\eta + O(EhW).
 \tag{9}
$$

Apply Cauchy–Green to $K$ separately on the two half-strips.
This moves each constant integral to the imaginary axis and costs
$O(E)$ before multiplication by $hW$. Only the test is moved across
that axis.

## 3. Coordinates and disk factors

In §§3–7 the letter $v$ denotes a coordinate. On the strip
$w=u+iv$, $|v|<\pi/2$, use the map and parameter

$$
 z=f(w)=
 \begin{cases}
 \sinh(w/p)&\text{butterfly},\\ w&\text{strip},
 \end{cases}
 \qquad
 \lambda=\begin{cases}1-1/p&\text{butterfly},\\ 1/2&\text{strip}.\end{cases}
$$

The derivative has real part bounded below by a positive constant,
so integration along a straight segment gives
$|f(w)-f(w')|\gg |w-w'|$. There is a holomorphic inverse on the
image. In the butterfly case the boundary curves satisfy
$\eta^2=\sin^2\theta+\xi^2\tan^2\theta$, as follows from
$\xi=\sinh(u/p)\cos(v/p)$ and $\eta=\cosh(u/p)\sin(v/p)$.
For each fixed $\xi$ the height increases strictly with $v$, by
these formulas or by the positive real part of $1/f'$.
In both cases, on the image within $\overline\Omega$ we have
$\cosh u\ll R$.

Put

$$
 G(w)=\cosh w-\tfrac18\cosh(\lambda w),\qquad g=\Re G.
$$

Declare a point **active** when it is in the image and $g>0$.
This set lies strictly inside the image at each finite boundary
point, since $g<0$ at $|v|=\pi/2$. On the active set

$$
 \cos v>\tfrac18\cos(\lambda\pi/2)
              \frac{\cosh(\lambda u)}{\cosh u}.
 \tag{10}
$$

In the strip case choose $h=2T/\pi$. In the butterfly case choose
$h=T/M_p$ for a sufficiently large fixed $M_p\ge1$.
In both cases every active point satisfies

$$
 h|\eta|<H_T(h\xi),\qquad
 q_T(h\xi)\asymp e^{-|u|}.
 \tag{11}
$$

For the first inequality in the butterfly, write $U=|u|/p$.
By (10), $\pi/2-|v|\ge\cos v>\cos(\lambda\pi/2)e^{-U}/16$.
Hence

$$
 \tan\theta\,|\xi|-|\eta|
 =\frac{\cosh U}{\cos\theta}
 \left(\sin(\theta-|v|/p)
       -(1-\tanh U)\sin\theta\cos(v/p)\right)>0
$$

for $U$ sufficiently large, since the first term in parentheses
is $\gg_p e^{-U}$ and the subtracted term is $O(e^{-2U})$.
For example one may use $U_0=\log(32\pi p/\cos(\lambda\pi/2))$
and $M_p=1+\cosh U_0$. For $U\ge U_0$ the sine term exceeds
$\cos(\lambda\pi/2)e^{-U}/(8\pi p)$ by the chord bound, and the
subtracted term is at most $2e^{-2U}$. For $U\le U_0$ we have
$|\eta|<M_p$.
For the weight comparison use $1+|\xi|\asymp_p e^U$.
The strip assertions follow directly.

For each disk meeting an active zero take one such zero as its
representative, in coordinates $z_j=f(w_j)$ where $w_j=u_j+iv_j$.
Omit the other disks. Put

$$
 d=\sum_j e^{-|u_j|}.
$$

Provided $X^{-\varepsilon}\le h$, (11) gives
$d\ll\sum_j q_T(\Re s_j-1/2)$ since the shift in the horizontal
coordinate is at most $h$ in the original plane.
Define the factors

$$
 b_j(w)=\frac{e^{w-u_j}-e^{iv_j}}{e^{w-u_j}+e^{-iv_j}},
 \qquad b_j^*(w)=\overline{b_j(\bar w)},\qquad
 P(w)=\prod_j b_j(w)b_j^*(w)b_j(-w)b_j^*(-w).
 \tag{12}
$$

The difference of the squared moduli of the denominator and
numerator is $4e^{u-u_j}\cos v\cos v_j$. Thus $|P|\le1$.
The product is even and nonnegative on both axes by conjugate
pairing. It may vanish there.

For $|v|\le 3/4$ let

$$
 \ell(v)=\sum_j e^{-|u_j|}
 \left(1+\log^+\frac1{|v-v_j|}+\log^+\frac1{|v+v_j|}\right)
$$

with the value $+\infty$ at a singularity and empty sum zero. Then

$$
 -\log|P(u+iv)|\le C\cosh u\,\ell(v),\qquad
 \int_{-3/4}^{3/4}\ell(v)\,dv\le C d .
 \tag{13}
$$

Indeed, for $s=u-u_j$ with $|s|\ge1$, the factor $|b_j|$ is
at least $(1-e^{-|s|})/(1+e^{-|s|})$, costing $O(e^{-|s|})$
in the logarithm. For $|s|\le1$ the squared numerator is
$(e^s-1)^2+4e^s\sin^2((v-v_j)/2)$ and the denominator is
bounded. This gives a lower bound $\gg |v-v_j|$.
Use $e^{-|s|}\le e^{|u|}e^{-|u_j|}\le2\cosh u\, e^{-|u_j|}$ and apply these bounds
also to the other factors. The integral follows by translation of
the integrable logarithms. In particular on $I=[1/8,1/4]$ Jensen gives

$$
 \int_I P(iv)\,dv\ge |I|e^{-C d}.
 \tag{14}
$$

## 4. The negative allowance and its correction

We construct a smooth even background $H$ which is $1$ for
$|v|\le1/2$ and equals $H_+$ above $v=3/4$, including the whole
upper exterior of the image. Below $v=-3/4$ use $H_-(z)=H_+(-z)$.
The two formulas for $H_+$ are

$$
 H_+(z)=
 \begin{cases}
 (1-iz)^{-1-1/(8p)}&\text{butterfly},\\
 ((1-iz)(1-ih^2z/16))^{-1}&\text{strip}.
 \end{cases}
 \tag{15}
$$

Use the principal branch. Wherever the upper formula is used,
including in the transition, $\Re H_+\gg\omega(z)$ on
$\overline\Omega$. In the butterfly, for $v\ge1/2$ the angle of
$z$ from the positive imaginary axis is at most
$\pi/2-1/(2p)$, also true in the upper exterior.
Adding $1$ to $-iz$ can only reduce the absolute argument.
Multiplication of this upper bound by $1+1/(8p)$ leaves a
strict margin below $\pi/2$. In the strip let $k=h^2/16$.
The real part of the denominator is
$(1+\eta)(1+k\eta)-k\xi^2\ge(3/4)(1+\eta)(1+k\eta)$ since
$k\xi^2\le1/4$. Its squared modulus is
$\ll(1+|z|^2)(1+k\eta)^2$, proving the claim. Thus a convex
interpolation from $1$ to these functions gives

$$
 |H|\le1,\qquad \Re H\ge c_0\omega(z)
 \quad(z\in\overline\Omega)
 \tag{16}
$$

for some $c_0>0$ independent of $h$.

Here is the choice of interpolation. On $(1/2,3/4)$ the open
set where $\ell(v)<C'(d+1)$ has measure at least $1/8$, by (13)
with $C'$ sufficiently large. Choose a smooth nonnegative function
supported compactly in that set, of integral one and bounded by
an absolute constant. For instance take a compact subset of measure
at least $1/16$, a smooth cutoff equal to one on it and at most
one everywhere, then normalize. Use its cumulative integral at
$|v|$ as the weight of $H_+$ or $H_-$. This defines $H$ also on
the full image without the restriction $|\xi|\le D/h$. In particular
$\bar\partial_w(H\circ f)$ is supported in those two transition
bands, uniformly bounded, and zero near all zeros of $P$.
On its support,

$$
 g\ge (1-(3/4)^2/2-1/8)\cosh u=\tfrac{19}{32}\cosh u,
 \qquad |P|\ge e^{-C(d+1)\cosh u}.
 \tag{17}
$$

Let $B\ge C_3(d+L_h^*)$ with $C_3$ sufficiently large and set

$$
 J(w)=e^{BG(w)-w^2}P(w),\qquad
 U(w)=\frac{\bar\partial_w(H\circ f)(w)}{J(w)} .
$$

Extend $U$ by zero off the transition support, including across
any zeros of $P$. From (17) and $u^2\ll\cosh u$ we get
$|U|\le e^{-(17/32)B\cosh u}$ on the support by increasing $C_3$.
Thus the Cauchy transform

$$
 Q(w)=\frac1\pi\int_{\mathbb C}\frac{U(\zeta)}{w-\zeta}\,dA(\zeta)
 \quad\text{satisfies}\quad
 \bar\partial_w Q=U,\qquad \|Q\|_\infty\le e^{-B/2}.
 \tag{18}
$$

Indeed split at distance one for the uniform bound and use the
fundamental solution $\bar\partial(1/(\pi w))=\delta_0$.
Local smoothness follows by smoothly localizing $U$ around any
point, since the remaining integral is holomorphic there.
As $U$ is odd, $Q$ is even.

With $\delta=e^{-B/16}$ and $b=e^{-B/8}$, take a fixed smooth
cutoff $0\le\chi\le1$ which vanishes on $(-\infty,0]$ and is one
on $[1/16,\infty)$. Our even test on the image is

$$
 K(f(w))=-H(f(w))+
       \chi(g)J(w)\big(Q(w)-b(w^2+\delta^2)\big).
 \tag{19}
$$

Off the image use just $-H$. The second term in (19) vanishes in a
neighbourhood of every finite boundary point of the image. On the
support of $\bar\partial_w(H\circ f)$ we have $\chi=1$, so the
derivatives of $-H$ and $JQ$ cancel there. Only differentiation
of the cutoff remains. On its transition $0\le g\le1/16$, and

$$
 |J|\le e^{B/16-u^2+\pi^2/4},\qquad
 |\bar\partial_w\chi(g)|\ll\cosh u .
$$

Since $|f'|\gg1$ and $1+|z|\ll e^{|u|}$, the Gaussian absorbs
all polynomial weights needed in (8), giving

$$
 |\bar\partial_z K|\le C e^{-B/16}(1+|z|)^{-6}.
 \tag{20}
$$

Within the closed vertical strip the image has bounded height for
fixed $h$. The tails of (15) have exponent strictly greater than
one, as required in (7).

## 5. Gain on the imaginary axis

The background costs at most

$$
 \int_{\mathbb R}|H(i\eta)|\,d\eta\ll
 \begin{cases}
 1 &\text{butterfly},\\
 1+\log(1/h)&\text{strip}.
 \end{cases}
 \tag{21}
$$

For the strip integrate $1/((1+\eta)(1+k\eta))$ on the upper
tail, splitting at $1/k$. The part of the imaginary axis inside the image has bounded
length in both geometries. On this part $w=iv$ and
$d\eta/dv\asymp1$. We have $G(iv)\le7/8$, since
$\cos(\lambda v)\ge\cos v$. The contribution from $Q$ is
$O(e^{3B/8})$. The quadratic term, including its sign, gives

$$
 b\,\chi(g)e^{B G(iv)+v^2}P(iv)(v^2-\delta^2).
$$

The negative part has integral $O(b e^{7B/8}\delta^3)=O(e^{9B/16})$.
On $I$ we have $G(iv)\ge1-1/32-1/8=27/32$ and
$v^2-\delta^2\gg1$ for sufficiently large $B$. By (14) the
positive part has integral $\gg e^{23B/32-Cd}$. Taking $C_3$
large in $B\ge C_3(d+L_h^*)$ absorbs (21) and both error terms.
In particular,

$$
 \Re\int_{\mathbb R} K(i\eta)\,d\eta\ge e^{B/2}.
 \tag{22}
$$

The logarithmic cost in (21) is the reason for the second choice of
$L_T$ in (1).

## 6. Suppression and counting

Write $Z=BR$. In $\overline\Omega$ we have
$|K|\le e^{C Z}$ from (19), using $\cosh u\ll R$.
On either vertical edge the integral of $|K|$ against
$1+\log(2+h|\eta|)$ is also at most $e^{C Z}$.
Indeed the image has height $O(1/h)$ there, and beyond the image
the tails in (15) cost at most a fixed power of $1/h$.
All such powers can be absorbed since $\log(1/h)\ll R$.

Let $\tau>0$ be a radius in the original $s$-plane, used both for
the disks and for a central band. Temporarily assume

$$
 \tau/h\le e^{-C_4 Z}
 \tag{23}
$$

for a sufficiently large constant $C_4$.
Use representatives and $P$ as in §3 with $\tau$ in place of
$X^{-\varepsilon}$. Denote by $n$ the total multiplicity left in
$\tau<|y|<H_T(x)$ after those deletions. Then

$$
 \Re\sum_\rho K(a_\rho)\le
 -\frac{c_0}{2}\sum_\rho\omega(a_\rho)+e^{C Z}n .
 \tag{24}
$$

We verify (24) separately on the following sets.

* Inactive points have $K=-H$. This includes the entire exterior of
  the desired height range by (11).
* For active points in a deleted disk we have
  $|w-w_j|\ll 2\tau/h$ using its representative and the lower
  Lipschitz bound in §3. In $b_j$ the numerator is $O(\tau/h)$
  and the denominator has modulus at least $e^{u-u_j}\cos v$.
  By (10) this is $\gg 1/R$. All other factors have modulus at
  most one. The term added to $-H$ thus has modulus at most
  $e^{C Z}\tau/h$. Since $|z|\ll1/h$ on the active part of
  $\overline\Omega$, this is at most $c_0\omega(z)/2$ by (23).
* On the real axis $J$ is nonnegative and
  $b\delta^2=e^{-B/4}>\|Q\|_\infty$. Therefore $\Re K\le-1$
  there. For $|\eta|\le\tau/h$, $|v|\ll\tau/h$ by the same
  inverse bound. For $|v|\le1/4$ the function $K\circ f$ is
  holomorphic, with derivative bounded by $e^{C Z}$ near the
  vertical segment from $u$ to $u+iv$. Indeed use a circle of
  radius $1/8$ in $w$, on which $\cosh(\Re w)\ll R$,
  $H=1$ and $\chi=1$. Thus $\Re K\le-1/2$ in this band by (23).
  We may take $c_0\le1$.

At all other points the crude bound for $K$ suffices. All inequalities
include the disk and inner band boundaries.

Use (6)–(9), (20) and (22) to bound the left side of (24) below by

$$
 \frac{hW}{2\pi}e^{B/2}-m e^{C Z}
 -C e^{-B/16}\left(hW+\sum_\rho\omega(a_\rho)\right).
$$

Increasing $C_3$ lets the last sum be absorbed by (24) without
estimating how many zeros are concentrated near the centre. After
absorbing $1/h$ in the exponential, for a fixed $C_5$ we have

$$
 W\le e^{C_5 B R}(m+n).
 \tag{25}
$$

To prove Theorem 1 take $\tau=X^{-\varepsilon}$.
In either geometry $Y\asymp(\log X)/R$ and
$L_h^*\asymp L_T$. From $Y\ge C_0 L_T$ it follows that
$R\ll\log X$, hence $\log(1/h)=o(\log X)$ uniformly and
$\tau\le h$ for large $X$. In particular $d\ll cY$ by (3).
Choose $B=C_3(d+L_h^*)$. By first making $C_0$ large and $c$
small we can ensure

$$
 \max(C_4,C_5)BR\le(\varepsilon/2)\log X.
$$

This proves (23) for large $X$. Now (25) gives
$n\ge m(X^{1-\varepsilon/2}-1)\ge m X^{1-\varepsilon}$.
To obtain (2), successively take a remaining point and delete
the disk about it until the cost exceeds $cY$. This must happen
in finitely many steps, since the outer region contains only finitely
many zeros and the count stays positive while (3) holds. The selected
points satisfy (2).

## 7. A wider central exclusion in the butterfly

At $T_b$ without disks take $B=C_3$ fixed, so $P=1$.
We show that $\Re K\le-1$ in the wider band $|y|\le c' h^p$ for
a sufficiently small constant $c'>0$. The scaled height
$|\eta|\le c'h^{p-1}$ places the point in the image with
$|v|\le1/4$ by the coordinate formulas. More precisely

$$
 |v|\ll_p\frac{c' h^{p-1}}{\cosh(u/p)},\qquad
 |v|\cosh u\ll_p c',
$$

because $\cosh(u/p)\ll_p1/h$ and
$\cosh u\ll_p\cosh^p(u/p)$. Thus the phase of $e^{BG-w^2}$
continued from the real axis is $O_p((B+1)c')$.
Also $w^2+\delta^2$ has real part at least
$(u^2+\delta^2)/2$ for small enough $c'$, and the absolute ratio
of its imaginary part to its real part is $O(|v|/\delta)$.
Take $C_3$ large so $|Q|\le b\delta^2/8$, then $c'$ small so
both phases have magnitude at most $1/8$. This gives
$\Re(J(Q-b(w^2+\delta^2)))\le0$. Since $H=1$ there, this proves
the assertion. Now (24)–(25) hold with the wider exclusion and
$h^p=(C_1/M_p)^p/\log X$, proving Corollary 2.

## 8. Comparisons

[Hall and Hayman](https://doi.org/10.1515/crll.2000.075) studied
both rectangular and butterfly regions for the Riemann zeta function.
[Hayman's review, Zbl 0967.11035](https://api.zbmath.org/v1/document/1526500)
reports a butterfly with half-width
$(\log\log t)^{-\kappa}+|\beta-1/2|\tan(\pi\alpha/2)$ for
$0<\kappa<\alpha/2$, allowing parameters that vary subject to
additional restrictions. For **fixed** $\alpha$ our range reaches
every $\kappa<\alpha$ and (4) treats the scale with exponent
$\alpha$ up to a constant factor. Our constants are not uniform
as $\alpha$ approaches either endpoint. We compare with the range
reported in the review and did not have the full journal text.

For the strip, [Zhao v2, p. 1](https://arxiv.org/pdf/2511.13898v2#page=1)
records the Hall–Hayman radius for zeta with denominator
$w-\log\log w-32$, $w=\log\log\log t$. Our denominator at
large $t$ is $w-\log\log\log w-O_\varepsilon(1)$.
[Zhao, Theorems 1–2 and Remark 2](https://arxiv.org/pdf/2511.13898v2#page=4)
treat general degree, distinguishing the growth conditions for
the leading constants $A$ and $2A$, and discuss extensions to
counts in nonrectangular regions. We work throughout under the
growth condition $X\to\infty$.

The [short-interval estimate](UniformGaps.md) in this repository
already gives $A$ under that condition with denominator
$v-\log\log v-13$. For the count in (1), its sufficient threshold
is a constant times $\log(1/T)$. The new threshold is of order
$1+\log\log(e/T)$, and the count is weighted. The constants here
are not numerically optimized or made explicit. None of these
arguments use a zero-location conjecture.

See the [verification record](ButterflyVerification.md) for the
finite checks and the scope of the literature search.
