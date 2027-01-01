# The length of a positive set for power weights

**yanshao**  ·  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

> All contributions to these manuscripts and their accompanying original code were made by GPT-6.3 Astra. No human has reviewed the work. yanshao is listed as author in name only.
>
> 声明：均由gpt6.3astra贡献，未经人工审核，作者仅挂名。

[Index](README.md) · [Original file](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/BesselLengths.md) · [PDF](papers/10-BesselLengths.pdf)

How short can the positive set of a bandlimited function be if its
integral against $|x|^p$ is nonnegative? We charge ordinary length,
so moving an interval away from the origin costs nothing. We also
allow infinitely many components, with no bound on their location.

For $0<p<2$ the best interval lies strictly on one side of zero.
For example at $p=1$ the first two positive zeros of $J_0$
give length $3.11525\ldots$, whereas the best interval centered
at zero has length $4.80965\ldots$.
For $p>2$ every minimizing sequence escapes to infinity. The two
transition cases have the same sharp constant but quite different
sets of extremizers. Near equality a single component accounts for
all but $O_p(\varepsilon)$ of the length, where $\varepsilon$ is
the excess over the infimum.

## 1. Results

Write $p=2\nu+1>-1$, $m=p/2$, $w(x)=|x|^p$ and
$\|F\|_w=\int_{\mathbb R}|F(x)|w(x)\,dx$. A test is a nonzero
real entire function of exponential type at most two with
$\|F\|_w<\infty$ and $\int_{\mathbb R} Fw\ge0$. Put

$$
 P(F)=\{x\in\mathbb R:F(x)>0\},\qquad s(F)=|P(F)|.
$$

No parity condition is imposed. Let $j_{\eta,n}$ be the $n$th
strictly positive zero of $J_\eta$ and abbreviate $j_n=j_{\nu,n}$.

**Theorem 1.** The infimum $L$ of $s(F)$ and all possible positive
sets at equality are as follows. Reflections of the indicated
intervals are included.

| Exponent | $L$ | Positive set at equality |
| --- | --- | --- |
| $-1<p<0$ | $2j_1$ | $(-j_1,j_1)$ |
| $p=0$ | $\pi$ | Every interval of length $\pi$ |
| $0<p<2$ | $j_2-j_1$ | $(j_1,j_2)$ |
| $p=2$ | $\pi$ | $(k\pi,(k+1)\pi)$ for integers $k\ge1$ |
| $p>2$ | $\pi$ | None |

For $p\ne0$ the only tests giving equality on $(a,b)$ are
positive multiples of

$$
 \frac{A_\nu(z)^2}{(z-a)(b-z)},\qquad
 A_\nu(z)=\Gamma(\nu+1)(z/2)^{-\nu}J_\nu(z),
 \tag{1}
$$

where the even power series defines $A_\nu$ everywhere. For $p=0$
replace $A_\nu(z)$ in (1) by $\sin(z-b)$. Apparent singularities
are removable throughout. Every extremizer has zero weighted
integral. Every finite length $s>L$ occurs even with strictly
positive integral and a Schwartz restriction to the line.
For a type bound $\delta>0$, dilate the sets and lengths by
$2/\delta$ and the functions by $F(z)\mapsto F(\delta z/2)$.

Here is a quantitative version. Define
$B_\nu=-A_\nu'$ and take the continuous phase

$$
 \phi(x)=\arg(A_\nu(x)+iB_\nu(x)),\quad \phi(0)=0,\qquad
 \phi(a(b))=\phi(b)-\pi,\qquad d(b)=b-a(b).
 \tag{2}
$$

For any $b$ let $G_b$ be the function in (1) with $a=a(b)$ and
$A_\nu$ in the numerator replaced by

$$
 T_b(z)=A_\nu(z)\sin\phi(b)-B_\nu(z)\cos\phi(b).
$$

Normalize $G_b$ by a positive factor so that $\|G_b\|_w=1$.
It is a test with positive set $(a(b),b)$ and zero weighted
integral. In particular these profiles make sense even if no
test attains $L$.

**Theorem 2.** Suppose $\|F\|_w=1$ and
$s(F)=L+\varepsilon$ with $0\le\varepsilon\le\varepsilon_p$
for some sufficiently small $\varepsilon_p>0$. There is a
component $(u,b)$ of $P(F)$ with

$$
 \begin{aligned}
 L\le d(b)&\le L+\varepsilon,\\
 s(F)-(b-u)+|u-a(b)|&\ll_p\varepsilon,\\
 \|F-G_b\|_w&\ll_p\sqrt{\varepsilon}.
 \end{aligned}
 \tag{3}
$$

The powers one for the discarded length and one half for the
norm cannot be increased, even at $p=0$.

* For $-1<p<2$ one can replace $G_b$ in the last line by an
  actual normalized extremizer. For $p\ne0$ in this range $b$
  is within $O_p(\sqrt{\varepsilon})$ of an optimizing endpoint.
* For $p=2$ let $S$ be the set of **right** endpoints in the
  table, including those of the reflected intervals. Then
  $\operatorname{dist}(b,S)\ll (1+|b|)\sqrt{\varepsilon}$.
* For $p>2$ one necessarily has
  $|b|\gg_p\varepsilon^{-1/2}$. More precisely,

$$
 \liminf_{\varepsilon\downarrow0}\ \varepsilon b^2
 \ \ge\ \frac{\pi}{2}m(m-1)
 \tag{4}
$$

along any such sequence, with equality possible. In this range
the translated **weighted densities** satisfy

$$
 \int_{\mathbb R}
 \left|w(b+t)F(b+t)-g(t)\right|\,dt\ll_p\sqrt{\varepsilon},
 \qquad
 g(t)=C\,\frac{\sin^2 t}{(t+\pi)(-t)},\quad \|g\|_1=1,\ C>0 .
 \tag{5}
$$

The profile in (5) is independent of $p$.

## 2. Weighted division and the positive intervals

We use the Fourier convention $\widehat F(\xi)=\int F(x)e^{-ix\xi}\,dx$
in the distributional sense. For any entire $H$ of type at most
two with finite $\|H\|_w$, its Fourier support lies in $[-2,2]$.
Indeed $\widetilde w(x)=(1+|x|)^p$ gives a finite norm as well
by local boundedness. Multiply $H$ by $\sin(x/N)/(x/N)$ to
obtain an ordinary integrable function of type at most $2+1/N$,
using $p>-1$. Apply the $L^1$ Paley–Wiener theorem and pass to
the limit in tempered distributions.

Convolution with a Schwartz function whose Fourier transform is
one on a neighborhood of $[-2,2]$ gives

$$
 \sup_x \widetilde w(x)(|H(x)|+|H'(x)|)
 \ll_p \|H\|_{\widetilde w}\ll_p\|H\|_w .
 \tag{6}
$$

For the first inequality use
$\widetilde w(x)/\widetilde w(y)\le(1+|x-y|)^{|p|}$. For the
second, absorb the integral over $|x|<r$ using the first
inequality with $r$ small and compare weights elsewhere.
Consequently, for **every** real zero $v$ of $H$,

$$
 \left\|\frac{H(x)}{x-v}\right\|_w\ll_p\|H\|_w .
 \tag{7}
$$

Use (6) on $|x-v|\le1$ and
$\int_{v-1}^{v+1}w(x)\,dx\ll_p\widetilde w(v)$. Division
preserves the type bound. Also a series of such functions
absolutely summable in this norm converges in tempered
distributions by (6), with support of the transforms still in
$[-2,2]$. Its limit has an entire representative of type at
most two by the distributional Paley–Wiener theorem.

Let $0<s=s(F)<\infty$. The empty positive set is impossible by
the integral condition. Merge intervals separated only by an
isolated zero, and write the resulting intervals as $(u_j,b_j)$.
The endpoints are distinct sign changes. By
[the partial fraction identities in (6) of the pole paper](PoleCurve.md#2-trading-many-intervals-for-one),

$$
 D(z)=\prod_j\frac{z-u_j}{z-b_j}
     =1+\sum_j\frac{r_j}{z-b_j},\qquad
 D(z)^{-1}=1-\sum_j\frac{h_j}{z-u_j},\qquad
 \sum_j r_j=\sum_j h_j=s
 \tag{8}
$$

with all residues $r_j,h_j$ in this notation positive. These
are identities for intervals alone. Local finiteness and the
sum of the lengths allow infinitely many factors.

Put $Q=-F/D$. It is nonnegative on the line and has at least
double zeros at every $b_j$. The second expansion in (8) and
(7) give $Q$ of type at most two with finite weighted norm.
Indeed the series agrees with the quotient off the endpoints,
so its entire representative is the desired one. The first
expansion now gives in the same norm

$$
 F=-Q-\sum_j r_j\,\frac{Q}{x-b_j}.
 \tag{9}
$$

We may rescale $F,Q$ together to make $\int Qw=1$.
With this convention $\|F\|_w\asymp_p 1$ for bounded $s\le L+1$,
by applying (7) in both directions. The advantage of (9) is
that **the same** nonnegative function occurs at every endpoint.

## 3. A bound at each right endpoint

Use the homogeneous de Branges space for
$E=A_\nu-iB_\nu$, with its norm rescaled to
$\|U\|^2=\int |U|^2w$. We record the inputs from
[Carneiro, Ismoilov and Ramos, §5.3 and Lemma 16](https://arxiv.org/pdf/2408.01186v1#page=22).
The space consists of all entire functions of type at most one
with this finite norm. The norm before rescaling is the one
with density $|E|^{-2}$, comparable to $w$ outside $[-1,1]$.
The function $E$ is Hermite–Biehler of bounded type in the upper
half-plane, of type one and without real zeros. Thus
[their Lemma 10](https://arxiv.org/pdf/2408.01186v1#page=12)
applies to $Q$. We have

$$
 Q(z)=U(z)\overline{U(\bar z)},\qquad \|U\|=1,\qquad U(b_j)=0 .
$$

Neither $A_\nu$ nor $B_\nu$ belongs to the space. By reflection
and parity no $T_b$ does either. The phase in (2) is odd and
strictly increasing with positive derivative. In fact the
Bessel identities $A_\nu'=-B_\nu$ and
$B_\nu'=A_\nu-2mB_\nu/x$ give

$$
 \phi'(x)=1-\frac m x\sin(2\phi(x))\quad(x\ne0),\qquad
 \phi'(0)=\frac1{2m+1}.
 \tag{10}
$$

It follows that $\phi$ is onto and $\phi'\asymp_p1$.
In particular $0<L_*=\inf_b d(b)\le\sup_b d(b)=D_*<\infty$.

Let $K$ denote the reproducing kernel for the rescaled norm
and $k_x=K(x,\cdot)/\sqrt{K(x,x)}$. By
[the kernel and basis formulas (3.2)–(3.4)](https://arxiv.org/pdf/2408.01186v1#page=11),
for every $b$ the kernels $k_\xi$ at the nodes
$\Lambda_b=\{\xi:\phi(\xi)\equiv\phi(b)\pmod\pi\}$ form an
orthonormal basis. They are real on the line, proportional to
$T_b(z)/(z-\xi)$, and

$$
 \langle k_x,k_y\rangle=
 \frac{\sin(\phi(y)-\phi(x))}{(y-x)\sqrt{\phi'(x)\phi'(y)}}.
 \tag{11}
$$

For any real zero $b$ of $U$, put $a=a(b)$ and define

$$
 R(b)=\int\frac{Q(x)}{b-x}w(x)\,dx
 =\sum_{\xi\in\Lambda_b\setminus\{b\}}
       \frac{|\langle U,k_\xi\rangle|^2}{b-\xi}.
 \tag{12}
$$

Indeed $U(z)/(b-z)$ belongs to the space by the type and norm
description. Apply Parseval to its inner product with $U$.
The term at $b$ vanishes. The squared inner products in the sum are
probability masses. Their largest multiplier is $1/d(b)$,
occurring only at $a$. Every other multiplier is at most
$1/(d(b)+L_*)$. We obtain

$$
 \frac1{d(b)}-R(b)\ \ge\
 c_*\left(1-|\langle U,k_a\rangle|^2\right),\qquad
 c_*=\frac{L_*}{D_*(D_*+L_*)}>0 .
 \tag{13}
$$

Combining (9) and (12) now yields

$$
 0\le\int Fw=-1+\sum_j r_j R(b_j)\le -1+s/L_* .
 \tag{14}
$$

Conversely, at any $b$ set $Q=k_a^2$ with $a=a(b)$. Then
$R(b)=1/d(b)$ and

$$
 H_{b,s}(z)=-k_a(z)^2\left(1+\frac{s}{z-b}\right)
 \tag{15}
$$

has integral $s/d(b)-1$ and positive length $s$ for $s>0$.
At $s=d(b)$ this is a positive multiple of $G_b$ by the kernel
formula. For $s>L_*$ take $d(b)<s'<s$ and dilate $H_{b,s'}$
by $z\mapsto s'z/s$. This gives strict integral positivity and
a type margin. Multiply by $\psi(\eta z)^2$, where $\psi$ is
the inverse transform of a smooth real even bump, $\psi(0)=1$.
For small $\eta>0$ this preserves the type bound, strict
positivity of the integral by dominated convergence, and length
since the additional zeros are isolated. The product is Schwartz
on the line by the convolution estimates of §2 for all derivatives.

If $s=L_*$, all endpoints must satisfy $d(b_j)=L_*$ and
$U$ must be proportional to every $k_{a(b_j)}$. Two kernels at
distinct real points cannot be proportional. For example
functions of the form $(z-x)\psi(\eta z)$ as above separate
distinct evaluations for sufficiently small $\eta$. As $a(b)$
is strictly increasing there is exactly one interval and (15)
gives the complete equality case.

## 4. Minimizing the phase gap

We compute $L_*$ and the minimizing endpoints. Denote the
positive zeros of $J_{\nu+1}$ by $q_n$ and set $q_0=0$.
Indeed $B_\nu(z)=zA_{\nu+1}(z)/(2\nu+2)$.
On the positive axis the phase takes successive values
$\pi/2,\pi,3\pi/2,2\pi,\ldots$ at $j_1,q_1,j_2,q_2,\ldots$.
From (2) and (10), when $ab\ne0$,

$$
 d'(b)=1-\frac{\phi'(b)}{\phi'(a)}
 =-\frac{m\sin(2\phi(b))}{\phi'(a)}
              \left(\frac1a-\frac1b\right),\qquad a=a(b).
 \tag{16}
$$

For $m=0$ all gaps are $\pi$. Otherwise reflect intervals
as needed. On $0\le b\le q_1$ the intervals cross or touch
zero. Both endpoint lengths are $q_1$ and the only interior
critical length is $2j_1$ at $b=j_1$. It is a strict minimum
for $m<0$ and a strict maximum for $m>0$. On $b\ge q_1$ the
successive local minima are as follows, by (16).

* For $m<0$ they are $q_n-q_{n-1}$ at $q_n$, including
  the boundary value $q_1$.
* For $m>0$ they are $j_n-j_{n-1}$ at $j_n$, $n\ge2$.
  In this case the gap decreases immediately to the right of $q_1$.

For clarity, consecutive positive zero spacings of $J_\eta$
strictly increase when $|\eta|<1/2$ and strictly decrease when
$|\eta|>1/2$. To see the direction, use

$$
 y''+P(x)y=0,\quad y=\sqrt x J_\eta(x),\qquad
 P(x)=1-(\eta^2-1/4)/x^2.
$$

Translate two successive arches to start at zero and adjust
their signs to be positive, calling them $u,v$ in that order.
Up to the earlier of the next two zeros the derivative of $u'v-uv'$ is
$(P_{\rm later}-P_{\rm earlier})uv$. For decreasing $P$ the
Wronskian is negative, excluding a first zero of $v$ at or
before that of $u$. Reverse the signs for increasing $P$.
In the comparison involving $q_0$ we have
$\eta=\nu+1\in(0,1/2)$. The initial Wronskian still tends to
zero since $u(t)$ is a constant times
$t^{\eta+1/2}(1+O(t^2))$ and $v(t)=O(t)$, with differentiated
expansions. At $|\eta|=1/2$ the equation gives constant spacing
$\pi$. All the spacings used here tend to $\pi$ by (10).

Thus for $m<0$ the crossing minimum wins. For $0<m<1$ the
first positive $A_\nu$ gap wins. At $m=1$ every positive
$A_\nu$ gap has length $\pi$, and for $m>1$ these gaps
decrease strictly to $\pi$. This proves $L_*=L$ and
Theorem 1, including all reflected intervals.

## 5. Stability for disconnected sets

Continue with $\int Qw=1$ and $s=L+\varepsilon\le L+1$.
All implicit constants below can depend on $p$. Define for
real zeros $b$ of $U$

$$
 \Delta(b)=1/L-R(b)\ge0 .
$$

Equations (13)–(14) imply

$$
 \sum_j r_j\Delta(b_j)\le\varepsilon/L,\qquad
 \min_{|\lambda|=1}\|U-\lambda k_{a(b)}\|^2
 \le 2\Delta(b)/c_* .
 \tag{17}
$$

The latter follows from $2-2t\le2(1-t^2)$ for $0\le t\le1$.
Some endpoint $b$ has $R(b)\ge1/s$ by (14), hence
$d(b)\le s$, $\Delta(b)\le\varepsilon/(sL)$.
Fix it, write $a=a(b)$ and rotate $U$ so that
$\|U-k_a\|\ll\sqrt{\varepsilon}$.

We need uniform separation even if $b$ tends to infinity.
Two facts from (11) will be useful.

1. For every $\rho>0$,
   $\sup_{|x-y|\ge\rho}|\langle k_x,k_y\rangle|<1$.
   Large differences are covered by the denominator in (11).
   For bounded differences with both points tending to one end
   of the line, (10) gives the sinc of the difference up to
   $o(1)$, uniformly away from zero. On a compact set use
   nonproportionality as in §3.
2. Uniformly for $|x-b|\le1$,
   $\|k_x-k_b\|\ll |x-b|$. Indeed $\phi'$ is bounded above
   and below, with bounded first two derivatives by (10)
   outside a compact set and smoothness inside it. Taylor
   expansion in (11) gives $1+O((x-b)^2)$ for the inner product,
   since the linear terms cancel.

Choose $\rho>0$ small, independent of $b$, with
$\rho\sup\phi'<\pi/4$ and $\rho<L/4$. For
$a-\rho\le x\le b+\rho$ we have

$$
 |\langle k_a,k_x\rangle|\gg |x-b|.
 \tag{18}
$$

In fact for $v=\phi(x)-\phi(a)\in[-\pi/4,5\pi/4]$,
$|\sin v|\gg |v|\,|v-\pi|$ by continuity at the two simple
zeros. Use (11) with the diagonal interpreted by continuity.
On the other hand

$$
 |\langle U-k_a,k_x\rangle|
 =|\langle U-k_a,k_x-k_b\rangle|
 \ll \sqrt{\varepsilon}\,|x-b| .
$$

Here both functions vanish at $b$, and for $|x-b|\ge1$ the
triangle inequality suffices. Thus **the only real zero of
$U$ in this enlarged interval is $b$** for small $\varepsilon$.

In particular every other $b_j$ is a distance at least $\rho$
from $b$. The map $b\mapsto a(b)$ is bi-Lipschitz by (10).
By fact 1 all corresponding kernel lines stay a fixed positive
distance from the line of $k_a$ on the unit sphere. Hence
(17) gives $\Delta(b_j)\gg1$ for every other endpoint.
Writing $r$ for the residue at $b$, we conclude

$$
 s-r\ll\varepsilon .
 \tag{19}
$$

For $a-\rho/2\le x<b$, the sum of the other fractions in (8)
is $O(\varepsilon)$, since their poles are outside the enlarged
interval. Also $r=d(b)+O(\varepsilon)$. The function $D$ is
strictly decreasing there and

$$
 (b-x)D(x)=a-x+O(\varepsilon).
$$

It has a unique root $u=a+O(\varepsilon)$ there, and $Q>0$
on $(u,b)$. Thus this is an actual component, even before
merging isolated zeros. This proves the length estimate in (3).

Finally $\|Q-k_a^2\|_w\le 2\|U-k_a\|$ by Cauchy–Schwarz.
Use (7) at $b$ for this difference, and at the remaining poles
for $Q$. By (9), (15) and (19),

$$
 \|F-H_{b,d(b)}\|_w\ll \sqrt{\varepsilon}.
$$

Both norms are bounded below by §2. Normalizing each to norm
one therefore proves (3).

## 6. Location and escape

For $-1<p<2$, $p\ne0$, the minimum is strictly below $\pi$.
For $m<0$ this follows also from $2j_1<q_1<\pi$ in §4.
Since $d(b)\to\pi$ at either end, near-minimizing endpoints
stay bounded. The finite minima are nondegenerate by (16),
since the sine has a simple zero and neither endpoint is zero.
This gives the claimed distance bound. The normalized profiles
are locally Lipschitz in $b$ in weighted norm. On compact sets
in $x,b$ use smooth dependence after removing the zeros at
$a(b),b$, for instance by the integral formula for a difference
quotient. In the tails the unnormalized profile and its
$b$-derivative are $O(|x|^{-p-2})$ by the bound on $|E|$ in §3.
Their weighted integrals of absolute values are thus bounded,
and the norms of the profiles before normalization are locally
bounded below. This proves the assertion about actual extremizers.
For $p=0$ every $G_b$ is already extremal.

When $m=1$, every minimum is still nondegenerate on compact
sets. On the far positive axis, between two consecutive
$B_\nu$ nodes, (16) gives $|d'(b)|\asymp b^{-2}|\sin(2\phi(b))|$.
Integrate from the intervening $A_\nu$ node to $b$. The sign
is fixed on that segment and the integral of the absolute sine
in phase coordinates is comparable to the squared phase
distance from that node, up to distance $\pi/2$. By (10) this
gives the stated bound for $p=2$. Reflect a negative interval
using $b\mapsto-a(b)$, a bi-Lipschitz involution preserving
$d$ and the optimizing set.

For $m>1$ we give the full oscillation at infinity. As $b\to+\infty$,

$$
 d(b)=\pi+\frac{\pi m}{2b^2}\bigl(m+\cos(2\phi(b))\bigr)
             +O_p(b^{-3}).
 \tag{20}
$$

First take $b=b_0=j_n$ large. For the solution $y$ in §4
with $\eta=\nu$, let $\theta=\arg(y'+iy)$ between the two
consecutive zeros ending at $b_0$. Direct differentiation gives
$\theta'=1-m(m-1)x^{-2}\sin^2\theta$. The phase increases by
$\pi$ there, and $x=b_0+O(1)$. Integrating the reciprocal
derivative in phase gives
$d(b_0)=\pi+\pi m(m-1)/(2b_0^2)+O(b_0^{-3})$.
Now take a general large $b$ within bounded distance of such a
$b_0$. By (10), $d(b)=\pi+O(1/b)$, so (16) gives
$d'(b)=-\pi m b^{-2}\sin(2\phi(b))+O(b^{-3})$.
Integrating in phase from $b_0$ proves (20).

Since $d(b)>L$ at every finite point, $|b|\to\infty$.
The lower envelope of (20) and reflection give (4), and
$G_{j_n}$ attains the limiting constant.

For (5) it suffices by (3) to treat $G_b$. We show that the
error for this profile is $O(1/|b|)$. Put $R=|b|$ and use the
leading large-argument expansions for
[$J_\nu,J_{\nu+1}$](https://dlmf.nist.gov/10.17#E3) and parity.
For a positive constant $C_p$,

$$
 w(x)|E(x)|^2=C_p+O_p(|x|^{-1})\quad (|x|\ge1).
$$

In $|t|\le R/2$ write $v=\phi(b+t)-\phi(b)$ and $d=d(b)$.
By (10), $v=t+O(1/R)$ uniformly here. To see the uniformity
over long intervals integrate $\sin(2\phi(x))/x$ by parts
using $(\cos(2\phi))'=-2\phi'\sin(2\phi)$,
$\phi''=O(1/R)$ and $|x|\ge R/2$. Before normalization the
weighted profile at $b+t$ is

$$
 w(b+t)|E(b+t)|^2\,\frac{\sin^2 v}{(t+d)(-t)}.
$$

For $|t|\le 10$ use the separate quotients
$\sin v/t$ and $\sin v/(t+d)$, with $v(0)=0$, $v(-d)=-\pi$.
They differ from $\sin t/t$ and $\sin t/(t+\pi)$ by $O(1/R)$
uniformly, by integrating the derivatives from the respective
zeros and using $v'=1+O(1/R)$ and $d=\pi+O(1/R)$.
For $10<|t|\le R/2$ the error from replacing the expression
by $C_p\sin^2 t/((t+\pi)(-t))$ is $O(1/(Rt^2))$.
On $|t|>R/2$ both functions have absolute integral $O(1/R)$
by boundedness of $w|E|^2$ for $p>2$. Normalization gives the
claimed estimate, and (4) completes the proof of Theorem 2.

## 7. Sharpness of the stability exponents

It suffices to work in the flat case. Take three successive
nodes $a=-\pi$, $b=0$, $c=\pi$ of the same grid. For small
$\delta>0$ consider

$$
 -k_a(z)^2\left(1+\frac{\pi+\delta}{z-b}+
                        \frac{\delta}{z-c}\right).
$$

The singularities cancel. The weighted integral equals
$-1+(\pi+\delta)/\pi+\delta/(2\pi)>0$ by (12).
The parenthesis has one zero below $b$ and another between
$b$ and $c$, by strict decrease. The sum of the distances from
these zeros to the next poles is $\pi+2\delta$ by the
coefficient at infinity. The positive interval ending at $c$
has length asymptotic to $\delta/2$ by its zero equation.
Thus even after choosing the best component one discards
at least a constant times $\varepsilon$.

For the norm bound take real $\tau\to0$ and put

$$
 U_\tau=\frac{k_a+\tau k_c}{\sqrt{1+\tau^2}},\qquad
 s_\tau=\pi\frac{1+\tau^2}{1-\tau^2},\qquad
 F_\tau=-U_\tau^2\left(1+\frac{s_\tau}{z-b}\right).
$$

Equation (12) gives integral zero. The length is $s_\tau$
since the zeros of $U_\tau$ are isolated. In unweighted $L^1$,

$$
 F_\tau=H_{b,\pi}-2\tau k_a k_c\left(1+\frac{\pi}{x-b}\right)
                  +O(\tau^2).
$$

This expansion follows from Cauchy–Schwarz and (7). The linear
term is nonzero and not proportional to $H_{b,\pi}$, as can
also be seen by evaluating at $c$ after division by $k_a$.
Hence even after normalization the distance to $G_b$ is
$\gg|\tau|\asymp\sqrt{s_\tau-\pi}$. For example, apply a
bounded functional vanishing on $H_{b,\pi}$ but nonzero on
the linear coefficient. Allowing translations cannot improve
this order. Indeed, a sequence of translates with error
$o(|\tau|)$ would have shifts tending to zero by $L^1$
convergence to $G_b$ and the absence of any nonzero period.
Unbounded shifts are excluded by the mass on a fixed compact
interval. Evaluation at $b$ is bounded by (6), and $G_b$ has
a simple zero there whereas $F_\tau(b)=0$. The shifts would
therefore be $o(|\tau|)$, giving $o(|\tau|)$ change in norm
because $G_b'$ is integrable. This is a contradiction.

## 8. Comparisons

[Carneiro, Ismoilov and Ramos, Corollary 5](https://arxiv.org/pdf/2408.01186v1#page=8)
give the exact last-sign-change radius $j_1$ at type two for
this power weight, after reversing the sign convention.
Their extremizer gives the first row of our table. A bound on
the radius about zero does not control the total length in
the required direction.

[Ramos, Corollary 7](https://arxiv.org/pdf/2404.07832v1#page=22)
solves the underlying multiplication problem at **each**
prescribed center $\alpha$. Its optimal radius is the first
positive $\lambda$ with $K(\alpha+\lambda,\alpha-\lambda)=0$.
This is precisely half a consecutive phase gap. The discussion
there also supplies the divided kernels at successive zeros.
Thus no new fixed-center formula is needed here. The problem
of minimizing over the location is essential even for a single
interval. In particular the best length for $0<p<2$ is
strictly smaller than both the centered length and the
limiting length at infinity.

[The pole curve, §§2 and 8](PoleCurve.md#2-trading-many-intervals-for-one)
uses the interval decomposition and a minimum phase spacing
for certain bounded weights. The flat threshold is already
implicit there, and the flat extremizer is the classical shape
in [Logan's problem A](https://arxiv.org/pdf/1904.11328v1#page=1).
Here (7) permits unbounded and singular powers. Using the same
factor at all endpoints in (12)–(19) gives quantitative control
of the actual components. The Bessel phase then yields the
table, the location estimates and the sharp escape scale.

See the [verification record](BesselLengthsVerification.md)
for the use of the literature, the [Lean lemmas](BesselLengths.lean)
and the [finite checks](BesselLengthsChecks.py).
