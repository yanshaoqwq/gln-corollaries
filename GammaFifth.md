# Fifth moments of gamma sums can have a gap

**yanshao**  ·  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

> All contributions to these manuscripts and their accompanying original code were made by GPT-6.3 Astra. No human has reviewed the work. yanshao is listed as author in name only.
>
> 声明：均由gpt6.3astra贡献，未经人工审核，作者仅挂名。

[Index](README.md) · [Original file](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/GammaFifth.md) · [PDF](papers/11-GammaFifth.pdf)

Fix the first four moments of a signed sum of independent central
gamma variables, allowing independent normal noise. Impose a common
positive lower bound on the gamma shapes. The possible fifth moments
form **one or two closed intervals**. One interval can be a single
point. We give an algebraic test for the gap, and every attainable
value has a realization with at most three terms. Three can be
necessary even for data from a quadratic form in three real normals.

The two outer endpoints have a stronger property. They simultaneously
minimize and maximize every fourth power of a positive part, at every
strike. We identify the sharp diameter in the fifth Zolotarev metric.
A gap in the fifth moments separates the class even in this metric.
We characterize when the moment gap alone gives the exact distance
between the two parts.

## 1. The class and the range test

Write $G_d$ for a gamma variable of shape $d$ and rate one and $Z$
for a standard normal. Fix $D>0$, set $b=D^{-1/2}$ and use independent
terms in the finite or countable sum

$$
 F=\sigma Z+\sum_i b x_i(G_{d_i}-d_i),\qquad
 d_i\ge D,\qquad
 \sigma^2+\sum_i b^2 x_i^2d_i=1.                                  \tag{1}
$$

The scales can have either sign. Count the normal, if present, as
one term. The sums converge in $L^2$. The shapes can vary continuously
above $D$. This distinction matters for quadratic forms, where
multiplicities can impose further restrictions.

Place mass $b^2 x_i^2d_i$ at $x_i$ and mass $\sigma^2$ at zero.
After combining equal scales we get precisely the discrete probability
measures $\mu$ with

$$
                    \mu\{x\}\ge x^2
             \quad\text{at each nonzero atom }x.                  \tag{2}
$$

Indeed mass $w$ at $x\ne0$ calls for shape $Dw/x^2$. All scales
are in $[-1,1]$ in these units. For $X$ of law $\mu$, put

$$
 \begin{aligned}
 m&=\mathbb E X=\frac{\mathbb E F^3}{2b},&
 h&=\mathbb E X^2=\frac{\mathbb E F^4-3}{6b^2},\\
 k&=\mathbb E X^3=\frac{\mathbb E F^5-10\mathbb E F^3}{24b^3},&
 s^2&=h-m^2 .
 \end{aligned}                                                    \tag{3}
$$

In fact $K_F(z)=\log\mathbb E e^{zF}$ satisfies

$$
 K'_F(z)=z\int\frac{d\mu(x)}{1-bxz},\qquad
 \kappa_{j+2}(F)=(j+1)!\,b^j\mathbb E X^j \quad (j\ge0).           \tag{4}
$$

The series for the derivative converges locally uniformly on
$|bz|<1$ by the variance bound. Integration and uniform integrability
of the exponentials on smaller real intervals justify (4) also for
the $L^2$ limit. Thus $\mu$ determines the law and conversely,
by compact moment determinacy.

Reflect if necessary, so $0\le m\le1$. The feasible second moments are

$$
 m^2\le h\le A^4+B^4,\qquad
 A,B\ge0,\quad A^2+B^2=1,\quad A^3-B^3=m.                         \tag{5}
$$

We include a proof below. If $s=0$, only $\delta_m$ occurs.
Assume $s>0$ from now on, so $m<1$. For $0<a<1$ use

$$
 \begin{aligned}
 q(a)&=\sqrt{1-a^2},&
 x(a)&=m-s q(a)/a,& y(a)&=m+s a/q(a),\\
 \mu_a&=a^2\delta_{x(a)}+q(a)^2\delta_{y(a)},\\
 T(a)&=\int u^3\,d\mu_a(u)
     =m^3+3ms^2+s^3\big(a/q(a)-q(a)/a\big).
 \end{aligned}                                                    \tag{6}
$$

These are all two-point fits to $m,h$ before imposing (2).
Both nodes and $T$ are strictly increasing. Define $a_0,c$ by

$$
 x(a_0)=-a_0,\qquad y(c)=q(c),\qquad
 g(a)=a(m-a)/q(a).
$$

The two equations have unique solutions and $a_0\le c$.
The two-point fits satisfying (2) have parameters

$$
 I=\{a\in[a_0,c]: g(a)\le s\}.                                    \tag{7}
$$

The excluded set $\{0<a<1:g(a)>s\}$ is empty or one open
interval $(l,r)$ inside $(0,m)$. When it exists, $a_0<l$.

**Theorem 1 (fifth moment range).** The least and greatest $k$ are
$T(a_0)$ and $T(\max I)$. Each is attained by a unique law, given
by (6). If $I$ is connected, $T(I)$ is the entire range.

Suppose $I=[a_0,l]\cup[r,c]$ with $l<r\le c$. Write
$d=y(a_0)$ and $t=y(r)$. Use the following test.

* If $a_0^2+2d^2\le1$, the range is $[T(a_0),T(c)]$.
* Otherwise take the unique $z_*\in[r,d)$ with numbers $A_*>z_*$
  and $B_*\ge0$ satisfying

$$
 \begin{aligned}
 z_*^2+A_*^2+B_*^2&=1,\\
 z_*^3+A_*^3-B_*^3&=m,\\
 z_*^4+A_*^4+B_*^4&=h .
 \end{aligned}                                                    \tag{8}
$$

In this second case the range is

$$
 [T(a_0),T(l)]\ \cup\
 [\min\{T(r),z_*^5+A_*^5-B_*^5\},\,T(c)].                         \tag{9}
$$

The intervals in (9) may overlap. In every case at most three
terms of (1) suffice. Thus a particular attainable $k$ needs
three terms exactly when $k\notin T(I)$.

The proof occupies §§2–4. Section 5 gives examples, §6 compares the
laws in fifth convex order and determines when the distance bound
across a gap is sharp, and §7 quantifies the failure of the ordinary
two-node Gauss rule.

## 2. Finding the actual outer endpoints

For any positive atom $Y>A$ in (2), its mass $w$ exceeds $A^2$,
so every remaining scale is at least $-B$. Then
$m\ge wY-(1-w)B>A^3-B^3$, impossible. Reflection gives the
support bound $[-B,A]$. Integration of $(A-X)(X+B)\ge0$
gives (5), using the endpoint weights $A^2,B^2$ for the upper
value. The lower bound is the variance inequality.

At $a=a_0$ the two nodes are $-a_0,d$ and
$d=(m+a_0^3)/(1-a_0^2)$. The function
$a(m+a)/q(a)$ increases from zero to infinity. Its value at $a_0$
is $s$, and its value at $B$ is the standard deviation for the
upper value in (5). Thus $a_0\le B$ and $d\le q(a_0)$. This proves
sufficiency in (5) and $a_0\le c$. The inequalities
$-a\le x(a)\le a$, $y(a)\le q(a)$ are exactly (7). On $(0,m)$,

$$
 g'(a)=(m-2a+a^3)/q(a)^3 .
$$

For $m>0$ the numerator has just one zero there, since it is
positive at zero, negative at $m$ and first decreases, then
possibly increases. Also $x(a)<0$ up to and slightly beyond
$a_0$, whereas $x(l)=l>0$ if the exclusion exists.

For an atom $u$ of mass $w$, Cauchy's inequality on the rest gives

$$
 u^2(u-m)^2\le w(u-m)^2\le (1-w)s^2\le(1-u^2)s^2 .               \tag{10}
$$

In particular the support misses $(l,r)$ when defined. It lies
in $[-a_0,y(c)]$ since $a(m+a)/q(a)$ increases and so does
$u(u-m)/\sqrt{1-u^2}$ for $u>m$. The latter function equals $s$
at $u=y(c)$. If $c\in I$, both outer endpoint fits are admissible.

**When the bound from (10) fails to be sharp.** Suppose $l<c<r$
and put $U=y(c)=q(c)$. Then

$$
 m>c^3+U^3\ge 1/\sqrt2 .
$$

We claim all scales are at most $y(l)$. Otherwise take an atom
$Y\in(y(l),U]$ and write $Y=y(a)$ with $l<a\le c$. If the mass
remaining after this atom is $\rho^2$, (10) applied with its
actual mass and (2) give

$$
 a\le\rho\le\sqrt{1-Y^2},\qquad
 m\le P_Y(\rho)=(1-\rho^2)Y+\rho^3.
$$

Here $P_Y(a)<m$ since $x(a)>a$. At the right endpoint,

$$
 P_Y(\sqrt{1-Y^2})=Y^3+(1-Y^2)^{3/2}\le U^3+c^3<m
$$

because $Y>m>1/\sqrt2$. But $P'_Y(\rho)=\rho(3\rho-2Y)$
allows no interior maximum. This proves the claim. In all cases
we have proved the sharp support bound

$$
                     -a_0\le X\le y(\max I).                     \tag{11}
$$

To bound $k$ from above, let $x,y$ be the nodes for $\max I$.
Integrate $(y-X)(X-x)^2\ge0$ and use the matching moments of
$\mu_{\max I}$. Equality forces exactly that measure. Integrating
$(X+a_0)(X-d)^2\ge0$ gives the lower bound with the same uniqueness.
This proves the first part of Theorem 1, including the connected
case by continuity of (6).

## 3. Which values can three terms add?

Assume $l<r\le c$. Then $r<m<d<t\le q(r)$, so $r<1/\sqrt2$.
We describe a path starting at $\mu_r$. It will suffice to
follow it up to either a repeated scale or three terms of shape $D$.

### A necessary interior atom

Suppose an admissible $\mu$ has $k=T(a)$ with $l<a<r$.
Write $\alpha=x(a)$ and $\beta=y(a)$. These are the Gauss nodes
matching moments through degree three. Here $l<\alpha<r$, so
$\alpha$ cannot occur in the support. Matching gives

$$
 \mathbb E[(X-\alpha)(X-\beta)]=
 \mathbb E[(X-\alpha)^2(X-\beta)]=0 .                              \tag{12}
$$

The first identity requires an atom $p\in[r,\beta)$, since the
integrand is negative only between the nodes and $s>0$. The second
requires an atom above $\beta$. In particular $p<t$ and
$2p^2<1$. Moreover

$$
                   m=r^3+(1-r^2)t>t/2 .
$$

### Admissible parameters for the path

For $r\le z\le\min(t,1/\sqrt2)$ put
$P=1-z^2$, $M=m-z^3$, $H=h-z^4$. Thus $M>0$.
When $M\le P^{3/2}$ define $A_z,B_z\ge0$ by

$$
 A_z^2+B_z^2=P,\qquad A_z^3-B_z^3=M,
 \qquad J(z)=z^4+A_z^4+B_z^4.
$$

Use all $z$ in the indicated interval satisfying

$$
            M\le P^{3/2},\qquad A_z\ge z,\qquad J(z)\ge h .        \tag{13}
$$

They form a closed interval $[r,Z_*]$. Indeed at $r$ the remaining
mass $1-r^2$ is concentrated at $t\le q(r)$, so (5) after rescaling
gives (13) with $A_r\ge t$. The first two tests keep initial
intervals, by the equivalent inequalities

$$
 m\le z^3+(1-z^2)^{3/2},\qquad
 m\ge 2z^3-(1-2z^2)^{3/2}.
$$

For the third, differentiation of the two equations for $A_z,B_z$
gives

$$
                        J'(z)=4z(z-A_z)(z+B_z).                  \tag{14}
$$

Indeed the differentiated equations give
$A_z A'_z+B_z B'_z=-z$ and $A_z^2 A'_z-B_z^2 B'_z=-z^2$.
Multiply the first by $A_zB_z$ and the second by $A_z-B_z$.
This works when $B_z>0$, with monotonicity up to $B_z=0$ by
continuity. It is strict decrease as long as $A_z>z$.

The atom $p$ in (12) passes all the tests. Subtract $p^2\delta_p$
from $\mu$ and denote the largest remaining positive scale by $R$.
It exists by (2), and $R>\beta>p$. Thus $M\le P R\le P^{3/2}$
at $z=p$. The remaining mass at $p$ might be below $p^2$.
We check the required bounds directly. If $R>A_p$, its mass
exceeds $A_p^2$, leaving all negative scales of magnitude less
than $B_p$, a contradiction to the first moment $M$. If a negative
scale has magnitude greater than $B_p$, its mass exceeds $B_p^2$,
so even $R$ must be smaller than $A_p$. This gives the opposite
contradiction. The residual support lies in $[-B_p,A_p]$,
whence $A_p\ge R>p$ and $H\le A_p^4+B_p^4$ by the chord bound.
This proves (13) without assuming (2) at the partially removed atom.

### The residual two-point fit

For every $z\in[r,Z_*]$ we have

$$
 PH-M^2=(1-z^2)s^2-z^2(z-m)^2\ge0 .
$$

Indeed $z\in[r,t]$, $t\le y(c)$ and the inequality holds between
$r$ and $m$ by the definition of $r$, then up to $y(c)$ by (10)'s
endpoint equation. Choose $0\le v\le B_z$ by

$$
 v^4+\frac{(M+v^3)^2}{P-v^2}=H,\qquad
 w=P-v^2,\qquad e=\frac{M+v^3}{w}.                                 \tag{15}
$$

The left side increases strictly from $M^2/P$ to $A_z^4+B_z^4$,
so the choice exists and varies continuously. We have
$e\le A_z\le\sqrt w$. Hence

$$
 \nu_z=v^2\delta_{-v}+z^2\delta_z+w\delta_e,\qquad
 Q(z)=\int u^3\,d\nu_z(u)=-v^5+z^5+we^3                           \tag{16}
$$

is admissible with moments $m,h$. At $z=r$ it is $\mu_r$.

For $z=p$ the residual from (12) has no scale below $-v$.
In fact a negative atom of magnitude $u$ still has mass at least
$u^2$, so Cauchy's inequality after subtracting that much mass gives
$H\ge u^4+(M+u^3)^2/(P-u^2)$. The denominator is positive since
$M>0$. Thus $u\le v$ by (15). Integrate $(X+v)(X-e)^2$ over
the residual and compare with its two-point fit. The result is

$$
                         T(a)=k\ge Q(p).                          \tag{17}
$$

Consequently **every attainable value strictly between $T(l)$ and
$T(r)$ occurs on the path (16)**, by continuity from $Q(r)=T(r)$
to $Q(p)$. This proves the three-term bound. To decide the gap
we still have to minimize $Q$.

## 4. Why the minimum needs only endpoint tests

If $a_0^2+2d^2\le1$, split mass $d^2$ from the atom at $d$ in
$\mu_{a_0}$. The residual still satisfies (2) and has an atom at
$d$, so $d$ satisfies (13) by the support and chord bounds.
Equation (15) then gives $v=a_0$, $e=d$. Thus $Q(d)=T(a_0)$,
and (16) fills the whole missing interval.

Assume $a_0^2+2d^2>1$. If $d$ were in $[r,Z_*]$, substitution
of $a_0$ into (15) would still give the required equality with
$P-a_0^2>0$. Indeed $d^2<1-a_0^2$ since $a_0<c$. Strict increase
on $[0,\sqrt P)$ would force $v=a_0$, contradicting $e^2\le w$.
Therefore $Z_*<d$. We have $e>z$ throughout, since this holds at
$r$ and equality would give the lower two-point fit with $z=d$.

At $Z_*$ we must have $J(Z_*)=h$. In fact $A_z\ge e>z$ rules out
both $A_z=z$ and $z=1/\sqrt2$. Also $z<d<t$. If $M=P^{3/2}$ then
$B_z=0$ and $M^2/P\le H\le A_z^4$ forces equality. Otherwise the
only possible stopping test is the last one in (13). By (14)
this uniquely specifies (8) with $z_*=Z_*$. Conversely every
solution to (8) as stated passes (13). At this point $v=B_*$ and
$e=A_*$ in (15).

It remains to show that $Q$ has no interior minimum. This is
automatic for a singleton interval. Otherwise $v>0$ on $(r,z_*)$
by strict positivity of $PH-M^2$ there, and (15) can be
differentiated. We get

$$
 \begin{aligned}
 v(v+e)(2v+e)v'&=z(e-z)(2z-e),\\
 w e'&=z(2e-3z)+v(2e+3v)v'.
 \end{aligned}                                                    \tag{18}
$$

At $r$, $e=t=(m-r^3)/(1-r^2)<2r$ since $g'(r)<0$.
While $e/2\le z<e$ we have $v'\ge0$. Since
$(2e+3v)/((v+e)(2v+e))\le 2/e$, (18) gives

$$
                  w e'\le z^2(3-4z/e),\qquad e'\le1/4 .
$$

For the second inequality, if the right side is positive use
$w\ge e^2$ and $\xi^2(3-4\xi)\le1/4$ for $\xi\ge1/2$.
Equivalently, after clearing denominators the two bounds use

$$
 \begin{aligned}
 z^2(3e-4z)-we e'&=(4v+3e)v^2v',\\
 e^3-4z^2(3e-4z)&=(2z-e)^2(4z+e).
 \end{aligned}
$$

A first zero of $2z-e$ is impossible by the mean value theorem,
since up to that zero its derivative is at least $7/4$ in the
interior. The bounds hold throughout the open interval.

At the current parameter freeze
$D_0=-v(5v+3e)/(4v+2e)$ and the polynomial
$P_0(u)=u^2(u-e)^2(u-D_0)$. Replacing $u^3$ in the expectation
defining $Q$ by $(u-e)^2(u-D_0)$ changes it by a constant along
the path, since the first two moments are fixed. The contribution
from the moving node $e$ has zero derivative at the current
parameter. Also $P_0'(-v)=0$. Consequently

$$
 Q'(z)=P_0'(z)=5z(z-e)(z+v)(z-C),\qquad
 C=\frac{e(5v+3e)}{5(2v+e)}.                                     \tag{19}
$$

Here $5(2v+e)^2 C'=(10v^2+12ve+3e^2)e'-e^2v'$.
In particular $\partial_v C\le0$ and $0<\partial_e C\le3/5$, so
$C'\le3/20$. Hence $z-C$ is strictly increasing. An interior
change of sign of $Q'$ can only be from positive to negative.
The minimum is the smaller of $Q(r)$ and $Q(z_*)$.
Together with (17) this proves (9) and completes Theorem 1.

## 5. A jump and two genuine intervals

Take the scales $3/5,4/5$ with masses $9/25,16/25$. Here

$$
 m=91/125,\qquad h=337/625,\qquad s=12/125,\qquad
 r=c=3/5,\qquad t=4/5 .
$$

Indeed $g(3/5)=s$ and $g'(3/5)<0$. The first inequality of
(13) fails immediately to the right of $r$, so the path consists
only of its initial point. The range is

$$
                  [T(a_0),T(l)]\ \cup\ \{1267/3125\}.             \tag{20}
$$

In particular the isolated value comes from a unique law.
There is also a short independent proof of a slightly smaller gap
of width $144/34375$ using only polynomial inequalities, included
in the [verification record](GammaFifthVerification.md#an-independent-gap-proof).

For the same $m$, the maximum jumps as $s$ increases to $12/125$.
Just below that value $c$ is slightly larger than $3/5$ and
$g(c)-s=(m-c^3-q(c)^3)/(c q(c))>0$. Thus the upper endpoint
approaches $T(l)$ of (20) from the smaller-$s$ side.
Just above, $c<3/5$ and $g(c)<s$, so $c>r$ by continuity of
the two distinct roots. As $s$ decreases to $12/125$, the path
shrinks to the singleton since the first inequality of (13) forces
$z\le3/5$. The construction (15) is continuous in the data there,
as $B_z\to0$ uniformly along the path.
The gap therefore persists with both intervals of positive length.

Here are three further examples in the second case of Theorem 1.
The four output columns are rounded to six decimal places, with
enclosures checked in the [finite verification](GammaFifthChecks.py).

| $m$ | $s$ | $T(l)$ | $T(r)$ | $Q(z_*)$ | $T(c)$ |
|---:|---:|---:|---:|---:|---:|
| 0.700 | 0.100 | 0.359136 | 0.363123 | 0.358210 | 0.363555 |
| 0.728 | 0.100 | 0.402364 | 0.407040 | 0.406793 | 0.407068 |
| 0.780 | 0.165 | 0.529467 | 0.532239 | 0.532557 | 0.532756 |

The three-term path fills the missing interval in the first row and
only part of it in the second. In the last row it adds no new values.

## 6. The two outer laws in fifth convex order

For $j=5,6$ write $L\preceq_j U$ for comparison of expectations
against all $C^{j-2}$ functions with convex derivative of order
$j-2$ and finite expectations. Write $\zeta_j$ for the supremum
of the absolute expectation difference over $C^{j-1}$ tests whose
$(j-1)$st derivative is $1$-Lipschitz. Denote the law from $\mu_a$
by $F_a$.

**Theorem 2.** For $s>0$ and $a_+=\max I$ every law in (1)
with the prescribed $m,h$ satisfies

$$
                 F_{a_0}\preceq_5 F\preceq_5 F_{a_+}.             \tag{21}
$$

For either comparison of distinct laws equality for a particular
test holds exactly when it agrees with a polynomial of degree at
most four on the union of the supports. The diameter in $\zeta_5$ is

$$
                    \frac{b^3}{5}\big(T(a_+)-T(a_0)\big),         \tag{22}
$$

attained only by the two outer laws up to exchange if positive.
For negative $m$, reflecting reverses the order in (21).

**Scale comparison.** Let $x<y$ be the nodes for $a_+$. For a
strike $t\le x$ majorize $(u-t)_+^2$ by $(u-t)^2$. For
$x<t<y$ and $u\le y$ use

$$
             (u-t)_+^2\le (u-x)^2 (y-t)^2/(y-x)^2 .
$$

For $u\ge t$ this follows from
$(u-x)(y-t)-(u-t)(y-x)=(t-x)(y-u)$. Both majorants agree
with the call at the two nodes. At $t\ge y$ the call vanishes
on the support. By (11) and moment matching, $\mu_{a_+}$ thus
maximizes all squared calls. Reflection of this argument gives the
minimum at $\mu_{a_0}$, since the sum of right and left squared
calls is a quadratic. The same proof orders two fits from (6) by
increasing $a$, even across an excluded interval.

**Transfer.** We record the calculation also for use in §7.
Suppose the scale measures of $L,U$ have matching moments through
degree $j-3$, with $j=5$ or $6$, and

$$
 C(t)=\int\frac{(x-t)_+^{j-3}}{(j-3)!}\,d(\mu_U-\mu_L)(x)\ge0.
$$

Put $\Delta=\int x^{j-2}\,d(\mu_U-\mu_L)(x)$. Then $C$ is
continuous, supported on $[-1,1]$ and has integral $\Delta/(j-2)!$,
by integrating from $-1$ and using moment matching. Taylor's
formula with integral remainder applied to (4) gives

$$
 K'_U(z)-K'_L(z)=(j-2)!\,b^{j-2}z^{j-1}
            \int\frac{C(t)}{(1-btz)^{j-1}}\,dt .                  \tag{23}
$$

If $\Delta=0$, (23) gives equality of the laws. Otherwise let
$W$ have density $C/\int C$, let $S$ have density $ju^{j-1}$
on $(0,1)$, and let $R$ be uniform there. Use independent
$W,S,R,G_{j-1}$. Conditional on $R$, independently use $U_R$
and $L_{1-R}$ with log transforms $R K_U$ and $(1-R)K_L$.
These fractional laws exist by multiplying shapes and normal
variances by the respective fractions and recentering. They are
only used for the proof.

Define the continuous function
$D_j(t)=(\mathbb E(U-t)_+^{j-1}-\mathbb E(L-t)_+^{j-1})/(j-1)!$.
Then

$$
 D_j(t)\,dt=\frac{b^{j-2}\Delta}{j}
       \mathcal L\big(U_R+L_{1-R}+b S W G_{j-1}\big).              \tag{24}
$$

Indeed integrate (23) from zero to $z$ and use the gamma transform
in the inner integral. Multiply by
$\int_0^1\exp(rK_U+(1-r)K_L)\,dr$ to get the difference of the
two moment generating functions. For small $z>0$, dividing this
difference by $z^j$ gives $\int e^{zt}D_j(t)\,dt$ by integration
of the calls. By (4) the laws match through degree $j-1$, giving
exponential decay of $D_j$ at the left as well as at the right.
Uniqueness of the bilateral Laplace transform proves (24).

Thus $D_j\ge0$. For a test $f$ as above with nonnegative
distributional derivative $f^{(j)}$,

$$
        \mathbb E f(U)-\mathbb E f(L)=\int D_j(t)\,f^{(j)}(dt).    \tag{25}
$$

This is the truncated moment characterization of
[Denuit, Lefèvre and Shaked, Theorem 3.2](https://files.ele-math.com/articles/mia-01-56.pdf).
For clarity, integrate $(x-t)_+^{j-1}/(j-1)!$ over $t\ge0$
and $(-1)^j(t-x)_+^{j-1}/(j-1)!$ over $t<0$ against $f^{(j)}$.
Their sum agrees with $f$ up to a polynomial of degree at most
$j-1$. The two parts live on opposite half-lines, so finite
expectations justify separate integration, and the polynomial
terms cancel. This proves (25) and hence (21).

**Strictness and distance.** For distinct laws, $D_j$ is strictly
positive in the interior of the union of their supports. Here are
the details of the support argument from
[the fourth-order comparison, §5](GammaOrder.md#5-strictness-and-the-diameter).
Each nonzero fractional law has interval support, its endpoints
scaled by the fraction, and a density bounded below locally in
the interior by a positive constant almost everywhere. A normal
component or two opposite signs give this on the line. For positive
scales alone the lower endpoint at fraction $r$ is
$-r\sum_i b x_i d_i$, possibly $-\infty$. At a finite endpoint
the bound follows by passage to the limit. To get the density
bound inside, take a finite partial sum whose endpoint is to the
left by a fixed margin. Make the independent remainder small in
variance, so with positive probability it is less than half that
margin in absolute value. The finite convolution has the required
bound on the resulting compact subinterval. Reflect for negative
scales.

For an interior point $t$ of the support of $U$, split off
$U_{1/2}$ when $R>1/2$. As $R\to1$ and $S\to0$, the rest in
(24), conditional on these two parameters, converges in law to
another $U_{1/2}$ by the transforms. Its probability in a small
neighborhood of $t/2$ stays positive uniformly near that corner.
The split density has a positive local lower bound there. Integrating
over a rectangle at the corner and using continuity gives $D_j(t)>0$.
Use $R\to0$ for $L$. Both supports contain zero in their interiors.
Outside the open union $D_j=0$ by moment matching. Equation (25)
now gives the stated equality criterion.

For an ordered pair in (24),
$\zeta_j(L,U)=b^{j-2}\Delta/j$, by using $x^j/j!\pm f$ for
metric tests $f$ and taking $x^j/j!$ for equality. More generally
the metric is bounded by the integral of the absolute difference
of the normalized calls, by (25) with the signed derivative density
bounded by one. For any two members in (21), that absolute difference
is bounded pointwise by the difference for the endpoints. Strictness
near zero holds unless the pair consists of the endpoints, proving
(22) and uniqueness. A gap of length $\eta$ in $k$ separates the
two parts of the class by at least $b^3\eta/5$ in $\zeta_5$, using
$x^5/120$ alone. The bound is attained when both sides of the gap
are two-point fits, by the scale comparison.

### Distance across a gap

**Corollary 3.** Suppose (9) has a genuine gap, of length
$\eta=k_+-T(l)>0$ where $k_+=\min\{T(r),Q(z_*)\}$.
The distance in $\zeta_5$ between the lower and upper parts is
exactly $b^3\eta/5$ if $T(r)\le Q(z_*)$. It is **strictly larger**
if $Q(z_*)<T(r)$.

First we identify the laws adjacent to the gap. The only scale
measure at $T(l)$ is $\mu_l$. At $k_+$ take precisely those of
$\mu_r,\nu_{z_*}$ that attain the smaller value, retaining both
in case of a tie and identifying duplicates.

Indeed, at either $T(l)$ or $T(r)$, an atom at the smaller Gauss
node forces equality in (10), hence the corresponding two-point
law. Without that atom, the argument of (12)–(17) still applies.
In the case $T(l)$ it gives $T(l)\ge Q(p)\ge k_+$, impossible.
At $T(r)=k_+$ it gives $p>r$ and $Q(p)=k_+$. The same equality
holds if $k_+<T(r)$ by (17), and again $p>r$.
For $z_*>r$, (19) and strict increase of $z-C$ imply that
every interior value of $Q$ is strictly above its minimum.
Thus $p=z_*$ in the remaining cases. Equality in the residual
cubic bound forces the two residual nodes $-v,e$, with the
prescribed masses. This gives exactly $\nu_{z_*}$.

For $k_+=T(r)$ the two fits already give the asserted distance.
Suppose $k_+<T(r)$. The two boundary laws are $L=F_l$ and
$U$ from $\nu_{z_*}$. Here $B_*>0$ by the strictly positive
residual variance on $(r,d)$. Consequently $L$ is bounded below,
whereas $U$ has an unbounded left tail. For every strike strictly
below the support of $L$ we have $D_5(t)<0$, by matching fourth
moments of translates. Choose a compact interval $E$ of positive
length in this region. The metric test

$$
 f(x)=x^5/120-2\int_E (x-t)_+^4/24\,dt
$$

has fifth derivative $1-2\mathbf 1_E$ almost everywhere and
absolutely continuous fourth derivative. It gives a difference
strictly greater than $b^3\eta/5$.

Finally the minimum distance is attained. The measures satisfying
(2) are weakly compact on $[-1,1]$. To see closedness, for any
nonzero support point $x$ of a weak limit choose atoms $x_n\to x$
of the approximating measures, using open neighborhoods. Every
closed neighborhood of $x$ then has limiting measure at least
$x^2$ by the closed-set inequality. Shrink to $x$. This also
proves discreteness, since each nonzero support point is an atom.
The two parts at fixed $m,h$ are closed by (3). Formula (4)
gives weak continuity of the associated laws and uniform exponential
moments in a neighborhood of zero. Each metric test has at most
polynomial growth, so the supremum defining $\zeta_5$ is lower
semicontinuous in the pair of measures. A pair attaining just
$b^3\eta/5$ would have to be the boundary pair by the polynomial
test. The strict improvement for that pair finishes the proof.

## 7. A quantitative obstruction to fitting only two terms

For given attainable $m,h,k$ with $s>0$, there is just one
$a$ with $T(a)=k$. Allow shapes smaller than $D$ temporarily and
let $F_a$ denote this two-point Gauss fit as before. Put
$\alpha=x(a)$ and $\beta=y(a)$. Then

$$
 \begin{aligned}
 F_a&\preceq_6 F,\\
 \zeta_6(F_a,F)
 &=\frac{b^4}{6}\,\mathbb E[(X-\alpha)^2(X-\beta)^2].
 \end{aligned}                                                    \tag{26}
$$

Indeed the cubic Hermite interpolant with double nodes $\alpha,\beta$
minorizes any smooth function with nonnegative fourth derivative,
by the interpolation remainder. Approximation by smooth convolutions
gives the same for cubic calls. Matching through degree three gives
the required sign of $C$ for (23) and the displayed expression for
$\Delta$ by subtracting a cubic. When $a\in I$ this proves that
$F_a$ is least in sixth convex order among the fits with the floor.

If $a\notin I$, Theorem 1 puts $\alpha$ in $(l,r)$.
Using the support exclusion and (12) gives the strict penalty

$$
 \frac{6}{b^4}\,\zeta_6(F_a,F)>
              (\alpha-l)(r-\alpha)\,a^2(\beta-\alpha)^2.          \tag{27}
$$

In fact the difference between the two sides equals
$\mathbb E[(X-l)(X-r)(X-\beta)^2]$ by moment matching. Zero
would require support on $\{l,r,\beta\}$. An atom at either
$l$ or $r$ forces equality in (10), hence a two-point law,
which cannot give the prescribed $k$. A single atom is excluded
by $s>0$.

**How far below the floor can the Gauss shape fall?**
Take three terms of shape $D$ with positive scales proportional to
$(\varepsilon,1,1+\varepsilon)$. Use the unnormalized nodes $u_i$
of this triple and weights $u_i^2$ of total mass $S_2$, writing
$S_j=\sum_i u_i^j$. Dividing nodes by $\sqrt{S_2}$ and weights by
$S_2$ preserves each weight-to-squared-node ratio, the shape in
units of $D$. The unnormalized Gauss nodes are the roots of

$$
 \sum_{i<j}u_i^2u_j^2(u_i-u_j)^2(x-u_i)(x-u_j)
 =(S_2S_4-S_3^2)x^2-(S_2S_5-S_3S_4)x+S_3S_5-S_4^2.              \tag{28}
$$

This follows by orthogonality to $1,x$. Dividing by $\varepsilon^2$
gives a polynomial tending to $(3x-1)(x-1)$. The weighted mean
$M=S_3/S_2$ tends to one and the variance
$V=(S_2S_4-S_3^2)/S_2^2\sim3\varepsilon^2/4$.
At the smaller root $u\to1/3$ the ratio is

$$
              \frac{S_2 V}{u^2(V+(M-u)^2)}
                    \sim \frac{243}{8}\varepsilon^2.
$$

For the integer triple $(1,4,5)$ the reduced polynomial is
$59x^2-420x+661$. Its smaller root lies between $2.3$ and $2.4$,
and the weight there is
$42\cdot944/(944+(190-42u)^2)<4.5<u^2$.
Thus **three terms are necessary** to match through the fifth
moment with (2). At $D=1/2$ the input is
$\sum_{i=1}^3 u_i(Z_i^2-1)/\sqrt{84}$ for independent standard
normals. The impossibility holds even with continuously variable
shapes above $1/2$ and with the option of a normal term.

See the [verification record](GammaFifthVerification.md) for the
relation to earlier work, the scope of the [Lean proofs](GammaFifth.lean)
and the [finite checks](GammaFifthChecks.py).
