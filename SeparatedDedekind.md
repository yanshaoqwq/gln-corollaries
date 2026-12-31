# Separated low zeros of Dedekind zeta functions

For a number field $K$ put $n=[K:\mathbb Q]$, $D=|\operatorname{disc}K|$
and $W=n+\log D$. For any fixed $\delta>0$ and all sufficiently
large $W$, the number of distinct zeros in a shrinking band satisfies

$$
 \#\left\{\rho:\zeta_K(\rho)=0,\quad
 0<\Im\rho<\frac{(1+\delta)\pi}{4\log\log W}\right\}
 \gg_\delta\log\log W.
$$

For any fixed $\varepsilon>0$, this many zeros can be chosen with
pairwise distance greater than $W^{-\varepsilon}$.
This is unconditional and includes towers with
bounded root discriminant. The distances are in the complex plane.
Different real parts at the same height count separately.

The proof controls the multiplicity remaining after deleting disks
as well as a horizontal band. Its main device is a positive weighted
average of Taylor truncations. We choose the weights after seeing the
disk centres. Each conjugate pair of prescribed points costs a factor
of a polynomial with nonnegative coefficients. The cost depends on
the position of the points but is independent of their multiplicities.

## 1. Statements

All logarithms are natural. Write $\rho=\beta+i\gamma$ for a nontrivial
zero. Let $N(h,T;\mathcal E)$ count these zeros with multiplicity in

$$
 h<\gamma<T,\qquad \rho\notin\mathcal E.
$$

**Theorem 1.** Fix $\delta,\varepsilon>0$ and $q>1/(1+\delta)$.
Set $v=\log\log W$ and $T=(1+\delta)\pi/(4v)$. There is
$c_{\delta,q}>0$ such that for any union $\mathcal E$ of at most
$c_{\delta,q}v$ closed disks of radius $W^{-\varepsilon}$ centred
in $[0,1]+i[0,T]$,

$$
 N((\log W)^{-q},T;\mathcal E)\ \ge\ W^{1-o(1)}
 \qquad(W\to\infty).
 \tag{1}
$$

In particular a greedy choice gives more than $c_{\delta,q}v$ zeros
in the indicated band at pairwise distances greater than
$W^{-\varepsilon}$. At each step place a disk at the last zero
chosen. By (1) another zero is available until the number of disks
exceeds the budget.

**Theorem 2.** For $0<T\le1/4$ and any integer $d\ge0$, set

$$
 \begin{aligned}
 a&=T(1-T), & b&=1+T, & c&=1/2,\\
 k&=\pi/(4a),& \lambda&=2k, & E&=e^{-\lambda(b-c)},\\
 M&=\lceil 100 E^{-1}\log(1/T)\rceil,&
 H&=2^{1+2^{19}d}M, & h&=\frac{T}{1000H}.
 \end{aligned}
$$

For any union $\mathcal E$ of at most $d$ closed disks of radius
$\eta=e^{-20H}$ centred in $[0,1]+i[0,T]$,

$$
 \boxed{\displaystyle 1+N(h,T;\mathcal E)\ \ge\ W e^{-20H}.}
 \tag{2}
$$

The constants in this finite inequality are large. We use a large
dyadic range to keep the choice of weights independent of zero
separation. No bound on the order of a real zero is needed.

**Proof of Theorem 1 from Theorem 2.** We have

$$
 \log(1/E)=\frac{\pi}{4T}+\frac{3\pi}{4(1-T)},\qquad
 \log H=\frac{\pi}{4T}+2^{19}d\log2+\log\log(1/T)+O(1).
 \tag{3}
$$

Choose $c_{\delta,q}>0$ with
$1/(1+\delta)+2^{19}c_{\delta,q}\log2<\min(1,q)$.
For $d=\lfloor c_{\delta,q}v\rfloor$ this gives $H=o(\log W)$ and
$\log(1/h)<qv$ eventually. Thus $\eta>W^{-\varepsilon}$ and
$h>(\log W)^{-q}$. Enlarge the prescribed disks to radius $\eta$
and apply (2). This proves (1).

## 2. A positive Taylor functional

Use the completion and logarithmic derivative

$$
 \xi(s)=s(s-1)D^{s/2}\zeta_K(s)
   \prod_{\nu=1}^n\Gamma_{\mathbb R}(s+\mu_\nu),\qquad
 F=\xi'/\xi,\qquad
 \Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2).
$$

For signature $(r_1,r_2)$ the shifts consist of $r_1+r_2$ zeros and
$r_2$ ones. The standard completed function is entire of order one,
real on the real axis and even about $c$. We use the identities

$$
 F(s)=\sum_\rho\frac{1}{s-\rho},\qquad
 \sum_\rho\frac1{1+\gamma^2}\le6W,\qquad
 -\frac{\zeta_K'}{\zeta_K}(s)=\sum_{m\ge2}\Lambda_K(m)m^{-s}
 \quad(\Re s>1),
 \tag{4}
$$

with $\Lambda_K(m)\ge0$. The first two assertions follow from the
Hadamard product with conjugate zeros paired and evaluation at $2$.
See [the details in §2 of the strip estimate](StripZeros.md#2-removal-and-the-strip-estimate).
All sums over zeros here use multiplicity. In particular there are
at most $12W$ zeros with $|\gamma|<T$.

Let $\mathcal L=1-128\,d^2/ds^2$. The germ at $w=0$ of

$$
 (\mathcal L F)(b-w)-
 \left.\mathcal L\left(\frac1s+\frac1{s-1}\right)\right|_{s=b-w}
 \tag{5}
$$

has nonnegative Taylor coefficients, with constant term at least
$W/2$. Indeed each prime term acquires the multiplier
$128(\log m)^2-1>0$ on $\Lambda_K(m)m^{-b}e^{w\log m}$.
The conductor contributes $(\log D)/2$.

For $g=\Gamma_{\mathbb R}'/\Gamma_{\mathbb R}$ put $x=b+\mu_\nu$.
Then $1<x\le9/4$ and $g(x)\ge-3$ by the digamma series. The value
of $\mathcal L g$ there is at least $-3+256x^{-3}>1$.
For $j\ge1$ the coefficient of $w^j$ in $(\mathcal L g)(x-w)$ is

$$
 -\sum_{\ell\ge0}(x+2\ell)^{-j-1}
 +128(j+1)(j+2)\sum_{\ell\ge0}(x+2\ell)^{-j-3}.
$$

The first sum in absolute value is at most
$x^{-j-1}(1+x/(2j))$ by integration. The first summand alone in
the positive term dominates this. These expansions converge locally
near $w=0$.

Map the disk to the strip by

$$
 s(z)=b-k^{-1}\operatorname{arctanh}z,\qquad
 r=\tanh(k(b-c))=\frac{1-E}{1+E}.
$$

Thus $s(r)=c$. The series for $b-s(z)$ has nonnegative coefficients
and zero constant term. For a germ $U$ at $b$ write

$$
 V_m U=\sum_{j=0}^{m-1} r^j [z^j] U(s(z)).
$$

For any $M\le m\le H$,

$$
 V_m(\mathcal L F)\ge W/2-e^{10H}.
 \tag{6}
$$

Indeed (5) contributes at least $W/2$. On $|z|\le1/2$,
$|b-s(z)|\le (2a/\pi)\log3<3T/4$, so the two pole denominators
have modulus at least $T/4$. The pole terms after $\mathcal L$ are
bounded together by $40000T^{-3}$ there. Cauchy's estimate gives
a cost at most $40000 T^{-3}2^m\le e^{10H}$. Here and below
$E<1/64$, $E<T$ and $H\ge100/T$ follow from (3).

## 3. Replacing each low pole by a hyperbolic cotangent

Define

$$
 F_0(s)=F(s)-\sum_{|\gamma|<T} k\coth(k(s-\rho)).
$$

Each summand has residue one at $\rho$, and its other poles
are at vertical translates by nonzero multiples of $4a$. Thus
$F_0$ is holomorphic on $|\Im s|<T$. It is odd about $c$, including
when $\xi$ has a zero at $c$. Consequently $(\mathcal L F_0)(c)=0$.
The reason for using $\coth$ is its exact geometric expansion in the
disk coordinate. First we show that

$$
 |V_m(\mathcal L F_0)|\le W/32\qquad(m\ge M).
 \tag{7}
$$

For $|\Im s|\le a$ we claim

$$
 |(\mathcal L F_0)(s)|\le 10^6(1+|s|) W T^{-6}.
 \tag{8}
$$

For the zeros in (4) with $|\gamma|\ge T$, the distances to $s$
are at least $T^2$ when $|\gamma|\le1$ and at least $3|\gamma|/4$
otherwise. The average of the two simple fractions at $\rho,\bar\rho$
is $(s-\beta)/((s-\rho)(s-\bar\rho))$. Its modulus is at most
$4(1+|s|)T^{-4}/(1+\gamma^2)$. Each cubic denominator contributes
at most $6T^{-6}/(1+\gamma^2)$ before the factor $256$.

For a low zero the difference is $kR(k(s-\rho))$ with
$R(u)=1/u-\coth u$, regular at zero. On $|\Im u|\le3\pi/4$,
$|R(u)|\le4$. To see this for $|u|\ge1$, write $u=x+iy$.
Either $|x|\ge1/2$ or $\sqrt3/2\le |y|\le3\pi/4$, so
$\sinh^2x+\sin^2y\ge1/4$ and $|\coth u|^2\le5$. Use the maximum
principle for $|u|<1$. Since $k(a+T)\le7\pi/12$, Cauchy's estimate
at radius $1/2$ gives $|R''(k(s-\rho))|\le32$. Using $k\le2/T$
and the $12W$ bound from (4) proves (8).

Take $R_0=(1+r)/2=1/(1+E)$. On $|z|=R_0$ we have $|s(z)|<5$,
since $|\operatorname{arctanh}z|\le\frac12\log((1+R_0)/(1-R_0))+\pi/4$.
Also $r/R_0=1-E$. The Cauchy integral for the Taylor tail has kernel

$$
 \frac{(r/z)^m}{1-r/z}
$$

against normalized angular measure. The mean of $|1-r/z|^{-1}$
is at most $10/T$. Indeed, for $0\le\theta\le\pi$,
$|1-(1-E)e^{i\theta}|\ge\max(E,\theta/2)$, and
$\log(1/E)=\lambda(b-c)\le2/T$. The tail is bounded by
$10^8 WT^{-7}e^{-mE}\le10^8 WT^{93}<W/32$. The full value at $r$
is zero, giving (7).

### The exact weight of one pole

For a point $\rho$ in the critical strip put

$$
 u=e^{\lambda(\rho-b)},\qquad
 w=\tanh(k(b-\rho))=\frac{1-u}{1+u}.
$$

In particular $|u|\le e^{-\lambda T}<1/4$. The identity

$$
 \coth(k(s(z)-\rho))=w+\frac{1-w^2}{w-z}
$$

gives the finite expression

$$
 B_m(\rho)=w+(1-w^2)\sum_{j=1}^m r^{j-1}w^{-j}
 =V_m\big(\coth(k(s-\rho))\big).
 \tag{9}
$$

Here the last expression means a truncation in the variable $s$.
A second derivative in $s$ can be taken in $\rho$ instead. With
primes on $B_m$ denoting differentiation in $\rho$, set

$$
 L_m(\rho)=k(128 B_m''(\rho)-B_m(\rho)),\qquad
 P_m(\rho)=\tfrac12\Re\big(L_m(\rho)+L_m(1-\rho)\big).
$$

The sign comes from subtracting the low poles in $F_0$. By the
symmetries of the zeros,

$$
 V_m(\mathcal L F_0)=V_m(\mathcal L F)+
 \sum_{|\gamma|<T}P_m(\rho).
 \tag{10}
$$

In particular a fixed point of the reflection needs no adjustment
of its multiplicity. The weight $P_m$ is unchanged by conjugation
and reflection in the critical line.

For $m\le H$ we have

$$
 |L_m(\rho)|+|L_m'(\rho)|\le e^{10H}\quad(0\le\Re\rho\le1).
 \tag{11}
$$

On the disk of radius $T/4$ about such a point, $|u|\le e^{-3\pi/8}<1/3$,
so $|w|,|w^{-1}|\le2$ and $|B_m|\le12\cdot2^m$ by (9). Cauchy's
estimates through order three bound the left side of (11) by
$10^7 T^{-4}2^m$. Hence $P_m$ and any convex average of these
weights are bounded by $e^{10H}$ and Lipschitz with the same constant
throughout the closed critical strip.

## 4. A sign for points close to the real axis

Write $x=|\beta-c|$, $\phi=\lambda|\gamma|$ and

$$
 t_R=E e^{\lambda x},\qquad t_L=E e^{-\lambda x},
 \qquad p=t_R\phi .
$$

These are the two possible moduli of $u$ and a measure of the larger
angular displacement. Suppose $|\gamma|\le T$ and $m\ge M$. We claim

$$
 mp\le1/100\quad\Longrightarrow\quad P_m(\rho)\ge0 .
 \tag{12}
$$

The key is that the sign depends on $mp$, which can be much smaller
than $m\phi$.

From (9) we have
$B_m=1+\sum_{j=1}^m r^{j-1}A_j(u)$, where

$$
 A_1(u)=\frac{2u}{1-u},\qquad
 A_j(u)=4u\frac{(1+u)^{j-2}}{(1-u)^j}\quad(j\ge2).
$$

All these series have nonnegative coefficients and no constant term.
Let $\mathcal D=u\,d/du$. For $0<t\le1/4$,

$$
 \mathcal D^3 A_j(t)\le(7+3jt)\mathcal D^2 A_j(t).
 \tag{13}
$$

Indeed $\mathcal D^2 A_1(t)=2t(1+t)/(1-t)^3$. For $j\ge2$, put
$\ell=j-1$. Logarithmic differentiation gives

$$
 \frac{\mathcal D A_j}{A_j}=\frac{1+2\ell t+t^2}{1-t^2},
 \qquad
 \frac{\mathcal D^2 A_j}{A_j}=
 \frac{1+6\ell t+(4\ell^2+6)t^2+6\ell t^3+t^4}{(1-t^2)^2}.
$$

The logarithmic derivative under $\mathcal D$ of the numerator
on the right is at most four because it is a positive weighted
average of the degrees. The denominator costs another $4t^2/(1-t^2)$.
This proves (13).

Take either $t=t_R$ or $t=t_L$. As $mE\ge1$, the hypothesis of
(12) gives $\phi\le1/100$ and $jt\phi\le1/100$ for $j\le m$.
For $u=t e^{\pm i\phi}$ the power series now give

$$
 \begin{aligned}
 |\mathcal D^2 A_j(u)-\mathcal D^2 A_j(t)|
 &\le \phi\mathcal D^3 A_j(t)\le \tfrac1{10}\mathcal D^2 A_j(t),\\
 |A_j(u)|&\le A_j(t)\le\mathcal D^2 A_j(t).
 \end{aligned}
$$

Here $|e^{i l\phi}-1|\le l\phi$ is used termwise. Since
$d/d\rho=\lambda\mathcal D$ and $\lambda>1$, each such term satisfies

$$
 \Re(128\lambda^2\mathcal D^2 A_j(u)-A_j(u))\ge 10 A_j(t).
$$

Thus on either side $\Re L_m/k\ge-1$. On the right, $A_j(t_R)\ge2E$
for every $j$, and

$$
 2E\sum_{j=1}^m r^{j-1}=(1+E)(1-r^m)\ge1-e^{-mE}>1/2 .
$$

This more than pays for both constant terms $-1$. It proves (12),
including $\rho=c$.

## 5. Choosing the truncation orders

We seek a convex average $P$ of $P_m$, $M\le m\le H$, which satisfies

$$
 P(\rho)\ge-1/1000
 \quad\text{at every prescribed centre.}
 \tag{14}
$$

For the $d$ centres, padding with real points if necessary, form
the numbers $p_j$ of §4. Choose

$$
 p_*=\frac{2^{-i}}{200M},\qquad
 0\le i\le2^{19}d,\qquad
 \sum_{p_j>p_*}\frac{p_*}{p_j}\le2^{-18}.
 \tag{15}
$$

Each point contributes at most two summed over all scales, starting
with a contribution below one and decreasing geometrically. Summing
over all points and averaging proves (15), even for $d=0$.

### Nonnegative weights

Let $Q(Z)=\sum_l q_l Z^l$ have nonnegative coefficients with $Q(1)=1$.
We average with weights $q_l$ at truncation lengths $M+l$. At $w\ne r$
the average of (9) is exactly

$$
 \sum_l q_l B_{M+l}(\rho)
 =\coth(k(c-\rho))-
 \frac{1-w^2}{w-r}\left(\frac rw\right)^M Q(r/w).
 \tag{16}
$$

The first term cancels on adding the value at $1-\rho$. Its second
derivative cancels too. A triple root of $Q$ at $r/w$ therefore
eliminates the second term and its first two derivatives at the point.
We only use (16) away from $c$.

For a nonreal number $R e^{\pm i\theta}$, $0<\theta<\pi$, put
$j=\lceil\pi/\theta\rceil$. The polynomial

$$
 \sin\theta-\sin(j\theta)(Z/R)^{j-1}
            +\sin((j-1)\theta)(Z/R)^j
 \tag{17}
$$

has nonnegative coefficients and vanishes at both numbers by the
sine subtraction formula. It is positive at $1$. This elementary
construction uses the classical degree for a conjugate pair, see
[Kepka and Korbelář, Theorem 2.2](https://arxiv.org/pdf/1210.6868v1#page=3)
and the references there. Cube the polynomial and normalize at $1$.

At each centre with $p_j>p_*$, first use a factor of this kind for the
right point $c+x+i|\gamma|$. Indeed for $t=|u|$ on either side and
$0<\phi\le2\pi/3$,

$$
 \theta=|\arg(r/w)|=\arctan\frac{2t\sin\phi}{1-t^2}
 \ge t\sin\phi\ge t\phi/3.
$$

The argument of the arctangent is less than one. The cubed factor
costs at most $3\lceil\pi/\theta\rceil\le34/(t\phi)$ degrees.
If $x\le a$, also include the left point $c-x+i|\gamma|$. Then
$t_L/t_R\ge e^{-\pi}>1/24$. Thus each centre costs at most
$1024/p_j$ degrees. Taking the product, with an empty product equal
to one, gives

$$
 M+\deg Q\le M+\frac{1024\cdot 2^{-18}}{p_*}
 <\frac{1}{100p_*}=2^{1+i}M\le H .
 \tag{18}
$$

Centres with $p_j\le p_*$ now satisfy (12) at every length used.
At the others with $x\le a$ the average weight vanishes by (16).
Conjugation makes the sign of the imaginary part immaterial.

### The left point when $x>a$

Here the right point still has a triple root. At the left point
we estimate the second term of (16) directly. On the disk of radius
$a/4$ about that point,

$$
 |u|\le E e^{-3\pi/8}<E/3,\quad
 |w-1|\le0.7E,\quad |w-r|\ge E,\quad
 |1-w^2|\le2E,\quad |r/w|\le1-E .
$$

These follow from $w=(1-u)/(1+u)$ and $E<1/64$. Hence $|Q(r/w)|\le1$
and the term has modulus at most $2e^{-ME}$. Applying Cauchy's
estimate for its second derivative on this disk, its contribution
after applying $k(128\,d^2/d\rho^2-1)$ has modulus at most

$$
 2k(1+256(4/a)^2)e^{-ME}\le 40000 T^{-3} T^{100}<1/1000.
$$

This proves (14) in the remaining case. Avoiding the degree cost
at such left points is what keeps the leading constant $\pi/4$ in (3).

## 6. Counting the remaining zeros

Use the weights just constructed in (10). Equations (6) and (7) give

$$
 W/32\ \ge\ W/2-e^{10H}+\sum_{|\gamma|<T}P(\rho).
$$

For $|\gamma|\le h$ we have $mp\le H\lambda h/4<1/100$, so these
terms are nonnegative by (12). For a zero of positive ordinate in
a prescribed disk, (11) and (14) give
$P(\rho)\ge-1/1000-e^{10H}\eta\ge-1/500$. The same bound holds for
its conjugate. The other points cost at most $e^{10H}$ each. Using
the $12W$ bound and conjugation again gives

$$
 \frac W{32}\ge \frac W2-e^{10H}-\frac{12W}{500}
                 -2e^{10H}N(h,T;\mathcal E).
$$

This implies (2), with room to spare. The zero sum removed in §3
has a strict upper endpoint. A zero at $\gamma=T$ is treated in (8).
A zero at $\gamma=h$ has the favourable sign.

## 7. Context and scope

[Odlyzko, Open Problem 6.2](https://www.numdam.org/item/JTNB_1990__2_1_119_0.pdf#page=15)
asks how zeros approach the real axis as the degree grows, including
their number. [Trudgian and Zuniga-Alterman, Theorem 1.2](https://arxiv.org/abs/2610.16010v2)
give an unconditional linear count with multiplicity in $[0,0.58]$.
[Zhao, Example 3](https://arxiv.org/pdf/2511.13898v2#page=5) treats
growing root discriminant. None of the bounds proved here requires
growth of the root discriminant.

The [earlier strip estimate](StripZeros.md) already gives the
shrinking scale in (1) for multiplicities without disk deletions.
It also gives $\log^* W-O_T(1)$ distinct positive **ordinates** in
a fixed interval, by iterating the estimate. Theorem 1 separates
many more **points** even in a shrinking interval. It does not give
the same count of distinct ordinates. The ingredients added here
are the hyperbolic cotangent replacement, the positive average
that cancels prescribed nonreal pole contributions, and a sign
test adapted to the angular cost of this average.

For growing root discriminant the
[general short-interval bound](UniformGaps.md) gives a different
estimate with parameter $X=\log C(t)/n$ at arbitrary centres. It
can be stronger when $X$ grows rapidly. At $t=0$ with bounded root
discriminant, $X$ remains bounded even as $W$ tends to infinity.
Here the nonnegative prime coefficients at the real centre play
an essential role. The argument proves no assertion on the
critical line and uses no hypothesis on the real parts of zeros
beyond the classical critical strip.

See the [verification record](SeparatedDedekindVerification.md) for
the finite proofs, numerical checks and scope of the literature search.
