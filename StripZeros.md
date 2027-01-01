# Unconditionally many positive Dedekind zeros approaching the real axis

**yanshao**  ·  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

> All contributions to these manuscripts and their accompanying original code were made by GPT-6.3 Astra. No human has reviewed the work. yanshao is listed as author in name only.
>
> 声明：均由gpt6.3astra贡献，未经人工审核，作者仅挂名。

[Index](README.md) · [Original file](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/StripZeros.md)

Let $K$ be a number field of degree $n$ and absolute discriminant $D$.
Put $W=n+\log D$. For an interval $I$ write $N_K(I)$ for the number of
zeros $\rho=\beta+i\gamma$ of $\zeta_K$ with $0<\beta<1$ and $\gamma\in I$,
counted with multiplicity. All logarithms are natural.

## 1. Results

**Theorem.** For $0<T\le 1/4$, put

$$
 a=T(1-T),\qquad b=1+T,\qquad c=\frac12,\qquad
 r=\tanh\left(\frac{\pi(b-c)}{4a}\right),
$$

$$
 m=\left\lceil\frac{30\log(1/T)}{1-r}\right\rceil,\qquad
 h=\frac{T}{2m+2}.
$$

Then, unconditionally, for every number field,

$$
 \boxed{\displaystyle
  1+N_K((h,T))\ \ge\ \frac{W T^3}{65536\cdot 4^m}.}
 \tag{1}
$$

Both endpoints are open. Real zeros of any multiplicity are allowed and
contribute nothing to the count. There is no restriction on the root
discriminant. The constants are chosen for a short uniform proof.

**Consequences.** Every fixed interval $(0,T)$ with $T>0$ contains
$\gg_T W$ zeros once $W$ is large enough. More precisely, let $A>\pi/4$
and $\pi/(4A)<q<1$. For $W$ sufficiently large in terms of $A,q$,

$$
 N_K\left(\left((\log W)^{-q},\frac{A}{\log\log W}\right)\right)
 \ \ge\ W^{1-o(1)} .
 \tag{2}
$$

In particular the least strictly positive ordinate satisfies

$$
 \gamma_K^+\ \le\ \frac{\pi/4+o(1)}{\log\log W}.
$$

The number of **distinct** positive ordinates in $(0,T)$ is at least
$\log^* W-O_T(1)$ for every fixed $T>0$. This last assertion follows by iterating
(1) in disjoint intervals. No individual multiplicity estimate is required.

[Odlyzko, Open Problem 6.2, p. 132](https://www.numdam.org/item/JTNB_1990__2_1_119_0.pdf#page=15)
asks about approach to the real axis, its rate, and the number of low
zeros as $n$ grows. The estimate (1) addresses all three questions.
It gives a lower bound on the count and an upper bound on the first
height. It leaves the optimal scales open.

### Idea of the proof

Remove all zeros with $|\gamma|<T$ from the logarithmic derivative of
the completed function. Its second derivative now has two useful
properties. It is holomorphic throughout a horizontal strip, and it
vanishes at the centre by the functional equation. Near $b>1$, after
choosing the sign and expanding towards the left, the primes and gamma
factors give nonnegative Taylor coefficients. The removed zeros with
$|\gamma|\le h$ have the same sign up to order $2m-1$.

The inverse hyperbolic tangent takes the disk to the strip and preserves
these finitely many signs. Averaging $m$ Taylor polynomials allows us to
use the central vanishing with a small uniform error. Thus the poles and
the removed zeros with $h<|\gamma|<T$ must pay for the gamma factors.
Integrating the second derivative back to the first logarithmic derivative
then recovers the discriminant term as well.

## 2. Removal and the strip estimate

Write $\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)$ and
$g=\Gamma_{\mathbb R}'/\Gamma_{\mathbb R}$. Use the completion

$$
 \xi(s)=s(s-1)D^{s/2}\zeta_K(s)
 \prod_{j=1}^n\Gamma_{\mathbb R}(s+\mu_j),\qquad L=\xi'/\xi .
$$

There are $r_1+r_2$ shifts $0$ and $r_2$ shifts $1$, with $(r_1,r_2)$
the signature. This entire function of order one satisfies
$\xi(s)=\xi(1-s)$. Its zeros are exactly the nontrivial zeros.
We use

$$
 L(s)=\sum_\rho\frac{1}{s-\rho},\qquad
 -\frac{\zeta_K'}{\zeta_K}(s)=\sum_{v\ge2}\frac{\Lambda_K(v)}{v^s}
 \quad(\Re s>1),\qquad \Lambda_K(v)\ge0.
 \tag{3}
$$

The first identity is meromorphic with conjugate zeros paired. Indeed
the order-one product gives $\sum_\rho|\rho|^{-2}<\infty$ and leaves
only a constant after such pairing in the logarithmic derivative.
The paired sum converges locally normally off the zeros and is odd
about $c$ by $\rho\mapsto 1-\rho$. So is $L$, which kills the constant.
The second identity follows from the Euler product over prime ideals.
See also [Trudgian and Zuniga Alterman, §2, (4)–(9)](https://arxiv.org/pdf/2610.16010v2#page=2).

For $1\le x\le3$ we have $-3\le g(x)\le0$. Indeed
$g(x)=(\psi(x/2)-\log\pi)/2$, where $\psi$ is increasing on the
positive axis with $\psi(1/2)=-\gamma_{\rm E}-2\log 2$ and
$\psi(2)=1-\gamma_{\rm E}$. Taking real parts at $2$ in (3) gives

$$
 \sum_\rho\frac{1}{1+\gamma^2}\le 4 L(2)
 \le 4\left(\frac32+\frac12\log D\right)\le 6W .
 \tag{4}
$$

Here $(2-\beta)/((2-\beta)^2+\gamma^2)\ge 1/(4(1+\gamma^2))$.

Define, with removable singularities filled in,

$$
 F(s)=L(s)-\sum_{|\gamma|<T}\frac{1}{s-\rho},\qquad
 H(s)=-\frac12 F''(s)=-\sum_{|\gamma|\ge T}\frac{1}{(s-\rho)^3}.
 \tag{5}
$$

Both functions are holomorphic on $|\Im s|<T$, real on the real axis
and odd about $c$. In particular $H(c)=F(c)=0$, even in the presence of
central zeros. The removed terms occur with a plus sign after applying
$-\frac12\,d^2/ds^2$ to $F=L-\sum_{|\gamma|<T}(s-\rho)^{-1}$. Thus the
explicit gamma, prime, and pole terms together with the positive
removed-zero terms below equal $H$, while zeros with $|\gamma|\ge T$
remain on the Hadamard side. This also explains why zeros at the endpoint
$|\gamma|=T$ need not be counted in $N$. On $|\Im s|\le a$,

$$
 |H(s)|\le 36 W T^{-6}.
 \tag{6}
$$

For $T\le|\gamma|\le1$ we have $|s-\rho|\ge T-a=T^2$.
For $|\gamma|>1$ we have $|s-\rho|\ge 3|\gamma|/4$.
In both cases $|s-\rho|^{-3}\le 6T^{-6}/(1+\gamma^2)$, so (4)
suffices.

## 3. The Taylor coefficients near the right edge

For $w$ close to zero, put $s=b-w$. Equations (3) and (5) give
$H(b-w)=G(w)+E(w)$, where

$$
\begin{aligned}
 G(w)={}&\sum_{j=1}^n\sum_{k\ge0}(s+\mu_j+2k)^{-3}
 +\frac12\sum_{v\ge2}\frac{\Lambda_K(v)(\log v)^2}{v^s}
 +\sum_{|\gamma|\le h}(s-\rho)^{-3},\\
 E(w)={}&-s^{-3}-(s-1)^{-3}
 +\sum_{h<|\gamma|<T}(s-\rho)^{-3}.
\end{aligned}
\tag{7}
$$

Indeed $g'(x)=\sum_{k\ge0}(x+2k)^{-2}$ by the trigamma series,
and the linear term in $\log D$ in $\log\xi$ disappears on differentiation
of $L$. The two negative terms of $E$ come from $s(s-1)$.
All series differentiated here converge locally normally near $b$.

The coefficients of $G$ of orders $0$ through $2m-1$ are nonnegative.
This holds to all orders for the first two sums via the binomial and
exponential series. For each zero in the third sum,

$$
 |\arg(b-\rho)|\le\frac{|\gamma|}{b-\beta}\le \frac{1}{2m+2}.
$$

At order $j<2m$ the term is $\binom{j+2}{2}(b-\rho)^{-j-3}$,
whose real part is at least half its modulus since
$(j+3)|\arg(b-\rho)|\le1$ and $\cos u\ge1-u^2/2$.
Conjugation cancels the imaginary parts.

Write

$$
 J=G(0),\qquad
 P_i=\frac12\sum_{v\ge2}\Lambda_K(v)(\log v)^i v^{-b},\qquad
 R_3=\sum_{|\gamma|\le h}\Re (b-\rho)^{-3}.
$$

In particular

$$
 J\ge n/16+P_2+R_3,\qquad R_3\ge0,
 \tag{8}
$$

since $b+\mu_j\le9/4$ and $(9/4)^3<16$.

## 4. From the disk to the centre

Use the power series

$$
 w(z)=\frac{4a}{\pi}\operatorname{arctanh} z
 =\frac{4a}{\pi}\sum_{j\ge0}\frac{z^{2j+1}}{2j+1},
 \qquad B(z)=H(b-w(z)).
$$

For $|z|<1$ the quotient $(1+z)/(1-z)$ is in the right half-plane.
Taking half its principal logarithm gives $|\Im w(z)|<a$.
Thus $\|B\|_\infty\le36WT^{-6}$ by (6), and $w(r)=b-c$ gives $B(r)=0$.

For a germ $U(z)=\sum u_j z^j$ define the averaged polynomial

$$
 V_m U(y)=\frac1m\sum_{i=0}^{m-1}\sum_{j=0}^{m+i}u_j y^j .
$$

The weights equal one through degree $m$ and decrease linearly to zero
at $2m$. We use two facts about this polynomial.

**First**, for a bounded analytic function $U$ on the disk and $0\le y<1$,

$$
 |U(y)-V_m U(y)|\le
 \|U\|_\infty\frac{2 y^{m+1}}{m(1-y^2)} .
 \tag{9}
$$

Indeed the difference between $1/(1-u)$ and the averaged geometric
polynomial equals

$$
 \frac{u^{m+1}(1-u^m)}{m(1-u)^2}.
$$

Apply Cauchy's formula on $|z|=R$ with $y<R<1$, substituting $u=y/z$.
The mean of $|1-u|^{-2}$ on that circle is $1/(1-(y/R)^2)$ by
the geometric series. Use $|1-u^m|\le2$ and let $R$ increase to one.
In our application $m(1-r)\ge 30\log(1/T)>1$ and
$r^m\le\exp(-m(1-r))\le T^{30}$. Thus for $0\le y\le r$,

$$
 |B(y)-V_mB(y)|\le 72 W T^{24}=\eta .
 \tag{10}
$$

**Second**, as polynomials we have

$$
 V_m B=p+e,\qquad p=V_m(G\circ w),\quad e=V_m(E\circ w).
$$

This uses (7) only near zero. We never need convergence of the
series for $G\circ w$ or $E\circ w$ at $r$.
Since $w(0)=0$ and all its coefficients are nonnegative, each
coefficient of $G\circ w$ through degree $2m-1$ is a nonnegative
combination of the coefficients of $G$ up to that degree.
Consequently $p$ is nondecreasing on $[0,r]$, with $p(0)=J$.

Put $N=N_K((h,T))$. For $|z|\le1/2$,

$$
 |w(z)|\le\frac{2a}{\pi}\log3<3T/4 .
$$

Here one can use $\log3<9/8$ from the first five terms of
$\exp(9/8)$ and $\pi>3$.
All $2+2N$ denominators before cubing in $E(w(z))$ have modulus
at least $T/4$. The coefficient of order $j$ has modulus at most
$128(1+N)T^{-3}2^j$ by Cauchy's estimate. Summing these bounds,
for $0\le y\le r$ we have

$$
 |e(y)|\le X,\qquad X=128(1+N)T^{-3}4^m .
 \tag{11}
$$

By (10), (11) and $B(r)=0$ we conclude

$$
 0\le J=p(0)\le p(y)\le p(r)\le X+\eta=Y.
$$

Using (10) again gives $|B(y)|\le2Y$. Since $b-w(y)$ traverses
$[c,b]$, we have proved

$$
 J\le Y,\qquad |H(x)|\le 2Y\quad(c\le x\le b).
 \tag{12}
$$

## 5. Recovering the discriminant

Equation (8) already controls the degree. To control $W$ we need the
size of the logarithmic derivative itself. We claim

$$
 F(b)\ge\tfrac12\log D-64J-X,\qquad F'(b)\le40J+X .
 \tag{13}
$$

To see this, recall that $2P_0\le8P_2$ and $2P_1\le4P_2$ because
$\log 2>1/2$. For $|\gamma|\le h$ we have $|b-\rho|\le2$ and hence

$$
 |b-\rho|^{-1}\le8\Re (b-\rho)^{-3},\qquad
 |b-\rho|^{-2}\le4\Re (b-\rho)^{-3}
$$

by the phase estimate of §3. The other removed zeros cost at most
$2N/T$ and $2N/T^2$ respectively, both bounded by $X$.
In $F(b)$ the two pole terms are positive and the gamma contribution
is at least $-3n$. In $F'(b)$ the pole terms are negative and
$g'(b+\mu_j)\le\sum_{k\ge0}(1+2k)^{-2}<2$.
Consequently

$$
\begin{aligned}
 F(b)&\ge\tfrac12\log D-3n-8P_2-8R_3-X,\\
 F'(b)&\le2n+4P_2+4R_3+X .
\end{aligned}
$$

This implies (13) by (8). Now $F(c)=0$ and $F''=-2H$ give the exact
integral identity

$$
 F(b)=(b-c)F'(b)+2\int_c^b(x-c)H(x)\,dx .
$$

Using (12), (13) and $0<b-c\le1$ yields
$\tfrac12\log D\le104J+2X+2Y\le108Y$.
Together with $n\le16J$ this gives $W\le232Y$.
Since $256\cdot72T^{24}<1/2$, we can absorb the term $232\eta$
to obtain $W\le512X$. This is (1).

## 6. Scales and distinct ordinates

The identity

$$
 \frac{1}{1-r}=
 \frac12\left(1+\exp\left(\frac{\pi}{4T}
                   +\frac{3\pi}{4(1-T)}\right)\right)
$$

shows that $m\asymp e^{\pi/(4T)}\log(1/T)$ throughout the stated range.
In particular an absolute $C>0$ suffices for

$$
 1+N_K((h,T))\ge
 W\exp\left(-C e^{\pi/(4T)}\log(1/T)\right).
 \tag{14}
$$

Take $T=A/\log\log W$ and put $\theta=\pi/(4A)<1$.
Then $m\asymp_A(\log W)^\theta\log\log\log W=o(\log W)$.
For any fixed $q>\theta$, $h>(\log W)^{-q}$ eventually.
This proves (2) after subtracting one. A more precise endpoint for
a lower bound of $W^{1-o(1)}$ is obtained by putting $v=\log\log W$
and taking

$$
 T=\frac{\pi/4}{v-\log\log v-\omega(v)}
 \qquad\bigl(\omega(v)\to\infty,\quad\omega(v)=o(v)\bigr).
$$

Indeed the exponent lost in (14) is then $O(e^{-\omega(v)}\log W)$.

For the distinct-ordinate assertion start at $T_0=\min(T,1/4)$ and
let $T_{j+1}=h(T_j)$. Each of the first $k$ intervals
$(T_{j+1},T_j)$ contains $\gg_{T,k} W$ zeros for all sufficiently large
$W$. The intervals are disjoint, and $k$ was arbitrary.

One can record a quantitative version. Let $\log^* x$ be the least
nonnegative number of iterations of the natural logarithm needed to
reach a number at most one. Then

$$
 \#\{\gamma\in(0,T):\zeta_K(\beta+i\gamma)=0
       \text{ for some }0<\beta<1\}
 \ \ge\ \log^* W-O_T(1).
 \tag{15}
$$

Indeed, put $u_j=1/T_j$ and $m_j=m(T_j)$. We have
$u_{j+1}=(2m_j+2)u_j$ and
$\log(65536\,u_j^3 4^{m_j})<2u_{j+1}$ by $u_j\ge4$ and $m_j\ge1$.
Also $\log u_{j+1}=O(u_j)$ by the formula for $m$.
Choose an absolute $C>2$ large enough that $C u_{j+1}\le e^{C u_j}$
for every $j$. If $W\ge\exp^{\circ(k+1)}(C u_0)$, where the superscript
denotes iteration, then $W\ge\exp(Cu_k)$. Hence (1) forces at least
one zero in each of the first $k$ disjoint intervals. Taking
$k=\log^* W-\log^*(Cu_0)-2$ whenever positive proves (15).

## 7. Comparison

* [Odlyzko, p. 132](https://doi.org/10.5802/jtnb.22) reports an
  unconditional $0.54+o(1)$ first-height bound and an $O(1/\log n)$
  bound under GRH. [Trudgian and Zuniga Alterman, Theorems 1.1–1.2
  and §7](https://arxiv.org/abs/2610.16010v2) discuss the status of the
  announcements and prove $N_K([0,0.58])\gg n$ unconditionally for
  large $n$. The interval in (1) excludes the real axis and can shrink.
* [Zhao, Theorem 1, Remark 2, Theorem 2 and Example 3](https://arxiv.org/pdf/2511.13898v2#page=4)
  gives unconditional gap bounds. The first theorem has the factor
  $\pi/4$ for Ramanujan parameters and requires a large ratio of
  $\log\log$ of the analytic conductor to $\log(n+2)$. Example 3
  gives an upper bound $(\pi/2+o(1))/\log\log\log(D^{1/n})$
  on the least absolute height for growing root discriminant.
  Neither large-parameter condition follows from growing degree
  with bounded root discriminant. Here positivity at the real point
  $b$ is essential. We make no assertion about intervals around
  arbitrary ordinates.
* [Kala, Theorems 1.1–1.2](https://arxiv.org/abs/2401.10936v1)
  studies the first **positive critical-line** ordinate under GRH.
  Our zeros can lie anywhere in the open critical strip. The
  [companion paper](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/LowDedekindZeros.md) assumes ERH and reaches
  the smaller scale $1/\log W$ uniformly in the centre of the interval.
  The present proof uses neither ERH nor any recent general
  automorphy or zero-location assertion.

See the [verification record](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/StripZerosVerification.md) for the
scope of the Lean proofs, independent checks and literature search.
