# Separated zeros in short intervals, uniformly in the degree

Let $m$ be the degree of an $L$-function, $C(t)$ its analytic conductor
at a real height $t$, and $X=\log C(t)/m$. We prove an unconditional
lower bound for the number of **distinct complex zeros**. For each
fixed $T>0$, as $X$ grows, the bound is
$\gg_T\log X$ in $0<|\gamma-t|<T$, uniformly in the degree. We can
require pairwise distances greater than $X^{-1/128}$. For the
Riemann zeta function this gives $\gg_T\log\log |t|$ in every such
interval at sufficiently large height.

The estimate survives in shrinking intervals. With local roots bounded
by $p^\vartheta$, put $A=\pi(1+2\vartheta)/4$. We get a zero within
$(A+o(1))/\log\log X$ of every centre as $X\to\infty$. This halves
the leading constant of [Zhao, Theorem 2](https://arxiv.org/pdf/2511.13898v2#page=5)
under its growth hypothesis $C(t)^{1/m}\to\infty$. The proof bounds
the total multiplicity left after deleting prescribed small disks
and excluding a band around the central height.

## 1. Setting and statements

Assume the absolutely convergent Euler product

$$
 L(s)=\prod_p\prod_{j=1}^m(1-\alpha_j(p)p^{-s})^{-1}
 \quad(\Re s>1),\qquad
 |\alpha_j(p)|\le p^\vartheta,\qquad 0\le\vartheta\le1.
$$

Write $\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)$. Suppose

$$
 \Xi(s)=[s(s-1)]^r N^{s/2}L(s)
 \prod_{j=1}^m\Gamma_{\mathbb R}(s+\mu_j)
$$

is entire of order one, with $\Xi(s)=\epsilon\overline{\Xi(1-\bar s)}$
and $|\epsilon|=1$. Here $m\ge1$, $N\ge1$, $\Re\mu_j>-1$ and
$0\le r\le m$ is the common pole order at $0,1$ of the completion
before multiplication by $[s(s-1)]^r$, taking $r=0$ if regular.
We count precisely the zeros $\rho=\beta+i\gamma$ of $\Xi$. They lie
in $0\le\beta\le1$ by the Euler product and reflection. Both boundary
lines are included. No conjugation invariance of the zeros is required.
These hypotheses cover the setting of [Zhao, §1.2](https://arxiv.org/pdf/2511.13898v2#page=3).

All logarithms are natural. Define

$$
 C(t)=N\prod_{j=1}^m(3+|\mu_j+it|),\qquad
 W=\log C(t),\qquad X=W/m,\qquad U=\frac{\pi}{4},\quad A=(1+2\vartheta)U .
$$

Let $D_t(T)$ denote the maximum size of a set of zeros with
$0<|\gamma-t|<T$ and pairwise Euclidean distances greater than
$X^{-1/128}$. The separation is in the complex plane. Two points
can have the same ordinate. For any subset $E$ of the plane, let

$$
 M_t(h,T;E)=
 \sum_{\substack{\Xi(\rho)=0,\ \rho\notin E\\h<|\gamma-t|<T}}
 \operatorname{ord}_\rho\Xi
$$

where each point enters the sum once.

**Theorem 1.** For $0<T\le1/4$,

$$
 D_t(T)\ \ge\ 2^{-17} e^{-A/T}\log X
 \qquad\text{if}\qquad
 e^{-A/T}\log X\ge 2^{17}\log(1/T).
 \tag{1}
$$

In particular, write $v=\log\log X$. Uniformly in $m,t,\vartheta$, as
$X\to\infty$ there is a zero with

$$
 0<|\gamma-t|<\frac{A}{v-\log\log v-13} .
 \tag{2}
$$

For any fixed $\delta>0$ take
$T=(1+\delta)A/v$. Then

$$
 D_t(T)\gg(\log X)^{\delta/(1+\delta)} .
 \tag{3}
$$

For each fixed $\varepsilon>0$, even after deleting any
$o((\log X)^{\delta/(1+\delta)})$ disks of radius $X^{-\varepsilon}$
centred in $|\Im s-t|<T$, the total multiplicity in
$0<|\gamma-t|<T$ is at least $mX^{1-o(1)}$.
Without deletions the same multiplicity bound holds in

$$
 (\log X)^{-q}<|\gamma-t|<T
 \quad\text{for each fixed } q>1/(1+\delta).
 \tag{4}
$$

**Theorem 2.** Let $0<T\le1/4$ and let $d$ be a nonnegative integer. Set

$$
 \begin{aligned}
 B&=128(d+\log(1/T)),&
 b_0&=\frac{T}{B}\exp(-U/T-64-32d),\\
 R&=\exp(256 B e^{A/T}),&
 S&=\exp(3 B e^{U/T}),\\
 h&=2^{-512d}b_0,& \tau&=T/S.
 \end{aligned}
$$

If $E$ is the union of at most $d$ closed disks of radius $\tau$
centred anywhere in $|\Im s-t|<T$, then

$$
 \boxed{\displaystyle W\le mR+S M_t(h,T;E).}
 \tag{5}
$$

The different exponents in $R$ and $S$ come from the right edge of
the contour and the edge of the critical strip, respectively. The
constants favour a uniform proof. The thresholds for (1) and (2)
are very large.

The reason for allowing arbitrary deletions is that a pole of the
logarithmic derivative is simple even at a multiple zero. A factor
vanishing at a disk centre makes the test function small throughout
the disk. The cost per factor in a logarithmic integral on the
critical line is bounded absolutely. For disks very close to the
central height a separate choice of scale controls the sign instead.

### Proof of Theorem 1 from Theorem 2

Put $Y=e^{-A/T}\log X$ and $L_0=\log(1/T)$. If $Y\ge 2^{17}L_0$,
take $d=\lfloor 2^{-17}Y\rfloor$. Then
$\log R=2^{15}(d+L_0)e^{A/T}\le(\log X)/2$. Since $X>4$,
(5) gives $M_t(h,T;E)\ge W/(2S)>0$ for every such $E$. Moreover,

$$
 \log(1/\tau)=L_0+\log S
 \le (2^{-17}+3/512)\log X < (\log X)/128 .
$$

Start with no disks and add one centred at each newly found zero.
Even after $d$ steps a further zero remains. These $d+1$ zeros are
pairwise more than $\tau$ apart, proving (1).

For $T=A/(v-\log\log v-13)$ we have $Y=e^{13}\log v$ and
$L_0=\log v+O(1)$. As $e^{13}>2^{17}$, this proves (2).
For $T=(1+\delta)A/v$ we get
$Y=(\log X)^{\delta/(1+\delta)}$, giving (3). Now $d=o(Y)$ implies
$\log R=o(\log X)$ and $\log(1/\tau)=o(\log X)$. Thus
$\tau>X^{-\varepsilon}$ eventually, giving the multiplicity assertion
by (5). With $d=0$,

$$
 \log(1/h)=U/T+O(\log v)\le v/(1+\delta)+O(\log v).
$$

Thus $h>(\log X)^{-q}$ eventually and (4) follows.

## 2. Bounds for the completed logarithmic derivative

Use coordinates $c_t=1/2+it$, $z=x+iy$, and set

$$
 F(z)=\frac{\Xi'}{\Xi}(c_t+z),\qquad
 D=1/2+\vartheta+T,\qquad z_\rho=\rho-c_t .
$$

Reflection gives $F(-\bar z)=-\overline{F(z)}$. For $|y|\le T$,

$$
 |F(D+iy)-W/2|\le 10m/T^2,\qquad
 |F(-D+iy)+W/2|\le 10m/T^2,\qquad
 |F(5/2)|\le11W .
 \tag{6}
$$

Indeed take $s=\sigma+i(t+y)$ with $(\sigma,\eta)$ equal to
$(1+\vartheta+T,T)$ or $(3,1)$. Then

$$
 \left|\frac{L'}{L}(s)\right|
 \le m\sum_{n\ge2}(\log n)n^{-1-\eta}
 \le m\int_1^\infty\log(2u)u^{-1-\eta}\,du\le2m/\eta^2.
$$

The pole factors cost at most $2m/\eta$. For $\Re w>0$ the
digamma function satisfies $|\psi(w)-\log w|\le1/\Re w$. In the
limit formula $\psi(w)=\lim_{n\to\infty}(\log n-\sum_{k=0}^{n-1}(w+k)^{-1})$,
replace the sum by the integral from $0$ to $n$. The error is at most
$\int_0^\infty|w+u|^{-2}du\le1/\Re w$. For $u_j=|\mu_j+it|$ we have

$$
 \eta/64\le \frac{|s+\mu_j|}{2\pi(3+u_j)}\le1,
$$

since $|s+\mu_j|\ge\eta$, $|s-it|\le 13/4$ and
$3+u_j\le 7+|s+\mu_j|$. Using the principal logarithm gives

$$
 \left|\frac{\Gamma_{\mathbb R}'}{\Gamma_{\mathbb R}}(s+\mu_j)
    -\frac12\log(3+u_j)\right|
 \le \eta^{-1}+\tfrac12(\log(64/\eta)+\pi/2)\le6/\eta .
$$

This proves (6) since $W\ge m\log3>m$.

**Choice of the horizontal edges.** We can take $T(1-T)\le a<T$
with no pole on $y=\pm a$ and

$$
 \int_{-D}^D (|F(x+ia)|+|F(x-ia)|)\,dx\le 20000 W/T^2 .
 \tag{7}
$$

Here is a proof allowing arbitrary multiplicities. By Hadamard
factorization, away from the zeros,

$$
 \Re F(z)=\sum_\rho\Re\frac1{z-z_\rho},\qquad
 F(z)-F(5/2)=
 \sum_\rho\left(\frac1{z-z_\rho}-\frac1{5/2-z_\rho}\right)
 \tag{8}
$$

with multiplicity. The series converge absolutely locally off their
poles since the real parts of the zeros are bounded and the order is
one. A possible zero at the origin of the original variable is handled
by a separate power of $s$. In the first identity the real constant
left by factorization is zero by evaluating on $x=0$ at a regular
point and pairing by $z_\rho\mapsto-\bar z_\rho$.

At $z=5/2$, each real part in (8) is at least
$2/(9(1+(\gamma-t)^2))$, so

$$
 \sum_\rho(1+(\gamma-t)^2)^{-1}\le 50W .
$$

On $|x|\le D$, $|y|\le T$, each difference in (8) for
$|\gamma-t|>1$ has modulus at most $14/(1+(\gamma-t)^2)$.
Indeed $|z-5/2|\le5$ and the denominators have moduli at least
$3|\gamma-t|/4$ and $|\gamma-t|$. There are at most $100W$ remaining
terms. For each, the subtracted fraction has modulus at most $1/2$
and the integral of $|z-z_\rho|^{-1}$ over the rectangle is at most
$10\pi$ by enclosing it in a disk of radius five about $z_\rho$.
The area is at most two. Thus the area integral of $|F|$ is less than
$10000 W$. Averaging over $a$ in a range of length $T^2$ proves
(7), with room to avoid the finitely many exceptional heights.

## 3. Removing disks without losing the sign near the centre

Write the disk centres as $c_t+\alpha_j$ and put
$v_j=|\Im\alpha_j|$. Choose

$$
 b=b_0 2^{-i},\qquad 0\le i\le512d,\qquad
 \sum_{v_j>b/2}\frac{b}{v_j}\le\frac1{128}.
 \tag{9}
$$

Such a choice exists. For each $v_j$ its contribution summed over
all the candidate scales is at most four by geometric decay from
a first contribution of size less than two. The sum over all scales
is at most $4d$, strictly less than $(512d+1)/128$. This argument also
covers $d=0$, repeated distances and $v_j=0$. Now $h\le b\le b_0$
and $\tau<h/2$. Indeed, with $u=U/T\ge\pi$,

$$
 \log(2T/h)=\log(2B)+u+64+(32+512\log2)d
 \le 6B+u<3B e^u=\log S .
$$

For each $v_j>b/2$ use the factor

$$
 f_j(z)=\frac{z-\alpha_j}{z-\alpha_j+4iT},\qquad
 f_j^*(z)=\overline{f_j(\bar z)} .
$$

Define

$$
 P(z)=\prod_{v_j>b/2} f_j(z) f_j(-z) f_j^*(z) f_j^*(-z).
$$

It is holomorphic on a neighbourhood of $|\Im z|\le T$ and
$|P|\le1$ there. For $f_j$ this follows by comparing squared moduli
since $\Im(z-\alpha_j)\ge-2T$. Each product of four factors is
nonnegative on both axes, by pairing conjugates. In particular
$P(x)>0$ for real $x$.

With $\lambda=\pi/(2a)$ take the even test function

$$
 K(z)=-(z^2+4b^2)P(z)\exp(B\cosh(\lambda z)).
 \tag{10}
$$

It vanishes at each included centre in translated coordinates. We claim

$$
 \Re K(x+iy)\le0\qquad (|x|\le1/2,\ |y|\le b).
 \tag{11}
$$

To see this, continue the argument of $P$ from zero argument at $x$
along the vertical segment to $x+iy$. For every included point,
$b/v_j\le1/128$. Each of the four factors has change in argument at most

$$
 b\left(\frac1{v_j-b}+\frac1{2T}\right)\le 3b/v_j ,
$$

by integrating its logarithmic derivative. Thus the change for $P$
is at most $12/128$. We also have

$$
 \lambda\le3/T,\qquad
 \cosh(\lambda/2)\le3 e^{U/T},\qquad
 \cosh(\lambda D)\le256 e^{A/T}.
 \tag{12}
$$

Indeed $\lambda/2\le U/T+U/(1-T)$ and
$\lambda D\le A/T+(A+\pi/2)/(1-T)$, with the added terms at most
$\pi/3$ and $5\pi/3$ respectively. Hence the phase from the exponential
has absolute value at most

$$
 B|\sinh(\lambda x)\sin(\lambda y)|
 \le 9B e^{U/T} b/T\le 9 e^{-64}<1/8 .
$$

The combined phase of $P$ and the exponential is at
most $1/2$ in absolute value. Now $x^2-y^2+4b^2\ge |2xy|$.
Rotating $z^2+4b^2$ by this phase leaves nonnegative real part,
since $\cos u\ge1/2\ge|\sin u|$ for $|u|\le1/2$. The leading minus
sign proves (11).

## 4. A lower bound on the critical line

On the imaginary axis in the $z$ coordinates,

$$
 K(iy)=(y^2-4b^2)P(iy)\exp(B\cos(\lambda y)).
$$

We need a lower bound which allows zeros of $P$ on the segment. Take
$J=[T/4,T/3]$, use normalized length measure there and let
$\mathbb E_J$ denote its average. Each individual factor $f$ of $P$
satisfies, for some $v$ with $|v|<T$,

$$
 |f(iy)|\ge\frac{|y-v|}{|y-v|+4T}\ge\frac{|y-v|}{6T}.
$$

Indeed, by the triangle inequality the denominator has modulus at most
the modulus of the numerator plus $4T$. Hence the proportion of $J$
with $-\log|f(iy)|>u$ is at most $\min(1,144e^{-u})$ for $u\ge0$.
Integrating gives $\mathbb E_J[-\log|f(iy)|]\le1+\log144<6$.
Jensen's inequality now yields

$$
 \mathbb E_J P(iy)\ge\exp(\mathbb E_J\log|P(iy)|)\ge e^{-24d}.
$$

Only an integrable logarithmic singularity occurs at a zero of a
factor on this interval. On $J$ we have $\lambda y\le2\pi/9$ and
$y^2-4b^2\ge T^2/32$ since $b\le T/16$. Thus

$$
 \int_J K(iy)\,dy\ge\frac{T^3}{384}\exp(B/2-24d).
$$

The possible negative contribution on $|y|<2b$ has modulus at most
$16b^3 e^B$. Its ratio to the last lower bound is at most

$$
 6144(b_0/T)^3 e^{B/2+24d}
 \le 6144\,e^{-192-8d}\,T^{-64}e^{-3U/T}<1/2 .
$$

For example $T^{-64}e^{-3U/T}\le (64/(3eU))^{64}< e^{160}$
by one-variable maximization. All other contributions are nonnegative.
Consequently

$$
 I=\frac{W}{2\pi}\int_{-a}^a K(iy)\,dy
 \ge\frac{WT^3}{1536\pi}\exp(B/2-24d)
 \ge\frac{WT^{-61}}{1536\pi}
 \ge 10^6 W/T^2 .
 \tag{13}
$$

## 5. The contour

Integrate $F(z)K(z)$ counterclockwise around the rectangle
$|\Re z|\le D$, $|\Im z|\le a$ and divide by $2\pi i$. By (6) and
(7) its boundary avoids poles. The residue sum is

$$
 \sum_{|\gamma-t|<a}(\operatorname{ord}_\rho\Xi)K(z_\rho).
 \tag{14}
$$

In this formula each distinct point appears once. An arbitrary
multiplicity only changes the residue of a simple pole of $F$.
By (11) all points with $|\gamma-t|\le b$ have nonpositive real
contribution. For the other points,

$$
 |z_\rho^2+4b^2|\le1/4+T^2+4b^2<1,\qquad
 |K(z_\rho)|\le\exp(B\cosh(\lambda/2))\le S .
$$

Here $|\exp(B\cosh(\lambda z))|=\exp(B\cosh(\lambda x)\cos(\lambda y))$.
If such a point lies in a deleted disk then $v_j>b-\tau\ge b/2$
for its centre. Hence $P$ includes $f_j$, with

$$
 |f_j(z_\rho)|\le \frac{\tau}{2T}=\frac1{2S}.
$$

All other factors in $P$ have modulus at most one. Thus
$|K(z_\rho)|\le1/2$ on the deleted disks outside the central band,
at zeros in the rectangle. By (8) and the bound following it there are at
most $100W$ zeros in the rectangle with multiplicity. Since $h\le b$
and $a<T$, the real part of (14) is at most $50W+S M_t(h,T;E)$.

On the vertical edges $|K|\le4R$ by (12), using
$D^2+T^2+4b^2<4$. On the horizontal edges $|K|\le4$ since
$\cos(\lambda a)=0$. Split the contour into a right and a left path
at $-ia$ and $ia$. On the right subtract $W/2$ from $F$ and on
the left subtract $-W/2$. The two constant terms together contribute
exactly $I$. Indeed, by holomorphy of $K$ the right integral of $K$
equals the integral from $-ia$ to $ia$ on the imaginary axis, and
the left integral is its negative.

The vertical error is at most $100mR/T^2$ by (6) and $4a\le1$.
The horizontal error is at most $20000W/T^2$ by (7), including
the subtracted constants on length $4D\le7$ and the factor $4/(2\pi)$.
Combining this with $50W$ from the disks and taking real parts gives

$$
 10^6 W/T^2\le I\le
 100000 W/T^2+100mR/T^2+S M_t(h,T;E).
$$

This proves (5). No separation from the boundary is assumed. The
choice of $a$ uses an area integral, and (11) includes equality
at $|y|=b$.

## 6. Examples and comparisons

* For $\zeta(s)$, $X=\log(3+|t|)$. For fixed $T$ the local bound is
  $\gg_T\log\log |t|$ zeros separated by more than
  $(\log(3+|t|))^{-1/128}$ in the complex plane. For
  $T=(1+\delta)\pi/(4\log\log\log(3+|t|))$ it is
  $\gg(\log\log(3+|t|))^{\delta/(1+\delta)}$.
  [Hall and Hayman](https://doi.org/10.1515/crll.2000.075),
  Theorem 1 as reproduced in [Hayman's review](https://api.zbmath.org/v1/document/1526500),
  already give the leading constant $\pi/4$ for the radius. Their
  displayed distinct-zero bound for an interval of length $\ell$ is
  $\ell w(w-\pi/(2\ell))/140$ for $w=\log\log\log t$ and
  $\ell w\ge c>\pi/2$. At the shrinking scale above this grows
  linearly in $w$, and at fixed length quadratically. The estimates
  here increase both lower bounds. [Wang, Theorem 1.2](https://arxiv.org/abs/2609.07918v2)
  gives a positive proportion of distinct zeros over intervals of
  length $t^\eta$ for fixed $0<\eta<1$. Our estimates concern much
  shorter intervals and give no positive proportion.
* For any primitive Dirichlet character of conductor $q>1$ take
  $\vartheta=0$ and $X=\log(q(3+|\mu+it|))$, with $\mu=0$ or $1$.
  At $t=0$ this gives $\gg_T\log\log q$ distinct nonreal zeros of
  absolute height below any fixed $T>0$ as $q\to\infty$, with no
  parity or reality condition. For complex characters the bound
  concerns both signs together. At any fixed $T$ one may also apply
  (1) in a smaller interval lying strictly on one side of the centre.
* [Zhao](https://arxiv.org/pdf/2511.13898v2#page=4), in Theorems 1–2 and Remark 2,
  proves the leading constant $A$ under a large
  $\log\log C(t)/\log(m+2)$ condition, discusses extending counts
  from Hall and Hayman, and proves the constant $2A$ with an
  $O(v^{-2})$ error when $C(t)^{1/m}$ is large. We use only the latter
  growth condition to obtain $A$ in (2), with a different secondary
  term, and obtain (5) under arbitrary deletions. No conjecture on
  zero locations or estimates on individual multiplicities enter.
* For a number field of degree $m$ and absolute discriminant $\Delta$
  the Dedekind zeta function has $\vartheta=0$ and
  $X=\log(\Delta^{1/m})+\log(3+|t|)+O(1)$. Thus for growing root
  discriminant at $t=0$ there are $\gg_T\log\log(\Delta^{1/m})$
  distinct points with $0<\gamma<T$, by conjugation. The
  [earlier estimate at zero](StripZeros.md) handles bounded root
  discriminant as well via positivity. Its large parameter is
  $m+\log\Delta$, and it gives a lower bound for distinct **ordinates**
  by iteration. Here (1) counts separated points and applies at any centre
  where $X$ is sufficiently large. At a bounded centre and bounded
  root discriminant (1) need not give any information.

See the [verification record](UniformGapsVerification.md) for the scope
of the finite checks and the literature search.
