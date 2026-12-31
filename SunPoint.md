# The generalized Sun inequality from 3078, with a sharp cubic bound

## 1. Result

Write $\Omega(m)$ for the number of prime factors counted with multiplicity,
with $\Omega(1)=0$. For real $a\ge2$ put

$$
 W_a(x)=\sum_{1\le m\le x}(-a)^{\Omega(m)},\qquad
 q=\log_2 a,\qquad z=1/a,\qquad F(a,x)=|W_a(x)|/x^q.
$$

**Theorem.** For every real $a\ge2$ and every real $x\ge3078$,

$$
 F(a,x)\le R(z)=1-2z+7z^2-\frac{9458}{1565}z^3<1.                 \tag{1}
$$

Equality in the first inequality occurs exactly at $(a,x)=(2,3130)$.
The common starting point $3078$ is the least possible even for the strict
inequality $F<1$. For $a\ge3$ the proof gives the stronger estimate

$$
 F(a,x)<R_7(z)=1-2z+7z^2-7z^3 .
$$

**Sharp constants.** For any fixed real $b>-2$, on the domain of (1),

$$
 \inf_{a,x}(a+b)(1-F(a,x))
   =\min\left\{\frac{17(2+b)}{3130},\,2\right\}.                \tag{2}
$$

For $b\le b_*=6226/17$ the infimum is attained only at $(2,3130)$.
For $b>b_*$ it is not attained. In particular the best constant in
$F\le1-C/(a+1)$ is $51/3130$.

To prove this, set $c=9458/1565$ and $D(z)=2-7z+cz^2$. Then
$D'\le-7+c<0$ on $[0,1/2]$, so $D\ge D(1/2)=17/1565>0$.
By (1) the quantity on the left is bounded below by $(1+bz)D(z)$.
At $b=-2$ this lower bound is zero at $z=1/2$ and positive to the left.
At $b=b_*$ use

$$
 (1+b_*z)D(z)-2=z(1/2-z)(4b_*-14-b_*cz).
$$

The last factor is strictly positive on the whole interval.
Interpolate linearly in $b$ between these endpoints, then use strict
increase in $b$ at every $z>0$. Equality at $(2,3130)$ in (1) gives the
first branch of (2). For the second branch let $a\to\infty$ at $x=4096$.
The counts there for $\Omega=12,11,10,9$ are $1,2,7,15$, giving
$F(a,4096)=1-2z+7z^2-15z^3+O(z^4)$ as $z\downarrow0$.

The cubic is sharp in a successive sense. By this expansion, any
polynomial upper bound with constant term 1 must have linear coefficient
at least $-2$ and, given $-2$, quadratic coefficient at least $7$.
In a cubic with those coefficients, $F(2,3130)=3113/3130$ forces the
coefficient of $z^3$ to be at least $-9458/1565$.
This does not identify the best majorant for each fixed $a$.
Finally $W_2(3077)=-3109$, so $F(2,x)>1$ throughout $[3077,3078)$.
These finite evaluations are included in §2.

### Relation to the question

Johnston, Leong and Tudzi (JLT), [arXiv:2408.04143v3](https://arxiv.org/abs/2408.04143v3),
Conjecture 1.4, ask for $F<1$ for each real $a\ge2$ and all sufficiently
large $x\ge x_0(a)$. This follows with one threshold in (1).
For the original $a=2$ question see [Sun, Conjecture 1.1](https://arxiv.org/abs/1204.6689v13).
JLT Theorem 1.6 treats $a=3$. Sihan Chen's preprints give the pointwise
$a=2$ inequality from 3078 ([C2](https://doi.org/10.5281/zenodo.23575284),
Theorem 1.1) and a bound for $\limsup_{x\to\infty}F(a,x)$ together with
an effective threshold depending on $a$ for $a\ge3$
([C3](https://doi.org/10.5281/zenodo.23575496), Theorem 1.1 and Corollary 3.4).
The first two corrections $-2z+7z^2$ already occur in the large-$a$
expansion for that limsup in C3, Theorem 5.3. We make no claim to determine
the exact limsup at $a=2$.

The main difficulty is the interval $2<a<3$. A comparison with $W_2$
gives a finite weighted sum with a last term carrying substantial mass.
We keep that term, control the errors in continuing the $W_2$ recurrence,
and exploit alternating signs across consecutive dyadic intervals of primes.
Sections 4–8 prove (1) for $2\le a\le3$, $x\ge2^{29}$ by this method.
There are two other estimates, a finite polynomial test in §2 and an
odd-part expansion for $a\ge3$ in §3. Either of these two can be checked
independently of §§4–8.

### Inputs and reproducibility

The external estimates used in §§4–8 are JLT Proposition A.3 (A.10)
and Lemma A.5, C2 Lemmas 4.2, 4.3 and 5.3, and the reported extrema in
[Mossinghoff and Trudgian (MT), arXiv:2007.14537v2](https://arxiv.org/abs/2007.14537v2),
§5, pp. 14–15. We state the needed ranges below. In particular, we take
the cited MT computation as an input. The programs here do not repeat
their search to $2.5\cdot10^{14}$. The argument uses no hypothesis on
zeros of $L$-functions.

Run `node SunPointChecks.cjs` from this directory with Node.js 22 and
a 64-bit GNU C++17 compiler supporting `__int128` and the GCC bit-count
builtins. Set `CXX` to the compiler executable if needed. Allow more than
1 GiB of free memory. [The driver](SunPointChecks.cjs) builds and runs
the checks in a fresh temporary directory. It keeps assertions enabled,
regenerates the data and checks exit status and numerical results.
All numerical tests use integer arithmetic, including directed bounds
for roots and logarithms. Decimal bounds denote rationals. The scope
of the separate [Lean companion](SunPoint.lean) is given in §9.

## 2. All parameters below the first large block

Here $3078\le x<P=2^{29}$. We prove the slightly stronger estimate

$$
 F(a,x)\le R_f(z)=R_7(z)+\frac{1497}{1565}(6z-2)z^3.
$$

Indeed $R_f\le R$ for $z\le1/2$ and $R_f\le R_7$ for $z\le1/3$.
It suffices to work at integers $v=\lfloor x\rfloor$. At other points
the numerator is unchanged and the denominator increases strictly.
Write $H_k(v)=\#\{m\le v:\Omega(m)=k\}$ for positive integer $m$.
On $2^n\le v<2^{n+1}$ put $y=v/2^n$. Since $2^{\Omega(m)}\le m$,

$$
 \frac{(-1)^n W_a(v)}{a^n}=\sum_{j=0}^n(-1)^jH_{n-j}(v)z^j,
 \qquad \frac{v^q}{a^n}=y^q .                                \tag{3}
$$

For an integer interval $[L,H]$ in this block set $y_0=L/2^n$.
Substitute $z=B/A$ with $A=4(1+u)$, $0\le u\le\infty$.
The endpoint $\infty$ means the limit.

| Range | $B$ | $T$ | $s$ |
|---|---|---|---|
| $0<z\le1/4$ | $u$ | $L^2$ | $0$ |
| $1/4\le z\le1/2$ | $1+2u$ | $2^nL$ | $\lfloor16(y_0-1)\rfloor$ |

Let $D_0=1-(s/16)(1-2z)$. In both rows $y^{-q}\le D_0\,4^n/T$.
For the first this is $q\ge2$. For the second use

$$
 y_0^{1-q}=(2z)^{\log_2 y_0}
 \le1-(1-2z)\log_2 y_0\le D_0 .
$$

Here the graph of the exponential lies below its chord on $[0,1]$
and $\log_2 y_0\ge y_0-1$ by concavity.

For each sign $\epsilon=\pm1$, multiply the right side of (3) by
$\epsilon A^n$ and bound it coefficient by coefficient from above by
$U$. Use the counts at $H$ for positive signs and those at $L$ for
negative signs, since $A^{n-j}B^j$ has nonnegative coefficients.
Check the coefficientwise inequality

$$
 1565\,(16 A^4 D_0)\,U
 \ \preceq\ 16T(1+u)^n\,[1565 A^4 R_f(B/A)].                  \tag{4}
$$

The multiplier preserves the enclosure since $16AD_0=64-2s+64u$.
Division gives the desired estimate. The check requires a strict
leading comparison at degree $n+4$, and also strictness at degree
zero in the second row. The first condition gives strictness for
$u>0$ and at infinity. The sole permitted leading tie is in the second
row on the singleton $3130$. The constant comparison there is strict,
so the tie can matter only at $a=2$. There is no need for strictness
at $z=0$.

[SunFinite.cpp](SunFinite.cpp) enumerates odd products in nonincreasing
prime order, starting at 1, checks for duplicates and missing entries,
and restores the powers of two by counting trailing zero bits.
It records prefixes every 4096 integers. It bisects an interval if (4)
fails, aborting on any unresolved singleton. The 1415 accepted intervals
cover all 536867834 integers, with two singletons and one leading tie.
In particular $W_2(3078)=-3045$ and $W_2(3130)=-3113$.

For the integer sizes, the scan checks $\sum_{m<P}2^{\Omega(m)}<2^{40}$.
For $k=n-j$ each coefficient of $A^kB^j$ is at most
$4^k2^j\binom ni\le2^{2n+k}$ at degree $i$. Hence partial sums for $U$
are below $2^{96}$ in absolute value. The additional multiplier has
coefficient sum at most $1565\cdot16\cdot8^4<2^{27}$. The other side is
bounded in absolute coefficient sum by
$2^{58+28+4}8^4(1565+3130+10955+13949+8982)<2^{118}$.
Signed 128-bit arithmetic suffices throughout.

## 3. Large parameters and large arguments

Let $a\ge3$, $x\ge P$, $x=2^{n+t}$, $0\le t<1$, $y=2^t$.
We use the odd-part expansion underlying C3, Lemma 2.1, and its
reference exponent $\rho=19/12$ from §3.1. We need a finite error
bound for every $x$ and a polynomial target. Put $M=2^{20}$ and,
for odd $m\le x$, write

$$
 K_m=\lfloor\log_2(x/m)\rfloor,\quad
 d_m=n-K_m-\Omega(m)=\lceil\log_2 m-t\rceil-\Omega(m).
$$

We have $d_m\ge0$ since $d_m+t\ge\log_2 m-\Omega(m)\ge0$.
Use $\sum_{j=0}^K(-a)^j=(1+a(-a)^K)/(1+a)$.
The part of $(-1)^n(1+z)W_a(x)/x^q$ from odd parts $m<M$ is exactly

$$
 a^{-t}P_y(z)+(-1)^n z x^{-q}\sum_{\substack{m<M\\m\ {\rm odd}}}(-a)^{\Omega(m)},
 \qquad P_y(z)=\sum_{\substack{m<M\\m\ {\rm odd}}}(-z)^{d_m}.    \tag{5}
$$

Here $\Omega(m)\le12$ since $3^{13}>M$. Hence the modulus of the second
term is at most $z(3z)^{17}\cdot44885110/3^{29}<10^{-6}z(3z)^{17}$,
using the sum of $3^{\Omega(m)}$ over those odd parts.

For $m\ge M$ keep the whole finite geometric sum together. Its modulus
is at most $a^{K_m}$. After including $a^{\Omega(m)}$ and dividing by
$x^q$, each contribution is at most $a^{-d_m-t}$. Since $3^{12}>2^{19}$
and $m\ge3^{\Omega(m)}$,

$$
 d_m+t\ge \log_2 m-\Omega(m)>\tfrac7{19}\log_2 m>7,\qquad
 a^{-d_m-t}\le(3z)^7 b_m,\quad b_m=(2^{\Omega(m)}/m)^\rho .
$$

Thus the tail in the normalization of (5) costs at most
$(1+z)(3z)^7/25$ by the following calculation.

### A positive tail

[SunLarge.cjs](SunLarge.cjs) counts prime-power incidences at odd
arguments. With $Q=10^{14}$ it finds $r_m=\lfloor Qb_m\rfloor$
for each odd $m<M$ and verifies

$$
 r_m^{12}m^{19}\le Q^{12}2^{19\Omega(m)}<(r_m+1)^{12}m^{19}.
$$

Starting at $V=Q$, update $V\gets\lceil VQ/(Q-r_p-1)\rceil$ at each
odd prime below $M$. This bounds the finite Euler product for $b_m$
by $458611405174725/Q$. For larger primes use the disjoint intervals
of length two ending at odd integers. Then

$$
 \sum_{p>M} b_p\le\frac32\int_{M-1}^\infty v^{-\rho}\,dv
 =\frac{18}{7}(M-1)^{-7/12}<10^{-3}.
$$

For every finite product $\prod(1-b_p)\ge1-\sum b_p$.
Expanding the increasing products of reciprocals now bounds the whole
sum over odd integers by $459070475650376/Q$. Subtracting
$\sum_{m<M,\ m\ {\rm odd}}r_m/Q=455124559934107/Q$ leaves
$3945915716269/Q<1/25$.

### All phases

Use $D=4096$ cells $1+k/D\le y<1+(k+1)/D$. For odd $m>1$ put
$e=\lfloor\log_2 m\rfloor$. At $y=1$ the exponent is
$d=e+1-\Omega(m)$ and its one change at $y=m/2^e$ adds

$$
 (-z)^{d-1}-(-z)^d=(-1)^{d-1}(z^{d-1}+z^d).
$$

Include changes at the left endpoint. For an upper polynomial $U_k$
also include the positive interior changes and for a lower polynomial
$V_k$ the negative ones. Commit all changes before the next cell. This
accounts for all 524287 jumps and bounds $P_y$ throughout each cell.
Writing $q_3=\log_2 3$, the chord estimate and $t\ge y-1$ give

$$
 a^{-t}=y^{-q_3}(3z)^t\le E_k(z)=
 \frac{\left\lceil2^{32}(D/(D+k))^\rho\right\rceil}{2^{32}}
 \left(1-\frac{k}{D}(1-3z)\right).
$$

Use integer twelfth powers again, with exact equality for $k=0$.
For each $H=U_k,-V_k$ check positivity of

$$
 (1+z)R_7(z)-10^{-6}z(3z)^{17}-(1+z)(3z)^7/25-E_k(z)H(z).       \tag{6}
$$

This suffices for the absolute value by choosing the sign of $P_y$.
Multiply by $10^6 D2^{32}$, substitute $z=u/(3+3u)$ and multiply by
$(3+3u)^{20}$. All coefficients are nonnegative and the leading one
is positive in all 8192 tests. This proves strictness for $u>0$ and
in the leading comparison at $z=1/3$. All dyadic coordinates are exact
in binary64 and the polynomial operations use arbitrary precision integers.

## 4. A finite comparison at the critical parameter

For the rest of the proof assume $2\le a\le3$ and $x=2^{n+t}\ge P$.
Write $J=29$, $y=2^t$, $0\le t<1$, $r=2/a$, $\lambda=1-r$.
Define, for $0\le s<1$ and $i\ge0$,

$$
 u_i(s)=\frac{(-1)^i W_2(2^{i+s})}{2^{i+s}},\qquad
 Z_j(s)=\lambda\sum_{i=0}^{j-1}r^i u_i(s)+r^j u_j(s)
 \quad(j\ge0).                                                \tag{7}
$$

Use $Z_j=0$ for $j<0$. For an odd integer $d$ let

$$
 h_d=\lceil\log_2 d-t\rceil,\qquad s=h_d+t-\log_2 d,\qquad j=n-h_d.
$$

Then $x/d=2^{j+s}$ with $0\le s<1$. In particular $d=x$ gives $j=s=0$.
Let $g$ be multiplicative on odd integers with
$g(p^\nu)=-(a-2)(-a)^{\nu-1}$ for $\nu\ge1$. We claim

$$
 \frac{(-1)^n W_a(x)}{x^q}=
 \sum_{\substack{d\le x\\ d\ {\rm odd}}}
 g(d)d^{-q}(-1)^{h_d}r^s Z_j(s).                             \tag{8}
$$

In fact, on odd integers the local series $(1+2X)^{-1}$ for the
critical weights becomes $(1+aX)^{-1}$ on multiplying by
$(1+2X)/(1+aX)$, the series for $g$. Let $U(v)$ be the sum defining
$W_2(v)$ restricted to odd integers. After this convolution and
separation of powers of two the inner sum attached to $g(d)$ is
$\sum_{i=0}^j(-a)^{j-i}U(2^{i+s})$.
Now $U(v)=W_2(v)+2W_2(v/2)$ and
$(-1)^i U(2^{i+s})/2^{i+s}=u_i(s)-u_{i-1}(s)$ with $u_{-1}=0$.
The sum of these differences with weights $r^i$ is (7), proving (8).
The last term in (7) makes the weights sum to one even for $r=1$.

For $i<J$ set $u_i^*=u_i$, and for $i\ge J$ continue by

$$
 u_i^*=\tfrac34 u_{i-2}^*+\tfrac14 u_{i-3}^* .
$$

Use $Z_j^*$ for (7) with this substitution. The following bounds are
the input to the rest of the comparison. We prove them in §5.

$$
 |u_i|\le1.16\quad(i\ge0),\qquad
 |u_i|\le C=.9904,\quad |u_i-u_i^*|\le.090\quad(i\ge J).         \tag{9}
$$

Thus $|Z_j|,|Z_j^*|\le1.16$. The error of using $Z_j^*$ is zero
for $j<J$ and at most $.090 r^J$ otherwise. We keep $d=1$ separate
and use the true $Z_n$ there.

## 5. Critical estimates

### 5.1. Integer data and the initial bounds

[SunBlocks.cpp](SunBlocks.cpp) partitions $1\le Y<2$ into $B=8192$
equal half-open cells. For each $0\le i<J$ it stores integer extrema of

$$
 w_i(Y)=(-1)^i W_2(2^iY)=2^iY u_i(\log_2Y).
$$

Each integer $m$ in $[2^i,2^{i+1})$ is assigned to every cell intersecting
$[m/2^i,(m+1)/2^i)$. Prime-power indicators give $\Omega$.
The same scan computes

$$
 A(v)=\sum_{m\le v}(\mu*\mu)(m),\qquad
 b_i=\max_{2^i\le m<2^{i+1}}\frac{|A(m)|}{m}\quad(0\le i<J)
$$

using the local coefficients $1,-2,1,0,\ldots$ for $\mu*\mu$.
These bounds hold at real arguments by flooring. The final sums are
$W_2(P-1)=62797201$ and $A(P-1)=135741$.
[SunCubic.cpp](SunCubic.cpp) checks (9) below $J$ and, at each fixed
$s$, the two estimates

$$
 \left|\sum_{i=a_0}^{b_0}(-1)^i u_i(s)\right|\le1.58
 \quad(0\le a_0\le b_0<J),\qquad
 \operatorname{diam}\{u_{26}(s),u_{27}(s),u_{28}(s)\}\le.028.    \tag{10}
$$

It uses the appropriate extrema with a common denominator $Y$, then
the left endpoint for the absolute bound.

[SunUpper.cpp](SunUpper.cpp) continues $W_2$ through $2^{34}-1$,
giving $|W_2(m)|/m\le.9781$ from $P$ through that endpoint and final
sum $-1980476301$. Here is the sieve rule. At multiples of each positive
power of each prime $p<2^{17}$ add $64+\lfloor\log_2 p\rfloor$.
The sum of the logarithmic parts is below 34 so it stays in the low
six bits. It is below 17 exactly when one more prime factor remains.
Indeed if there is such a factor it occurs once and the other part is
below $2^{17}$. Otherwise the sum is at least
$(3/5)\log_2 m\ge17.4$, since
$\lfloor\log_2 p\rfloor\ge(3/5)\log_2 p$ for every prime
(check 2 and 3, then use $\lfloor\log_2 p\rfloor\ge2$).
This gives $\Omega(m)$ from a 16-bit counter. The bound checked after
each addition keeps the running signed sum and the comparison products
within signed 64 bits.

On the integer interval $[1.5\cdot10^{10},2.5\cdot10^{14}]$, MT §5,
the paragraph preceding Table 1 and the table give the extrema

$$
 -\frac{51364764131}{52513285735},\qquad
 \frac{102737766207}{105026571390}.
$$

Both absolute values are below $.97821$. Since $2^{34}>1.5\cdot10^{10}$
and $2^{47}<2.5\cdot10^{14}$, this supplies all indices $34\le i<47$.
The real-argument extension again follows by flooring.

### 5.2. A bound for the forcing term

With the notation of C2, equations (3)–(6), let

$$
 V(x)=W_2(x)-3W_2(x/4)+2W_2(x/8)=\sum_{d\le x}e(d) A(x/d).
$$

Indeed at 2 the multiplier is $(1-X)^2(1+2X)$, leaving the local series
$(1-X)^2$ of $\mu*\mu$. At odd primes the remaining factor is
$(1-3X^2+2X^3)^{-1}$. Thus $e$ is supported on odd integers and
$|e(p^\nu)|$ at an odd prime has series $(1-3X^2-2X^3)^{-1}$,
by replacing $X$ by $-X$. The true recurrence for $u_j$ adds
$(-1)^j V(2^{j+s})/2^{j+s}$ to the homogeneous rule.

[SunCritical.cjs](SunCritical.cjs) bounds $E=\sum_d|e(d)|/d$ by
an upper Euler product $E^+\le2.305538$. At primes above $R_0=2^{19}$
it suffices to use the factor $(1-4/R_0)^{-1}$ because
$\sum_{p>R_0}(3/p^2+2/p^3)\le4/R_0$.
For odd $1<d\le2^{46}$ supported on primes at most $R_0$, enumerate
the nonzero terms by increasing primes with exponents at least two.
Let $m_k$ be the sum of $|e(d)|/d$ rounded **down per term** to multiples
of $10^{-24}$ for $k=\lceil\log_2 d\rceil$. Set $m_0=1$ and
$\Delta=E^+-\sum_{k=0}^{46}m_k\le.000102$.

C2, Lemma 4.3 (20), gives for $v\ge1$

$$
 \frac{|A(v)|}{v}\le1.53v^{-1/4}+.33v^{-1/2}
             +2.9\cdot10^{-7}+\tfrac23\,10^{-10}(\log v+4).
$$

For $i\ge J$ use $b_i=1.53\,2^{-i/4}+.33\,2^{-i/2}$, reduced when
possible by §5.3. The last two terms above are paid separately even
where $b_i$ is reduced. Set $b_i=0$ for $i<0$.
At $x=2^{j+s}$ with $k\ge1$ the argument $x/d$ has dyadic index
$j-k$ or $j-k+1$. As $b_i\le1$, charge the whole residual $\Delta$
at 1. For $J\le j\le75$ put

$$
 \begin{aligned}
 H_j&=19.278\,2^{-j/4}+11.55\,2^{-3j/10},\\
 D_j&=\min\left(H_j,\ \Delta+b_j+
             \sum_{k=1}^{46}m_k\max(b_{j-k},b_{j-k+1})\right).
 \end{aligned}                                                 \tag{11}
$$

Use $D_j=H_j$ after 75. For $L=\log x$ we obtain $|V(x)|/x\le D_j+f(L)$,
where

$$
 f(L)=
 \begin{cases}
 6.7\cdot10^{-7}+1.54\cdot10^{-10}(L+4)&L<2800,\\
 3\cdot10^{-12}(L+3)+e^{-L/50}&2800\le L<45000,\\
 12000000 L^{-3}&L\ge45000 .
 \end{cases}                                                   \tag{12}
$$

In the first range the two omitted terms times $E^+$ fit the first
line, and C2 (21) gives the alternative $H_j+f(L)$ for $L\ge0$.
In the other ranges C2, Lemma 5.3 (24),(25), gives $f(L)$ alone.

### 5.3. Finer estimates for the convolution square

For $29\le i\le52$ [SunHybrid.cpp](SunHybrid.cpp) encloses $|A(v)|/v$
over each of 256 equal cells in the dyadic block. Use the integer endpoints
$l,w$ of each cell, inclusive. Write $M(v)=\sum_{m\le v}\mu(m)$.
The hyperbola identity gives

$$
 A(v)=2\sum_{d\le\sqrt v}\mu(d)M(v/d)-M(\sqrt v)^2.
$$

Take $D_0=\lfloor w/P\rfloor$, $T=\lfloor\sqrt w\rfloor$.
For $d\le D_0$ both $v/d$ and $\sqrt v$ are between 33 and
$10^{16}$ since $w<2l$ and $w<2^{53}$. JLT (A.10) gives
$|M(u)|\le.571\sqrt u$ there. C2, Lemma 4.2 (19), gives
$\sum_{d\le D_0}\mu(d)^2/\sqrt d\le(4/3)\sqrt{D_0}$.
Thus the small-$d$ terms with the factor two and the square term cost
at most $(8\cdot.571/3)\sqrt w\sqrt{D_0}+.327\sqrt w$.
Replace square roots by one plus their integer floors.

For $D_0<d\le T$ all indices $\lfloor v/d\rfloor$ are below $P$.
Tabulate the maxima of $|M|$ in 256 equal cells per dyadic block up
to $P$, by sieving $\mu$. Group consecutive $d$ for which
$\lfloor w/d\rfloor$ lies in one such cell. For a group $a_0\le d\le b_0$
use the largest table entry in all cells meeting
$[\lfloor l/b_0\rfloor,\lfloor w/a_0\rfloor]$. Multiply by twice the
count in the group divisible by neither 4 nor 9. This upper bounds the
number of possible nonzero contributions with the factor two and
allows extra terms beyond $\sqrt v$. The counting function is
$u-\lfloor u/4\rfloor-\lfloor u/9\rfloor+\lfloor u/36\rfloor$ at integer $u$.
Divide the total by $l$, round up to a multiple of $10^{-9}$ and take
the maximum over the 256 cells. The first and last upper numerators
are 3435542 and 108276.

### 5.4. Propagation

Start once at $j_0=29$ and once at $j_0=47$. Compare $u$ with the
homogeneous continuation of its three true values immediately before
$j_0$. Propagate $D_j$ with zero initial data by
$F_j=(3F_{j-2}+F_{j-3})/4+D_j$ through 75. The subsequent contribution
is bounded by the previous maximum plus $\sum_{j>75}H_j$ by convexity.

For (12) the response to one unit input at lag $m\ge0$ is
$4/9+(5/9+m/3)(-1/2)^m$, by the recurrence or C2, Lemma 2.1 (7).
The sum of absolute deviations from $4/9$ is $16/9$. Thus we may use
$4/9$ times the sum of (12) on the progression plus $16/9$ times its
supremum, which is below $111\cdot10^{-8}$. To specify the sum estimate
put $\eta=.693$, $N(T)=1+\lceil T/\eta\rceil$ and
$B(T,c)=\lceil T^2/(2\eta)\rceil+T+cN(T)$. The points $L$ have spacing
$\log2>\eta$. Below $T$ their number is at most $N(T)$ and
$\sum(L+c)\le B(T,c)$, by charging each point except the largest to
the interval of length $\eta$ on its right. The three sums are bounded by

$$
 \begin{aligned}
 I_0&=6.7\cdot10^{-7} N(2800)+1.54\cdot10^{-10}B(2800,4),\\
 I_1&=3\cdot10^{-12}B(45000,3)+10^{-18},\\
 I_2&=12000000\left(K^{-3}+(2\eta K^2)^{-1}\right),\quad K=45000.
 \end{aligned}
$$

Use $2^{-1/50}<.99$ and $100(3/8)^{56}<10^{-18}$ for the exponential
and integral comparison for the last line. This version of the estimate
in C2 §6 works for either starting index since the first two counts
allow all $L\ge0$ below their respective cutoffs. Throughout,
$.693<\log2<.694$ follows by taking the first four terms in
$2\sum_{i\ge0}3^{-2i-1}/(2i+1)$ with a geometric remainder.

The script uses scale $10^{24}$ and rounds upper bounds up. It checks
rational majorants of $2^{-1/4},2^{-1/2},2^{-3/10}$ by integer powers.
The geometric tail is at most $.000240$ and the propagated cost of
(12) at most $.005443$. Including both, the two maximum errors are
bounded by $.089209$ and $.012156$ respectively. The first proves
the continuation estimate in (9). In the second case the initial
indices 44–46 have absolute bound $.97821$ by MT, hence all $j\ge47$
have bound $.97821+.012156<.9904$. This proves (9).

## 6. Pairing the large primes

For a real variable $w>P$ use $h=\lceil\log_2 w-t\rceil$,
$s=h+t-\log_2w$ and put $G(w)=(-1)^h r^s Z^*_{n-h}(s)$,
including the zero convention for negative indices. We prove

$$
 \left|\sum_{p>P}p^{-q}G(p)\right|\le .140 r^{29},\qquad
 \sum_{p>P}p^{-q}\le\sum_{k\ge29}\frac{r^k}{k}+.0003r^{29}.       \tag{13}
$$

The unsigned estimate will only be used for $r<1$. The signed test
vanishes beyond $x$.

### 6.1. Variation and prime discrepancy

On $w=2^{k+v}$, $0\le v<1$, set $i=\mathbf1_{v>t}$. Then
$h=k+i$, $s=t-v+i$. On each of the two pieces with fixed $i$, the
nonzero test is up to sign a convex combination with constant coefficients
of $r^s u_b(s)$, $0\le b<J$. Between jumps the logarithmic decay rate
in $s$ is $\log a\le\log3<1.1$. A jump at $2^{b+s}=2^f m$ with $m$ odd
has modulus at most $2^{\Omega(m)}/m$. Each odd part occurs at most
once in that dyadic block.

On odd integers, $2^\Omega$ is majorized coefficientwise by the convolution
of $|e|$ with two copies of the indicator of odd integers. Indeed

$$
 (1-2X)^{-1}=(1+X)^2(1-3X^2-2X^3)^{-1}
$$

and $1+X\preceq(1-X)^{-1}$. The odd harmonic sum up to $u\ge1$ is
at most $1+\frac12\log u$ by integral comparison. Summing this bound
at $P/m$ against $1/m$ on odd $m\le P$, writing the logarithm as an
integral, gives at most $1+\log P+(\log P)^2/8$. Thus the jump mass
is at most $E(1+\log P+(\log P)^2/8)<166$. Adding the smooth cost
$1.16\cdot1.1$ gives variation below 170 per piece.

At $v=t$ use the value on the left. At a dyadic right endpoint
the formula with the next $k$ and $v=0$ agrees with the limit from
the left. If $t=0$ the initial piece reduces to a point. The sign or
the horizon may change across the join, at cost at most $2\cdot1.16$.
In particular $G$ is left-continuous in $w$, including at $w=x$.

Write $\psi(w)=\sum_{p^b\le w}\log p$ for $b\ge1$.
JLT, Lemma A.5 with $\beta=2$, gives
$|\psi(w)-\lfloor w\rfloor|<.0188209w/\log^2 w$ for $w\ge e^{20}$.
As $\log P>20$ and $\log^2w/w$ decreases here, we have
$|\psi(w)-w|\le.019w/\log^2w$ for $w\ge P$.
On $(2^k,2^{k+1}]$ compare the integrals of
$G(w)w^{-q}/\log w$ against $d\psi(w)$ and $dw$.
Write $S$ for the supremum of $|\psi(w)-w|$ on the closed block
and $f$ for the integrand. Partial summation bounds the difference by
$S(\operatorname{Var}f+2\|f\|_\infty)$. This follows by
integration by parts on the smooth pieces, assigning boundary atoms
to the interval on the left and combining the boundary terms.
The decreasing factor $w^{-q}/\log w$ bounds the variation plus
twice the supremum by

$$
 (340+5\cdot1.16)\frac{2^{-kq}}{k\log2}
 \le352\frac{2^{-kq}}{k\log2}.
$$

Consequently the total cost is at most

$$
 \frac{.038\cdot352}{.693^3}
 \left(\frac1{29^3}+\frac1{2\cdot29^2}\right)r^{29}<.0256r^{29}.
$$

For $G=1$ use 3 in place of 352, giving less than $.0003r^{29}$.
At $p^b$ the measure $d\psi/\log w$ has mass $1/b$. In the unsigned
bound retain all powers. In the signed one, removing powers with $b\ge2$
costs at most

$$
 1.16r^{29}\left(2/\sqrt P+1/\lfloor\sqrt P\rfloor\right)<.0002r^{29}.
$$

Indeed $w^{-q}\le r^{29}/w$ above $P$. At each integer base
$2\le m\le\sqrt P$ the geometric reciprocal tail starting above $P$
costs at most $2/P$. For larger bases use $1/(m(m-1))$.

### 6.2. The integral with a finite horizon

By (10) every alternating interval of $u^*_b(s)$ has modulus below 3.
To see this in the tail, write $d_j=u^*_{27+j}-u^*_{26+j}$ at the
fixed phase. For $j\ge2$ we have $d_j=-d_{j-1}-d_{j-2}/4$, so

$$
 d_j=(d_0+(-2d_1-d_0)j)(-1/2)^j,\qquad
 \sum_{j\ge0}|d_j|\le .028\sum_{j\ge0}(1+3j)2^{-j}=.224.
$$

Pair adjacent terms at indices $\ge29$, leaving at most one unpaired.
A crossing interval costs at most $1.58+1.16+.224<3$, also in reverse
order and with either initial sign.

For fixed $v$, hence fixed $i,s$, put $N=n-i-J$.
After the substitution $w=2^{k+v}$, the integrand summed across blocks
is zero for $N<0$. Otherwise it is

$$
 \sum_{k=J}^{J+N}\frac{(-1)^{k+i}r^{k+v+s}}{k+v}
 \left(\lambda\sum_{b=0}^{J+N-k-1}r^b u_b^*(s)
       +r^{J+N-k}u^*_{J+N-k}(s)\right).
$$

Interchange the finite sums in the first part. For each $0\le b<N$
the alternating decreasing kernel runs from $J$ to $J+N-b-1$.
Bounding by the first term gives a total at most
$1.16(1-r^N)r^{J+v+s}/(J+v)$. In the terminal part the power of $r$
is constant. The alternating interval bound and partial summation
against $1/(k+v)$ give at most $3r^N r^{J+v+s}/(J+v)$.
This includes $N=0$, when only the terminal part remains.
The two costs together are at most $3r^J/J$.
Integrate in $v$ from 0 to 1 and use $3/29+.0256+.0002<.140$.
The unsigned integral in each block is bounded by $r^k/k$.
This proves (13).

## 7. Positive error bounds

For odd $d$ put

$$
 m(d)=|g(d)|d^{-q}=\lambda^{\omega(d)}
          \prod_{p^\nu\parallel d} c_p^\nu,\qquad
 c_p=(2/p)^q=(2/p)r^{\log_2p-1},
$$

where $\omega$ counts distinct primes and $m(1)=1$.

### 7.1. Very close to two

At $\lambda=0$ only $d=1$ survives, so (9) suffices.
For $0<\lambda\le10^{-5}$, $a<2.001$ and
$q-1=-\log(1-\lambda)/\log2\ge\lambda$. Write $Q=\sum_{d\ {\rm odd}}m(d)$.
The local mass beyond 1 is $\lambda c_p/(1-c_p)$, so

$$
 \begin{aligned}
 \log Q
 &\le\lambda\left(a\sum_{p>2}p^{-q}+\sum_{p>2}\frac4{p(p-2)}\right)\\
 &\le\lambda\left(2.001\log(1+1/\lambda)+2\right)<.000261.
 \end{aligned}
$$

For the first sum use finite Euler products bounded by
$\sum_{m\ge1}m^{-q}\le1+1/(q-1)$, then take logarithms and increase the
cutoff. For the second sum telescope over all odd integers at least 3.
The function $v\log(1+1/v)=\int_0^1v/(v+t)\,dt$ increases, and
$e^{12}>(8/3)^{12}>100001$. Thus $Q-1\le.000261/(1-.000261)<.000262$.
In (8) the unshifted cost is at most $C+(1.16-C)(1-r^J)$ by (9).
The whole estimate is therefore at most

$$
 C+(1.16-C)\,29\cdot10^{-5}+1.16\cdot.000262<.991<.994<R(z).
$$

Here $z=(1-\lambda)/2$ and $R$ is increasing on $[1/3,1/2]$ because
its concave derivative is positive at both ends.

### 7.2. The other parameter intervals

Put $D=8191$. The signed computation retains $d=1$, the odd
$3\le d\le D$ and the primes $D<p<P$. Fix a band
$10^{-5}\le\ell\le\lambda\le h\le1/3$, and put $U=1-\ell$.
For odd $p\le D$ set $j=\lfloor\log_2 p\rfloor$ and

$$
 \gamma_p=\frac{2000(p-2^j)}{694(p+2^j)},\qquad
 c'_p=(2/p)U^{j-1}(1-\gamma_p\ell).
$$

Then $c_p\le c'_p$. Indeed $\log v\ge2(v-1)/(v+1)$ for $v\ge1$ by
differentiation, and $r^\alpha\le1-\alpha\lambda$ for $0\le\alpha\le1$
by concavity in $r$. Use these majorants and $h$ in place of $\lambda$
to form weights $m'$ supported on integers with only these odd primes.
Write

$$
 G_0=\prod_{2<p\le D}\left(1+\frac{h c'_p}{1-c'_p}\right),\qquad
 O=G_0-\sum_{\substack{d\le D\\d\ {\rm odd}}}m'(d).
$$

This bounds the omitted small-prime mass by subtraction **at the same
artificial weights**.

For $13\le k<29$ a sieve in [SunCubic.cpp](SunCubic.cpp) checks
$\sum_{2^k<p<2^{k+1}}1/p\le1/k$ with reciprocals rounded up on scale
$2^{48}$. By (13) and $m(p)=2\lambda p^{-1}r^{\log_2p-1}$,
the mass $t'$ on single primes above $D$ satisfies

$$
 t'\le T=2h\left(\frac{-\log\ell-\sum_{k=1}^{12}U^k/k}{U}
                  +.0003 U^{28}\right).
$$

This uses the positive series $\sum_{k\ge13}U^{k-1}/k$.
At each such prime including higher powers costs a factor at most
$\alpha=8192/8190$ since $c_p\le2/8192$. Put $Z=\alpha T<1$,
checked on each band. The mass of composites having a prime above
$D$ is at most

$$
 G_0(e^{\alpha t'}-1)-t'
 \le G_0\left(Z+\frac{3Z^2}{2(3-Z)}\right)-T.
$$

The first expression increases in $t'$ as $G_0\alpha\ge1$.
Insert $T$ and bound the exponential from degree two by a geometric
series. The rational majorant is also increasing in $T$.

The total cost outside the signed calculation, apart from the crossing
cells in §8, is bounded by

$$
 \begin{aligned}
 \mathcal E={}&1.16\left(O+G_0\left(Z+\frac{3Z^2}{2(3-Z)}\right)-T\right)\\
 &+.140\,\frac{2h}{1-h}U^{29}
     +.090\,U^{29}(G_0-1+T).
 \end{aligned}                                                 \tag{14}
$$

The first line bounds the omitted composites using (9).
The second accounts for signed primes above $P$ by (13) with
$|g(p)|=a-2$, then for the cost of replacing $Z_j$ by $Z_j^*$ on
the retained shifts and the large primes. Overcounting the latter
positive cost on already bounded terms is harmless.

[SunBudgets.cjs](SunBudgets.cjs) uses scale $10^{24}$, rounding $\ell$
down and $h$ up and using the exact complement of the rounded $\ell$.
The $c'_p$ are rounded up. In the subtracted sum for $O$ it multiplies
these same weights with downward rounding, using $h c'_p$ on the first
occurrence and $c'_p$ thereafter. For a logarithm it reduces the
argument to $1\le v\le2$ by powers of two and uses
$2\sum_{j=1,3,\ldots,49} w^j/j$ with $w=(v-1)/(v+1)$, adding
$3w^{51}$ for the remainder. Upper bounds round up and subtracted
lower bounds down.

## 8. The signed calculation

Let $M=4096$ in this section and use a cell
$b/M\le y<(b+1)/M$, $M\le b<2M$.
For a retained $d>1$ define

$$
 m=\lfloor\log_2 d\rfloor,\quad
 i=\mathbf1_{y<d/2^m},\quad h_d=m+i,\quad Y=2^{h_d}y/d,\quad
 k=h_d-\Omega(d),\quad e=\omega(d).
$$

Here $1\le Y<2$, $s=\log_2Y$, and $k\ge0$ since $d\ge2^{\Omega(d)}$.
All these $d$ have $h_d\le J\le n$.
Use $T=\min(n-h_d,J)$ and replace $Z_j$ by $Z_j^*$ in (8).
The resulting summand is

$$
 \frac{r^t}{y}(-1)^k\lambda^e(r/2)^k
 \left(\lambda\sum_{i'=0}^{T-1}(r/2)^{i'} w_{i'}(Y)
          +(r/2)^T W_T^{\rm end}(Y)\right).                    \tag{15}
$$

Indeed $g(d)=(-a)^{\Omega(d)}\lambda^e$ and
$d^{-q}r^s/Y=2^{-h_d q}r^t/y$. If $T<J$ then $W_T^{\rm end}=w_T$.
For $T=J$ the quantity $W_J^{\rm end}$ is in the convex hull of
$2^{J-i'}w_{i'}(Y)$ for $26\le i'\le28$.
The remaining weights $\lambda\sum_{i'=J}^{j-1}r^{i'}+r^j=r^J$
combine **all** the continuation values in that hull.
This also explains why every $n\ge58$ is covered by the calculation
for $n=58$.

### 8.1. Enclosures for the shifts

For odd $3\le d\le D$ the choice of $i$ is constant on the cell
since $m\le12$. Use the full transformed interval for $Y$ in the
table of §5.1. For primes $D<p<P$ take $H=512$, grouping $p/2^m$
in cells $[v/H,(v+1)/H)$ with exact counts for each $m$.
Outside $v=\lfloor y H\rfloor$ the indicator is constant. Use
$k=m+i-1$, $e=1$ and all table cells meeting the enclosure

$$
 \frac{2^i bH}{M(v+1)}\le Y<\frac{2^i(b+1)H}{Mv}.
$$

The upper endpoint is strict, including at a table boundary.
In the crossing cell use instead the absolute bound
$1.16\cdot2h U^{m-1}/2^m$ per prime directly from (8). Denote the sum
of these latter bounds by $X$.

### 8.2. Signs and bands

For either sign $\epsilon=\pm1$, the unshifted term in (8) multiplied
by $\epsilon$ is at most

$$
 r^t\left(C+\frac{\lambda}{y}\sum_{j<J}(r/2)^j\epsilon w_j(y)
           -C\lambda\sum_{j<J}r^j\right)                        \tag{16}
$$

by (9), since the weight from $J$ on is $r^J$.
Add (16) and $\epsilon$ times the retained (15), taking interval
endpoints giving upper bounds. In the bracket after extracting $r^t$,
collect like terms $\lambda^e r^k$. Combine numerators before division
by $y$, using the left endpoint on a positive numerator and the right
on a negative one. For a positive coefficient use $h^e(1-\ell)^k$,
and for a negative coefficient use $\ell^e(1-h)^k$. Replace a negative
total by zero. Multiply by

$$
 1-\ell\,\frac{2000(b-M)}{694(b+M)}\ \ge r^t
$$

by the logarithm and concavity estimates of §7.2. Add $\mathcal E+X$.
Call the resulting upper bound $A_0$. Since $R$ increases on
$[1/3,1/2]$, we can compare $A_0$ to $R((1-h)/2)$.

[SunCubic.cpp](SunCubic.cpp) uses scale $L_0=3000000000$.
Starting with 30000, each next scaled endpoint is
$\min(L_0/3,u+\lfloor u/80\rfloor)$ from the current $u$.
This covers $[10^{-5},1/3]$ with 839 closed bands.
All upper quantities round up, all lower quantities down, including
the lower target $R((1-h)/2)$. To speed up the check, group at most
12 consecutive bands, enclosing each monomial by the smallest lower
and largest upper value among them. Use the smallest left endpoint
in the multiplier, separate maxima for $\mathcal E$ and $X$, and the
smallest target in the group. If the resulting bound for
$A_0+1-R((1-h)/2)$ is at least $1-1500000/L_0$, check each band
separately. Thus no parameter is tested merely by sampling.

The largest final upper enclosure for $A_0+1-R((1-h)/2)$ is

$$
 \frac{2998931498}{3000000000}<1-\frac1{3000}
$$

at $n=58$, $b=6260$, $\epsilon=1$ and scaled endpoints
$55024488,55712294$. This is a bound on a cell, with no assertion
of attainment by the original sum. Together with §7.1 it gives
$F(a,x)<R(1/a)-1/3000$ on the entire middle range
$2\le a\le3$, $x\ge2^{29}$. Sections 2 and 3 complete (1).

### 8.3. Integer sizes in the checks

The critical block sums fit signed 32 bits as checked before recording
them. Their running sums are bounded a priori by $P^2$ and the
cross products for $b_i$ fit signed 64 bits. The hyperbola estimates
sum at most $2\lfloor\sqrt w\rfloor P$ in the grouped part, and use
a signed 128-bit product before the last division. In the signed
calculation the table entries including the terminal hull fit signed
32 bits. There are fewer than $2^{29}$ shifted objects, each contributing
at most once to a given pair of exponents. Thus even the unscaled
group sums fit signed 64 bits. The product with $M L_0$ for directed
division fits signed 128 bits. The directed quotient routine checks
absolute values below $2^{57}$, leaving room for the cap adjustment
and addition of at most $7\cdot60$ terms after multiplication by
bounds on scale $L_0$. The expression for $L_0 R((1-h)/2)$ uses a
common denominator $8\cdot1565 L_0^2$ and a numerator of magnitude
below $2^{111}$. The prime histogram uses a segmented odd sieve.
The harmonic totals on each block are bounded by $2^{48}+2^{29}$
even if every integer is included.

## 9. Scope of the Lean verification

[SunPoint.lean](SunPoint.lean) uses Lean 4.34.1 and imports `Init`.
The main namespace is `SunPoint`. The following are mathematical
components of the proof.

- `odd_coefficient`, `finite_comparison` and `arithmetic_comparison` give
  the local coefficient identity and the finite comparison with its last
  term. The arithmetic version takes a doubling rule for the exponent
  function, integer cutoffs, odd divisor data and first indices as inputs.
- `Z_between`, `Z_error`, `Z_cap` and `terminal_hull` treat the weighted
  sums and the continuation. `impulse_formula`, `flat_response` and
  `critical_error` give propagation from a supplied forcing estimate.
- `continued_intervals`, `finite_pairing` and `signed_test` treat
  alternating sums at a fixed phase, including the terminal part.
  `two_piece_discrepancy` is a finite variation estimate on samples.
- `defect` and `Edges.geometric` treat the sum over powers of two.
  `Edges.strictTop` and `Edges.strictConstant` justify strict coefficient
  tests. `Shift.first`, `Shift.endpoint` and `Shift.second` prove the
  cleared algebraic inequalities for (2). `Edges.witnesses` and
  `Numbers` include integer checks with supplied counts or constants.

The module also proves auxiliary versions of some estimates, including
a Bernstein polynomial criterion. The interval enclosures and actual
tables in this paper are checked by the programs. The identification
of the arithmetic data, the analytic estimates and integrals, and the
final application to all real $a,x$ are part of the written proof.
There is no Lean theorem asserting (1) for the arithmetic function.
