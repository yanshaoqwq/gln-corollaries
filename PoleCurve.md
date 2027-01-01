# The exact pole bound with missing Fourier signs

**yanshao**  ·  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

> All contributions to these manuscripts and their accompanying original code were made by GPT-6.3 Astra. No human has reviewed the work. yanshao is listed as author in name only.
>
> 声明：均由gpt6.3astra贡献，未经人工审核，作者仅挂名。

[Index](README.md) · [Original file](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/PoleCurve.md)

How much of the maximum modulus of a sector test must still occur
at the pole if we drop some of the prime sign constraints?
There is a range in which the loss tends to zero. It extends
**two thirds of the way to the cancellation threshold**.
After that the sharp bound follows a cosine curve.

The central inequality concerns arbitrary real bandlimited functions.
It involves the measure of the entire positive set and the maximum
modulus of the Fourier transform. A partial fraction decomposition
reduces even infinitely many positive intervals to a single interval.
The position of the largest Fourier coefficient in the equality case
comes out of the proof.

## 1. Results

Use the definitions and hypotheses of
[MissingSigns, §1](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/MissingSigns.md#1-statements).
In particular, for $0<\alpha<1$ put

$$
 \theta=\pi\alpha/2,\qquad A=\tfrac12\tan\theta,\qquad
 L=2\pi/A,\qquad B=R/2,\qquad
 E=R^{1/\alpha}\left(1+\log\left(1+\int_1^R x^{2-1/(1-\alpha)}dx\right)\right).
$$

The test $f$ is real even entire, nonzero and integrable on the
line, $F(u)=\int f(x)e^{-iux}dx$, $P=\max_{[-2,2]}|f|$ and
$M=\sup_{|\Im z|\le B}|f(z)|$. We require

$$
 \begin{aligned}
 \Re f(x+iy)&\le0
 && (|y|\le B,\quad |x|\ge\max(1,|y|\tan\theta)),\\
 F(0)&\ge0,\qquad \int_1^R x^2|f(x)|dx\le C_*P,\qquad
 \int_{|x|\ge R}|f(x)|W(|x|/R)dx\le P.
 \end{aligned}
 \tag{1}
$$

For a reduced class $a\bmod d$ put
$\mu=\varphi(d)\sum_{p\equiv a\bmod d}(\log p)/p\,\delta_{\log p}$
over primes. Set $\ell(t)=\log(e^e+t)$, $l=\log\ell$.
The four versions are as follows.

| Sampling | Tail weight $W$ | Input |
|---|---|---|
| All primes $(d=1)$ | $\ell^{2/3}l^{4/3}$ | Unconditional |
| All primes $(d=1)$ | $l$ | **Z** |
| $\log d\le c_0 E$ | $l$ | **D** |
| $d\mu=ds$ | $1$ | Unconditional |

Here **Z** and **D** are the fixed zero-free half-plane assumptions
for $\zeta$ and uniformly for Dirichlet $L$-functions respectively.
See [PrimeMoments, §1](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/PrimeMoments.md#1-definitions-and-results)
for their precise form and the separate upstream input.
Take $C_*$ sufficiently large and $c_0>0$ sufficiently small as
in MissingSigns. Write

$$
 \mathcal B=\{s\ge c_0 E:F(s/R)>0\},\qquad
 b(f)=\mu(\mathcal B),\qquad
 m_R(b)=\inf_{b(f)\le b}\frac{-f(iB)}M .
$$

**Theorem 1.** Uniformly for $0\le b\le L$ and for the allowed
classes and moduli,

$$
 \boxed{\displaystyle m_R(b)=
 \min\left(1,\,2\cos\frac{\pi b}{2L}\right)+o(1)
 \qquad(R\to\infty).}
 \tag{2}
$$

The same holds if one also requires $F(0)>0$ and both
[archimedean coefficients](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/SampledPoles.md#1-tests-and-statements)
positive. One can charge violations starting anywhere between
$\log 2$ and $c_0 E$. In particular the lower bound applies to arbitrary omitted
sets of the indicated weight, since only violations cost anything.

For $2\pi/3\le u\le\pi$ put $U=u/2$, $c=\cos U$, and define

$$
 \begin{aligned}
 \phi_u(y)&=\mathbf1_{[-1/2,1/2]}(y)\sin(u(1/2-|y|)),\\
 K_u(y)&=\phi_u(y+1/2)+\phi_u(y-1/2)-2c\phi_u(y),\\
 H_u(t)&=\widehat K_u(t)=
      \frac{4u(\cos(t/2)-c)^2}{u^2-t^2}.
 \end{aligned}
 \tag{3}
$$

The quotient uses removable values. We have
$K_u(0)=-2c\sin U$, $K_u(1/2)=\|K_u\|_\infty=\sin U$.

**Theorem 2.** Fix $2L/3<b<L$ and put $u=Ab/2$.
If $b(f)\le b+o(1)$ and $-f(iB)/M\le 2\cos(u/2)+o(1)$,
then there are $T\gg E$ with

$$
 \begin{aligned}
 \mu\big(\mathcal B\mathbin{\triangle}(T-b/2,T+b/2)\big)&=o(1),\\
 \sup_{x\in\mathbb R}\left|
 \frac{f(Rx+iB)}M-e^{-ixT}\frac{K_u(x/A)}{\sin(u/2)}
 \right|&=o(1).
 \end{aligned}
 \tag{4}
$$

At $b=L$ the same conclusion is the critical case of
[MissingSigns, Theorem 2](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/MissingSigns.md#1-statements).
At $2L/3$ even tests with no violations attain the limiting bound,
so this rigidity does not extend to that endpoint.

### The underlying inequality

Use the Fourier convention $\widehat V(x)=\int V(t)e^{-ixt}dt$.
A function of band $a$ here is continuous and integrable, with
$\widehat V$ supported on $[-a,a]$. It is identified with its
entire extension by inversion.

**Theorem 3.** Suppose $V$ is real of band one and
$|\{V>0\}|\le 2u$ for $0\le u\le\pi$. Then

$$
 \boxed{\displaystyle
 -\int_{\mathbb R} V\ \ge\
 \min(1,2\cos(u/2))\,\|\widehat V\|_\infty .}
 \tag{5}
$$

The constant is sharp. When $2\pi/3<u<\pi$, equality for a
nonzero function holds precisely for translates of positive
multiples of $H_u$. The maximizing frequencies then have
absolute value $1/2$.

For a real function of band $A$, use (5) with $u=Ab/2$ if
$|\{V>0\}|\le b$. This follows by applying (5) to $V(t/A)$.
No symmetry or positive definiteness is assumed.

## 2. Trading many intervals for one

The following reduction works also for other linear inequalities
on functions of band one. Suppose the positive set of $V$ has
finite nonzero length $s$. Merge components separated by an
isolated zero, ignoring those zeros in measuring length. Since
the zeros are isolated, the resulting intervals $(a_j,b_j)$
have distinct endpoints, are locally finite and have total
length $s$. Each endpoint is a sign change.

Put

$$
 D(z)=\prod_j\frac{z-a_j}{z-b_j}
     =1+\sum_j\frac{p_j}{z-b_j},\qquad
 D(z)^{-1}=1-\sum_j\frac{q_j}{z-a_j}.
 \tag{6}
$$

All $p_j,q_j$ are positive and each family sums to $s$.
Indeed, for any finite subfamily the residue at $b_j$ is
$b_j-a_j$ times the other factors evaluated at $b_j$, all
positive. Use reciprocals for $a_j$, and compare the terms
of order $1/z$ at infinity. In the infinite case both products
converge locally uniformly away from the endpoints by summability
of the lengths. Each fixed residue has a strictly positive
limiting magnitude. The sums of the limiting magnitudes are
at most $s$. The partial fraction identities pass to the limit
since poles with modulus greater than $N>|z|$ contribute at most
$s/(N-|z|)$ in absolute value. Finally $iy(D(iy)-1)\to s$ as
$y\to+\infty$, by expanding the product to first order with
remainder $O(s^2/y^2)$ before multiplication by $iy$.
Dominated convergence gives $\sum p_j=s$, and likewise for $q_j$.

Set $Q=-V/D$. This is nonnegative on the line, with at least
double zeros at all $b_j$. It is of band one. In fact for
a band-one function $G$ and a real zero $a$, the function
$G(t)/(t-a)$ has the same band bound and

$$
 \left\|G(t)/(t-a)\right\|_1\le2\|G'\|_\infty+\|G\|_1.
$$

For the support assertion, subtract the inversion formula at $a$
from that at $t$ and write each exponential difference quotient
as an integral over the segment between zero and its frequency.
Thus the quotient is the inverse transform of a finite measure
supported on $[-1,1]$. Now use (6) for $1/D$ and convergence
in $L^1$. Applying the same argument to $Q$ gives

$$
 V=\sum_j\frac{p_j}{s} V_j,\qquad
 V_j(t)=-Q(t)\left(1+\frac{s}{t-b_j}\right).
 \tag{7}
$$

This is a convex combination converging in $L^1$. Each $V_j$
is of band one and is nonpositive off the **single** interval
$(b_j-s,b_j)$ of length $s$. It is positive there except at
isolated points. There is no increase in the length budget.

Consequently to prove (5) it suffices by the triangle inequality
to treat one interval, which we may centre at zero and enlarge
to $(-u,u)$. For $s=0$ the claim follows directly by integration.
For $u\le 2\pi/3$ we need only the case $u=2\pi/3$.
The case $u=\pi$ is [MissingSigns, Lemma 3](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/MissingSigns.md#3-the-sign-of-a-bandlimited-limit).

## 3. Positive quadrature for a cosine weight

Suppose $2\pi/3\le u<\pi$, $c=\cos(u/2)$ and
$V(t)\le0$ for $|t|\ge u$. We claim that

$$
 \int V(t)(1+2c\cos(xt+\beta))\,dt\le0
 \qquad (0<x<1,\ \beta\in\mathbb R).
 \tag{8}
$$

Taking the best phase proves (5), by continuity and symmetry.
We will need strictness for $2\pi/3<u<\pi$. We give the quadrature
argument in detail because the phase $\beta$ can be arbitrary.

Choose an integer $n\ge1$ with $nx\le1\le(n+1)x$. Define
$P(z)=\sum_{j=0}^n p_j z^j$ here only, with $p_0=1$,
$p_{n+1}=0$ and

$$
 c p_{j-1}+p_j+c p_{j+1}=0\qquad(1\le j\le n).
$$

For $c=a/(1+a^2)$ with $0<a<1$ we have

$$
 p_j=(-a)^j\frac{1-a^{2n+2-2j}}{1-a^{2n+2}},
 \tag{9}
$$

and for $a=1$ use $(-1)^j(n+1-j)/(n+1)$.
The absolute coefficients are strictly decreasing. Thus $P$
has no zeros in the closed unit disk. Indeed multiply $P(-z)$
by $1-z$ and apply the triangle inequality to the differences
of the coefficients. A zero in that disk would require $z=1$,
where $P(-1)>0$.

On the unit circle let $w(z)=C/|P(z)|^2$, with mean one.
Its Fourier coefficients through order $n$ coincide with those
of $1+c(z+z^{-1})$. To see this, both weights integrate
$z^{-k}P(z)$ to zero for $1\le k\le n$, by the reciprocal
power series or the recurrence. These conditions and the mean
determine the required coefficients. Indeed, if
$\Re(\overline{P(z)}S(z))$ is constant for a polynomial $S$
of degree at most $n$ with $S(0)=0$, divide by $|P|^2$ and
average. The mean of $\Re(S/P)$ is zero, so the constant
vanishes. Harmonic uniqueness then gives $S=0$. This proves
linear independence of the constant and the $2n$ real test
functions in a space of real dimension $2n+1$.

Take $z=e^{i(xt+\beta)}$. The remaining frequencies have
absolute value at least $(n+1)x\ge1$ and $\widehat V(\pm1)=0$.
Thus the left hand side of (8) equals $\int V(t)w(z)\,dt$.
Introduce the increasing phase

$$
 e^{i\psi(t)}=e^{it}\frac{\overline{P(z)}}{P(z)},\qquad
 \psi(t)=t-2\arg P(z),
 \tag{10}
$$

using the logarithm on the disk with value zero at zero.
For each root $r$ of $P$, $\Re(z/(z-r))<1/2$ on the circle.
Hence $\psi'>1-nx\ge0$. The derivative is periodic and bounded
away from zero. For $k\ge1$ the expansion of

$$
 w(z)e^{ik\psi(t)}=
 C e^{ikt}\frac{\overline{P(z)}^{\,k-1}}{P(z)^{k+1}}
$$

has all frequencies at least $k-(k-1)nx\ge1$.
The series used here converge absolutely for each fixed $k$
since the zeros lie strictly outside the disk. It follows that
for every real $\gamma$,

$$
 \int V(t)w(z)\,dt
   =2\pi\sum_{\psi(t)\in\gamma+2\pi\mathbb Z}
              \frac{V(t)w(z)}{\psi'(t)} .
 \tag{11}
$$

Indeed change variables to $\psi(t)$ and periodize. The preceding
calculation and conjugation kill every nonconstant Fourier
coefficient. The periodization converges absolutely and locally
uniformly. A band-one function is the convolution of itself
with a Schwartz kernel whose transform is one on $[-1,1]$,
so the sum of its suprema in modulus on the integer unit
intervals is finite. The derivative bounds on the phase now
give the stated convergence.

It suffices to show $\psi(u)-\psi(-u)\le2\pi$, since then
a choice of $\gamma$ puts no node in $(-u,u)$. With strict
inequality there is an open arc of choices and (8) is strict
for a nonzero function, by isolation of zeros.

## 4. Bounding the phase increment

Write $U=u/2$, $t=xu$ in this section, and put

$$
 J=\Im\left(e^{iu} P(e^{i(\beta-t)})P(e^{-i(\beta+t)})\right).
 \tag{12}
$$

Its sign is that of the sine of half the phase increment.
The mean of the increment over $\beta$ is $2u<2\pi$.

### Frequencies at least one half

For $1/2\le x<1$ take $n=1$. Then $P(z)=1-cz$ and
$|\arg P(z)|\le\arcsin c$ by tangency to the circle.
The increment is at most $2u+4\arcsin c=2\pi$.
Equality requires both arguments in (12) to be $\arcsin c$.
This forces $\beta-t\equiv-\beta-t\equiv-U\bmod 2\pi$,
hence $x=1/2$ and $\beta\equiv0\bmod 2\pi$.

### Frequencies between one third and one half

Let $1/3\le x<1/2$, so $2U/3\le t<U$.
For $n=2$ we multiply $P$ by $p=1-c^2$ and use
$P(z)=p-cz+c^2z^2$, which preserves the phase. Set
$d=U-t$, $r=2d$, $v=\cos\beta$. Expanding (12) gives

$$
 \begin{aligned}
 J&=J_0+2c(1-v)B_0+4pc^2(1-v)^2\sin r,\\
 B_0&=2p(\cos t-2c)\sin r+(1-2c^2)\sin(t-r),\\
 J_0&=2\Re Z\Im Z,\qquad Z=e^{iU}P(e^{-it}).
 \end{aligned}
 \tag{13}
$$

Here $J_0$ corresponds to $\beta=0$. We have

$$
 \begin{aligned}
 \Re Z&=c(1-\cos d+2c\sin t\sin d),\\
 \Im Z&=p\sin U-c\sin d-c^2\sin(U-2d)\\
 &\ge 3\sqrt3/8-U/4>1/4 .
 \end{aligned}
$$

Since $2\sin t\ge1$, we get $J_0>pc^2\sin r/4$.
For $h=t-2U/3\ge0$ we have $t-r=3h$ and
$r=2U/3-2h\le\pi/2-2h$. Therefore

$$
 \sin(t-r)=(1+2\cos(2h))\sin h\ge3\sin r\sin h .
$$

As $(1-2c^2)/(2p)\ge1/3$ we obtain

$$
 \frac{B_0}{2p\sin r}
 \ge \cos t+\sin h-2c
 \ge \cos(2U/3)-2c\ge -c/2.
$$

The middle inequality follows from $t\le\pi/2$.
For the last one, $\cos(2U/3)-(3/2)\cos U$ is increasing
on $[\pi/3,\pi/2]$ and $\cos(2\pi/9)>3/4$.
Completing the square in (13) yields $J>0$.
By continuity in $\beta$ and the mean increment, the increment
must be strictly less than $2\pi$ throughout this case.

### Frequencies below one third

For $0<x<1/3$ and $u\le3\pi/4$ the function
$V(t)(1+2c\cos(xt+\beta))$ in (8), with $t$ again the
integration variable, has band $1+x$ and positive set of
length at most $2u<2\pi/(1+x)$. Strictness follows from
[MissingSigns, Lemma 3](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/MissingSigns.md#3-the-sign-of-a-bandlimited-limit)
by scaling.

It remains to consider $u>3\pi/4$ and $n\ge3$. Here
$c<\cos(3\pi/8)$ and $a<7/15$ since $a/(1+a^2)$ is increasing up to one and
$\cos(3\pi/8)=\sqrt{2-\sqrt2}/2<105/274$. On $|z|=1$, (9) gives

$$
 |(1+az)P(z)-1|
 \le\frac{a^{n+1}(1+a)}{1+a^{n+1}}\le a^4(1+a)=:e.
 \tag{14}
$$

Indeed the absolute coefficients after the constant are
$(1-a^2)a^{2n+2-j}/(1-a^{2n+2})$ for $1\le j\le n+1$.
At the two arguments in (12) the sum of the arguments of
$1+az$ is smallest at $\beta=0$. Their product is

$$
 e^{-it}\big((1+a^2)\cos t+2a\cos\beta
                   +i(1-a^2)\sin t\big),\qquad t=xu.
$$

The imaginary part in parentheses is positive, so increasing
the real part decreases the argument. Hence half the sum of
the arguments of the two factors $P$ is at most

$$
 \arg(1+a e^{it})+\arcsin e
 \le\arcsin\left(\frac{\sqrt3\,a}{2\sqrt{1+a+a^2}}\right)
         +\arcsin e < \arcsin c .
 \tag{15}
$$

Here $t\le\pi/3$ and the argument increases up to that point.
For the last inequality the two arcsines on the left have
sum less than $\pi/2$ (both arguments are below $1/2$).
Their arguments sum to less than $c$. Indeed set
$D=1+a/2+7a^2/25$. We have $D^2\le1+a+a^2$ by expansion,
$\sqrt3/2<867/1000$ and

$$
 D-(1+a^2)\left(867/1000+a^3(1+a)D\right)>0
 \quad(0\le a\le 7/15).
 \tag{16}
$$

The polynomial is concave there since all coefficients of
degrees at least two are negative, and substitution gives
values greater than $1/1000$ at both endpoints.
This proves (15), giving an increment strictly below $2\pi$.

Thus (8) holds, with strict inequality for nonzero $V$
unless $x=1/2$ and $\beta\equiv0\bmod 2\pi$.

## 5. Sharpness and uniqueness

For $2\pi/3\le u\le\pi$ the distribution
$\phi_u''+u^2\phi_u$ consists of point masses of weight $u$
at $\pm1/2$ and $-2uc$ at zero. This gives (3) by transforming
twice, first $\phi_u$ and then the indicated combination of
translates. In particular $H_u$ is real of band one, positive
on $(-u,u)$ and nonpositive outside. Its integral is
$2\pi K_u(0)$ and $\widehat H_u(1/2)=2\pi\sin U$.
Applying (5) for $u<\pi$ gives $\|K_u\|_\infty=\sin U$ and
equality in (5). For $u=\pi$ use continuity. For the constant
one in (5) any nonzero nonpositive band-one function gives
equality, for instance the negative of a squared sinc function.

Now take $2\pi/3<u<\pi$ and first suppose, as in (8), that $V(t)\le0$ for $|t|\ge u$.
Equality in (5) requires a maximizing frequency strictly
between zero and one in absolute value, since $2c<1$ and
$\widehat V$ vanishes at the endpoints of its band. Thus it
requires equality in (8), so $x=1/2$ and $\beta$ is zero
modulo $2\pi$. In (11) choose $\gamma=\pi$ and $n=1$.
The nodes have $z^2-2cz+1=0$ for $z=e^{it/2}$, that is,

$$
 t=\pm u+4\pi k,\qquad k\in\mathbb Z .
$$

Every value there is nonpositive, so all vanish. All these
zeros except possibly $\pm u$ are at least double.
It follows that

$$
 \frac{(u^2-z^2)V(z)}{(\cos(z/2)-c)^2}
$$

is entire. Its growth is $O(1+|z|^2)$ outside fixed small
disjoint disks around the nodes, by the inversion bound
$|V(z)|\ll e^{|\Im z|}$ and periodicity of the denominator
in each fixed strip. The same bound holds inside the disks
by the maximum principle. This polynomial has degree at most
one, since $V(t)\to0$ on the real line and we may evaluate
at $4\pi k$. A linear polynomial with nonzero slope is excluded
by the sign on the two tails. Thus $V$ is a positive multiple
of $H_u$.

For general $V$ equality requires $s=2u$, by strict decrease
of the bound beyond $2\pi/3$. In (7) each $V_j$ must itself
give equality, since all coefficients are positive.
Consequently each is a multiple of $H_u(t-b_j+u)$.
The common $Q$ would then be proportional, for every $j$, to

$$
 \frac{(\cos((t-b_j+u)/2)-c)^2}{(t-b_j+2u)^2}.
$$

This expression gives a double zero at $b_j$ and has one
removed double zero at $b_j-2u$. To see that these functions
cannot be proportional for two distinct $b_j$, the cosine
squares would have to be proportional by comparing along
$t+4\pi k$ as $k\to\infty$ for every fixed $t$. The remaining
squared denominators would then also have to be proportional.
Hence there is only one interval. This completes Theorem 3.

## 6. Transfer to the whole edge

We explain why the full complex modulus in (2) obeys the
band-one inequality even when several widely separated groups
of violations contribute. Use the functions from
[MissingSigns, §2](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/MissingSigns.md#2-three-facts-about-the-edge),

$$
 \begin{aligned}
 g(y)&=\Re f(y+iB),\qquad U_R(s)=\widehat g(s/R)/(RM),\\
 \chi_H(s)&=\min(1,\max(0,s/H-1)),\qquad
 \chi=\chi_{H_0},\qquad \rho=-f(iB)/M .
 \end{aligned}
$$

Here $H_X\ge H_0\asymp E$ are the cutoffs there.
For bounded $b(f)$, $M<\infty$ and
$\sup_{x\in\mathbb R}|f(Rx+iB)|=M$. Equations (8)–(11)
there give

$$
 \begin{aligned}
 \pi f(Rx+iB)/M&=\int\chi_{H_{|x|}}U_R(s)e^{-ixs}\,d\mu(s)+o(1),\\
 \int\chi U_R\,d\mu&=-\pi\rho+o(1),\qquad
 \int\chi|U_R|\,d\mu\ll1.
 \end{aligned}
 \tag{17}
$$

The first estimate is uniform over the whole line.
Also $\sup|U_R|\ll1$, $U_R=o(1)$ on $[0,4H_0]$ and
$\mu(\{\chi>0,\ U_R>0\})\le b(f)$.

For $T\ge4H_0$ and any fixed function $V$ of band $A$ we have

$$
 \int\chi_{H_{|x|}}(s)V(s-T)e^{-ixs}\,d\mu(s)
   =e^{-ixT}\widehat V(x)+o(1)
 \tag{18}
$$

uniformly in $T,x$. This is (12) of MissingSigns with the
decay assumption there replaced by summability of the suprema
on unit intervals, proved as for (11) above. More explicitly,
for prime samples insert damping $e^{-\epsilon s}$, use inversion
of $V$ over $[-A,A]$ and apply
[PrimeMoments, (9)](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/PrimeMoments.md#3-a-smoothed-comparison-with-the-prime-measure)
to replace $d\mu$ by $ds$. The cutoff covers every frequency
$x+y$ for $|y|\le A$, with a uniform error $o(1)$ times
$\|\widehat V\|_1$. Take $\epsilon\downarrow0$ using the bounded
masses of unit intervals above $H_0$. For $ds$ replace the ramp,
extended by zero on the left, by its value at $T$ using the
Lipschitz bound $1/H_0$ and dominated convergence. That value
is one for $|x|\le A$ by $H_{|x|}/H_0=1+o(1)$ there.

### A finite extraction

Consider a sequence with $b(f)\to b\le L$, $\rho\to r$.
As in [MissingSigns, §4](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/MissingSigns.md#4-extracting-the-exceptional-interval),
for any centres $T_i\ge4H_0$ with pairwise distances tending
to infinity we can take subsequences with

$$
 U_R(T_i+t)\longrightarrow V_i(t)
$$

locally uniformly. The limits are real of band $A$ with
$|V_i'|\le A^2$, and for each finite family

$$
 \sum_i\|V_i\|_1\le C,\qquad \sum_i|\{V_i>0\}|\le b .
 \tag{19}
$$

These are consequences of spatial confinement to $[-A,A]$
after rescaling, local weak convergence of translated sampling
measures to Lebesgue measure and (17). The derivative bound
applies to the limits alone.

Given $\epsilon>0$, we can arrange a finite family, possibly
empty, for which

$$
 D_R(s)=U_R(s)-\sum_i V_i(s-T_i),\qquad
 \limsup\int\chi D_R^+\,d\mu\le (L+1)\epsilon .
 \tag{20}
$$

Indeed, so long as there are points above $H_0$ at distances
tending to infinity from all previous centres with $U_R>\epsilon$
on a subsequence, use them as new centres. They lie above
$4H_0$ eventually. Each new limit has value at least $\epsilon$
at zero and thus absolute integral bounded below in terms of
$A,\epsilon$. By (19) this process terminates. Outside fixed
sufficiently large neighbourhoods of the final centres,
$U_R^+\le\epsilon$ eventually, by a diagonal choice otherwise.
Its positive integral there costs at most $(L+1)\epsilon$.
The tails of the finitely many subtracted functions have
arbitrarily small absolute integral as the radii increase,
by summable unit suprema and the unit mass bound. Inside fixed
neighbourhoods use compact convergence. This proves (20).
The procedure can start with any already extracted nonzero limit.

Set $N_i=\|\widehat V_i\|_\infty$, $a_i=-\int V_i$.
Using (17)–(20) at zero and then on the whole edge gives

$$
 \begin{aligned}
 \sum_i a_i&\le\pi r+(L+1)\epsilon,\\
 \pi&\le\sum_i N_i+\pi r-\sum_i a_i+2(L+1)\epsilon .
 \end{aligned}
 \tag{21}
$$

In fact $\int\chi D_R\,d\mu\to-\pi r+\sum_i a_i$ and
$\chi_{H_{|x|}}\le\chi$, so the residual contribution in
modulus is bounded using $|D_R|=2D_R^+-D_R$.

Write $m(b)=\min(1,2\cos(\pi b/(2L)))$. By (5) and (19),
$a_i\ge m(b)N_i$. For $m(b)>0$ substitute
$\sum_i(N_i-a_i)\le(1/m(b)-1)\sum_i a_i$ in (21) and
send $\epsilon$ to zero. This gives $r\ge m(b)$.
For $m(b)=0$ the first line of (21) suffices.

### Rigidity

Suppose $2L/3<b<L$ and we are in Theorem 2.
The lower bound and strict decrease imply $b(f)\to b$,
$\rho\to m(b)$. Since $\int\chi |U_R|\,d\mu\ge\pi-o(1)$
by (17), the positive integral stays bounded below.
We can therefore first extract a limit $V_1$ positive at zero.
Let $s_1=|\{V_1>0\}|$. If $s_1<b$, all the lengths in any
further extraction including this limit are bounded by
$\max(s_1,b-s_1)<b$. Repeating (21) with the improved
constant contradicts $r=m(b)$. Hence $s_1=b$.

Now the extraction for (20) stops after this first limit for
every $\epsilon>0$. Thus (21) gives
$a_1\le\pi r$ and $\pi\le N_1+\pi r-a_1$.
Since $a_1\ge m(b)N_1$ and $0<m(b)=r<1$, we must have
$a_1=\pi r$ and $N_1=\pi$. Also
$\int\chi|D_R|\,d\mu\to0$. By equality in Theorem 3,
absorbing a fixed translation into $T=T_1$ gives

$$
 V_1(t)=\frac{A}{2\sin(u/2)}H_u(At).
$$

The shift is allowed because $T_1-4H_0\to\infty$. A bounded
distance would force the nonzero limit to vanish on a half-line.
Compact subintervals of $(-b/2,b/2)$ translate into the positive
set eventually. Their masses tend to their lengths, so the total
budget gives the first line of (4). Formula (18) gives its second
line because $\widehat V_1(x)=\pi K_u(x/A)/\sin(u/2)$.
The argument on subsequences gives the full assertion by taking
the infimum of the sum of both errors over $T\ge4H_0$.

## 7. Attaining the curve

For $b\le2L/3$ use the background test of
[SectorTests, Proposition 2](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/SectorTests.md#1-growth-on-a-disk-and-at-the-pole).
For $2L/3<b\le L$, choose $D<A$ near $A$ and $2\pi/3<u<Db/2$
near $Ab/2$. The function $K(y)=K_u(y/D)$ is continuous, real,
even and supported on $[-D,D]$. Its transform
$D H_u(Dt)$ is nonpositive outside $(-u/D,u/D)$.

Apply [MissingSigns, (21)–(26)](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/MissingSigns.md#6-placing-the-interval-and-attaining-the-slope)
to this $K$. Those formulas use only these support, continuity
and sign properties for the smoothing and estimates.
Explicitly, convolve $K$ with
$\sqrt{T/(4\pi)}e^{-Ty^2/4}$, continue the convolution to an
entire function $Q_T$, and put

$$
 h(z)=\sum_{\nu=\pm1}
 e^{-i\nu T(z/R-i\nu/2)}Q_T(z/R-i\nu/2).
$$

For any sufficiently large $T\ge C_{D,u,\alpha}E$ the Fourier
sign on $s\ge\log 2$ holds outside $(T-u/D,T+u/D)$,
and $h(Rx+iB)=e^{-ixT}K(x)+o(1)$ uniformly in $x$.
In the exterior in (1) and on the real line the perturbation
decays as $O_j(e^{-\eta T}(1+|\Re z|/R)^{-j})$ for some
$\eta>0$ and every fixed $j$. Add $e^{(C_1+1)E}h$ to the
background test of strip norm at most $e^{C_1 E}$.
The exterior margin and archimedean bounds in that construction
give (1), $F(0)>0$ and both coefficients positive. The interval
has mass $2u/D+o(1)<b$ for large $R$, uniformly in its centre.
The pole fraction tends to $-K(0)/\|K\|_\infty=2\cos(u/2)$.
Let $D$ approach $A$ and $u$ approach $Ab/2$.

This proves the pointwise upper bounds. Monotonicity of $m_R$
and continuity of the limit on $[0,L]$ give uniformity by a
finite partition, also over the classes and moduli. This
completes (2).

## 8. A weighted consequence and comparisons

Here is a version of the length principle that does not require
an even weight. Let $P$ be any polynomial of degree $n\ge1$
without zeros on the closed unit disk, $0<x\le1/n$ and

$$
 w(t)=|P(e^{ixt})|^{-2},\qquad
 \psi(t)=t-2\arg P(e^{ixt})
$$

with a continuous branch. For each $a$ define $d(a)>0$ by
$\psi(a+d(a))=\psi(a)+2\pi$.

**Corollary 4.** Among nonzero real functions $V$ of band one
with $\int Vw\ge0$ the minimum of $|\{V>0\}|$ equals
$\min_a d(a)$.

Indeed the phase is increasing with a positive lower bound on
its derivative as in (10). The spacing is continuous and periodic.
The proof of (11) applies verbatim, as the recurrence was used
only to match the cosine moments. For any interval shorter than
the minimum spacing there is an open arc of parameters avoiding
that interval. Thus each nonzero function nonpositive outside
such an interval has strictly negative weighted integral.
The reduction (7) proves the same for any shorter total length,
since $w$ is bounded. For the reverse inequality take a minimizing
$a$, put $b=a+d(a)$, $\gamma=\psi(a)$ and use

$$
 B_\gamma(t)=\Im\left(e^{i(t-\gamma)/2}\overline{P(e^{ixt})}\right),
 \qquad V(t)=\frac{B_\gamma(t)^2}{(t-a)(b-t)}.
$$

On the line $B_\gamma$ vanishes at the quadrature nodes, exactly
where $\psi(t)\equiv\gamma\bmod 2\pi$. It is a finite sum of
exponentials of frequencies in $[-1/2,1/2]$. The two divisions
preserve the band bound for the square by the exponential
difference quotient argument of §2. The resulting function is
integrable, positive precisely on $(a,b)$ and vanishes at every
node, including the endpoints. Thus (11) gives equality.

### Relation to earlier results

[Carneiro, Ismoilov and Ramos, EP1 and Theorem 2](https://arxiv.org/pdf/2408.01186v1#page=3)
solve a last-sign-change problem for even measures under
de Branges hypotheses. In their convention one changes the
sign of our test. The square divided by a quadratic in the
corollary is of the familiar form of their extremizer. Here
the positive set can be unbounded and disconnected, its cost
is Lebesgue measure, and the phase can vary with the location
of the interval. The proof uses explicit quadrature for the
indicated weights. In (8) the optimization is also over the
frequency and phase of the weight.

[Ismailov](https://arxiv.org/abs/2302.05308v4) proves bounds for
positivity sets of trigonometric polynomials and almost periodic
functions in terms of Motzkin density.
[Ismoilov](https://arxiv.org/abs/2606.02299) treats a last sign
radius for trigonometric polynomials with a symmetric measure.
[Logan's problem A](https://arxiv.org/pdf/1904.11328v1#page=1)
gives the critical shape at $u=\pi$ in the positive definite
setting. The comparison in
[MissingSigns, §7](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/MissingSigns.md#7-comparisons)
concerns the passage to prime samples.

[MissingSigns](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/MissingSigns.md) gives the cancellation threshold,
the critical limiting shape and the two-sided derivative there.
Formula (2) determines the entire curve up to that threshold.
It gives the same left slope $A/2$ in the deficit $L-b$.
We do not determine the curve for $b>L$, or a rate uniform
relative to a vanishing deficit. See the
[verification record](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/PoleCurveVerification.md) for the
analytic dependencies, Lean scope and numerical checks.
