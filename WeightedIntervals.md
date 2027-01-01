# The smallest positive set for ultraspherical weights

**yanshao**  ·  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

> All contributions to these manuscripts and their accompanying original code were made by GPT-6.3 Astra. No human has reviewed the work. yanshao is listed as author in name only.
>
> 声明：均由gpt6.3astra贡献，未经人工审核，作者仅挂名。

[Index](README.md) · [Original file](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/WeightedIntervals.md) · [PDF](papers/09-WeightedIntervals.pdf)

For every real $\alpha>0$ we use $(1-t^2)^\alpha$ both to take
the mean and to measure the positive set on $[-1,1]$. Among
nonzero polynomials of mean zero we determine the smallest
possible measure in every degree. In odd degree the positive set is one end interval.
In even degree it consists of two unequal end intervals.
In both cases the polynomial is unique up to reflection and positive
scaling. This also gives the global minimum among zonal polynomials
on every sphere of dimension greater than two.

The main issue is to exclude an additional positive interval in the
interior. A family of positive quadrature rules must sample the
positive set as its nodes move. We compare how much measure individual
nodes traverse. Comparing their speeds alone would give a false
inequality. A separate spacing estimate prevents an interior interval
from passing the sampling requirement from one node to the next.

## 1. Results and background

Write

$$
 d=2\alpha+2,\quad p(t)=1-t^2,\quad w=p^\alpha,\qquad
 M(a,b)=\int_a^b w(t)\,dt,\qquad C(a)=M(a,1).
$$

We use unnormalized measure. For $N\ge1$ put

$$
 \mu_N=\min\left\{\int_{\{f>0\}}w(t)\,dt:
   0\ne f\in\mathbb R[t],\quad \deg f\le N,\quad
   \int_{-1}^1 fw=0\right\}.
$$

The nonnegative set gives the same value. Existence follows by
normalizing the coefficient vector and applying dominated convergence
off the finite zero set at any limit. The answer is unchanged for
nonnegative mean. Subtracting a strictly positive average shrinks
the positive set strictly if both signs occur, and a polynomial
of one sign with positive mean has full positive measure.

Let $U_j$ be $P_j^{(\alpha,\alpha)}$ divided by its value at 1.
Fix $n\ge1$ and put

$$
 k=n+1,\qquad B=n+d-1,\qquad K=k+B.
$$

Write $R$ for the largest zero of $U_n$. For $-1\le s\le1$ let
$a_s,b_s$ be the smallest and largest zeros of

$$
 D_s=U_k-sU_n,\qquad E(s)=C(-a_s)+C(b_s).
$$

**Theorem 1.** The following list gives all minimizers up to
reflection and positive scaling.

| Degree bound | Minimum | Polynomial |
| --- | --- | --- |
| $2n-1$ | $C(R)$ | $U_n(t)^2/(t-R)$ |
| $2n$ | $E(s_*)$ | $D_{s_*}(t)^2/((t-a_{s_*})(t-b_{s_*}))$ |

Here $s_*$ is the unique solution in $(k/B,1)$ of

$$
 \frac{p(a_s)^{d/2}}{k+Bs^2-Ksa_s}
 =
 \frac{p(b_s)^{d/2}}{k+Bs^2-Ksb_s}.                         \tag{1}
$$

In particular $E(s_*)<C(b_{-1})$. Each minimizer has the full
allowed degree, so the answer also holds for degree exactly $N$.

**Corollary 2.** For fixed $\alpha>0$, with $j_{\alpha,1}$ the
first positive zero of $J_\alpha$,

$$
 \lim_{N\to\infty} N^d\mu_N=\frac{2^d}{d}j_{\alpha,1}^{\,d}.
$$

Indeed $1-R\sim j_{\alpha,1}^2/(2n^2)$ by the
[Mehler–Heine formula](https://dlmf.nist.gov/18.11#ii) and
simplicity of the Bessel zero. One can use locally uniform convergence
and the sign on the compact interval before that zero.
Also $C(1-h)\sim 2^\alpha h^{\alpha+1}/(\alpha+1)$.
Squeeze the even degrees between their odd neighbors.

For integer $d>2$ the pushforward of uniform probability on
$S^d$ by any unit coordinate is $w(t)\,dt/M(-1,1)$. Thus
$\mu_N/M(-1,1)$ is the exact answer in the zonal class of
Yudin's spherical problem. The full-space [local classification](SphericalCaps.md)
shows that these profiles also resist small nonzonal perturbations.
The unrestricted global problem remains open here.

### Earlier results

* [Arestov and Raevskaya (1997)](https://www.mathnet.ru/eng/mzm1615)
  obtain exact answers for **Lebesgue length** and a class of
  mean weights. The area weight in the present problem vanishes
  at both endpoints.
* [Deikalova (2006)](https://elar.urfu.ru/handle/10995/24601),
  (2)–(4), (7) and §2.3, gives the order for the full and zonal
  spherical problems and uses the odd Gegenbauer profile.
* [Tikhanovtseva (2010)](https://www.mathnet.ru/eng/timm664)
  solves the same-weight quadratic case, including the asymmetry.
  [Kuznetsov and Tikhanovtseva (2012)](https://www.mathnet.ru/eng/timm880),
  Theorems 1–3, bound the number of intervals and solve the cubic
  case. We use their two-root idea, Lemma 3, below.
  [Tikhanovtseva (2014)](https://www.mathnet.ru/eng/timm1049),
  (0.4)–(0.5) and §2, proves the order $N^{-d}$. The constant in
  Corollary 2 already occurs in her upper estimate.
* [Ismoilov, Corollaries 4–5](https://arxiv.org/pdf/2606.02299v1#page=7)
  gives the sharp centered radius and single-cap area bounds.
  [The earlier local paper, §§1–2](SphericalCaps.md#2-nodes-and-motion)
  optimizes $E$ and gives an improved upper bound. Its latitude
  tilt uses an extra coordinate. Here the competitors and all
  variations are one-dimensional. We prove the lower bounds and
  uniqueness for arbitrary sign sets in this class.

## 2. Moving quadrature rules

We use the standard [Jacobi identities](https://dlmf.nist.gov/18.9)
and [differential equation](https://dlmf.nist.gov/18.8), in our
normalization

$$
 \begin{aligned}
 pU_j'&=j(U_{j-1}-tU_j)=(j+d-1)(tU_j-U_{j+1}),\\
 pU_j''-dtU_j'+\lambda_j U_j&=0,\qquad \lambda_j=j(j+d-1).
 \end{aligned}                                                \tag{2}
$$

Here and below ordinary polynomial derivatives use $t$. In particular
$U_j'(1)=\lambda_j/d$. The zeros are simple and interior by
orthogonality for a positive weight on $(-1,1)$.

### The even rule

Write $T=U_k/U_n$. Its partial fractions have a positive linear
leading term and strictly negative residues by (2). On each
branch $T'>0$, with $T(-1)=-1$, $T(1)=1$ at the two ends.
Let $t_1(s)<\cdots<t_k(s)$ solve $T(t)=s$, so $a_s=t_1(s)$,
$b_s=t_k(s)$ and $a_s=-b_{-s}$. Put

$$
 r=b_{-1},\qquad \rho=b_0,\qquad X=p^{d/2}=p w.
$$

We have $a_{-1}=-1$, $R<r<\rho$ and $b_1=1$.
In particular $r$ is the largest zero of $P_n^{(\alpha,\alpha+1)}$,
since $D_{-1}/(1+t)$ is orthogonal through degree $n-1$ for
the weight $(1+t)w$.
Every nonextreme node stays in $(-R,R)$. The nodes of $D_s$
support a positive quadrature rule exact through degree $2n$.
Indeed divide by $D_s$, use orthogonality of $D_s$ through
degree $n-1$ and interpolate the remainder. Testing a squared
cardinal polynomial proves positivity. Likewise the Gaussian
rule at the zeros of $U_n$ is positive and exact through $2n-1$.
Both profiles in Theorem 1 have mean zero by these rules.

For an interior node $t=t_i(s)$ formula (2) gives

$$
 G(s,t)=k+Bs^2-Kst,\qquad
 \frac{dt}{ds}=\frac{p(t)}{G(s,t)},\qquad
 v_i(s)=w(t)\frac{dt}{ds}=\frac{X(t)}{G(s,t)}.                \tag{3}
$$

On $0\le s<1$ we have $G(s,t_i)>1-s^2$.
In fact $b_s$ is strictly convex by the negative residues of $T$
on its last branch. Its endpoint slope is $d/K<1$ by (2), so
$b_s>s$ and $b_s'\le(1-b_s)/(1-s)$. Hence
$(1-s^2)/G(s,b_s)\le(1+s)/(1+b_s)<1$. Use $t_i\le b_s$.
Reflection gives the analogous bound for negative $s$.

We record the flux identity of
[the local paper, (9)](SphericalCaps.md#the-two-boundary-fluxes)
in a form valid for any two nodes $x=t_i<y=t_j$.
Write $G_x=G(s,x)$ and similarly for $y$. Differentiating (3)
and clearing denominators gives

$$
 \frac{d}{ds}\log\frac{v_j}{v_i}
 =
 \frac{(y-x)(k^2-B^2s^2)}{G_xG_y}
 \left(2-\frac{1-s^2}{G_x}-\frac{1-s^2}{G_y}\right).           \tag{4}
$$

Thus $v_k/v_1$ increases from 1 to its maximum at $k/B$,
then decreases to zero at 1 since $w(1)=0$ and $b'_1=d/K$.
As $E'=v_1-v_k$, this proves all the scalar minimization
claims in Theorem 1, including $E''(s_*)>0$. At the peak
$s=k/B$, $G(s,t)=Ks(1-t)$, so speed ratios are ratios of

$$
 H(t)=(1+t)w(t).                                             \tag{5}
$$

### The odd rule

Let $u_1<\cdots<u_n=R$ be the zeros of $U_n$. For $q>0$
take the nodes $-1$ and the $n$ zeros $\xi_i(q)$ of
$U_n-q(1-t)U_n'$. Put

$$
 F(t)=(1-t)\frac{U_n'(t)}{U_n(t)}
      =\sum_{j=1}^n\frac{1-u_j}{t-u_j}-n .
$$

On each branch to the right of $u_i$, $F$ decreases strictly
from infinity to zero at the next critical point of $U_n$,
or at 1 for $i=n$. The equation $F=1/q$ moves each $\xi_i$
strictly right from $u_i$ to that end as $q$ runs from zero to
infinity. In particular $F(r)=B$ and $F(\rho)=B\rho/(1+\rho)$
by (2).

The rule is exact through degree $2n-1$. Its node polynomial
$(1+t)U_n-qpU_n'$ is orthogonal through degree $n-2$ by
integration by parts, since $X'=-dtw$. Division and interpolation
apply as before. For the $n$
moving nodes, test $1+t$ times the square of each cardinal
polynomial on those $n$ nodes to prove positivity. For $-1$ test
$(1-t)U_n'-U_n/q$. Its integral is independent of $q$, and its
value at $-1$ has constant nonzero sign by (2). For the limiting rule
at $q=\infty$ the same division proof works and the test
$(1-t)(U_n')^2$ gives a positive weight at $-1$. Thus the ratio
of that integral to that value is positive throughout.


## 3. From node motion to the global minimum

We state the three comparisons needed in the argument. Their
proofs occupy §§4–7.

**Lemma 3 (motion on the right).** If $1<i<k$, $t_i(0)\ge0$
and $0<s\le1$, then

$$
 M(t_i(0),t_i(s))>M(\rho,b_s).                              \tag{6}
$$

**Lemma 4 (odd motion).** If $i<n$ and $q>0$, then

$$
 M(u_i,\xi_i(q))>M(R,\xi_n(q)).                              \tag{7}
$$

From either end of any Gaussian gap $(u_i,u_{i+1})$ to its
critical point the mass is strictly greater than $C(R)$.

**Lemma 5 (even spacing).** For $n\ge2$, all $-1\le s\le1$
and all $i<k$,

$$
 M(t_i(s),t_{i+1}(s))>C(r).                                \tag{8}
$$

### The sign pattern

Ignore isolated zeros when describing the positive intervals.
Call an interval at either end a cap. An extremizer has at most
one bounded interval, by which we mean a positive interval with
both endpoints in $(-1,1)$. We give the argument for the
degree-at-most convention.

At a crossing, set $\sigma=1$ for a downward change of sign and
$\sigma=-1$ for an upward one. Move one copy of each of two
crossings $a<b$, keeping all other factors fixed. This works
also for multiple odd roots, since the remaining copies have
even multiplicity. The mean $m$ is affine in each variable.
Neither mean derivative can vanish, since the corresponding
root could then move alone to decrease area. The area derivatives
are $\sigma_a w(a),\sigma_b w(b)$. For a stationary Lagrangian
area $+\ell m$ we obtain

$$
 \ell m_{ab}=\frac{\sigma_b w(b)-\sigma_a w(a)}{b-a}
$$

by subtracting the two stationarity equations. The second
derivative on the tangent vector
$(1/(\sigma_a w(a)),-1/(\sigma_b w(b)))$ is nonnegative.
For two downward changes this yields, with $Z=1/w$,

$$
 Z'(a)+Z'(b)\le 2\,\frac{Z(b)-Z(a)}{b-a}.                   \tag{9}
$$

The reverse holds for two upward changes. This is the two-root
test of [Kuznetsov and Tikhanovtseva, Lemma 3](https://www.mathnet.ru/eng/timm880).
The left side minus the right side equals
$\int_a^b (t-a)(b-t)Z'''(t)\,dt/(b-a)$.
The power series of $(1-t^2)^{-\alpha}$ makes $Z'''$ odd and
strictly increasing, so this difference has the sign of $a+b$
by pairing about the midpoint. Two bounded intervals would
give a nonnegative sum of their left ends and a nonpositive
sum of their larger right ends. This proves the assertion.

In odd degree there cannot be two caps, even in the presence
of a bounded interval. First a pole inside the closure of a
positive cap cannot be a root. For example, if $f=(1+t)G$,
then $G>0$ immediately to the right of $-1$. If $\int G w=0$,
move that root inward. Otherwise shift the factor by a small
constant giving positive mean. This adds no positive area.
Subtracting the new average removes area near a crossing,
again impossible. Reflection handles the other pole.

With both caps present write $f=S J^2 L$ where $S$ is the signed
product of one factor for each crossing, $J^2$ takes all remaining
interior zeros and $L>0$ on the closed interval. The degree budget
for $L$ is odd and at least one. The functional
$P\mapsto\int S J^2 P w$ vanishes on this whole budget.
Otherwise a small variation of $L$ could give positive mean
with unchanged positive set, followed by a constant subtraction.
Thus $S J^2(1+v t)$ is also an extremizer for $|v|<1$. At a
crossing $a$ its mean derivative on moving that factor is
$-(1+va)I_a$, where $I_a=\int (S/(t-a)) J^2 w\ne0$ by the
single-root argument at $v=0$. For two crossings the ratio of
the derivatives varies with $v$, contradicting stationarity
with the fixed area gradient.

### How to use the rules

For each parameter there must be a node in the closure of the
positive intervals, apart from possibly finitely many parameters.
Indeed otherwise the positive quadrature and zero mean force
all the sampled values to vanish. Even one strictly moving
node can hit a root of the fixed polynomial at only finitely
many parameters. The covering statement with closed intervals
therefore holds by continuity throughout. For the odd rule,
when the left cap is absent the fixed pole can always be
discarded in this argument, since its sampled value is nonpositive.

In odd degree reflect to put any cap on the right. If only that
cap occurs, with boundary $c$, write $f=(t-c)G$, $G\ge0$.
If $c>R$, the Gaussian rule forces $G$ to vanish at all $n$
nodes, using at least $2n$ degrees. At $c=R$ the other $n-1$
nodes exhaust the budget and give the stated polynomial.
A smaller $c$ costs more.

Suppose there is a bounded interval $(l,h)$ and put $c=1$ if
there is no cap. Cost at most $C(R)$ forces $c>R$.
For all $q$ with $\xi_n(q)<c$ a moving node must be in $[l,h]$.
At $q=0$ this interval contains some $u_i$ by continuity. By
Lemma 4 no other branch can ever meet it. Indeed the preceding
branch ends at a critical point more than $C(R)$ to its left
in mass, and the next one starts still farther away on the right.
If $i=n$, this would require $h\ge c$, impossible. For $i<n$
let $\xi_n$ tend to $c$. By (7) at the limiting parameter if
$c<1$, or by the strict critical-point estimate if $c=1$,
the bounded interval costs more than $M(R,c)$. This excludes it.
The linear case is immediate.

In even degree the quadratic case follows from
[Tikhanovtseva's theorem](https://www.mathnet.ru/eng/timm664)
and §2, since the exterior roots have product $-1/(d+1)$,
exactly the family $D_s$ up to a scalar, and the linear
cost is larger because $E(s_*)<C(r)<C(0)$. Suppose now $n\ge2$. At cost at most $E(s_*)$
each cap has area less than $C(r)$. Write their inner boundaries
as $a_u$ on the left and $b_v$ on the right, taking $u=-1$
or $v=1$ for a missing cap. If $u\ge v$, the caps alone cost
at least $E(u)$, strictly more for $u>v$. Equality in the problem
requires $u=v=\pm s_*$ and no bounded interval. The rule at $u$
forces vanishing at the $k-2$ interior nodes as well as the two
boundaries. Those $k-2$ zeros cost at least two degrees each.
This gives the required polynomial.

If $u<v$, the caps cannot cover any parameter in $(u,v)$.
The unique possible bounded interval must cover them all.
By (8) it cannot contain two nodes for the same parameter.
The finitely many closed sets where each node is in its closure
cover $[u,v]$ and are pairwise disjoint. Connectedness gives a
single index $i$ throughout. The two extreme indices are impossible
because they touch a cap boundary at $u$ or $v$ (possibly a pole).

For $s\le0$ every interior node has $v_i(s)>v_k(s)$, since
$|t_i|<R<b_s$ and $G(s,t_i)\le G(s,b_s)$. For $s\ge0$ the
reflected statement gives $v_i(s)>v_1(s)$. Thus if $v\le0$,
the interval costs more than $M(b_u,b_v)$, raising the total
above $E(u)$. If $u\ge0$ use $E(v)$ instead. For $u<0<v$,
reflect if needed so $t_i(0)\ge0$. The speed comparison on
$[u,0]$ and (6) on $[0,v]$ again give a cost above $E(u)$.
This proves Theorem 1 given the three lemmas.


## 4. Distances in the mass coordinate

Here $U=U_n$ with $n\ge2$. Use $dz=w(t)\,dt$ and put

$$
 W=p^{d-1}=p w^2,\qquad P=W U_z=X U',\qquad
 A=\frac{\lambda_n C(R)^2}{W(R)}.
$$

Then $P_z=-\lambda_n U$, $X_z=-d\,t$ and $X$ is concave in
$z$. We need the bounds

$$
 A\le 1.815\quad(n\ge3),\qquad
 A<\frac{\pi^2}{6}\left(1+\frac1{d+1}\right)\quad(n=2).
                                                               \tag{10}
$$

In particular $A<\pi^2/4$. On a Gaussian gap $W\ge W(R)$.
From a zero of $U$ to the critical point, integration by parts
and the Dirichlet–Neumann Wirtinger inequality give a mass of
at least $\frac\pi2\sqrt{W(R)/\lambda_n}>C(R)$, proving the
last assertion of Lemma 4. The same calculation works from
either end. One can obtain this version of Wirtinger by even
reflection at the Neumann end.

To prove (10) set

$$
 c=C(R)/w(R),\qquad \gamma=\frac{d R C(R)}{X(R)},\qquad
 \beta=2-2/d.
$$

Write $\bar t$ for the weighted average of $t$ on $[R,1]$.
Integrating $X'$ gives $\gamma=R/\bar t$. Since $w$ decreases,
$\bar t\le(1+R)/2$. Also $C(t)/w(t)$ decreases for $t\ge R$
by log concavity, on integrating $w(t+h)/w(t)$ in $h\ge0$
with zero extension. Thus $\bar t-R=\int_R^1 C(t)\,dt/C(R)\le c$,
so

$$
 \gamma\ge\frac{2R}{1+R},\qquad
 \gamma+\gamma^2\frac{p(R)}{dR^2}\ge1.
$$

We have $R^2=1/(d+1)$ for $n=2$ and $R^2\ge3/(d+3)$ for
$n\ge3$ by (2) and interlacing. Hence $\gamma>.618$ for
$n=2$ and $\gamma>.79$ for $n\ge3$.

Use inward mass $v=C(t)$ on $[R,1]$ and put $D=C(R)$.
For $V=D-v$ the ground state identity gives

$$
 \int_0^D (W V_v^2-\lambda_n V^2)\,dv
   =\int_0^D W U^2 ((V/U)_v)^2\,dv\ge0 .
$$

Integrate first on a truncated interval. The boundary term
$W U_v V^2/U$ vanishes at 0 since $W U_v=-X U'$ there in
the limit and $U(1)=1$. At $D$, $V$ and $U$ vanish simply.
For $u=1-v/D$ concavity gives $X(t)/X(R)\le1-\gamma u$.
As $W=X^\beta$ and $1<\beta<2$, we get

$$
 \begin{aligned}
 A&\le3\int_0^1(1-\gamma u)^\beta\,du\\
  &\le 3\left(1-\frac{\beta\gamma}2+
                     \frac{(\beta-1)\gamma^2}3\right).
 \end{aligned}                                                \tag{11}
$$

The second inequality uses the tangent bound on
$(1-\gamma u)^{\beta-1}$. The result decreases in $\gamma$ and
in $\beta$ on the indicated ranges. For $n\ge3$ use $.79$ and 1.
For $n=2$ use $.618$ and $2-2/d$ to get less than
$1.528+1.091/d<(\pi^2/6)(1+1/(d+1))$. This proves (10).

Two further consequences will be useful. For $y>R$, set $L=M(R,y)$.
The last partial fraction of $U'/U$ and monotonicity of $w$ give

$$
 F(y)\ge\frac{1-y}{y-R}\ge\frac{C(y)}L .
$$

At $r$ and $\rho$ this implies

$$
 C(r)\le\frac{B}{B+1}C(R),\qquad
 C(\rho)\le\frac B{B+2}C(R).                                \tag{12}
$$

For the other direction we have

$$
 F(y)L\le(1-R)w(R)\left(1-\frac{L}{w(R)p(R)}\right).           \tag{13}
$$

Indeed write $h=y-R$. The sum of the other terms of $U'/U$
at $R$ is $D_0=dR/(2p(R))$ by (2), and they decrease to the
right. Log concavity gives

$$
 L\le w(R)h\,\frac{1-e^{-2v}}{2v}
     \le\frac{w(R)h}{1+v},\qquad v=\frac{\alpha R h}{p(R)}.
$$

The last step follows from $\tanh v\le v$ for $v<1$ and is
immediate for $v\ge1$. Multiply by
$(1-y)(1/h+D_0)$. The remaining factor is at most

$$
 \left(1-\frac h{1-R}\right)
 \left(1+\frac{R h}{p(R)(1+v)}\right)
 \le 1-\frac h{p(R)} .
$$

Use $h\ge L/w(R)$ to finish (13).


## 5. The right half of the even rule

We prove Lemma 3. Write $x=t_i(s)$, $y=b_s$, with
$x_0=t_i(0)\ge0$, $1<i<k$. In particular $k\ge3$.

### A speed comparison for $d\ge 27/10$

By (4) it suffices to show that $H(y)\le1$ at $s=k/B$.
Indeed $\log H$ is strictly concave and $H(0)=1$, so then
$H(x)>H(y)$ for $0<x<y$. This proves $v_i>v_k$ throughout
$[0,1)$.

For $d\ge4$ we have $y\ge\rho\ge\sqrt{3/(d+3)}$.
The function $H$ decreases beyond $1/(d-1)$, and at this lower
bound for $y$ it is already less than 1 for $d=4$ and decreases
as $d$ increases. For the power factor, differentiate
$(d-2)\log(d/(d+3))$ and use $\log(1+3/d)>3/(d+3)$.

For $27/10\le d\le4$, convexity of $b_s$ and $b'_1=d/K$ give

$$
 y\ge1-\frac{d(d-2)}{K B}\ge1-\delta,\qquad
 \delta=\frac{d(d-2)}{(d+4)(d+1)}.
$$

Here $0<\delta\le1/5$ and $1-\delta>1/(d-1)$.
Thus $H(y)\le(2-\delta)[\delta(2-\delta)]^\alpha$.
This bound decreases with $\alpha$. In fact $\delta$ increases
and $\delta/\alpha$ decreases, so the logarithmic derivative
is at most $\log(9/25)+1<0$. At $d=27/10$ the bound is less
than one by raising to the twentieth power.

### A displacement comparison for $2<d\le 27/10$

Here we prove the stronger unweighted inequality

$$
 t_i(s)-x_0\ge b_s-\rho\qquad (0\le s\le1).                  \tag{14}
$$

This gives the strict inequality in (6) for $s>0$ since $0\le x_0\le t_i(s)<\rho$
and $w$ is strictly decreasing there.

First $y-x$ attains its maximum at an endpoint. By (3) its
derivative has the sign of

$$
 \frac{Ks}{k+Bs^2}-\frac{x+y}{1+xy}.
$$

For $s\ge k/B$ the first fraction is at least 1. Before that
point compare inverse hyperbolic tangents. The derivative of
the second transformed fraction equals $1/G_x+1/G_y<2/(1-s^2)$.
That of the first is

$$
 \frac{K(k-Bs^2)}{(1-s^2)(k^2-B^2s^2)}\ge\frac{K/k}{1-s^2}.
$$

Hence the sign can change only from negative to positive.
It remains to show $t_i(1)-x_0\ge h$ for $h=1-\rho$.
When $k=3$ the only such $x_0$ is 0. By (2),
$t_i(1)=1/(1+\sqrt{d+4})>1-\sqrt{3/(d+3)}=h$, as can be
checked at the upper endpoint $27/10$.

Suppose $k\ge4$. We first show

$$
 \rho\ge\cos\frac{\pi}{k+1},\qquad 1-x_0\ge\frac{17}5 h.     \tag{15}
$$

For the first bound the largest zero decreases with $d\ge2$.
Indeed the symmetric tridiagonal recurrence matrix for $U_k$
has zero diagonal and consecutive off-diagonal entries

$$
 \sqrt{\frac{j(j+d-2)}{(2j+d-3)(2j+d-1)}},\qquad 1\le j<k.
$$

This follows from (2), or the three-term recurrence obtained
by equating its first two expressions. Each entry decreases
with $d$ by logarithmic differentiation, and the maximum
Rayleigh quotient can use a nonnegative vector. At $d=3$ use
$U_k(\cos\theta)=\sin((k+1)\theta)/((k+1)\sin\theta)$.

Write $\theta_1=\arccos\rho$, $\theta_2$ for the next zero
angle and $J=k+(d-1)/2$. Equation (2) gives for
$Y=(\sin\theta)^{(d-1)/2}U_k(\cos\theta)$

$$
 Y''+\left(J^2+\frac{(d-1)(3-d)}{4\sin^2\theta}\right)Y=0 .
$$

On $[\theta_1,\theta_2]\subset(0,\pi/2]$ the coefficient is
at most $J^2+1/(4p(\rho))$. Also
$J^2 p(\rho)\ge\lambda_k p(\rho)\ge d(1+\rho)>3.6$
by retaining the last term of $U_k'(1)/U_k(1)=\lambda_k/d$.
Dirichlet Wirtinger gives
$\theta_2-\theta_1>.96\pi/J\ge .96\theta_1$.
Since $\sin(.98\theta_1)\ge .98\sin\theta_1$,

$$
 \frac{1-x_0}{h}
 \ge\frac{\sin^2(\theta_2/2)}{\sin^2(\theta_1/2)}
 \ge (.98)^2\,2(1+\rho)>\frac{17}5 .
$$

Now put $z=x_0+h$ and $u=h\sqrt{\lambda_k/p(z)}$.
For $h\le z\le1-2.4h$ we claim

$$
 1+z-kh-\frac{4\lambda_k h^2}{\pi^2(1-z)}>0.                 \tag{16}
$$

The left side is concave in $z$. At $z=h$ and $z=1-2.4h$
we need respectively

$$
 (k-1)h+\frac{.406\,\lambda_k h^2}{1-h}<1,\qquad
 (k+2.4)h+\frac{.406\,\lambda_k h}{2.4}<2 .
$$

We used $4/\pi^2<.406$. For $k=4$ insert $h<.191$ from (15)
and $\lambda_k\le22.8$. For $k\ge5$, insert
$h<5/(k+1)^2$ and $\lambda_k<(k+1)^2$. The resulting upper
bounds decrease starting at 5 and are less than 1 and 2 there.

In particular $u<\pi/2$. Until its first critical point after
$x_0$, the logarithmic derivative $L=U_k'/U_k$ satisfies

$$
 L'\ge-\lambda_k/p(z)-L^2\qquad (x_0<t\le z),
$$

by (2) and $t\ge0$. Integrating the arctangent inequality
from $L=+\infty$ shows the critical point is beyond $z$ and

$$
 h L(z)\ge u\cot u\ge1-4u^2/\pi^2>kh/(1+z).
$$

For the middle bound, $(1-u\cot u)/u^2$ increases to $4/\pi^2$
by the [cotangent partial fractions](https://dlmf.nist.gov/4.22#E3).
The last inequality is (16). On the nodal gap to the right
of $x_0$, $1/T(t)=t+p(t)L(t)/k$ starts at positive infinity and decreases.
Its residue at each zero $z_j$ of $U_k$ is $p(z_j)/k$ by (2). Since $1/T(z)>1$, the node for
$s=1$ lies beyond $z$. This proves (14) and Lemma 3.

### Transfer to a Gaussian node

The proof just given uses any $k\ge3$. Consequently for $n\ge3$
we can apply (6) with $k$ replaced by $n$. Start at $u_i\ge0$,
$i<n$, and at $R$. Move both to the right by the same mass
$0<L<C(R)$ to $x,y$. In the even rule for $U_n/U_{n-1}$ the
last node reaches $y$ at some $s\in(0,1)$. By (6) the node
starting at $u_i$ has already passed $x$. Hence

$$
 \frac{U_{n-1}(x)}{U_n(x)}>\frac{U_{n-1}(y)}{U_n(y)},\qquad
 F(x)>F(y),                                                 \tag{17}
$$

using $F(t)=n(U_{n-1}(t)/U_n(t)-t)/(1+t)$ and $F(y)>0$.
By strict decrease of $F$ on its branches this gives (7)
for all such $i$.


## 6. The negative half of the odd rule

We finish Lemma 4. We first give a speed test useful for small
$R$, then prove a cumulative comparison for the remaining range.
Set $\lambda=\lambda_n$. At $t=\xi_i(q)$ equation (2) gives

$$
 \begin{aligned}
 a&=1+q+\lambda q^2,\qquad b=1-(d-1)q-\lambda q^2,\\
 g_t&=a+bt,\qquad
 \xi_i'=p(t)/g_t,\qquad V_i=w(t)\xi_i'=X(t)/g_t .
 \end{aligned}                                                \tag{18}
$$

The denominators are positive by $F'<0$. Put $x=\xi_i$,
$y=\xi_n$ with $i<n$. Since $|x|\le R<y$, we have $V_n<V_i$
for $q\le1/B$, when $b=(1+nq)(1-Bq)\ge0$. Differentiation
as in (4) gives

$$
 \frac{d}{dq}\log\frac{V_n}{V_i}
 =
 \frac{(y-x)(2-(d-2)q)}{g_xg_y}
 \left[1+2\lambda q-(a-b)\left(\frac1{g_x}+\frac1{g_y}\right)\right].
                                                               \tag{19}
$$

For $q\ge1/B$ the bracket is positive. Indeed the polynomial
defining the moving roots has fixed value at 1 and leading
coefficient proportional to $1+nq$. Hence

$$
 \sum_j\frac{1+\xi_j}{g_{\xi_j}}
 =\sum_j\frac{\xi_j'}{1-\xi_j}=\frac n{1+nq}.
$$

Use $(a-b)/g_t=1-b(1+t)/g_t$ and $b\le0$ to bound the bracket
below by $\lambda q+n-1$. Thus the maximum ratio on this range
is at $q=1/\alpha$, where $a=-b$ and $V_n/V_i=H(y)/H(x)$.

A sufficient condition there is

$$
 \xi_1+\xi_n\ge 2/(d-1).                                    \tag{20}
$$

Indeed $(\log H)'=(1-(d-1)t)/p(t)$. Pair the integrand on
$[x,y]$ around its positive midpoint. The right member has
larger absolute argument and hence larger $1/p$. Under (20)
the integral is strictly negative.

For $n\ge3$ and $R\le .46$, we have $d\ge11$ because
$R^2\ge3/(d+3)$. At $q=1/\alpha$,
$y-R\ge 2(1-R)/d$ by the last partial fraction of $F$.
To verify (20) put

$$
 h=\frac2d\left(R+\frac1{d-1}\right),\qquad
 D_0=\frac{dR}{2p(R)}.
$$

Then $h<R$, $\alpha h\le1/2$ and $D_0 h\le1/3$, the last
by $.46(.46+.1)/(1-.46^2)<1/3$. The sum of reciprocals of
the distances of the other zeros from $-R$ is $D_0$ by (2).
At $-R+h$ that sum is at most $D_0/(1-D_0h)$, with no
intervening zero. Consequently

$$
 h F(-R+h)\ge(1+R-h)\left(1-\frac{D_0h}{1-D_0h}\right)
 \ge\alpha h .
$$

Thus $\xi_1+R\ge h$ and (20) holds.

For $n=2$, the two moving zeros at the peak have sum $4/(d+2)$,
so (20) applies for $d\ge4$. For $2<d<4$ the quadratic equation
for the nodes gives

$$
 \frac{x+R}{y-R}=\frac{R(1+R)}{y-R^2}
 >\frac1{1+\alpha R(y-R)/p(R)} .
$$

After clearing denominators the comparison is affine in $y$.
At $R$ it is strict, and at 1 it uses
$R+(\alpha+2)R^2=R+(1+R^2)/2>1$ since $R\ge1/\sqrt5$.
Now $M(-R,x)\ge(x+R)w(R)$, and the exponential bound in the
proof of (13) proves (7).

### A cumulative estimate

Assume $n\ge3$, $R\ge .46$ and $t_0=u_i<0$. For
$0<L<C(R)$ move $t_0,R$ to the right by equal mass $L$, to
$x,y$ respectively. By (10) the segment from $t_0$ is before
the next critical point. Hence $x\le0$ by symmetry and
interlacing. Normalize $U_n$ so that $P=1$ at $t_0$. In mass
starting there, $P_{zz}=-\lambda P/W$ and $P_z(0)=0$.
As $W\ge W(t_0)\ge W(R)$, comparison with the cosine gives

$$
 1\ge P(L)\ge\cos\left(\sqrt{\lambda/W(R)}\,L\right)
 \ge\cos\sqrt A .
$$

Indeed with $Q(z)=\cos(\sqrt{\lambda/W(R)}\,z)$ the Wronskian
$P_z Q-P Q_z$ has nonnegative derivative and starts at zero.
Thus $P/Q$ is nondecreasing up to $L$. Also $1/W=p/X^2$.
Use $p\le p(x)$ and the chord under the concave function $X$
to get

$$
 U_n(x)=\int_0^L\frac{P}{W}\,dz
 \le\frac{p(x)L}{X(t_0)X(x)},\qquad
 F(x)L\ge\cos\sqrt A\,\frac{X(t_0)}{1+x}.                    \tag{21}
$$

Write $l=L/w(R)$. Then $x\le t_0+l$. By (13) and (21) we
only need

$$
 (1-R)w(R)(1-l/p(R))\,\frac{1+t_0+l}{X(t_0)}<\cos\sqrt A .
$$

The last quotient is log convex as a function of $t_0$ on
$[-R,0]$, since $X(t)=(1-t)^{d/2}(1+t)^{d/2}$.
At $-R$, maximizing the resulting quadratic in $l$ gives
the first term below. At 0, $(1+l)(1-l/p(R))\le1$, and
$1/w(R)\ge1+\alpha R^2\ge5(1-R^2)/2$ by $dR^2\ge3p(R)$.
It remains to check

$$
 Z(R)=\max\left\{\frac{(1-R)(2+R)^2}{4(1+R)^2},
                        \frac{2}{5(1+R)}\right\}<\cos\sqrt A. \tag{22}
$$

Here are rational bounds to keep the small margins explicit.
On each row $[a,b]$ put $g=\max(.79,2a/(1+a))$,
$j=\min(1,2b^2/(3(1-b^2)))$ (take $j=1$ at $b=1$).
Use the right side of (11) at $\gamma=g,\ \beta=2-j$ as $A_0$.
Then $A\le A_0$ and $Z(R)\le Z(a)$. The middle column is
rounded down from $1-A_0/2+A_0^2/24-A_0^3/720$ and the last
up from $Z(a)$.

| Range | Lower bound on $\cos\sqrt A$ | Upper bound on $Z$ |
| --- | --- | --- |
| $[.46,.48]$ | .391 | .384 |
| $[.48,.53]$ | .377 | .366 |
| $[.53,.62]$ | .343 | .322 |
| $[.62,.70]$ | .295 | .249 |
| $[.70,.75]$ | .269 | .236 |
| $[.75,1]$ | .258 | .229 |

Thus $F(x)>F(y)$ and strict decrease gives (7). Together with
(17) and the critical-point estimate in §4 this proves Lemma 4.


## 7. Spacing of simultaneous nodes

It remains to prove Lemma 5. By reflection take $s\ge0$.
Let $V=U_k$ with zeros $z_i=t_i(0)$ and let $e_i$ be the
critical point between $z_i,z_{i+1}$. Since
$1/T=t+pV'/(kV)$ decreases on that gap and equals $e_i<1$
at $t=e_i$, we have

$$
 t_i(s)\le t_i(1)<e_i<z_{i+1}\le t_{i+1}(s).
$$

All $e_i$ lie in $(-R,R)$, since $p V'/V=-kR$ at $R$
in the last gap and by reflection at the other end.
The zeros $z_2,\ldots,z_{k-1}$ are also there. Thus if
$i<k-1$, Wirtinger on $[e_i,z_{i+1}]$ gives mass at least
$\frac\pi2\sqrt{W(R)/\lambda_k}$. This exceeds $C(r)$.
Indeed by (12) it suffices that

$$
 \frac{(n+1)B}{n(B+1)} A < \pi^2/4,                         \tag{23}
$$

which follows from (10), using $(n+1)/n\le4/3$ for $n\ge3$.

Consider the last gap. For $d\ge27/10$ we proved in §5 that
$v_{k-1}>v_k$ throughout $[0,1)$. Thus its mass is minimized
at $s=1$, where it is $C(t_{k-1}(1))>C(r)$.

Let $2<d\le27/10$ and put $t=t_{k-1}(1)$. We will show
$M(t,\rho)>C(r)$. For $n=2$, the roots other than 1 of $D_1$
solve $(d+3)x^2+2x-1=0$. Thus $r-t=2/(d+3)>1-\rho$ since
$\rho=\sqrt{3/(d+3)}$. We have $0<t<r<\rho$, so
$M(t,r)>C(\rho)$ by monotonicity of $w$, as required.

For $n\ge3$ we have $0<t<R<\rho$. Put

$$
 \eta=\frac{k}{B+1},\qquad m=\sqrt{\eta/p(R)},\qquad
 \Theta=\arctan(mR)+\arctan(m(1-R)).
$$

Use $P=X V'$ on $[t,R]$ and take the phase

$$
 \varphi=\arctan\frac{-P}{\sqrt{\lambda_k W(R)}\,V}.
$$

There is no zero of $V$ in this segment. Since $P_z=-\lambda_k V$
and $W\ge W(R)$, one gets
$0<\varphi_z\le\sqrt{\lambda_k/W(R)}$ by differentiation.
At $R$ we have $P/V=-kR w(R)$, and at $t$ the ratio is
$k(1-t)w(t)\ge k(1-R)w(R)$. Hence

$$
 M(t,R)\ge\Theta\sqrt{W(R)/\lambda_k}.
$$

Adding $M(R,\rho)=C(R)-C(\rho)$ and using (12), it suffices
to prove

$$
 \Theta>
 \sqrt{A\frac{\lambda_k}{\lambda_n}}\left(
                \frac{B}{B+1}-\frac{2}{B+2}\right).          \tag{24}
$$

We include details of this last scalar estimate. Since
$\lambda_k/\lambda_n\le(n+2)/n$ and $B\le n+1.7$, the right
side is at most

$$
 1.348\left(1+\frac1n\right)\left(1-\frac{3}{n+3.7}\right).
$$

This expression increases for $n\ge3$ to $1.348$.
On the left, $\Theta<\pi/2$ and

$$
 \tan\Theta=\frac{\sqrt\eta}
 {\sqrt{1-R^2}\,(1-\eta R/(1+R))}.
$$

This increases with both inputs, and
$\eta\ge(n+1)/(n+2.7)$, $R\ge\cos(\pi/(n+1))$ by §5.
For the three ranges use the following strict lower bounds
for $R$ at their left ends. In each row the indicated angle
is smaller than $\Theta$ and larger than the right side of (24).

| $n$ | Lower bound for $R$ | Angle in radians |
| --- | --- | --- |
| $3$ | $.707$ | $1$ |
| $4$ to $8$ | $.809$ | $1.13$ |
| $9$ and above | $.951$ | $1.35$ |

For instance the three lower bounds follow from the exact cosines
at $\pi/4,\pi/5,\pi/10$. To check the angle comparisons one
can square the tangent formula, bounding the sine of each test
angle above by its Taylor polynomial through degree 9 and the
cosine below through degree 10. This proves (24), completing
Lemma 5 and the proof of the theorem.

See the [verification record](WeightedIntervalsVerification.md)
for the scope of the [Lean proofs](WeightedIntervals.lean)
and the [independent numerical checks](WeightedIntervalsChecks.py).
