# Many low Dedekind zeros in shrinking intervals

## 1. Local counts

Odlyzko asks in [Open Problem 6.2, p. 132](https://www.numdam.org/item/JTNB_1990__2_1_119_0.pdf#page=15)
how fast zeros approach the real axis as the degree grows, and how many there are.
On the same page he reports a zero at height $O(1/\log n)$ under GRH.
We give a conditional lower bound for the number of **positive** ordinates
at this scale, and a bound in **every** interval of a specified length.

Let $K$ have degree $n$, absolute discriminant $D$, and $W=n+\log D$.
Write $N(I)$ for the number of nontrivial zeros of $\zeta_K$ with
ordinate in $I$, with multiplicity. Write $m_0=N(\{0\})$.
Assume ERH for this Dedekind zeta function. All logarithms are natural.

**Theorem 1.** Fix $b>3$. For sufficiently large $W$ and

$$
 R_b\le R\le 2\log W+2\log\log W-C_b, \tag{1}
$$

we have both

$$
 N((\pi/R,b\pi/R))\gg_b W/R^3+m_0 \tag{2}
$$

and, uniformly for every $t\ge b\pi/R$,

$$
 N((t-b\pi/R,t+b\pi/R))\gg_b
 W/R^3+\frac{n}{R}\log(1+t^2)+m_0. \tag{3}
$$

All intervals are open. The constants are independent of the signature,
the discriminant and the centre of the interval. In fact in (2) and (3)
one can replace $m_0$ by $N([-u_b/R,u_b/R])$ for a constant $u_b>0$.

* Taking $R=2\log n$ and $3<b<3+2\varepsilon/\pi$ in (2) gives
  $\gg_\varepsilon n/(\log n)^3$ zeros with
  $0<\gamma<(3\pi/2+\varepsilon)/\log n$ as $n\to\infty$.
  This also works with $W$ in place of $n$ as $W\to\infty$.
* For all large $W$, every open interval of length
  $(3\pi+\varepsilon)/\log W$ in the nonnegative half-line contains
  $\gg_\varepsilon W/(\log W)^3$ zeros. Take $R=2\log W$ and
  $3<b<3+\varepsilon/\pi$ in (3). At any fixed $t>0$ the degree
  contribution alone is $\gg_{t,\varepsilon}n/\log W$.
* For each fixed $T>0$ the number of **distinct** ordinates satisfies

$$
 \liminf_{W\to\infty}\frac{\#\{\gamma:0<\gamma<T\}}{\log W}
 \ \ge\ \frac{T}{3\pi}. \tag{4}
$$

Here the liminf is over fields satisfying the hypothesis. Pack
$\lfloor T\log W/(3\pi+\varepsilon)\rfloor$ disjoint open intervals
and then let $\varepsilon$ decrease to zero. No simplicity hypothesis is used.

**Theorem 2 (exact ratio three).** Put $I_R=(\pi/R,3\pi/R)$.
For $R$ above a sufficiently large constant the following bounds hold.

| Upper limit on $R$ | Lower bound for $N(I_R)$ |
| --- | --- |
| $2\log n-C$ | $\gg n/R^4+m_0$ |
| $\kappa\log n$, fixed $0<\kappa<2$ | $\gg_\kappa n/R^3+m_0$ |
| $\kappa\log W$, fixed $0<\kappa<1$ | $\gg_\kappa W/R^3+m_0$ |

The lower threshold may depend on $\kappa$. The last two rows use
trigonometric polynomials that preserve the sign in the ordinate variable
and enlarge the frequency support. Section 5 explains the two different
support thresholds.

## 2. A pair of kernels

Use $\mathcal F G(v)=\int_{\mathbb R}G(x)e^{-i\pi vx}\,dx$.
With $X=x^2$, set

$$
 H(x)=\frac{\cos^2(\pi x/2)}{(X-1)^2},\qquad
 P(x)=-\frac{\cos^2(\pi x/2)}{(X-1)(X-9)},\qquad
 U(x)=H(x)+P(x)=\frac{8H(x)}{9-X}. \tag{5}
$$

Take all removable values by continuity. These even entire functions
are $O((1+|x|)^{-4})$ in each fixed horizontal strip. We have $H\ge0$,
$P\le0$ outside $1<|x|<3$, and $U\le0$ for $|x|\ge3$.
In particular $P(\pm1)=P(\pm3)=U(\pm3)=0$.

Let $K_0=\mathcal F H$, $L_0=\mathcal F U$ and
$J(v)=\sin^3(\pi |v|)$ for $|v|\le1$, extended by zero.
The transforms are even and supported on $[-1,1]$. For $0\le v\le1$
and $w=\pi(1-v)$,

$$
 K_0(v)=\frac{\pi}{4}(\sin w-w\cos w),\qquad
 L_0(v)=K_0(v)-\frac{\pi}{12}J(v). \tag{6}
$$

Indeed the inverse transform is $\tfrac12\int \mathcal F G(v)e^{i\pi vx}\,dv$.
The inverse of $\pi\cos(\pi v)$ on $[-1/2,1/2]$, zero elsewhere, is
$\cos(\pi x/2)/(1-X)$. Half the convolution of that transform with itself
gives $K_0$. For $P$, expand $4\sin^3\theta=3\sin\theta-\sin(3\theta)$
and use
$\int_0^1\sin(j\pi v)\cos(\pi xv)\,dv=j(1+\cos(\pi x))/(\pi(j^2-X))$
for $j=1,3$.

Crucially $0\le L_0\le K_0$ everywhere. In the variable $w$ the derivative
of $4L_0/\pi$ is $\sin w\,(w-\sin w\cos w)\ge0$, and the value at $w=0$
is zero. Also $K_0$ is strictly decreasing on $[0,1]$ and
$K_0(v)=K_0(0)-\pi^4 v^2/8+O(|v|^3)$ with $K_0(0)=\pi^2/4$.

### Sign in the ordinate variable

Put $a=3/b<1$. For $y=0$ or $y\ge b$ use

$$
 G_y(x)=\frac a2\{U(a(x-y))+U(a(x+y))\}-(1-\eta)H(x),
 \qquad \eta=d_b/R^2. \tag{7}
$$

We take $d_b>0$ small and $R$ large. The sup norms on the real line
are uniformly bounded. For $y\ge b$ a positive value is possible only
when $\bigl|\,|x|-y\,\bigr|<b$, and $G_y(0)\le-(1-\eta)$.

For $y=0$ the positive set is contained in $1<|x|<b$.
The outer sign follows from (5). On $0\le x\le1$, $U(ax)\le H(ax)$ and

$$
 \frac{aH(ax)}{H(x)}
 \le a\left(\frac{1+x}{1+ax}\right)^2
 \le \frac{4a}{(1+a)^2}<1.
$$

For the first inequality write $\sqrt{H(x)}$ as
$\sin(\pi(1-x)/2)/((1-x)(1+x))$ and use the decrease of
$\sin u/u$ on $[0,\pi/2]$, with the limiting value at zero.
Thus the inner sign holds for $\eta\le(1-a)^2/(1+a)^2$.
In both cases $G_y(0)\le-1/10$ for all sufficiently large $R$, since
$U(0)=8/9$.

### Sign at prime powers

Write $g_y=\mathcal F G_y$. Then

$$
 g_y(v)=\cos(\pi yv)L_0(v/a)-(1-\eta)K_0(v),\qquad
 g_y(0)=\eta K_0(0).
$$

For some $q_b>0$ we have $K_0(v)-L_0(v/a)\ge q_b v^2 K_0(v)$
on $0\le v\le1$. Indeed use $K_0(v)-K_0(v/a)$, the expansion at zero,
strict decrease on $(0,a]$ and vanishing of $K_0(v/a)$ on $[a,1]$.
For $d_b\le q_b(\log 2)^2/2$ this proves

$$
 g_y(v)\le-\tfrac12 q_b v^2 K_0(v)\quad ((\log 2)/R\le v\le1). \tag{8}
$$

The small positive value at zero captures the discriminant while
missing every prime power. Moreover, for all $v\ge0$,

$$
 g_y(0)-g_y(v)\ge K_0(v)-L_0(v/a)
                  +(1-\cos(\pi yv))L_0(v/a)\ge0. \tag{9}
$$

Both terms will be useful. The first gives a degree contribution even
for $y=0$, and the second detects the distance from the centre.

## 3. Explicit formula

For a field put $r=1$. We also allow the Artin data of Section 6, where
$r$ is the common order of the completed poles at $0,1$.
Use $M=n+\log D$ and $W=M/r$. For even $G$ as above put
$f(z)=G(Rz/\pi)$ and
$\widehat f(u)=\int_{\mathbb R} f(z)e^{-iuz}\,dz=(\pi/R)\mathcal F G(u/R)$.
The completion has factor
$D^{s/2}\prod_{j=1}^n\Gamma_{\mathbb R}(s+\mu_j)$,
where $\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)$ and $\mu_j=0,1$.
For signature $(r_1,r_2)$ the multiplicities are $r_1+r_2$ and $r_2$,
by duplication. Write $\Lambda_V(m)$ for the coefficients of $-L'/L$.

With $\psi=\Gamma'/\Gamma$, the explicit formula is

$$
 2\pi\sum_\gamma f(\gamma)=
 \widehat f(0)\log D+\sum_{j=1}^n A_{\mu_j}
 -2\sum_{m\ge2}\frac{\Lambda_V(m)}{\sqrt m}\widehat f(\log m)
 +2\pi r[f(i/2)+f(-i/2)]. \tag{10}
$$

Here $A_\mu=\int_{\mathbb R}f(z)(\Re\psi((1/2+\mu+iz)/2)-\log\pi)\,dz$.
This is [Carneiro–Finder, Lemma 5](https://arxiv.org/pdf/1504.01833v1#page=7)
with the frequency rescaled and real shifts. The functions have the required
strip decay for each choice of parameters. The sums are over nontrivial
zeros with multiplicities, real ordinates by the hypothesis. The prime
sum is finite. With $c=(1/2+\mu)/2$ we have

$$
 A_\mu=(\psi(c)-\log\pi)\widehat f(0)+
 \int_0^\infty\frac{2e^{-(1/2+\mu)u}}{1-e^{-2u}}
      [\widehat f(0)-\widehat f(u)]\,du. \tag{11}
$$

Indeed subtract $\psi(c)$ in the digamma integral and change variables
to twice $u$. The real difference introduces $1-\cos(zu)$.
The finite second absolute moment of $f$ justifies integration at zero,
and the kernel decays exponentially at infinity. Both possible constants
$\psi(c)-\log\pi$ exceed $-6$, by the quarter-argument values
$-\gamma_{\rm E}-3\log 2\mp\pi/2$ for $\psi(c)$.

Take $G=G_y$ and $t=\pi y/R$. By (9) the integral is nonnegative.
On $1\le u\le2$ its first part is $\gg_b R^{-3}$ by the quadratic gap,
uniformly in $y$. The second part on $0<u\le1$ is

$$
 \gg\frac1R\int_0^1(1-\cos(tu))\frac{du}{u}
 \gg\frac{\log(1+t^2)}R .
$$

Here $L_0(u/(aR))$ is bounded below for $R$ large in terms of $b$.
For $t\le1$ use $1-\cos z\gg z^2$ on $[0,1]$. For $t\ge1$
the integral is positive and continuous and equals $\log t+O(1)$ at
infinity by integration by parts. Decreasing $d_b$ absorbs the possible
loss $6\pi d_bK_0(0)/R^3$ in (11). The coefficients $\Lambda_V(m)$
are nonnegative, so (8) makes the prime term in (10) nonnegative.
The conductor and archimedean terms together are therefore

$$
 \gg_b M/R^3+n\log(1+t^2)/R. \tag{12}
$$

The polar contribution is $O_b(r e^{R/2}/R^4)$ **uniformly in $y$**.
At $z=\pm iR/(2\pi)$ each shifted argument $a(z\pm y)$ has imaginary
part of magnitude $aR/(2\pi)$. Each linear denominator factor in (5)
has modulus at least this large, and the cosine square is $O(e^{aR/2})$.
The unshifted $H$ has the analogous estimate with $a=1$.
Relative to $M/R^3$ the cost is $O_b(e^{R/2}/(RW))$.
This ratio is increasing in $R>2$ and at the upper end of (1) is
$O_b(e^{-C_b/2})$. Increase $C_b$ so at least half of (12) remains.

For the appropriate positive interval $I$, the sign bounds and reflection
symmetry give
$\sum_\gamma f(\gamma)\le2\|G_y\|_\infty N(I)-m_0/10$.
This proves the displayed counts of Theorem 1. For the stronger central
term, $H'$ and $U'$ are bounded on the real line by removability and
(5), so $G_y'$ is uniformly bounded there. Thus $G_y(x)\le-1/20$
for $|x|\le u_b/\pi$ with a fixed sufficiently small $u_b>0$,
uniformly in $y$. In the same upper bound one can subtract
$N([-u_b/R,u_b/R])/20$ in place of $m_0/10$.

**A prime-sensitive refinement.** In (2) and (3) one can add

$$
 R^{-3}\sum_{2\le m\le e^{R/2}}
 \frac{\Lambda_V(m)(\log m)^2}{\sqrt m}
$$

to the lower bound, by keeping (8) up to $v=1/2$ where $K_0$ is
bounded below. For example, each rational prime $p\le e^{R/2}$ splitting
completely contributes at least $n(\log p)^3/(\sqrt p R^3)$ to this
expression in the field case.

## 4. The exact ratio

For the first row of Theorem 2 use $G=P$. Its transform $-\pi J/12$
vanishes at zero and is nonpositive everywhere. On $1\le u\le2$ in (11)
we obtain $A_\mu\gg R^{-4}$ since $\sin(\pi u/R)\ge 2u/R$ for $R\ge4$.
Here and below a restriction of the integral gives a lower bound because
the complementary integrand is nonnegative. The pole cost is
$O(r e^{R/2}/R^4)$, absorbed for $R\le2\log(n/r)-C$.
Use $P(0)=-1/9$ and the same zero-side inequality.

### A second difference for the degree term

Fix $0<\lambda\le1$. For $k=1,2,3$ set

$$
 (c_1,c_2,c_3)=(1,-2,1),\quad h_k=\pi^{-1}\arctan(\lambda/k),
 \quad A_k=(k^2+\lambda^2)^{3/2}.
$$

Define

$$
 Q(x)=1+\frac1{128}\sum_{k=1}^3 c_k A_k\cos(\pi h_k x),
 \qquad B(x)=P(x)Q(x).
$$

Since $\sum |c_k|A_k\le 2^{3/2}+2\cdot5^{3/2}+10^{3/2}<64$,
$1/2<Q<3/2$. Thus $B$ preserves the sign of $P$.
Its transform has support in $[-1-h_1,1+h_1]$ and

$$
 S(v):=-\frac{12}{\pi}\mathcal F B(v)
 =J(v)+\frac1{256}\sum_{k=1}^3 c_k A_k[J(v+h_k)+J(v-h_k)]. \tag{13}
$$

For $0\le v\le1$, let $s=\sin(\pi v)$, $c=\cos(\pi v)$, and
$z_+=\max(z,0)$. The two shifted terms after multiplication by $A_k$ are

$$
 (ks+\lambda c)_+^3,\qquad |ks-\lambda c|^3.
$$

Indeed $v+h_k$ can cross the right endpoint, while $|v-h_k|\le1$.
Both displayed functions are convex in $k$, so their second differences
are nonnegative. For $1\le v\le1+h_1$ the plus shift vanishes
and the minus shift gives $(ks-\lambda c)_+^3$ by the same sine formula.
This is convex as well. Thus $S\ge0$, with $S(0)=0$.
On $[0,1/4]$ the first second difference alone is

$$
 (s+\lambda c)^3-2(2s+\lambda c)^3+(3s+\lambda c)^3
 =12s^3+6\lambda cs^2.
$$

In particular $S(v)\gg\lambda v^2$ there.
It follows from (11) that $A_\mu\gg\lambda/R^3$.
The pole term is $O(r e^{(1+h_1)R/2}/R^4)$.
For fixed $0<\kappa<2$ choose $\lambda$ so $(1+h_1)\kappa<2$.
If $R\le\kappa\log(n/r)$, the pole cost divided by $n\lambda/R^3$
is $O((n/r)^{(1+h_1)\kappa/2-1}/(\lambda R))$.
This proves the second row for sufficiently large $R$.

### A second pair of shifts for the conductor

For $0<\kappa<1$ fix $0<\xi<1/8$ such that $(2+2\xi)\kappa<2$.
Use $\lambda=1$ and replace $Q$ by

$$
 Q(x)+\epsilon\left[-\cos(\pi x/2)+
 A\{\cos(\pi(1+\xi)x)+\cos(\pi(1+2\xi)x)\}\right],
 \qquad \epsilon=d/R^2. \tag{14}
$$

Choose the constant $A$ first. Write
$J_h(v)=(J(v+h)+J(v-h))/2$.
On $[3/4,3/2]$, $J_{1+\xi}+J_{1+2\xi}$ is strictly positive.
The two terms $J(v-1-\xi)$ and $J(v-1-2\xi)$ have arguments in $(-1,1)$ and cannot vanish
simultaneously. By compactness we can take $A>0$ large enough that

$$
 T(v):=J_{1/2}(v)-A(J_{1+\xi}(v)+J_{1+2\xi}(v))\le0
 \quad (v\ge3/4),
$$

using $J_{1/2}(v)=0$ for $v\ge3/2$. Everywhere $T(v)\le1=T(0)$.
For the new test $G$ the transform is
$(\pi/12)(-S+\epsilon T)$. It has support in $[-2-2\xi,2+2\xi]$.
On $[0,3/4]$ we have $S(v)\gg v^2$ by (13) near zero and
$S\ge J$ on $[1/4,3/4]$. Thus for small enough $d>0$ the transform
is nonpositive at $v\ge(\log2)/R$, and its value at zero is $\pi d/(12R^2)$.
Also $\mathcal F G(0)-\mathcal F G(v)\ge(\pi/12)S(v)$.
As before we can decrease $d$ to absorb the possible loss from the constant in (11).
For large $R$ the multiplier in (14) lies between $1/4$ and $2$.
The combined conductor and gamma terms are $\gg M/R^3$, and the pole cost
is $O_\xi(r e^{(2+2\xi)R/2}/R^4)$. This proves the last row by
$R\le\kappa\log W$. In all three tests $-G(0)$ has an absolute positive
lower bound, giving the term $m_0$.

## 5. Two limitations on support

These are obstructions for the tests, without any optimality claim for
the true counts. Suppose $G$ is continuous, even, real,
$O((1+|x|)^{-4})$, with compactly supported transform $g$.

* If $\operatorname{supp}g\subset[-1,1]$, $g(0)=0$ and $G(x)\le0$
  for $|x|\ge3$, then

$$
 -\frac{g''(0)}{2\pi^2}
 =\sum_{j\in\mathbb Z}((2j+1)^2-1)G(2j+1)\le0.
$$

Thus the strict negative curvature that gives a quadratic gain at zero
requires extra bandwidth at this endpoint.

* If $\operatorname{supp}g\subset[-2,2]$, $g(1)\le0$ and
  $G(x)\le0$ outside $1<|x|<3$, then

$$
 \tfrac12(g(0)-2g(1))=\sum_{j\in\mathbb Z}G(2j+1)\le0.
$$

Hence $g(0)>0$ is impossible. In particular the value at zero used
for the conductor term in (14) needs bandwidth greater than two.
In both arguments periodize with period two and evaluate at one.
The periodizations converge uniformly on compact intervals. Their transforms
in the Poisson formulas are continuous with compact support, hence vanish
at its outer endpoints. For the first calculation the transform of
$(x^2-1)G(x)$ is $-g''/\pi^2-g$.

## 6. Artin version and arithmetic inputs

Take a nonzero continuous finite-image complex representation $V$ of
the absolute Galois group of $\mathbb Q$ with pointwise nonnegative
character. Use $n=\dim V$, $D$ the **absolute Artin conductor**,
$r=\dim V^G$, $M=n+\log D$ and $W=M/r$. The average of the character
on the finite image is positive, so $r\ge1$. Reality of the character
gives self-duality. Assume Artin holomorphy for the nontrivial irreducible
constituents and RH for all constituents, including the trivial one.
We use the classical Artin functional equation and local factors, with
the completion of order at most one after removing the poles.
The two real shifts count the eigenspaces of complex conjugation for
$+1,-1$ respectively. The only completed poles are at zero and one,
of order $r$.

For a Frobenius lift $\sigma$ at $p$ and inertia image $I$, including
ramified primes,

$$
 \frac{\Lambda_V(p^k)}{\log p}
 =\operatorname{tr}(\sigma^k\mid V^I)
 =\frac1{|I|}\sum_{h\in I}\chi_V(\sigma^k h)\ge0.
$$

The inertia average is the projector onto the invariants, and $\sigma$
normalizes $I$. This verifies precisely the positivity used in (10).
A transitive permutation action recovers the field case by Artin formalism
and the conductor-discriminant formula. **For a field, ERH for $\zeta_K$
suffices** because its own continuation, functional equation, pole,
nonnegative coefficients and order bound are classical.

For $L(s,V)$, use $W$ as just defined in the upper limits on $R$,
replace $\log n$ in Theorem 2 by $\log(n/r)$, and replace $W/R^3$ in
the lower bounds by $M/R^3$. All other terms in (2), (3) and the table
are unchanged. Formula (4) still holds as $W\to\infty$.
For example take $V=\rho\otimes\rho^\vee$ for irreducible $\rho$.
Here $r=1$, $\chi_V=|\chi_\rho|^2$ and $n=(\dim\rho)^2$.
On any fixed interval $(0,T)$ below the first positive zeta ordinate,
all the counted zeros come from the trace-zero endomorphisms, since the
scalar line contributes exactly $\zeta(s)$. The lower bounds in that
interval therefore apply to the trace-zero factor even though its own
character may change sign.

**Project assumptions.** For the field statement the input is
[OAI.NumberTheory.ERH.extended_riemann_hypothesis at 0364b3e](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L224-L247).
For the Artin variant the project reference is
[Results.base_change_induction_strong_artin at 9924a35](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37639-L37641)
with the local data in [Results.words](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37621-L37625).
See [Model.StrongArtin and Riemann](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23629-L23649)
for the invariant multiplicity, order and critical line after clearing poles,
and [Fam.Gal](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8854-L8860)
for finite and infinite local matching. We take the stated analytic
properties as hypotheses. The challenge file indexes statements and
is not itself a proof.

## 7. Comparisons and verification

* [Odlyzko, §6](https://doi.org/10.5802/jtnb.22) asks the three-part question for
  Dedekind zeta functions. [Tsfasman–Vlăduţ, GRH Theorem 5.1 and Proposition 5.2](https://arxiv.org/abs/math/0205129)
  give the limiting zero distribution for asymptotically exact families
  and qualitative convergence of the lowest height to zero.
* [Omar](https://doi.org/10.4064/aa-95-1-61-65) treats fixed degree.
  [Kala, Theorems 1.1–1.2](https://arxiv.org/abs/2401.10936v1)
  gives explicit alternatives involving the log root discriminant.
  The stronger $O(1/\log D)$ prediction attributed there to Tollis, (2),
  remains outside these estimates.
* [Trudgian and Zuniga Alterman, Theorems 1.1–1.2](https://arxiv.org/abs/2610.16010v2)
  prove unconditionally that $N([0,0.58])\gg n$ for large degree.
  Their introduction discusses the status of Odlyzko's single-zero
  announcements. The shrinking intervals here rely on ERH.
* [Carneiro–Finder, Corollary 3(ii)](https://arxiv.org/abs/1504.01833v1)
  has a GRH gap bound with denominator $\log\log(C^{3/n})$
  for large enough $C^{3/n}$, where $C$ is the analytic conductor.
  [Zhao, Theorems 1–2 and Corollary 1](https://arxiv.org/abs/2511.13898v2)
  gives unconditional bounds and a universal constant.
  At bounded height with bounded root discriminant, $C^{1/n}$ stays
  bounded as $n$ grows. The estimate (3) gives shrinking intervals
  in that regime, with a count and explicit treatment of the central zero.

The [verification record](LowDedekindZerosVerification.md) gives reproduction
commands, the scope of the Lean lemmas, numerical checks and search limitations.
The estimates above are written proofs conditional on the stated inputs.
