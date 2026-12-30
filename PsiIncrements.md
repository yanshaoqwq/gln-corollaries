# Small increments and sign changes of the Chebyshev error

**Abstract.** Assume RH for the Riemann zeta function. Suppose a single deletion of positive zero ordinates, removing $O(\sqrt{t\log t})$ copies up to height $t$, leaves no nonzero finitely supported integer relation with coefficients of absolute value at most two. We prove that $\psi(x)-x$ and $\psi(xe^h)-xe^h$ have opposite signs with logarithmic density asymptotic to $p(0)\sqrt{(2/\pi)h\log(1/h)}$ as $h\downarrow0$. Here $p$ is the limiting density of the full normalized error in logarithmic time and $p(0)>0$. Thus the number of strict sign changes up to $T$ divided by $\log T$ tends to infinity. The key step is a normal limit for the increment conditional on the first value lying near zero.

## 1. The question and the two conditional results

Write

$$
 \psi(x)=\sum_{n\le x}\Lambda(n)=\sum_{p^k\le x}\log p,
 \qquad E(x)=\psi(x)-x,
 \qquad f(y)=e^{-y/2}E(e^y).
$$

Here $p$ in the sum runs over primes, $k$ over positive integers and logarithms are natural. Following [Martin et al., §2.7][signs], for $T>1$ let $W_\psi(T)$ be the largest integer $n\ge0$ for which there are points

$$
 1<t_0<\cdots<t_n<T,\qquad E(t_{j-1})E(t_j)<0
 \quad(1\le j\le n).
$$

The count is finite since there are finitely many jumps on a compact interval and $E$ decreases linearly between them. This convention counts strict reversals across jumps and ignores a mere touch at zero. Allowing the endpoints would change the count by at most two.

In the *Comparative Prime Number Theory Problem List*, [Greg Martin's entry 17, Problem 1(c)][problem] asks whether

$$
 K=\liminf_{T\to\infty}\frac{W_\psi(T)}{\log T}=+\infty .
$$

The question allows RH. We need an additional hypothesis on relations among ordinates. For comparison, [Grześkowiak, Kaczorowski, Pańkowski and Radziejewski, Theorem 1][gkpr] prove unconditionally that $K\ge\gamma_1/\pi+1/60$, where $\gamma_1$ is the first positive ordinate. They denote it by $\gamma_0$. Their $V(T)$ uses $[1,T]$. Allowing the endpoints adds at most two strict alternations, which has no effect on the lower limit after division by $\log T$.

**Hypotheses.** RH means that every nontrivial zero of the Riemann zeta function has real part $1/2$. List the positive ordinates of these zeros in nondecreasing order, with one entry per copy. Counts up to $t$ include the endpoint.

**Condition (D).** There is one fixed sublist $\mathcal E$ of copies with

$$
 N_{\mathcal E}(t)=\#\{\gamma\in\mathcal E:\gamma\le t\}
    =O(\sqrt{t\log t})\qquad(t\to\infty).
$$

On the complementary list $\Gamma$, for every finitely supported integer vector $(k_\gamma)_{\gamma\in\Gamma}$,

$$
 \sum_{\gamma\in\Gamma} k_\gamma\gamma=0,\qquad
 |k_\gamma|\le 2\ \text{for all entries}
 \quad\Longrightarrow\quad
 k_\gamma=0\ \text{for all entries}.
$$

The bound is on each coefficient. The length and height of the support are unrestricted. No two retained copies can coincide. A deleted copy may coincide with a retained one, and we impose no restriction on relations involving deleted copies.

In particular a zero of multiplicity $m$ requires at least $m-1$ deletions. A hypothesis of rational linear independence only for distinct ordinates would leave the number of extra copies to be controlled.

Rational linear independence of the full list would suffice with $\mathcal E$ empty. The coefficient condition alone is weaker on abstract lists. For instance the highest power of three in a putative relation among $1,3,9,\ldots$ exceeds twice the sum of all preceding powers. Yet every pair is rationally dependent. We infer neither linear independence nor (D) from RH or from a test at any fixed height.

[Best and Trudgian, Appendix A, Table 2][finite] report finite bounds on integer relations for specified initial segments of the ordinates. Such a computation establishes neither RH nor (D). We use no data from that table and no finite lower bound for Problem 1(b).

**Theorem B.** Assume RH and (D). Then $K=+\infty$. In fact the stationary pair $(F,F\circ S_h)$ of §2 has opposite signs with probability $\gg\sqrt{h\log(1/h)}$ at every sufficiently small separation $h>0$.

**Theorem C.** Assume RH and (D). For $y$ uniform on $[0,Y]$, the law of $f(y)$ as $Y\to\infty$ converges to a law with a smooth density $p$ satisfying $p(0)>0$. For every fixed $h>0$ the logarithmic density

$$
 d(h)=\lim_{T\to\infty}\frac1{\log T}
 \int_1^T \mathbf 1_{\{E(x)E(xe^h)<0\}}\,\frac{dx}{x}
$$

exists. As $h\downarrow0$,

$$
 d(h)\sim p(0)\sqrt{\frac{2}{\pi}\,h\log(1/h)} .
 \tag{1}
$$

The density $p$ belongs to the **full** normalized error, with all dependencies among the phases retained. The large $T$ limit comes first. Problem 1(c) under RH alone remains open here. We obtain no estimate on the scale of $\sqrt T$ up to logarithmic factors suggested in that entry.

**Problem 2** in the same entry asks for progress beyond repeated averaging. We count opposite signs at two samples of the original error. A crossing requires an increment whose magnitude exceeds the distance of the first value from zero. To study increments near zero, we first prove a normal limit against fixed tests, then use Fourier inversion to pass to shrinking intervals.

The bound of two in (D) serves twice. It makes distinct character monomials with exponents in $\{0,\pm1\}$ on $\Gamma$ orthogonal in §4. In §§5–6 it separates the Fourier indices that can contribute to a single frequency. This gives an integrable bound while keeping the deleted ordinates in both samples.

## 2. From time averages to a probability on a group

### Sampling on a grid

For $Y>h$ let $A_h(Y)$ be the length of the set of $0<y<Y-h$ such that $f(y)f(y+h)<0$. For each $0<s<h$ sample at $s+jh$ for $j\ge0$ while the times are below $Y$. After deleting zero values, each originally adjacent pair with opposite signs still contributes a sign change. Taking one point from each run of equal signs shows that the number of changes is at most $W_\psi(e^Y)$. Integrating the count of the original opposite pairs over $s$ counts each allowed start once, apart from endpoints of measure zero. Hence

$$
 A_h(Y)\le hW_\psi(e^Y),\qquad
 K\ge \frac{d(h)}h
 \tag{2}
$$

whenever $d(h)$ exists, since the omitted final interval has length at most $h$. Thus (1) implies the conclusion about $K$. We turn to the law of the two samples.

### The stationary pair

Assume RH from now on and write $\rho_\gamma=1/2+i\gamma$. We use the Riemann–von Mangoldt formula, for instance [the conductor-one case of (11) in Bailleul, Hayani and Untrau][count]. Let $N(t)$ count all positive ordinates through $t$, including multiplicities. Then

$$
 N(t)=\frac{t}{2\pi}\log\frac{t}{2\pi e}+O(\log(2+t)),\qquad
 N(t+1)-N(t)\ll\log(2+t)
 \tag{3}
$$

for $t\ge2$. Subtracting the main terms a unit apart costs $O(\log(2+t))$. The local estimate extends to closed unit intervals by enlargement. In particular it bounds each multiplicity.

Let $G$ be the closure of $g(y)=(e^{i\gamma y})_{\gamma>0}$, $y\in\mathbb R$, in the product of circles indexed by the full list. Use Haar probability on $G$, write $Z_\gamma$ for its coordinate functions, and put $S_h z=g(h)z$. A monomial in finitely many coordinates with integer exponents restricts on the flow to $e^{i\omega y}$ with $\omega$ the sum of the ordinates weighted by those exponents.

If $\omega=0$ the character is identically one by density. Otherwise translation invariance gives Haar mean zero, which also equals its limiting time mean on $[0,Y]$. The monomials form a self-conjugate algebra after taking linear combinations and separate points. Stone–Weierstrass proves equidistribution and also gives density of their span in $L^2(G)$.

On $G$ define the real random variable

$$
 F=-2\operatorname{Re}\sum_{\gamma>0}\frac{Z_\gamma}{\rho_\gamma}.
 \tag{4}
$$

Equal ordinates give identical coordinates. On $H\le\gamma<2H$ the sum of squared multiplicities over distinct ordinates is $O(H\log^2(2H))$ by (3). After grouping copies, orthogonality therefore gives convergence in $L^2(G)$, with

$$
 \mathbb E F=0,\qquad
 \mathbb E F^2=2\sum_{\gamma\ \mathrm{distinct},\,\gamma>0}
 \frac{m_\gamma^2}{1/4+\gamma^2}>0,
$$

where $m_\gamma$ is the full multiplicity. We claim under RH that for each fixed $h>0$,

$$
 (f(y),f(y+h))\ \Longrightarrow\ (F,F\circ S_h)
 \qquad (y\ \mathrm{uniform\ on}\ [0,Y],\ Y\to\infty).
 \tag{5}
$$

We give the details because a representative of (4) defined almost everywhere on $G$ need not have specified values along the flow.

### An explicit formula in local mean square

Extend $f$ by zero to negative $y$. For $\operatorname{Re}s>1/2$ its Laplace transform is

$$
 L(s)=\int_0^\infty f(y)e^{-sy}\,dy
 =-\frac{\zeta'(s+1/2)}{(s+1/2)\zeta(s+1/2)}-\frac1{s-1/2}.
$$

Indeed each summand of $\psi(e^y)$ starts at $y=\log n$, and the series for $-\zeta'/\zeta$ converges absolutely at $s+1/2$. For a smooth compactly supported test function $\eta$ on $(0,\infty)$ put $H_\eta(s)=\int\eta(y)e^{sy}\,dy$. Fourier inversion of the test function gives

$$
 \int f(y)\eta(y)\,dy
 =\frac1{2\pi i}\int_{\operatorname{Re}s=1} L(s)H_\eta(s)\,ds .
$$

Here $e^{-y}f(y)$ is integrable by $\psi(x)\ll x\log(2x)$, and integration by parts gives arbitrarily rapid decay of $H_\eta$ in the strip $-1\le\operatorname{Re}s\le1$.

We move the line to $-1$. To describe the poles and bound the new contours, put $A(x)=\sum_{n\ge1}e^{-\pi n^2x}$. Gaussian Poisson summation gives $1+2A(x)=x^{-1/2}(1+2A(1/x))$. For $\operatorname{Re}w>1$ integrate $A(x)x^{w/2}$ against $dx/x$ on $(0,\infty)$. Termwise integration on the left and splitting at one on the right give

$$
 \pi^{-w/2}\Gamma(w/2)\zeta(w)
 =\frac1{w(w-1)}+\int_1^\infty A(x)
    \left(x^{w/2}+x^{(1-w)/2}\right)\frac{dx}{x}.
$$

The integral is entire by exponential decay. This continues $\zeta$, gives residue one at $w=1$ and gives $\zeta(0)=-1/2$. In particular

$$
 \xi(w)=\tfrac12 w(w-1)\pi^{-w/2}\Gamma(w/2)\zeta(w)
$$

is entire and satisfies $\xi(w)=\xi(1-w)$. On $|w|=R$ the integral above is bounded by a constant times $\int_1^\infty e^{-\pi x}x^{(R+1)/2}\,dx/x$. Stirling's formula gives $\log\max_{|w|=R}|\xi(w)|\ll R\log R$, and the positive real axis gives order exactly one.

For clarity, $\xi$ has no zeros on the boundary of the critical strip. For $v>1$ and real $t\ne0$ the Euler product gives

$$
 |\zeta(v)|^3|\zeta(v+it)|^4|\zeta(v+2it)|\ge1,
$$

since the terms in the logarithm use $3+4\cos\theta+\cos(2\theta)=2(1+\cos\theta)^2$. A zero at $1+it$ would make the product tend to zero as $v\downarrow1$. Reflection, the Euler product to the right of the strip and $\xi(0)=\xi(1)=1/2$ now locate all zeros of $\xi$ in the open strip. They are exactly the nontrivial zeros of $\zeta$ with their multiplicities.

By Hadamard factorization we can subtract the logarithmic derivatives of $\xi$ at $w=s+1/2$ and $w_0=2+it$, $t=\operatorname{Im}s$. The constant and convergence corrections cancel. Each nontrivial zero $\rho$ contributes

$$
 (w-\rho)^{-1}-(w_0-\rho)^{-1}.
$$

For $|t-\operatorname{Im}\rho|\ge1$ this is $O(|t-\operatorname{Im}\rho|^{-2})$, summing to $O(\log(2+|t|))$ by (3) and conjugation.

For each large integer $n$, choose $t\in[n,n+1]$ at distance $\gg1/\log n$ from all ordinates. This is possible by removing intervals of sufficiently small total length around the $O(\log n)$ ordinates in $[n-1,n+2]$. On those horizontals and their reflections the nearby terms sum in absolute value to $O(\log^2(2+|t|))$. On $\operatorname{Re}s=-1$ there is a fixed horizontal gap to all nontrivial zeros. Stirling's formula for the logarithmic derivative of gamma and absolute convergence at $w_0$ now bound $\zeta'/\zeta(w)$ by $O(\log^2(2+|t|))$ on these contours at large heights. The horizontal integrals vanish and

$$
 |L(-1+it)|\ll\frac{\log^2(2+|t|)}{1+|t|}.
$$

There is no pole on the new line. At $s=1/2$ the two residues in $L$ cancel. Since $\zeta(0)=-1/2$, the residue at $s=-1/2$ is $c_0=-\zeta'(0)/\zeta(0)$. Under RH the remaining poles crossed are at $s=i\gamma$ and their conjugates, each positive ordinate contributing $-1/\rho_\gamma$ per copy. The alternating sum $\sum_{n\ge1}(-1)^{n-1}/\sqrt n=(1-\sqrt2)\zeta(1/2)$ is positive, and the trivial zeros lie farther left.

The residue sum against $H_\eta$ converges absolutely. Plancherel on the new line gives the distributional identity on $y>0$

$$
 f(y)=-2\operatorname{Re}\sum_{\gamma>0}\frac{e^{i\gamma y}}{\rho_\gamma}
       +c_0 e^{-y/2}+e^{-y}R(y),
 \qquad R\in L^2(\mathbb R),
 \tag{6}
$$

where $R$ is the inverse Fourier transform of $L(-1+it)$ with kernel $e^{ity}$ and factor $1/(2\pi)$.

For any selection of copies in $H\le\gamma<2H$, $H\ge2$, we have

$$
 \int_a^{a+1}\left|\sum c_\gamma e^{i\gamma y}\right|^2dy
 \ll \log(2H)\sum |c_\gamma|^2
 \qquad(a\in\mathbb R).
$$

Majorize the interval indicator by the translate of a fixed nonnegative smooth compactly supported function. In the expansion the absolute kernel is $\ll(1+|\gamma-\gamma'|)^{-2}$. Each row sums to $O(\log(2H))$ by (3), including repeated copies. Use symmetry and $2|ab|\le |a|^2+|b|^2$. For $c_\gamma=1/\rho_\gamma$ the resulting norm is $O(\log(2H)/\sqrt H)$. Summing over $H,2H,4H,\ldots$ gives the same bound for the norm of the whole tail, uniformly in $a$. Thus the series in (6) has a local $L^2$ limit representing the distribution there. Equality with this limit and the two remainders holds almost everywhere. We need no pointwise convergence assertion at the jumps.

For a bounded Lipschitz test of the pair in (5), both remainder terms of (6) have vanishing averaged mean square on $[0,Y]$ and $[h,Y+h]$. Cover either interval by at most $Y+2$ unit intervals. Cutting the zero series at $H$ now costs $O(\log(2H)/\sqrt H)$ in limiting mean error times the Lipschitz constant. Apply equidistribution to the finite pair, then let $H\to\infty$ using (4) in $L^2(G)$. This proves (5) without a continuity assumption at the jumps of $\psi$.

## 3. The size of an increment

From here on assume (D) as well. Split (4) as $F=U+V$ over $\Gamma$ and $\mathcal E$, respectively. Put $a_\gamma=2/|\rho_\gamma|$, the cosine amplitude of a single copy. The exceptional series for $V$ converges absolutely and uniformly since on a dyadic band $[H,2H)$ the sum of its amplitudes is $O(\sqrt{\log(2H)/H})$.

Write $\Delta_h U=U\circ S_h-U$ and similarly for other variables. Retained frequencies are distinct. With $\sigma=\sigma_h=\|\Delta_h U\|_2$, orthogonality gives

$$
 \sigma^2=\frac12\sum_{\Gamma}a_\gamma^2 |e^{i\gamma h}-1|^2
 =4\sum_{\Gamma}\frac{1-\cos(h\gamma)}{1/4+\gamma^2}
 \sim h\log(1/h).
 \tag{7}
$$

For the retained count $N_\Gamma=N-N_{\mathcal E}$, (3) and (D) give $N_\Gamma(t)\sim(t/(2\pi))\log t$. Hence on every compact subinterval of $v>0$ we have convergence of measures

$$
 \frac{h}{\log(1/h)}\sum_{\Gamma}\delta_{h\gamma}
 \longrightarrow \frac{dv}{2\pi}
$$

by subtraction at the endpoints. The variance divided by $h\log(1/h)$ integrates $4(1-\cos v)/(v^2+h^2/4)$ against the measure on the left. Before division the part with $h\gamma<\epsilon$ is at most $2h^2 N_\Gamma(\epsilon/h)$. Above $M/h$ the sum is $O((h/M)(1+\log(M/h)))$ by dyadic summation. The limiting relative costs are $O(\epsilon)$ and $O(1/M)$. Finally

$$
 \int_0^\infty\frac{1-\cos v}{v^2}\,dv
 =\int_0^\infty \frac{dt}{1+t^2}=\frac{\pi}{2},
$$

by inserting $v^{-2}=\int_0^\infty t e^{-tv}\,dt$ and using nonnegativity. This gives the coefficient one in (7).

For small $h>0$ define

$$
 Y_h=\frac{\Delta_h U}{\sigma},\qquad
 R_h=\frac{\Delta_h V}{\sigma},\qquad
 X_h=\frac{\Delta_h F}{\sigma}=Y_h+R_h .
$$

For each copy let $b_\gamma=a_\gamma |e^{i\gamma h}-1|/\sigma$. Then

$$
 \sum_\Gamma b_\gamma^2=2,\qquad
 b_*=\sup_{\Gamma} b_\gamma\le 2h/\sigma=o(1).
 \tag{8}
$$

For every copy the unnormalized amplitude satisfies

$$
 \sigma b_\gamma\le\frac{2}{\gamma}\min(h\gamma,2).
$$

This follows from the chord length bound and $|\rho_\gamma|\ge\gamma$. Use the first bound through $1/h$ and the second on $(2^j/h,2^{j+1}/h]$ for $j\ge0$. The deleted copies therefore satisfy

$$
 \sigma\sum_{\mathcal E} b_\gamma
 \ll h N_{\mathcal E}(1/h)
 +\sum_{j\ge0}\frac{h}{2^j}N_{\mathcal E}(2^{j+1}/h)
 \ll \sqrt{h\log(1/h)} .
 \tag{9}
$$

The last inequality uses $\sum_{j\ge0}2^{-j/2}\sqrt{1+j}<\infty$. Thus $\sum_{\mathcal E} b_\gamma=O(1)$ and $\|R_h\|_\infty=O(1)$. This does not give uniform convergence of $R_h$ to zero.

We need two different uses of (9). First, after grouping equal characters in $R_h$, the sum of absolute Fourier coefficients is still $O(1)$. A cosine of amplitude $b_\gamma$ has two coefficients of modulus $b_\gamma/2$. Distinct positive ordinates give distinct characters on the flow, also distinct from all negative ones. Each grouped coefficient is at most

$$
 C\sup_{\gamma>0}
 \log(2+\gamma)\frac{\min(h,1/\gamma)}{\sigma}
 \ll\frac{h\log(1/h)}{\sigma}\ll\sigma
$$

by the multiplicity bound (3), splitting at $1/h$. Bounding the sum of squares by the largest modulus times the sum of moduli, Parseval yields

$$
 \mathbb E |R_h|^2\ll\sigma .
 \tag{10}
$$

This suffices for convergence against fixed tests. Second, we will use the absolute sum in (9) **before grouping** to control a Fourier integral uniformly in $h$. The distinction matters since the event on which we condition will itself have probability of order $\sigma$.

## 4. A normal limit against fixed tests

Write $Z_\gamma=e^{i\theta_\gamma}$ and absorb each phase shift into the angle of its cosine. For each fixed real $t$, all sufficiently small $h$ and every finite subsum $Y'$ of $Y_h$,

$$
 \mathbb E e^{tY'}\le e^{4t^2}.
 \tag{11}
$$

Indeed $|t|b_*\le1/2$ eventually. For $|v|\le1/2$, integrating $v/(1+v)$ from zero gives $v-\log(1+v)\le 2v^2$. Apply $e^v\le(1+v)e^{2v^2}$ to the terms $v$ of $tY'$. The correction is at most $e^{4t^2}$ by (8), and the product of $1+v$ has mean one. All its nonconstant choices give exponents in $\{0,\pm1\}$, so none can produce the trivial character by (D). Passage to an almost surely convergent subsequence of the partial sums and Fatou give (11) for $Y_h$. Since $|x|^8\le8!(e^x+e^{-x})$, (9) and (11) at $t=\pm1$ imply

$$
 \mathbb E|\Delta_h F|^8\ll\sigma^8 .
 \tag{12}
$$

We next show for every fixed $H\in L^2(G)$ and $z\in\mathbb R$ that

$$
 \mathbb E(H e^{izX_h})\longrightarrow
 (\mathbb E H)e^{-z^2/2}.
 \tag{13}
$$

Start with $Y_h$. Write the terms in $zY_h$ as $y_\gamma=z b_\gamma\cos(\theta_\gamma+\beta_\gamma)$ for $\gamma\in\Gamma$, and form the product

$$
 P_h=\prod_{\Gamma}(1+i y_\gamma).
$$

Two different choices of exponents $0,\pm1$ in the expansion give different characters. Equality would give a relation with coefficients at most two in modulus. This is where the full coefficient bound of (D) enters. In increasing finite products the old coefficients are unchanged, and all added terms are orthogonal to the old ones.

The squared $L^2$ norms are the products of $1+z^2 b_\gamma^2/2$ and are at most $e^{z^2}$. The squared norm of the difference of two nested products is the difference of their squared norms. This proves $L^2$ convergence. The products also satisfy $|P_h|\le e^{z^2}$ almost surely, by $|1+iy|\le e^{y^2/2}$ for real $y$.

For a fixed monomial $\chi$, even one using deleted copies, at most one term in the entire expansion has character $\bar\chi$. When $\chi$ is trivial, this term has coefficient one. Otherwise a matching coefficient has at least one nonconstant factor, and its modulus is at most $|z|b_*/2$ once this bound is below one. Thus $\mathbb E(H P_h)\to\mathbb E H$ by density and the uniform $L^2$ bound.

For small $h$ use the logarithm near one. We have

$$
 \log(1+i y_\gamma)
 =i y_\gamma+\tfrac12 y_\gamma^2+O(|y_\gamma|^3),
 \qquad
 \sum_{\Gamma}|y_\gamma|^3\le 2|z|^3 b_* .
$$

The squares sum absolutely, with

$$
 \mathbb E\sum_\Gamma y_\gamma^2=z^2,\qquad
 \operatorname{Var}\!\left(\sum_\Gamma y_\gamma^2\right)
 =\frac{z^4}{8}\sum_\Gamma b_\gamma^4=o(1).
$$

Indeed the nonconstant parts are cosines at the distinct doubled frequencies. For fixed $h$ the linear sum converges in $L^2$ and the other sums converge absolutely. Exponentiating the sum of the individual logarithms therefore gives the same product in probability as the $L^2$ limit above. Now as $h\downarrow0$,

$$
 e^{izY_h}-e^{-z^2/2}P_h\longrightarrow 0
$$

in probability and, by the uniform bound, in $L^2$. This proves (13) with $Y_h$. Since $|e^{izX_h}-e^{izY_h}|\le |z||R_h|$, (10) proves (13) as stated.

The fixed test $H=e^{iuF}$ in (13) gives pointwise convergence of the joint characteristic function. An indicator of a shrinking interval for $F$ would vary with $h$. To reach that case we need an integrable bound in $u$.

## 5. Summing the resonances

### A product bound

Call a subset of $\mathbb Z$ separated if distinct entries differ by at least three. For a nonnegative summable sequence $q$ on $\mathbb Z$ let

$$
 \mathcal B(q)=\sup_{S\ \mathrm{separated}}\sum_{k\in S}q(k).
$$

Suppose $\mathcal R\subset\mathbb Z^n$ has the property that two different tuples differ by at least three in some coordinate. Then

$$
 \sum_{k\in\mathcal R}\prod_{j=1}^n q_j(k_j)
 \le\prod_{j=1}^n\mathcal B(q_j).
 \tag{14}
$$

It is enough to consider finite boxes by monotone convergence. Exclude zero sequences, for which the inequality is immediate. Induct on $n$ from the definition for $n=1$. For first coordinate $k$ let $w_k$ be the sum of the remaining products in that slice divided by $\prod_{j=2}^n\mathcal B(q_j)$. Include zeros for empty slices. In any three consecutive slices the remaining tuples are distinct and satisfy the same separation property. By induction the sum of the three $w_k$ is at most one.

Lay half-open intervals of lengths $w_k$ end to end in increasing order of $k$ and project modulo one. A uniform point on the circle belongs to each projected interval with probability $w_k$. Apart from endpoints it belongs to at most one out of any three consecutive intervals, since their total length is at most one. The selected indices are separated, so the expected weight $\sum_k q_1(k)w_k$ is at most $\mathcal B(q_1)$. This gives (14).

In a finite product of absolutely convergent circle Fourier expansions, integration over $G$ retains precisely the tuples with total frequency zero. Fix all orders in the deleted coordinates. Two surviving tuples on $\Gamma$ differ by a relation there. By (D) they are equal or differ by at least three somewhere. Thus (14) applies to the moduli on the retained coordinates. We can sum absolutely over the deleted orders, even when a deleted and a retained coordinate coincide.

The same bound applies after multiplying the integrand by any coordinate monomial $\chi$ on $G$, with integer exponents of finite support. Its frequency changes the target sum for the surviving tuples. This target cancels on subtraction, so the bound is uniform in $\chi$.

### The one-dimensional integral

Let $i^k J_k(r)$ be the Fourier coefficient of $e^{ir\cos\theta}$ at order $k$, and put

$$
 B_2(r)=\mathcal B\big((|J_k(r)|)_{k\in\mathbb Z}\big).
$$

We will use

$$
 I=\int_0^\infty \log B_2(r)\,\frac{dr}{r^2}<-\frac1{50}.
 \tag{15}
$$

Here and below $r\ge0$. Expanding the two exponentials with exponents $ir e^{\pm i\theta}/2$ gives $|J_{-k}(r)|=|J_k(r)|$ and for $k\ge0$

$$
 J_k(r)=\sum_{j\ge0}\frac{(-1)^j(r/2)^{k+2j}}{j!(k+j)!},
 \qquad |J_k(r)|\le\frac{(r/2)^k}{k!}.
 \tag{16}
$$

For the bound, factor out $(r/2)^k/k!$. The remaining series is the integral of $e^{irx}$ against the probability density proportional to $(1-x^2)^{k-1/2}$ on $(-1,1)$. Indeed the odd moments vanish and the beta integral gives even moment $(2j)!k!/(4^j j!(k+j)!)$. Thus the tail in order is locally uniformly summable. Finite maxima converge locally uniformly to $B_2$, which is continuous and positive since Parseval gives $\sum_k|J_k(r)|^2=1$.

For $0\le r\le1/2$ a separated set containing zero omits $\pm1,\pm2$. If it omits zero, even the sum of all four neighbouring weights is at most $r+r^2/4\le9/16<15/16\le J_0(r)$. Using the alternating series for $J_0$ and summing the factorial bound from order three gives

$$
 1-\frac{r^2}{4}\le B_2(r)
 \le 1-\frac{r^2}{4}+\frac{r^4}{64}
       +\frac{r^3}{24(1-r/8)}
 \le 1-\frac{11}{50}r^2 .
$$

For the last step the two positive corrections divided by $r^2$ are at most $1/256+1/45$. The integral from zero to $1/2$ is absolutely convergent and at most $-11/100$.

For $r\ge16$ the orders with $|k|\le2r$ contribute at most $\sqrt{4r/3+1}$ on a separated set, by counting and Cauchy–Schwarz. For $k>2r$ the bound $k!\ge(k/e)^k$ gives $|J_k(r)|\le(17/25)^k$ since $e<68/25$. The total tail in both directions is at most $2(17/25)^{32}/(1-17/25)<1/25$. Since $\sqrt{4/3+1/16}<119/100$, we have

$$
 B_2(r)\le\frac65\sqrt r .
$$

The tail has squared mass below $1/625$, so one of the at most $4r+1$ central coefficients has modulus $\gg r^{-1/2}$. This proves absolute integrability at infinity, with

$$
 \int_{16}^\infty\log B_2(r)\,\frac{dr}{r^2}
 \le \frac{\log(24/5)+1/2}{16}<\frac{13}{100}.
$$

Here $\log(24/5)<79/50$. Section 8 certifies the elementary constants and an upper bound below $-1/25$ on $[1/2,16]$. Together these give (15).

## 6. A uniform bound for Fourier inversion

For each fixed $\lambda\in\mathbb C$, there are $c,C>0$ such that for all sufficiently small $h>0$ and all $u\in\mathbb R$, uniformly in the monomial $\chi$ of §5,

$$
 \left|\mathbb E\big[\chi\exp(iuF+\lambda X_h)\big]\right|
 \le C\exp\big(-c|u|\log(2+|u|)\big).
 \tag{17}
$$

We will usually take $\chi=1$. We need purely imaginary $\lambda$ to localize the normal limit, and $\lambda=\pm1$ to estimate the tails. For both purposes it is important that (17) holds with $X_h$, including $R_h$.

### A single tilted factor

After rotation a retained coordinate has factor

$$
 \exp\big(ir\cos\theta+w\cos(\theta+\beta)\big),
 \qquad r=|u|a_\gamma,\quad |w|=|\lambda|b_\gamma ,
$$

where $\beta$ is real and $w$ may be complex. Write $B(r,w,\beta)$ for $\mathcal B$ of the absolute Fourier coefficients. The second exponential has absolute coefficient sum at most $e^{|w|}$ by its power series, since a cosine has absolute coefficient sum one. Convolution and translation of separated sets give

$$
 B(r,w,\beta)\le B_2(r)e^{|w|}.
 \tag{18}
$$

For small arguments we need a quadratic cost. Put $s=r+|w|$. When $s\le1/32$,

$$
 B(r,w,\beta)\le e^{|w|^2}.
 \tag{19}
$$

Indeed a set omitting zero costs at most $e^s-1<1$. For a set containing zero, the orders $|k|\ge3$ cost at most $e^s s^3/6$ since the exponent has only first harmonics. Through degree two the constant coefficient is

$$
 1-r^2/4+w^2/4+i r w\cos\beta/2
$$

with error at most $e^s s^3/6$. The two errors together are at most $(r^2+|w|^2)/24$, using $e^s\le(1-s)^{-1}<2$ and $s^2\le 2(r^2+|w|^2)$. Take absolute values about the positive term $1-r^2/4$ and use $r|w|/2\le r^2/8+|w|^2/2$. The negative quadratic in $r$ absorbs the remaining $r^2$ cost. The resulting upper bound is $1-r^2/12+19|w|^2/24\le1+|w|^2$, proving (19).

### Counting the radii

Set $L=|u|$ and $r_\gamma=L a_\gamma$. On compact intervals of $r>0$ we have

$$
 \frac1{L\log L}\sum_\Gamma\delta_{r_\gamma}
 \longrightarrow \frac1\pi\frac{dr}{r^2}
 \qquad(L\to\infty).
 \tag{20}
$$

Indeed for fixed $r>0$ the condition $r_\gamma\ge r$ has height cutoff $\sqrt{4L^2/r^2-1/4}$. The retained counting law gives limit $1/(\pi r)$ for the scaled count above $r$, and subtraction gives (20).

For $M>32$ the band $2^jM<r_\gamma\le2^{j+1}M$, $j\ge0$, has $O(L\log L/(2^jM))$ entries by (3) and the cutoff. Each positive part of $\log B_2(r_\gamma)$ there is $O(1+j+\log M)$. Thus after division by $L\log L$ the entire upper tail costs $O((1+\log M)/M)$, uniformly for large $L$.

By absolute convergence and (15) we can take $0<\alpha<1/64$ small and $M$ large so that the integral on $[\alpha,M]$ divided by $\pi$, even with this upper tail allowance, is strictly negative. Apply (20) to the continuous logarithm on that compact interval. For some $\eta>0$ and all large $L$,

$$
 \sum_{\gamma\in\Gamma,\ r_\gamma\ge\alpha}\log B_2(r_\gamma)
 \le -\eta L\log L .
 \tag{21}
$$

### Putting the factors together

Work first with finite truncations containing all retained indices with $r_\gamma\ge\alpha$. Choose $h$ small enough that $|\lambda|b_*\le1/64$. Expand into absolutely convergent Fourier series and use (14) after fixing the deleted orders and the target frequency determined by $\chi$. For $r_\gamma<\alpha$, (19) bounds the logarithmic cost by $|\lambda|^2\sum_\Gamma b_\gamma^2=2|\lambda|^2$. On the retained part with $r_\gamma\ge\alpha$ use (18) and (21). The extra cost above (21) is at most

$$
 |\lambda|\sum_{\gamma\in\Gamma,\ r_\gamma\ge\alpha} b_\gamma
 \le |\lambda|\sqrt{2N_\Gamma(2L/\alpha)}
 =O_{\alpha,\lambda}(\sqrt{L\log L}).
$$

For all deleted factors the absolute sum of the product expansion is bounded by

$$
 \exp\left(L\sum_{\mathcal E}a_\gamma+
            |\lambda|\sum_{\mathcal E}b_\gamma\right)
 \le \exp\big(O_\lambda(L+1)\big)
$$

by absolute convergence and (9). These losses are smaller than half the saving in (21) for large enough $L$.

For each fixed $u,h$ let the truncations exhaust the list. The monomial has modulus one, and the finite sums converge in probability by (4) and translation invariance. The exponentials are uniformly integrable by (11) at $2\operatorname{Re}\lambda$ and the absolute bound (9) on every partial exceptional increment. Thus the estimate passes to the expectation in (17). The same moment bounds suffice for bounded $L$ after increasing $C$. This completes the proof of (17).

## 7. Crossings near zero

### Positivity of the marginal density

At $\lambda=0$ and $\chi=1$, (17) and Fourier inversion give $F$ a bounded continuous density $p$. Every derivative is bounded since multiplication by any fixed power of $u$ preserves integrability of the bound. In fact the inversion integral defines an entire function of the density variable, since the decay in (17) beats every exponential. Hence $p$ cannot vanish throughout an open interval, as its integral is one. This gives full support on $\mathbb R$. Positivity at the particular point zero still requires proof.

By (5) both marginals of the limiting pair have this density. In particular $\Pr(F=0)=0$ and both axes have zero mass for the pair. Applying (5) to the strict opposite-sign event, and using $dy=dx/x$ and the positive normalization in $f$, gives for each fixed $h>0$

$$
 d(h)=\Pr(F\cdot(F\circ S_h)<0).
 \tag{22}
$$

We show $p(0)>0$. If $p(0)=0$, nonnegativity gives $p'(0)=0$ and Taylor's theorem yields $\Pr(|F|\le r)=O(r^3)$. A crossing requires $|F|\le r$ or $|\Delta_h F|>r$. Choosing $r=h^{7/20}$ and using (7) and (12) gives

$$
 \Pr(F\cdot(F\circ S_h)<0)
 \ll r^3+\sigma^8/r^8
 \ll h^{21/20}+h^{6/5}\log^4(1/h)=o(h).
$$

For fixed $t>0$ subdivide $[0,t]$ into $n$ equal steps. Almost surely none of the $n+1$ samples is zero. Opposite endpoint signs require some adjacent opposite pair, so by stationarity the probability is at most $n\,o(t/n)$ and hence zero. This argument needs no path continuity.

It follows that $\mathbf 1_{\{F>0\}}$ is invariant in $L^2(G)$ under each $S_t$, also for negative $t$ by inversion. Its coefficient at any nontrivial character vanishes, since that character is nontrivial somewhere on the dense flow. Density of the monomials makes the indicator constant almost surely. This contradicts the zero mean and positive variance in §2, which require both signs with positive probability.

### A local normal limit for the full increment

For real $z$ the complex measure

$$
 \mu_{h,z}(A)=\mathbb E\big(e^{izX_h}\mathbf 1_{\{F\in A\}}\big)
$$

has Fourier transform $\mathbb E e^{iuF+izX_h}$ in the positive-exponent convention. By (13) with $H=e^{iuF}$ this tends pointwise to $(\mathbb E e^{iuF})e^{-z^2/2}$. For each fixed $z$, (17) at $\lambda=iz$ gives an integrable majorant for all small $h$. Fourier inversion gives a continuous density $q_{h,z}$ with

$$
 \sup_x |q_{h,z}(x)-p(x)e^{-z^2/2}|
 \le\frac1{2\pi}\int_{\mathbb R}
 \left|\mathbb E e^{iuF+izX_h}-(\mathbb E e^{iuF})e^{-z^2/2}\right|du
 \longrightarrow0 .
 \tag{23}
$$

For any fixed $a<b$ let $I_h=(a\sigma,b\sigma)$. Integrate (23) over $I_h$. The error is $o(\sigma)$, and continuity and positivity of $p$ at zero give

$$
 \Pr(F\in I_h)\sim(b-a)p(0)\sigma,\qquad
 \mathcal L(X_h\mid F\in I_h)\Longrightarrow N(0,1).
 \tag{24}
$$

For the second assertion divide by the first probability and apply the continuity theorem for characteristic functions. Only fixed values of $z$ are used in taking these limits. In particular the big $O$ in (D) suffices. Applying (10) alone after division by $\Pr(F\in I_h)$ would permit an error of constant size. In (23) the deleted increment has already been included in the uniform Fourier bound.

One can also see directly why a rare large exceptional increment cannot change the constant. Put $\nu_h(A)=\mathbb E(|R_h|^2\mathbf 1_{\{F\in A\}})$. By (10) its transform is $O(\sigma)$ everywhere. By (9) the expansion of $|R_h|^2$ in character monomials has absolute coefficient sum $O(1)$. Apply (17) termwise at $\lambda=0$, using uniformity in $\chi$. Thus

$$
 |\widehat\nu_h(u)|\ll\min\{\sigma,\exp(-c|u|\log(2+|u|))\}.
$$

Inversion and dominated convergence give $\|d\nu_h/dx\|_\infty=o(1)$. In particular $\nu_h(I_h)=o(\sigma)$, so the conditional second moment of $R_h$ on $I_h$ tends to zero.

For instance $0<F<\sigma$ and $X_h<-1$ force a crossing. By (24) their joint probability is asymptotic to $p(0)\Phi(-1)\sigma$, with $\Phi$ the standard normal distribution function. This gives the lower bound needed in (2) for every sufficiently small $h$. To obtain the precise constant we must also account for larger increments.

### Integrating across the sign boundary

By (17) at $\lambda=\pm1$ and Fourier inversion, each of the positive measures

$$
 A\longmapsto\mathbb E\big(e^{\pm X_h}\mathbf 1_{\{F\in A\}}\big)
$$

has a density bounded independently of small $h$. Hence for every finite interval $J$ and $t\ge0$,

$$
 \Pr(F\in J,\ |X_h|\ge t)\ll |J|e^{-t}.
 \tag{25}
$$

The factor $|J|$ lets us sum over many short intervals.

Fix a positive integer $A$. Restrict the finite measures

$$
 \frac1{\sigma}\mathcal L(F/\sigma,X_h)
$$

to $[-A,A]\times\mathbb R$. They converge weakly there to $p(0)\,dx\,d\Phi(z)$. Indeed (24) gives convergence on rectangles with interval sides and convergence of total masses. Endpoints in the first coordinate have zero mass. By (25) the mass outside $|z|\le t$ is $O(Ae^{-t})$ uniformly, giving tightness. In these coordinates a crossing is exactly $x(x+z)<0$. Its boundary lies in the two lines $x=0$ and $x+z=0$, both null for the limiting measure. Thus the restricted crossing masses converge.

Outside this strip split into bands $j\le |F|/\sigma<j+1$ for $j\ge A$. Each band consists of two intervals of length $\sigma$ in the original variable, and a crossing there requires $|X_h|\ge j$. Summing (25) over the two intervals for each $j$ gives a total crossing probability outside the strip of $O(\sigma e^{-A})$. Use (22) and let $h\downarrow0$ first, then $A\to\infty$. For fixed $z$ the crossing interval for $x$ has endpoints $0,-z$ and length $|z|$. Consequently

$$
 \lim_{h\downarrow0}\frac{d(h)}{\sigma_h}
 =p(0)\int_{\mathbb R}|z|\,d\Phi(z)
 =p(0)\sqrt{\frac2\pi}.
$$

The integral includes both directions of crossing. This proves (1) by (7) and gives the probability bound in Theorem B by (22). Finally (2) holds at every fixed $h>0$, and $d(h)/h\to\infty$. Thus $W_\psi(T)/\log T$ eventually exceeds every fixed bound, proving Theorem B.

## 8. An integer certificate for the resonance integral

Run `node verify-increments.cjs` with Node.js 22. The [verifier](verify-increments.cjs) uses only integer arithmetic and the built-in assertion module. It certifies the fixed numerical inequalities in (15) without zero data. We describe all errors in the upper bound.

The code uses [exact quotients and signed ceilings](verify-increments.cjs#L6-L22), [Taylor polynomials and endpoint checks](verify-increments.cjs#L24-L50), [parameters and error bounds](verify-increments.cjs#L52-L70), [polynomial coefficients](verify-increments.cjs#L72-L85), [midpoint maxima](verify-increments.cjs#L87-L105) and [integration and final comparisons](verify-increments.cjs#L107-L130).

For the two outer ranges in §5 the script checks rational inequalities by cross multiplication. With $P_6(x)=\sum_{j=0}^6 x^j/j!$, the estimates involving exponentials follow from

$$
 e\le P_6(1)+\frac{8}{7\cdot7!}<\frac{68}{25},\qquad
 e^{79/50}>P_6(79/50)>\frac{24}{5}.
$$

In the first inequality the terms starting at $1/7!$ have successive ratios at most $1/8$. The factorial estimate in §5 follows by bounding $\sum_{j=1}^k\log j$ below by $\int_1^k\log x\,dx$.

### Exact midpoint weights

Take $d=128$ and the $1984$ cells $[i/d,(i+1)/d]$, $d/2\le i<16d$. Their midpoints are $r_i=(2i+1)/(2d)$. For $0\le k\le40$ truncate (16) to

$$
 T_k(r_i)=\sum_{j=0}^{40}
 \frac{(-1)^j(r_i/2)^{k+2j}}{j!(k+j)!}.
$$

Put $P=2i+1$, $B=4d$, so $r_i/2=P/B$. A common denominator is

$$
 Q=B^{120}\,40!\,80!.
$$

Each $B^{k+2j}j!(k+j)!$ divides $Q$ since $k+2j\le120$, $j\le40$ and $k+j\le80$. The program checks exact division, uses Horner evaluation in $-P^2$ and multiplies by $P^k$ to obtain $QT_k(r_i)$. There is no arithmetic error in these signed sums.

The omitted orders $|k|>40$ cost in total at most

$$
 \frac{2\cdot8^{41}}{41!(1-8/42)}<10^{-10}
$$

by (16), uniformly for $r\le16$. For each retained order the first omitted term in the series has modulus at most $8^{k+82}/(41!(k+41)!)$. Use $(k+41)!\ge k!41!$ and $8^k/k!\le8^8/8!$. Subsequent ratios are at most $64/42^2$. Thus the error per weight, also after taking absolute values, is at most

$$
 \frac{8^{90}}{8!(41!)^2(1-64/42^2)}<10^{-20}.
$$

At most $27$ indices from $[-40,40]$ can occur in a separated set. Both truncations together therefore cost less than $10^{-8}$.

### Maximization, movement and integration

For the weights $w_k=Q|T_{|k|}(r_i)|$ in increasing order $-40\le k\le40$, let $M_k$ be the maximum sum through $k$. Start with zeros for $k<-40$. Omitting or including the last position gives exactly

$$
 M_k=\max(M_{k-1},w_k+M_{k-3}).
$$

Write $c_i=M_{40}$ for the cell. To control movement away from $r_i$, differentiate $e^{ir\cos\theta}$ in $r$ and use Parseval. This gives $\sum_{k\in\mathbb Z}|J'_k(r)|^2=1/2$ since the squared modulus of the derivative is $\cos^2\theta$. For any fixed separated subset of the box, the sum of its moduli changes by at most

$$
 \sqrt{27/2}\,|r-r_i|\le \frac{\sqrt{27/2}}{2d}<\frac1{64}
$$

by integration and Cauchy–Schwarz. This bound holds for the maximum too, even if the maximizing set changes within the cell. Thus throughout the cell

$$
 \log B_2(r)\le B_2(r)-1
 \le \frac{c_i}{Q}+\frac1{64}+10^{-8}-1.
$$

The exact integral of $r^{-2}$ on the cell is $d/(i(i+1))$. Both correction denominators divide $Q$. Compute the integer

$$
 A=\sum_{i=d/2}^{16d-1}
 \left\lceil
 \frac{d(c_i+Q/64+Q/10^8-Q)}{i(i+1)}
 \right\rceil .
$$

For a numerator $n$ and positive denominator $b$, the code verifies $(q-1)b<n\le qb$ for each returned ceiling $q$, including negative values. In particular the direction of rounding is independent of the sign of the cell bound. The checked result is

$$
 \int_{1/2}^{16}\log B_2(r)\,\frac{dr}{r^2}
 \le \frac{A}{Q}\le-\frac{49155}{10^6}<-\frac1{25}.
$$

Adding the two outer bounds $-11/100$ and $13/100$ proves (15).

## 9. Scope of the Lean companion

[PsiIncrements.lean](PsiIncrements.lean) imports only Init. With Lean 4.34.1 run `lean -j2 PsiIncrements.lean`. The public theorems in namespace `PsiIncrements` concern finite lists and coefficient vectors.

* In §4 take a finite list of retained ordinates and map an integer vector to its frequency. Here `FrequencyMap` is used with a field as its target. Its evaluation preserves subtraction and sends zero to zero. Under `RestrictedIndependent F 2`, `collision_unique` proves that equal frequencies force two vectors with entries in $\{0,\pm1\}$ to coincide. The theorem `collision_iff_diagonal` characterizes zero frequency of their difference.
* On a list of such vectors without repetitions, `diagonal_energy` reduces the double sum of $c_kc_l$ over zero frequency differences to $\sum_k c_k^2$, with decidable equality on the field and the vectors. This handles the scalar diagonal calculation, for example with coefficient moduli. Orthogonality under Haar measure, complex conjugation and the infinite product limit are written arguments.
* The theorem `exceptional_increment_bound` gives a finite model of the estimate preceding (9). It uses an ordered field with decidable comparison, a list of **positive natural numbers** $q$ allowing repetitions, $h\ge0$ and a field element $A$ of unrestricted sign. Given $0\le a(q)\le A/q$ and $|\delta(q)|\le\min(hq,2)$, it bounds $\left|\sum_q a(q)\delta(q)\right|$ by $\sum_q (A/q)\min(hq,2)$. For the real ordinates in §3 we use the triangle inequality directly, with $A=2$.

Neither RH nor (D) is verified by the module. The zero estimates, character bounds, distributional limits, passage to signs and Theorems B and C are written proofs. Section 8 uses a separate integer computation.

## References

* Alia Hamieh, Habiba Kadiri, Greg Martin and Nathan Ng, [*Comparative Prime Number Theory Problem List*][problem], arXiv 2407.03530v1, p. 7, entry 17, Problems 1(c) and 2.
* Greg Martin et al., [*An annotated bibliography for comparative prime number theory*][signs], arXiv 2309.08729v3, §2.7, pp. 7–8.
* M. Grześkowiak, J. Kaczorowski, Ł. Pańkowski and M. Radziejewski, [*On the sign changes of $\psi(x)-x$*][gkpr], arXiv 2408.10399v2, Theorem 1.
* A. Bailleul, M. Hayani and T. Untrau, [*A Wasserstein metric approach to generalized Skewes’ numbers. I. Prime number races*][count], arXiv 2603.20093v2, §5.1, equation (11).
* D. G. Best and T. S. Trudgian, [*Linear relations of zeroes of the zeta-function*][finite], arXiv 1209.3843v3, Appendix A, pp. 12–13, Table 2.

[problem]: https://arxiv.org/pdf/2407.03530v1#page=7
[signs]: https://arxiv.org/pdf/2309.08729v3#page=7
[gkpr]: https://arxiv.org/pdf/2408.10399v2#page=1
[count]: https://arxiv.org/pdf/2603.20093v2#page=14
[finite]: https://arxiv.org/pdf/1209.3843v3#page=12
