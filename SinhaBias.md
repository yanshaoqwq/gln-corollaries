# The bias in the greatest prime factor race modulo four

## Abstract

Let $P(n)$ be the greatest prime factor of $n$. Assuming the Riemann hypothesis for the Dirichlet beta function, we show that the excess of integers up to $x$ with $P(n)\equiv3\bmod 4$ over those with $P(n)\equiv1\bmod 4$ is asymptotic to half the sum of $P(n)^{-1/2}$ over $2\le n\le x$. In terms of the Dickman function $\rho$, the excess is asymptotic to

$$
 \frac{x}{4}\int_2^x \rho\!\left(\frac{\log x}{\log t}\right)\frac{dt}{t^{3/2}}.
$$

The comparison with the exact sum holds pointwise and its relative error decays faster than any fixed inverse power of $\log x$. We retain the jumps of a finite Euler product until cancellation has been obtained in both prime variables. This gives one smooth weight for the two sums. Bounds on its derivatives make the contribution of the nontrivial zeros of the Dirichlet beta function negligible, leaving the prime squares to determine the sign. We first prove the comparison assuming RH also for $\zeta$. Section 9 removes that assumption using the classical prime number theorem and a mean-square estimate.

## 1. The question and the comparison

For real $x\ge2$ put

$$
 f_b(x)=\#\{n\in\mathbb N\mid 2\le n\le x,\ P(n)\equiv b\pmod 4\}\qquad (b=1,3).
$$

Let $\chi=\chi_{-4}$ be zero on even integers and take the values $1,-1$ on the classes $1,3$ respectively. Write $\beta(s)=L(s,\chi)$. We use the conventions

$$
 D(x)=f_1(x)-f_3(x)=\sum_{2\le n\le x}\chi(P(n)),
 \qquad S(x)=\sum_{2\le n\le x}\frac1{\sqrt{P(n)}}.
 \tag{1}
$$

[Nilotpal Kanti Sinha, Question 2][question] (4 November 2022) asks for the growth of $f_3-f_1$, hence of $-D$. The final request in [Problem 18, contributed by Alexandre Bailleul][list], asks for an asymptotic for the character sum, with the sign of $D$. We exclude $1$ throughout (1). Powers of $2$ contribute only to $S$. In particular $D(2)=0$ and $D(3)=-1$.

All logarithms are natural. For large $x$ let

$$
 L=\log x,\qquad B=\sqrt{L\log L},\qquad
 \delta_r(x)=\int_2^x \rho\!\left(\frac L{\log t}\right)\frac{dt}{t^{1+r}}\quad (r>0).
$$

Here $\rho$ is continuous on $[0,\infty)$, equals $1$ on $[0,1]$ and satisfies $u\rho'(u)=-\rho(u-1)$ for $u>1$. We set it equal to zero on the negative half-line. For $u\ge1$ we have $u\rho(u)=\int_{u-1}^u\rho(t)\,dt$, by differentiation and the value at $1$. This excludes a first zero, so $\rho$ stays positive and the differential equation makes it nonincreasing on $[0,\infty)$.

**Theorem.** Assume that every nontrivial zero of each of $\zeta$ and $\beta$ has real part $1/2$. For every fixed $A>0$, as $x$ tends to infinity through real values,

$$
 \boxed{\displaystyle D(x)+\tfrac12 S(x)=O_A\big(S(x)B^{-A}\big).}
 \tag{2}
$$

In particular,

$$
 f_3(x)-f_1(x)\sim \tfrac12 S(x)\sim \tfrac14 x\delta_{1/2}(x),
 \qquad
 \log\frac{f_3(x)-f_1(x)}{x}\sim -B .
 \tag{3}
$$

[Section 9](#9-removing-the-hypothesis-on-zeta) shows that RH for $\beta$ alone suffices. No simplicity, spacing or independence hypothesis on zeros is imposed. The precision in (2) concerns the comparison with the **exact** sum $S$. Replacing $S$ by its leading term in (3) introduces a relative error of order $B/L$, as shown at the end of [Section 8](#8-the-dickman-integral).

Thus the lead is eventually positive, is $o(x)$ and exceeds every fixed $x^{1-\epsilon}$ for all sufficiently large $x$ depending on $\epsilon>0$. In particular Sinha's empirical fit with exponent $0.8122$ cannot describe the asymptotic growth under these hypotheses. The logarithmic estimate in (3) does not give an equivalent of the form $cxe^{-B}$. Nor do we obtain a threshold that would settle [Question 1][question], whether the lead first taken at $3$ is ever lost. Since the difference changes by at most one at each integer, a reversal would require a tie.

### Analytic hypotheses

For a precise stronger input implying the hypotheses of the theorem, take the [pinned declaration][grh] `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` in `openai/math` at `0364b3e06d1c3b91010358658966a9ae79491f15`. It concerns a primitive Dirichlet character of nonzero modulus and a zero of its $L$-function outside the integer image of [`trivialZeros`][trivial]. The unique character modulo $1$ is primitive and gives $\zeta$. Its exceptional integers are $-2,-4,\ldots$. The character $\chi$ modulo $4$ is odd and primitive since neither modulus $1$ nor modulus $2$ distinguishes $1$ from $3$ among the odd integers. It gives $\beta$, with exceptional integers $-1,-3,\ldots$. These two specializations suffice. We use the critical-line statements as hypotheses and make no assertion about verification of their source. In particular, the central nonvanishing used below will be proved separately.

### Related estimates

[Ivić, Theorem 2, (2.10)][ivic2] gives the count in each fixed reduced class modulo $k$ as $x/\varphi(k)+O_\epsilon(x\exp(-L^{3/8-\epsilon}))$. Taking the difference for $k=4$ cancels the two terms $x/2$, with at most a unit adjustment for $n=1$. Even the error $O(x\exp(-c\sqrt L))$ mentioned under GRH [after (5.6)][ivic5] exceeds the scale in (3). Ivić also evaluates the positive sums with exponent $r>0$. We return to the normalization of this result in [Section 8](#8-the-dickman-integral).

[Dawsey, Theorem 2, (3)][dawsey] treats the Frobenius class of the greatest prime factor. For $\mathbb Q(i)$ the two odd classes have equal leading terms with errors $O(x\exp(-cL^{1/3}))$. [Pollack and Singha Roy, Theorem 1.1][pollack] combine equidistribution with leading digits, allowing moduli up to any fixed power of $\log x$ for the largest prime factor. Their upper cutoff on the prime factor is at least $x^{1/U}$ for fixed $U$, whereas the range relevant below has $\log P(n)\asymp B$. [Hayani, Corollary 1.2][hayani] gives natural density one for the lead of class $3$ in the race **over primes** weighted by $p^{-1/2}$ under RH for $\beta$. Here the weight on those primes varies with $x$, and a pointwise estimate is needed.

A signed formula for the same statistic with a restriction on the integers appears in [Sinha's preprint, Theorem 1.1 and Corollary 1.2][sinha]. Under the same two hypotheses, for each fixed $k\ge2$ it states an explicit formula for the sum in (1) restricted to $\Omega(n)=k$, counting prime factors with multiplicity, and eventual negativity in that layer. The formula has scale $x^{1-1/(2k)}/L^k$ with a prime-square term and an oscillating sum over zeros. The paragraph following the corollary explains the lack of uniformity in $k$. Each fixed scale is $o(S(x))$ by (3). Indeed, the part we retain with $n\ge\sqrt x$ and $P(n)\le e^{5B}$ forces $\Omega(n)\ge L/(10B)$ since $n\le P(n)^{\Omega(n)}$. The smaller $n$ cost at most $\sqrt x$ in either sum. No fixed-layer estimate enters the proof.

### Why two prime sums arise

Write $\Psi(z,p)=\#\{m\in\mathbb N\mid 1\le m\le z,\ P(m)\le p\}$, using $P(1)=1$ here. For either $a_p=\chi(p)$ or $a_p=p^{-1/2}$ we have

$$
 \mathcal A(x)=\sum_{2\le n\le x}a_{P(n)}
       =\sum_{p\le x}a_p\Psi(x/p,p).
 \tag{4}
$$

The unique choice $p=P(n)$ leaves $m=n/p$ with $P(m)\le p$, including the possibility $p\mid m$. [Greg Martin][martin] pointed out the signed identity and suggested a smooth weight and Perron inversion. [Eric Naslund][naslund] raised the issue of cancellation in the errors. For example, [Hildebrand's estimate as stated in Ivić, (3.3)–(3.4)][ivic3] gives a main term $(x/p)\rho(L/\log p-1)$ with relative error $O(\log B/B)$ when $\log p\asymp B$. In an interval $j\le\log p<j+1$ an absolute estimate of this error for $D$ would cost about $e^{j/2}$ times the corresponding positive error bound for $S$.

For background on Perron integrals with a fixed smoothness bound see [Younis, §1.3][younis], and for estimates of $\Psi(x/d,y)/\Psi(x,y)$ see [Gorodetsky, Corollary 1.1][gorodetsky]. In (4) both arguments change together. The product over primes $q\le p$ jumps at the very primes being summed. We separate its error into an ordered pair of prime variables in Section 5. After controlling this error, we can move the integration lines and obtain a common smooth weight $g$ on the logarithmic scale. Up to errors $o(S(x))$, the two sums become

$$
 \sum_p\frac{\log p}{p}g(\log p)\quad\text{for } S(x),
 \qquad
 \sum_p\frac{\chi(p)\log p}{\sqrt p}g(\log p)\quad\text{for } D(x).
$$

After we include all prime powers in the second expression, the explicit formula for $\beta$ bounds the result by a small multiple of the first. The prime squares alone contribute half the first expression to leading order. This is the first of the two factors of $1/2$ in (3).

## 2. Two estimates for primes

The constants below can depend on fixed smooth functions and on a fixed order of differentiation. Symbols $c,C$ denote positive constants that may change at each occurrence. A factor $B^C$ always has fixed exponent, independent of the prime interval and frequencies under consideration. We use $p,q$ for primes, $\Lambda$ for the von Mangoldt function and $\|\,\cdot\,\|_1$ for the integral of the absolute value on $\mathbb R$.

Fix a nonnegative $\phi\in C_c^\infty((-1,1))$ of integral one. For $0<h\le1$ put

$$
 K_h(s)=\int_{\mathbb R}\phi(u)e^{hus}\,du,\qquad
 R_h(z)=\int_{\mathbb R}\phi(u)\mathbf 1_{ze^{hu}\ge1}\,du\quad (z>0).
$$

For any $\sigma>0$,

$$
 R_h(z)=\frac1{2\pi i}\int_{\Re s=\sigma}K_h(s)z^s\,\frac{ds}{s},
 \qquad
 |K_h(\sigma+it)|\ll_N (1+h|t|)^{-N}\quad (0\le\sigma\le2).
 \tag{5}
$$

Indeed the Mellin integral of $R_h(z)$ against $z^{-s-1}dz$ is $K_h(s)/s$ for $\Re s>0$. Integration by parts in $u$ gives the decay on every bounded strip, hence ordinary Fourier inversion in $\log z$ applies. On bounded sets $K_h$ and every fixed derivative are bounded uniformly in $h$.

### Logarithmic derivatives

Let $F_\omega$ denote $\zeta$ for $\omega$ identically one on all integers and $\beta$ for $\omega=\chi$. We recall the analytic facts needed for the contour shifts, including the growth bound that permits the use of Hadamard factorization. Write

$$
 \Xi_0(s)=s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s),\qquad
 \Xi_1(s)=(4/\pi)^{(s+1)/2}\Gamma((s+1)/2)\beta(s).
$$

For $v>0$ define

$$
 T_0(v)=\sum_{n\ge1}e^{-\pi n^2v},\qquad
 T_1(v)=\sum_{n\ge1}n\chi(n)e^{-\pi n^2v/4}.
$$

Poisson summation gives $1+2T_0(v)=v^{-1/2}(1+2T_0(1/v))$ and $T_1(v)=v^{-3/2}T_1(1/v)$. For the latter, sum $f(t)=t e^{-\pi vt^2/4}$ on the progressions modulo four, multiply by the corresponding character values and add. In the Fourier convention with kernel $e^{-2\pi iut}$ the transform is $-iu(4/v)^{3/2}e^{-4\pi u^2/v}$. At frequency $k/4$ its multiplier from the progressions is $\tfrac14\sum_{r=0}^3\chi(r)e^{2\pi irk/4}=i\chi(k)/2$. Thus the sum over all integers is $2v^{-3/2}T_1(1/v)$ and also $2T_1(v)$.

For $\Re s>1$ integrate $T_0(v)v^{s/2}$ and $T_1(v)v^{(s+1)/2}$ against $dv/v$ on $(0,\infty)$ term by term by absolute convergence. Splitting at one and using the transformations gives

$$
 \begin{aligned}
 \Xi_0(s)&=1+s(s-1)\int_1^\infty T_0(v)
            \big(v^{s/2}+v^{(1-s)/2}\big)\frac{dv}{v},\\
 \Xi_1(s)&=\int_1^\infty T_1(v)
            \big(v^{(s+1)/2}+v^{(2-s)/2}\big)\frac{dv}{v}.
 \end{aligned}
$$

In the first integral the elementary polar terms before multiplication are $1/(s-1)-1/s$. Both expressions extend to entire functions invariant under $s\mapsto1-s$. For $|s|\le R$, exponential decay of $T_i(v)$ on $[1,\infty)$ bounds the integrals by a constant times $\int_1^\infty e^{-cv}v^{R+2}\,dv$ for $R\ge2$. Stirling's formula gives growth at most $\exp(O(R\log R))$. In particular their order is at most one. The first identity gives residue one for $\zeta$ at one. The series for $\beta$ represents it throughout $\Re s>0$ by locally uniform convergence there, using bounded partial sums of $\chi$.

The Euler products and symmetry put all zeros of the completions in the closed critical strip. To handle the edges, observe that for $\sigma>1$ and real $t$,

$$
 |\zeta(\sigma)^3 F_\omega(\sigma+it)^4\zeta(\sigma+2it)|\ge1 .
$$

In the logarithm of the modulus the coefficient at $p^k$ after removing $p^{-k\sigma}/k$ is $3+4\omega(p)^k\cos u+\cos(2u)$ with $u=kt\log p$. It is nonnegative since for $\omega(p)^k=\pm1$ it is $2(1\pm\cos u)^2$, and for value zero it is at least two. At fixed $t\ne0$ a zero of $F_\omega(1+it)$ would force the product to tend to zero as $\sigma\downarrow1$. At $s=1$ the completions are nonzero by the residue just computed and the alternating series for $\beta(1)$. Symmetry treats the other edge. Thus the zeros of these entire functions are exactly the nontrivial zeros of the respective $L$-functions.

Let $\rho_0$ run through the zeros of the relevant completion $\Xi$, with multiplicity. By Hadamard factorization,

$$
 \frac{\Xi'}{\Xi}(z)=b_\Xi+
     \sum_{\rho_0}\left(\frac1{z-\rho_0}+\frac1{\rho_0}\right)
$$

for a constant $b_\Xi$, with no term at zero. Taking real parts at $z=2+iu$ gives

$$
 \sum_{\rho_0}\frac{1}{1+(u-\Im\rho_0)^2}\ll\log(3+|u|).
 \tag{6}
$$

In fact $\Re\big((2+iu-\rho_0)^{-1}\big)$ is comparable to the summand. The constant in the logarithmic derivative and the sum of $\Re(1/\rho_0)$ are bounded, since the real parts of the zeros are bounded and $\sum_{\rho_0}|\rho_0|^{-2}<\infty$ by the order bound. On the other side the Euler series at real part $2$ is absolutely convergent and the gamma term is $O(\log(3+|u|))$ by Stirling's formula.

Subtract the logarithmic derivatives at $z=\sigma+iu$ and $2+iu$, with $1/4\le\sigma\le2$. For $|\Im\rho_0-u|>1$ each difference of reciprocal terms is bounded by a constant times the summand of (6). There are $O(\log(3+|u|))$ closer zeros. Removing the gamma and polynomial factors and retaining the pole term explicitly gives, at regular points,

$$
 \frac{F_\omega'}{F_\omega}(z)
 =-\frac{\mathbf 1_{\omega=1}}{z-1}
  +\sum_{|\Im\rho_0-u|\le1}\frac1{z-\rho_0}
  +O(\log(3+|u|)).
 \tag{7}
$$

The error is uniform even as $z$ approaches a displayed singularity. These arguments require no lower bound on distances between zeros.

### A twist of arbitrary height

**Lemma 1.** For $X\ge3$ and every real $\tau$,

$$
 \sum_{n\le X}\Lambda(n)\omega(n)n^{-i\tau}
 =\mathbf 1_{\omega=1}\frac{X^{1-i\tau}}{1-i\tau}
   +O\!\left(\sqrt X\,\log^3(3+X+|\tau|)\right).
 \tag{8}
$$

Only RH for $F_\omega$ is used in this assertion.

**Proof.** First take $X$ a large half-integer and $h=X^{-2}$. Neither $Xe^h$ nor $Xe^{-h}$ is as much as $1/2$ from $X$. Thus $R_h(X/n)=\mathbf 1_{n\le X}$ for all integers $n\ge1$. On the line $\Re s=2$ absolute convergence gives the sum as the integral in (5) with $z=X$ and additional factor $-F_\omega'(s+i\tau)/F_\omega(s+i\tau)$.

Move to $\sigma_0=1/2+1/\log X$, taking $X$ large enough that $\sigma_0\le3/4$. The pole at $s=1-i\tau$ for $\omega=1$ contributes $X^{1-i\tau}K_h(1-i\tau)/(1-i\tau)$. Since $|e^{hu(1-i\tau)}-1|\le e h|u||1-i\tau|$, dropping the kernel here costs $O(Xh)$ uniformly. By RH every zero in (7) is at horizontal distance at least $1/\log X$ from the strip of the shift. On the new line the pole is a fixed distance away, and on the horizontal sides at heights $\pm H$ it is also separated for $H>|\tau|+2$. Thus on these three sides

$$
 \left|\frac{F_\omega'}{F_\omega}(s+i\tau)\right|
 \ll \log X\log(3+|t|+|\tau|),\qquad t=\Im s.
$$

For fixed $X,\tau$ the horizontal integrals tend to zero by (5). On the new line $X^{\sigma_0}=e\sqrt X$. Splitting at $|t|=X^2$ gives

$$
 \int_{\mathbb R}
 \frac{\log(3+|t|+|\tau|)}{(1+|t|)(1+|t|/X^2)^2}\,dt
 \ll \log X\log(3+X+|\tau|).
$$

For the tail one can put $|t|=X^2v$ and use the integrability of $(1+\log v)v^{-3}$ on $[1,\infty)$. This proves (8) at half-integers. For general $X$ use $\lfloor X\rfloor+1/2$. The main term has derivative of modulus one in the ordinary case, and bounded $X$ is immediate. $\square$

Powers $p^k$ with $k\ge2$ cost $O(\sqrt X\log^2 X)$ in (8) by counting the possible bases for each $k\le\log X/\log 2$. Subtracting at two endpoints and using partial summation with $1/\log t$, we obtain for $j\ge1$ and any interval $I\subset[j,j+1]$

$$
 \sum_{\log p\in I}\omega(p)p^{-i\tau}
 -\mathbf 1_{\omega=1}\int_I e^{(1-i\tau)v}\frac{dv}{v}
 \ll e^{j/2}\big(1+j+\log(3+|\tau|)\big)^3 .
 \tag{9}
$$

Either endpoint may be included or excluded since a single term is harmless. The oscillation has already been incorporated in (8) before partial summation. In particular $j\asymp B$ and $|\tau|\le e^{20B}$ cost only $e^{j/2}B^C$. At $\tau=0$ we also have, for all $z\ge2$,

$$
 \vartheta(z)=\sum_{p\le z}\log p=z+O(\sqrt z\log^3(3z)),
 \qquad
 \sum_{p\le z}\chi(p)\ll\sqrt z\log^3(3z).
 \tag{10}
$$

### A test function for the beta zeros

**Lemma 2.** Under RH for $\beta$, for $g\in C_c^\infty((0,\infty))$ and each integer $m\ge2$,

$$
 \left|\sum_{n\ge2}\frac{\chi(n)\Lambda(n)}{\sqrt n}g(\log n)\right|
 \ll_m \|g^{(m)}\|_1 .
 \tag{11}
$$

**Proof.** Put $G(s)=\int g(v)e^{(s-1/2)v}\,dv$. On the line $\Re s=2$, Fourier inversion and absolute convergence identify the sum with

$$
 \frac1{2\pi i}\int_{\Re s=2}G(s)\frac{-\beta'(s)}{\beta(s)}\,ds .
$$

Shift to $\Re s=1/4$. For every large integer $n$ one can choose $T_n\in[n,n+1]$ at distance at least $c/\log n$ from every zero ordinate. Indeed (6) bounds their number in $[n-1,n+2]$ by $O(\log n)$, so the deleted intervals have total length less than one for small $c$. Conjugation gives the same separation at $-T_n$. Formula (7) bounds the logarithmic derivative by $O(\log^2 T_n)$ there. For each fixed $g$, integration by parts gives arbitrarily rapid decay of $G$ on the horizontal sides. They disappear before any limit in $x$ is taken.

Each nontrivial zero $1/2+i\gamma$ contributes $-G(1/2+i\gamma)$ per occurrence. There is no central term because the convergent alternating series gives $\beta(1/2)>1-1/\sqrt3>0$. By (6) and isolation of zeros, $\sum_\gamma|\gamma|^{-m}<\infty$. Integrating by parts $m$ times bounds each transform by $|\gamma|^{-m}\|g^{(m)}\|_1$. On the new line (7) gives $O(\log(3+|t|))$ for the logarithmic derivative, and

$$
 |G(1/4+it)|\le |{-1/4+it}|^{-m}\|g^{(m)}\|_1
$$

by the same integration by parts and positivity of the support variable. This proves (11), with a constant independent of the location and size of the support. $\square$

## 3. The real saddle and the ordinary prime measure

Let $a=\log 2$. The interval $\mathcal I=[B/6,6B]$ will leave room for rounding the ends of shorter intervals. Uniformly for $y\in\mathcal I$, let $d=d(y)>0$ solve

$$
 \int_a^y e^{dv}\,dv=L-y,\qquad \alpha(y)=1-d(y),\qquad
 V(y)=\int_a^y v e^{dv}\,dv .
 \tag{12}
$$

The integral in the equation increases strictly from $y-a<L-y$ to infinity. The derivative with respect to $d$ is $V>0$, so the solution is smooth. Define

$$
 J(s,y)=\int_a^y e^{(1-s)v}\frac{dv}{v},\qquad
 H(s,y)=s(L-y)+y/2+J(s,y),\qquad F(y)=H(\alpha(y),y).
 \tag{13}
$$

The term $y/2$ will compensate for taking a factor $p^{-1/2}$ outside the integral when $y=\log p$. We have $H_s(\alpha,y)=0$ and $H_{ss}(\alpha,y)=V$.

### Size and variation

Set $\lambda=yd(y)$ and $E=e^\lambda$. Uniformly on $\mathcal I$,

$$
 \lambda=\log B+O(1),\qquad E\sim\frac{B^2}{2y},\qquad
 V\sim yL,\qquad J(\alpha,y)\ll\log B+B/\log B.
 \tag{14}
$$

Indeed $(e^\lambda-e^{a\lambda/y})/\lambda=(L-y)/y$. Substitution of $\log B\pm C$ brackets the solution for a sufficiently large fixed $C$, since $L\log B\sim B^2/2$ and $y/B$ stays in a compact subinterval of $(0,\infty)$. This gives the first two estimates. Integration by parts gives $V=(yE-ae^{ad}-(L-y))/d$, proving the third since $E/d\sim L$ and $yd\to\infty$. For the last, use $v\le 1/d$ and then integrate $e^z/z$ from $1$ to $\lambda$, splitting at $\lambda/2$.

Differentiating (12) and using stationarity in (13) gives

$$
 \begin{aligned}
 d'&=-(1+E)/V=O(1/L),\\
 F'&=\tfrac12-\alpha+E/y=O(1),\\
 F''&=\frac{E}{y^2}(\lambda-1)-\frac{(1+E)^2}{V}
       =O(\log B/B).
 \end{aligned}
 \tag{15}
$$

All fixed higher derivatives of $\alpha$ are bounded by fixed powers of $B$. Indeed successive implicit differentiations have leading coefficient $V$ and the remaining partial derivatives in (12) involve only moments of $e^{dv}$ on $[a,y]$ and endpoint terms, all polynomially bounded by (14).

For an integer $j$ with $I_j=[j,j+1)\subset\mathcal I$, put $\alpha_j=\alpha(j)$ and $J_j=J(\alpha_j,j)$. If $y\in I_j$ and $\sigma$ is between $\alpha_j$ and $\alpha(y)$, then

$$
 |\sigma-\alpha(y)|\ll L^{-1},\qquad
 H(\sigma,y)=F(y)+O(B/L),\qquad J(\alpha_j,y)=J_j+O(1).
 \tag{16}
$$

The first bound follows from (15). In the second the linear term vanishes and $H_{ss}(\sigma,y)\ll V(y)$ since $y/L=o(1)$. In the third the integrand at the upper end is $O(1)$ by (14).

Fix $w\in C_c^\infty((1/5,5))$ with $0\le w\le1$, equal to $1$ on $[1/4,4]$. Our positive scale and its maximum exponent are

$$
 M=\int_{\mathcal I}w(y/B)\frac{e^{F(y)}}{y\sqrt{V(y)}}\,dy,\qquad
 F_*=\max_{y\in\mathcal I}F(y).
$$

By (12)–(14),

$$
 F(y)=L-\tfrac12(y+B^2/y)+o(B),\qquad
 F_*=L-B+o(B),\qquad e^{F_*}B^{-C}\ll M\ll B^C e^{F_*}.
 \tag{17}
$$

Indeed $d(L-y)\sim B^2/(2y)$ and $J=o(B)$. Every maximum has $y/B\to1$ since $(z+1/z)/2$ has its unique minimum at $1$ for $z>0$. Off any fixed neighborhood of $1$ in that ratio, $F\le F_*-cB$ with $c>0$ depending on the neighborhood. The lower bound for $M$ follows by integrating within one unit of a maximum using (15). In particular $\log(M/x)\sim-B$.

We will call an error **negligible** if it is $O_A(MB^{-A})$ for every fixed $A>0$. For instance $B^Ce^{F_*-c\sqrt B}$ is negligible by the polynomial comparison in (17). The less precise expansion $F_*=L-B+o(B)$ alone would not justify such a comparison.

### The discrepancy on a logarithmic interval

Use the signed measure

$$
 d\mathcal R(v)=\sum_q\delta_{\log q}(dv)-\mathbf 1_{v\ge a}\frac{e^v}{v}\,dv
$$

with $\delta_b$ denoting unit mass at $b$. Put $Y=7B$, fixed while $y$ varies. We record separately what is needed from the ordinary primes. From (10) by partial summation we have the following convenient common bounds for $z\ge 2$ and $v\ge a$,

$$
 \vartheta(z)-z\ll z e^{-c\sqrt{\log z}},\qquad
 \mathcal R([a,v])\ll e^{v-c\sqrt v}.
 \tag{18}
$$

Here and below a bound on a signed quantity bounds its modulus. For real $|\sigma-1|\le 12\log B/B$ and $I\subset[B/8,Y]$ any interval, put

$$
 N_{\sigma,I}(u)=\int_I e^{-(\sigma+iu)v}\,d\mathcal R(v).
$$

We shall use

$$
 \sup_{|u|\le 1}|N_{\sigma,I}(u)|
 +\int_{-e^{20B}}^{e^{20B}}\frac{|N_{\sigma,I}(u)|}{1+|u|}\,du
 \ll e^{-c\sqrt B}.
 \tag{19}
$$

Under RH for $\zeta$ this follows immediately from (9) with $\omega=1$. Split $I$ into unit intervals and partial intervals. On the piece in $[j,j+1]$ transfer just $e^{-\sigma v}$ by partial summation. The bound there is $B^Ce^{-(\sigma-1/2)j}$ at every indicated frequency, uniformly in endpoints. Summation gives $O(e^{-cB})$ and the integrated bound costs only $O(B)$ more. Section 9 gives an alternative proof of (18)–(19).

For later use define the analytic function

$$
 C_Y(s)=\int_{[a,Y]}e^{-sv}\,d\mathcal R(v)
         +\sum_q\sum_{k\ge2}\frac{q^{-ks}}{k}
 \qquad (\Re s>1/2).
 \tag{20}
$$

The integral has finite support and the series converges locally absolutely. On $|\Re s-1|\le12\log B/B$, $|\Im s|\le1$, this function and every fixed derivative are bounded independently of $B$. In fact on $[a,Y]$ we have $|1-\Re s|v=o(1)\sqrt v$ uniformly. Integration by parts, with zero cumulative mass before $a$, gives

$$
 \begin{aligned}
 \int_{[a,Y]}(-v)^m e^{-sv}\,d\mathcal R(v)
 &=(-Y)^m e^{-sY}\mathcal R([a,Y])\\
 &\quad-\int_a^Y \mathcal R([a,v])
        \frac{d}{dv}\big((-v)^m e^{-sv}\big)\,dv .
 \end{aligned}
$$

The endpoint is bounded. By (18) the integrand is $O_m((1+v)^{m+1}e^{-c\sqrt v/2})$ after decreasing $c$ if needed. The differentiated series converges absolutely for $\Re s\ge3/4$. In particular $C_Y(1)$ is real and tends to a finite constant $C_\infty$ by the same argument at $s=1$. Keeping $Y$ finite avoids any appeal to convergence of the discrepancy integral to infinity to the left of $1$.

## 4. Localizing the finite products

For $z\ge2$ and $\Re s>0$ write

$$
 Z(s,z)=\prod_{q\le z}(1-q^{-s})^{-1}.
$$

Take its logarithm by summing $q^{-ks}/k$ over $q\le z$, $k\ge1$. For $a\le y\le Y$ and $s$ with $|\Re s-1|\le12\log B/B$, $|\Im s|\le1$, splitting this logarithm gives the exact identity

$$
 \begin{aligned}
 Z(s,e^y)&=\exp\{J(s,y)+C_Y(s)-E_Y(s,y)-P_2(s,y)\},\\
 E_Y(s,y)&=\int_{(y,Y]} e^{-sv}\,d\mathcal R(v),\qquad
 P_2(s,y)=\sum_{q>e^y}\sum_{k\ge2}\frac{q^{-ks}}{k}.
 \end{aligned}
 \tag{21}
$$

In particular the left endpoint in $E_Y$ is open. For $y\in\mathcal I$ and these $s$,

$$
 |E_Y(s,y)|\ll e^{-c\sqrt B},\qquad
 |P_2(s,y)|\ll e^{(1-2\Re s)y}\ll B^C e^{-y}.
 \tag{22}
$$

Use (19) for the first bound and sum over all integers above $e^y$ for the second. All the saddle lines in (16) lie inside the stated strip for large $B$ by (14).

### Removing the ends and smoothing the integer cutoff

In (4) insert $w((\log p)/B)$. For $p\le e^{B/4}$ the cost is at most $\Psi(x,e^{B/4})$. With $b=B/4$ and $\sigma=1-\log B/b$ we have

$$
 \Psi(x,e^b)\le x^\sigma Z(\sigma,e^b)
       \le x\exp(-2B+o(B)).
$$

The first inequality sums $(x/m)^\sigma$ over all the allowed $m$. In the second, (20)–(22) reduce the logarithm of the product to $J(\sigma,b)+O(1)=O(\log B+B/\log B)$ by the integral estimate in (14), since $(1-\sigma)b=\log B$. Also $L\log B/b\sim2B$.

For $p\ge e^{4B}$ fix $m=n/p\le xe^{-4B}$. Sum first over

$$
 \max(P(m),e^{4B})\le p\le x/m
$$

with weight $a_p(1-w((\log p)/B))$. The cutoff has bounded total variation independently of $B$. For the signed weight apply (10) on each initial segment and use partial summation. For the positive weight use $\sum_{n\le z}n^{-1/2}\le2\sqrt z$. In both cases the bound is $O(\sqrt{x/m}\,L^C)$. Summation over $m$ gives $O(xe^{-2B}L^C)$. Both ends are negligible by (17).

Now average the integer cutoff $xe^{\eta u}$ against $\phi(u)\,du$ with

$$
 \eta=e^{-3B},\qquad T=e^{5B}.
$$

Keep $B,w$ and the whole partition into $I_j$ fixed. Only integers in $[xe^{-\eta},xe^\eta]$ can change their contribution, each by at most one by (4). The cost $O(x\eta+1)$ is negligible, including for integral $x$.

In the rest of the proof sum over the $O(B)$ integers $j$ for which $I_j$ meets the support of $w(y/B)$, omitting intervals with no primes. Then $B/5-1\le j\le5B$ and $I_j\subset\mathcal I$. Write $y_p=\log p$, and write $\sum_{p\in j}$ for $\sum_{y_p\in I_j}$. Applying (5) with $z=x/(pm)$ gives, for every fixed $A>0$,

$$
 \begin{aligned}
 \mathcal A(x)&=\sum_j\frac1{2\pi i}
 \int_{\Re s=\alpha_j}\frac{K_\eta(s)}{s}
 \sum_{p\in j} a_p w(y_p/B)e^{s(L-y_p)}Z(s,p)\,ds\\
 &\quad+O_A(M B^{-A}).
 \end{aligned}
 \tag{23}
$$

For each $p$ the absolute sum of $m^{-\alpha_j}$ over $P(m)\le p$ is the finite product $Z(\alpha_j,p)$. Together with (5) this justifies the interchange including the infinite sum over $m$. The line is common to all primes in one interval.

### Large imaginary parts

Write $s=\alpha_j+it$ and

$$
 N_j=\exp\{\alpha_j(L-j)+J_j\}=e^{F(j)-j/2}.
$$

By (16) and (20)–(22), $|Z(s,p)|\le Z(\alpha_j,p)\ll e^{J_j}$. For $|t|>T$ taking absolute values term by term in (23) is harmless. The absolute contribution $E_{j,>T}$ of each interval satisfies

$$
 E_{j,>T}\ll e^j N_j\int_T^\infty(1+\eta t)^{-N}\frac{dt}{t}
 \ll e^{F(j)+j/2}e^{-2NB}.
$$

For example $N=4$ gives a negligible total.

For $1\le |t|\le T$ we use both oscillations in (23). First put $\ell_j=1/d(j)\asymp B/\log B$ and $I_j^-=[j-\ell_j,j]$. This lies in $[B/8,Y]$ for large $B$ and is to the left of or at every $y_p$ in the interval. All terms in

$$
 \log Z(\alpha_j,p)-\log |Z(s,p)|
 =\sum_{q\le p}\sum_{k\ge1}
     \frac{q^{-k\alpha_j}}{k}(1-\cos(kt\log q))
$$

are nonnegative. Retain only $k=1$ with $\log q\in I_j^-$. Putting $R_j(t)=N_{\alpha_j,I_j^-}(t)$, this part equals

$$
 \int_{I_j^-}(1-\cos(tv))\frac{e^{d(j)v}}{v}\,dv
      +R_j(0)-\Re R_j(t).
$$

By (14) the density is bounded below by a positive constant on the full interval. Taking it out by nonnegativity, the remaining integral is at least $\ell_j-2/|t|$. Since $R_j(0)=o(1)$, we obtain

$$
 \max_{p\in j}|Z(s,p)|\ll e^{J_j}\big(e^{-c\ell_j}+|R_j(t)|\big).
 \tag{24}
$$

For $|R_j(t)|\le1$ use the preceding logarithmic lower bound. For $|R_j(t)|>1$ use the bound on the real axis. Importantly the right side is common to the interval.

Next order its primes as $p_1<\dots<p_h$ and set $Z_i=Z(s,p_i)$. Consecutive terms satisfy the exact jump formula

$$
 Z_i-Z_{i-1}=p_i^{-s}Z_i\quad (2\le i\le h),\qquad
 \sum_{p\in j}p^{-\alpha_j}\ll e^{(1-\alpha_j)j}/j\ll1.
 \tag{25}
$$

For the sum use $\pi(z)\ll z/\log z$ from (18) and then (14). Hence $|Z_h|+\sum_{i=2}^h|Z_i-Z_{i-1}|\ll\max_i|Z_i|$. Multiplication by $w(y_p/B)e^{-\alpha_j(y_p-j)}$ preserves this upper bound up to a constant, since that multiplier has bounded supremum and variation.

Partial sums of $a_p p^{-it}$ within the interval are $\ll e^{j/2}B^C$, by (9) for $\chi$ and absolute values for $p^{-1/2}$. Apply Abel summation with this oscillation in the partial sums, **before** integration in $t$. Restoring $e^{\alpha_j(L-j)}$ gives

$$
 \left|\sum_{p\in j}a_p w(y_p/B)e^{s(L-y_p)}Z(s,p)\right|
 \ll B^C e^{F(j)}\big(e^{-c\ell_j}+|R_j(t)|\big).
$$

The common factor $e^{itL}$ has modulus one. Since $|K_\eta(s)/s|\ll(1+|t|)^{-1}$, the integral in this range is negligible by (19) and $\log T=5B$, even after summing in $j$. Including $p^{-it}$ in the variation would have incurred an uncontrolled cost in $|t|$. Taking absolute values in $p$ first would instead have lost a factor of order $e^{j/2}$ up to powers of $B$.

## 5. Cancellation at a moving prime endpoint

It remains to handle $s=\alpha_j+it$, $|t|\le1$. We show that in (23) we can now replace $Z(s,p)$ by

$$
 Z_0(s,y_p)=\exp\{J(s,y_p)+C_Y(s)\}
 \tag{26}
$$

with a negligible **summed** error. The difficulty is that the coarser bound in (22) for $E_Y$ cannot absorb $e^{j/2}$, and even a bound $B^Ce^{-j/2}$ would still leave an error of the size of the target up to powers of $B$.

Use the entire function $b(z)=\int_0^1e^{-uz}\,du$. The exact identity $e^{-z}=1-zb(z)$ and (21)–(22) give

$$
 \frac{Z(s,p)}{Z_0(s,y_p)}
 =1-E_Y(s,y_p)b(E_Y(s,y_p))+O(B^C e^{-j}).
 \tag{27}
$$

Only $P_2$ has been estimated in the remainder. Since $|Z_0|\ll e^{J_j}$, the last error costs $O(B^C N_j)$ per interval by absolute summation over at most $O(e^j)$ primes. For $a_p=p^{-1/2}$ the middle term also costs at most $O(N_j e^{j/2}e^{-c\sqrt B})$ by (22). These estimates are negligible since $N_j=e^{F(j)-j/2}$.

### The two measures

For the signed sum define, on $I_j$,

$$
 \begin{aligned}
 r(y)&=w(y/B)e^{-\alpha_j(y-j)}
       e^{J(s,y)-J_j+C_Y(s)} b(E_Y(s,y)),\\
 d\mu(y)&=\sum_{p\in j}\chi(p)p^{-it}r(y_p)\delta_{y_p}(dy),\\
 d\nu(v)&=\mathbf 1_{I_j}(v)e^{-sv}\,d\mathcal R(v).
 \end{aligned}
 \tag{28}
$$

After removing $N_j e^{itL}$, the middle term of (27), apart from its sign, is $\int E_Y(s,y)\,d\mu(y)$. It is essential that $r$ has bounded supremum and bounded variation on $I_j$, uniformly in $j,t,x$. Indeed $|J_y(s,y)|\ll1$ and $\Re J(s,y)\le J_j+O(1)$. The variation of $E_Y(s,y)$ as $y$ moves across the interval is at most

$$
 \int_{I_j} e^{-\alpha_j v}\,|d\mathcal R|(v)
 \le \sum_{p\in j}p^{-\alpha_j}+\int_j^{j+1}\frac{e^{d(j)v}}{v}\,dv\ll1
$$

by (14) and (25). On the disk $|z|\le1$, $b,b'$ are bounded, so its composition with $E_Y$ obeys the same type of bound. In particular no absolute estimate for $E_Y^2$ is needed.

Use $\widehat\mu(\xi)=\int e^{-i\xi y}\,d\mu(y)$ and similarly for functions and other measures. For $R=e^{3j}$ we have

$$
 \begin{aligned}
 \sup_{|\xi|\le R}|\widehat\mu(\xi)|&\ll e^{j/2}B^C,
 &\|\mu\|_{\rm TV}&\ll e^j,\\
 \int_{-R}^{R}|\widehat\nu(\xi)|\frac{d\xi}{1+|\xi|}
     &\ll e^{-c\sqrt B},
 &\|\nu\|_{\rm TV}&\ll1 .
 \end{aligned}
 \tag{29}
$$

Here $\|\,\cdot\,\|_{\rm TV}$ denotes total mass of the variation measure. The first frequency estimate follows by Abel summation with $r$ and (9) for $\chi$ at $t+\xi$. For the second, $\widehat\nu(\xi)=N_{\alpha_j,I_j}(t+\xi)$, so use (19), since $1+|\xi|\asymp 1+|t+\xi|$ and $R+1\le e^{20B}$. In the two-RH proof the pointwise bound here is in fact $B^C e^{-j/2}$ by (9) with $\omega=1$. The two opposite exponents in $j$ are what permit cancellation in the ordered sum.

### The strict inequality

For $y\in I_j$ the portion of $E_Y(s,y)$ on $[j+1,Y]$ is independent of $y$. It has size $O(e^{-c\sqrt B})$ by (19), so its integral against $\mu$ is $\ll e^{j/2}B^Ce^{-c\sqrt B}$ by (29) at zero. The remaining contribution is

$$
 \iint \mathbf 1_{v>y}\,d\mu(y)\,d\nu(v).
 \tag{30}
$$

Choose a smooth function $U$ equal to zero on $(-\infty,0]$, equal to one on $[1,\infty)$ and between zero and one everywhere. Let $\psi$ be smooth, supported on $(-2,2)$ and equal to one on $[-1,1]$. Put $h=e^{-2j}$ and $U_h(z)=\psi(z)U(z/h)$. For $v,y\in I_j$ this changes the step only on $0<v-y<h$. Distinct integers in $[e^j,e^{j+1})$ have logarithms separated by at least $e^{-j-1}>h$, by the mean value theorem. On the diagonal $U_h(0)=0$. Thus every pair of atoms is counted exactly. The continuous part of $\nu$ has density of modulus $e^{d(j)v}/v\ll1$, so the change in (30) is $O(e^jh)$.

The norms $\|U_h\|_1,\|U_h'\|_1$ are bounded and $\|U_h^{(m)}\|_1\ll_m h^{1-m}$ for $m\ge2$, by scaling the transition interval. Consequently

$$
 |\widehat U_h(\xi)|\ll_m
 \min(1,|\xi|^{-1},h^{1-m}|\xi|^{-m}).
$$

Absolute Fourier inversion and finiteness of the measures turn the smoothed expression into

$$
 \frac1{2\pi}\int_{\mathbb R}
 \widehat U_h(\xi)\widehat\mu(\xi)\widehat\nu(-\xi)\,d\xi .
$$

The part $|\xi|\le R$ is $\ll e^{j/2}B^Ce^{-c\sqrt B}$ by (29). Beyond $R$ use total variations, obtaining $O_m(e^j(hR)^{1-m})=O(e^{-2j})$ for $m=4$. Including the step error and the constant tail, we have proved

$$
 \left|\int E_Y(s,y)\,d\mu(y)\right|
 \ll B^C e^{j/2-c\sqrt B}.
 \tag{31}
$$

This argument separates two sums over the same primes without any statistical assumption on the pairs. Multiplication by $N_j$, integration against the bounded kernel on $|t|\le1$ and summation over $j$ give a negligible error by (17). This proves the replacement (26).

## 6. A common smooth weight

Set

$$
 A_0(s)=e^{C_Y(s)}K_\eta(s)/s,\qquad
 \Phi(s,y)=e^{H(s,y)}A_0(s),\qquad
 W(y)=\frac1{2\pi}\int_{-1}^1\Phi(\alpha(y)+it,y)\,dt .
 \tag{32}
$$

These definitions of $\Phi,W$ are for $y\in\mathcal I$. On the strip used in (20) the amplitude $A_0$ is analytic in a neighborhood of the rectangle and all its fixed derivatives are bounded. Conjugation gives real $W$.

### Moving the short vertical segments

After (26) the integral for $p$ in (23) is the integral of $\Phi(s,y_p)\,ds/(2\pi i)$ from $\alpha_j-i$ to $\alpha_j+i$, multiplied by $a_p p^{-1/2}w(y_p/B)$. We now move to $\alpha(y_p)\pm i$.

Write $\Delta(y)=\alpha(y)-\alpha_j$ and $s_\pm=\alpha_j+\theta\Delta(y)\pm i$ for $0\le\theta\le1$. For $\sigma$ between the two real parts, we have

$$
 H(\sigma,y)-\Re H(\sigma+it,y)
 =\int_a^y(1-\cos(tv))\frac{e^{(1-\sigma)v}}{v}\,dv .
 \tag{33}
$$

On the last interval of length $\ell=1/d(y)\asymp B/\log B$ the density is bounded below uniformly by (14) and (16). At $t=\pm1$ the integral is therefore $\gg\ell$ since the unweighted cosine integral has modulus at most $2$. Equations (15)–(16) imply

$$
 |e^{H(s_\pm,y)}|\ll e^{F(j)-cB/\log B}.
$$

By Cauchy's theorem, with both vertical integrals oriented upwards,

$$
 \int_{\alpha_j-i}^{\alpha_j+i}\Phi(s,y)\,ds
 -\int_{\alpha(y)-i}^{\alpha(y)+i}\Phi(s,y)\,ds
 =\int_0^1 \Delta(y)\big(\Phi(s_-,y)-\Phi(s_+,y)\big)\,d\theta.
$$

For fixed $\theta$ and either choice of sign, the supremum and variation on $I_j$ of

$$
 w(y/B)\Delta(y)\Phi(s_\pm,y)
$$

are $\ll B^C e^{F(j)-cB/\log B}$. To see this, differentiate along $y$. Besides the derivatives of $w(y/B)$ and $\Delta$ one obtains $H_y+\theta\alpha'H_s$ multiplying the integrand and $\theta\alpha'A_0'$ in place of the amplitude. Here $|H_s|\ll L$ by (12) and (16), $|H_y|\ll1$ by (14), and $|\alpha'|\ll1/L$. The oriented length $\Delta$ is smooth even where it vanishes.

The partial sums of $\chi(p)/\sqrt p$ on $I_j$ are $\ll B^C$ by (9) and partial summation, and $\sum_{p\in j}1/p\ll1/j$. Abel summation at fixed $\theta$ followed by integration in $\theta$ makes the total horizontal contribution negligible. Bounding each horizontal integral separately and then summing its modulus would not suffice. We have proved for both choices in (4)

$$
 \mathcal A(x)=\sum_p a_p p^{-1/2}w(y_p/B)W(y_p)+O_A(MB^{-A})
 \qquad(A>0).
 \tag{34}
$$

A weight multiplied by $w(y/B)$ is understood to be zero off $\mathcal I$.

### Size of the vertical integral

Write $U_0(y)=e^{F(y)}/\sqrt{V(y)}$. We claim, uniformly on $\mathcal I$,

$$
 W(y)=\left(\frac{e^{C_\infty}}{\sqrt{2\pi}}+o(1)\right)U_0(y).
 \tag{35}
$$

For $\sigma=\alpha(y)$, denote (33) by $\mathcal D(t,y)$. If $|t|\le1/y$ then $1-\cos(tv)\gg t^2v^2$ throughout and $\mathcal D\gg Vt^2$. For $1/y\le |t|\le1$ use the last interval of length $\ell$ again. Integrating the exponential of $itv$ over that interval gives

$$
 \mathcal D(t,y)\gg
 \ell\left(1-\left|\frac{\sin(t\ell/2)}{t\ell/2}\right|\right)
 \gg \ell\min(1,t^2\ell^2)\gg \frac B{(\log B)^3}.
 \tag{36}
$$

The middle bound follows by Taylor expansion at zero, strict inequality $|\sin u|<|u|$ elsewhere and decay of $|\sin u/u|$ at infinity. This also controls phases with $ty$ close to multiples of $2\pi$.

In the first range set $z=t\sqrt V$. Taylor expansion using $|H_{sss}(\alpha+it,y)|\le yV$ gives

$$
 H(\alpha+it,y)=F(y)-z^2/2+O\big(B|z|^3/\sqrt V\big).
$$

Uniformly, $B/\sqrt V\to0$ and $\sqrt V/y\to\infty$. On bounded $z$ intervals $A_0(\alpha+it)\to e^{C_\infty}$ by (20), the derivative bound there and $K_\eta(1)\to1$. The majorant after removing $e^F$ is a constant times $e^{-cz^2}$ throughout the first range. Bound the tails of this Gaussian first and use (36) on the remaining $t$ interval. The resulting uniform limit, with the factor $1/(2\pi)$ in (32), is (35).

### Derivatives without differentiating the asymptotic

Put $q_B=(\log B/B)^{1/2}$ and

$$
 g(y)=w(y/B)W(y)/y
 \tag{37}
$$

extended by zero. This is in $C_c^\infty((0,\infty))$. We will prove

$$
 \int g\sim \frac{e^{C_\infty}}{\sqrt{2\pi}}M,\qquad
 \|g^{(m)}\|_1\ll_m M q_B^m\quad(m=0,1,2,\ldots).
 \tag{38}
$$

The first assertion follows from (35). For the second we need moments of the slope $F'$ but no precise location or curvature at a maximum. Write $I_k=\int_{\mathcal I}(F')^{2k}e^F\,dy$. Integration by parts for $k\ge1$ gives

$$
 I_k=[(F')^{2k-1}e^F]_{\partial\mathcal I}
      -(2k-1)\int_{\mathcal I}(F')^{2k-2}F'' e^F\,dy ,
$$

where the bracket is the value at the right endpoint minus the value at the left. Both endpoint values are $O_k(e^{F_*-cB})$ by (15) and (17). Since $I_0\gg e^{F_*}$, (15) gives $I_k\ll_k q_B^{2k}I_0$ by induction. Odd absolute moments follow by Cauchy–Schwarz. The factor $1/(y\sqrt V)$ is comparable to $1/(B\sqrt{BL})$ everywhere, and deleting the part where $w\ne1$ from $I_0$ costs $O(Be^{F_*-cB})$. Consequently for every integer $r\ge0$

$$
 \int_{\mathcal I}|F'|^r\frac{U_0(y)}{y}\,dy\ll_r q_B^r M .
 \tag{39}
$$

For any smooth integrand $Q(s,y)$ analytic in $s$ near the segments, the chain rule and $\partial_t Q=iQ_s$ give

$$
 \frac d{dy}\int_{-1}^1 Q(\alpha(y)+it,y)\,dt
 =\int_{-1}^1 Q_y(\alpha(y)+it,y)\,dt
   +\frac{\alpha'(y)}i[Q(\alpha(y)+it,y)]_{t=-1}^{1}.
 \tag{40}
$$

Thus the $m$th derivative in (32) has interior integrand $\partial_y^m\Phi$ at **fixed** $s$. Inductively all other terms are endpoint values of mixed partials of $\Phi$ multiplied by polynomials in derivatives of $\alpha$. Indeed differentiation of a boundary value applies $\partial_y+\alpha'\partial_s$ there. All these terms are $O_m(B^{C_m}e^{F(y)-cB/\log B})$ by (33) at $t=\pm1$, (12)–(15) and the derivative bounds for $A_0$. Each fixed mixed derivative of $H$ costs at most a polynomial, by differentiating its defining integral. The same polynomial bound with the saving in (36) applies to the interior integrals for $1/y\le |t|\le1$.

In the central range $|t|\le1/y$ at $s=\alpha(y)+it$,

$$
 \begin{aligned}
 H_y&=\tfrac12-s+e^{(1-s)y}/y=F'(y)+O(B|t|),\\
 |\partial_y^r H|&\ll_r(d+|t|+1/y)^{r-1}\qquad (r\ge2).
 \end{aligned}
 \tag{41}
$$

For the first line use $|e^{-ity}-1|\le |ty|$, and for the second differentiate $e^{(1-s)y}/y$ a further $r-1$ times at fixed $s$ and use $E/y\ll1$. Now $B/\sqrt V\ll q_B$, and $d+1/y\ll q_B^2$. With $z=t\sqrt V$, the first derivative is $O(|F'|+q_B|z|)$, and each higher derivative is $O_r(q_B^{2r-2})=O_r(q_B^r)$. By the product rule, $\partial_y^m e^H$ is $e^H$ times a sum of products of derivatives of $H$ whose orders sum to $m$. Consequently

$$
 |\partial_y^m e^{H(s,y)}|
 \ll_m e^{F(y)-cz^2}\big(|F'(y)|+q_B(1+|z|)\big)^m .
$$

Integrating the Gaussian moments, and absorbing the exponentially small terms from the other ranges and endpoints, yields

$$
 |W^{(m)}(y)|\ll_m U_0(y)(|F'(y)|+q_B)^m.
$$

The $r$th derivative of $w(y/B)/y$ is $O_r(B^{-r}/y)$ on $\mathcal I$. Since $B^{-1}\le q_B$, Leibniz's rule and (39) prove (38). We also have $\sup(|g|+|g'|)\ll B^C e^{F_*}$. All fixed orders here are estimates on the same weight. Only its total mass requires (35).

## 7. The prime squares and the comparison

For $k=1,2$ we have by (18)

$$
 \sum_p\frac{\log p}{p}g(k\log p)
 =\int e^{-v}g(kv)\,d\vartheta(e^v)
 =\frac1k\int g+O_A(M B^{-A}) .
 \tag{42}
$$

Indeed replacing $\vartheta(e^v)$ by $e^v$ gives $\int g(kv)\,dv$. In the error integrate by parts. Compact support eliminates the boundary terms. On the support $v\ge B/(5k)$, and the derivative of the weight is $e^{-v}(kg'(kv)-g(kv))$. Hence the error is $\ll e^{-c\sqrt B}(\|g'\|_1+\|g\|_1)$ by (18), which suffices by (38).

The positive case of (34) and (42) for $k=1$ give

$$
 S(x)=\int g+O_A(MB^{-A})\sim \frac{e^{C_\infty}}{\sqrt{2\pi}}M .
 \tag{43}
$$

The signed case gives

$$
 D(x)=\sum_p\frac{\chi(p)\log p}{\sqrt p}g(\log p)+O_A(MB^{-A}).
 \tag{44}
$$

With all prime powers included the sum on the right is negligible. Indeed use (11) and (38) with any integer $m>\max(2,2A)$, so that $q_B^m\ll_A B^{-A}$ upon fixing such an $m$ in terms of $A$. For powers $p^k$ with $k\ge3$ in the support of $g(k\log p)$,

$$
 p^{-k/2}\le e^{-B/40}p^{-3k/8},\qquad
 \sum_p\sum_{k\ge3}\frac{\log p}{p^{3k/8}}
 =\sum_p\frac{\log p}{p^{9/8}(1-p^{-3/8})}<\infty .
$$

The bound on $\sup|g|$ after (41) and (17) make their total negligible as well. But $\chi(p^2)=1$ for odd $p$ and $\Lambda(p^2)=\log p$. The prime $2$ is eventually outside the support for $k=2$. Thus the square contribution to the full sum is

$$
 \sum_{p\ne2}\frac{\log p}{p}g(2\log p)
   =\tfrac12\int g+O_A(MB^{-A})
$$

by (42). Its sign is positive. Subtraction from the full sum in (11) leaves $-\tfrac12\int g$ in (44), up to negligible error. By (43) this proves (2). Taking just $m=2$ in (11) already gives the comparison with relative error $o(1)$. Equation (17) with (43) proves the logarithmic assertion in (3).

## 8. The Dickman integral

In [Ivić's notation, (1.10)][ivic1], $S(x)$ is $S_{1/2}(x)-1$ for modulus $k=1$, since his convention $P(1)=1$ includes the term at $1$. His [definition (1.15)][ivicdelta] is our $\delta_r$. The leading polynomial in [Theorem 2, (2.11)–(2.12)][ivic2] is $Q_{0,r}=r$, and [Corollary 3, (2.13)][iviccor] starts with $r x\delta_r(x)/\varphi(k)$. This agrees with [the calculation preceding (6.16) and in (6.17)][ivic6]. The introductory (1.14) instead prints coefficient $1$ with the same $\delta_r$. To decide the constant independently of that discrepancy we compute it from (32)–(35).

### Normalizing the Euler product

For real $\epsilon>0$, absolute convergence gives

$$
 \log\zeta(1+\epsilon)=
 \lim_{Y\to\infty} C_Y(1+\epsilon)+\int_a^\infty e^{-\epsilon v}\frac{dv}{v}.
$$

By (18) and partial integration the first term tends to $C_\infty$ as $\epsilon\downarrow0$ by dominated convergence. In the integral put $t=\epsilon v$. As $z\downarrow0$,

$$
 \int_z^\infty e^{-t}\frac{dt}{t}=-\log z-\gamma_{\!E}+o(1),
$$

where $\gamma_{\!E}$ is Euler's constant. Indeed subtracting $\int_z^1dt/t$ gives in the limit the constant term of $\Gamma(s)$ at zero, by splitting its defining integral at one. Since the residue of $\zeta$ at one is one, comparison gives

$$
 C_\infty=\gamma_{\!E}+\log a .
 \tag{45}
$$

### Matching the argument of the Dickman function

We use the classical asymptotic quoted in [Ivić, (1.6)–(1.7)][ivic1], attributed there to Alladi. For $h>1$ let $\xi(h)>0$ solve $e^{\xi}=1+h\xi$. As $h\to\infty$,

$$
 \rho(h)=\big(1+O(1/h)\big)
     \sqrt{\frac{\xi'(h)}{2\pi}}
     \exp\!\left(\gamma_{\!E}-\int_1^h\xi(v)\,dv\right).
 \tag{46}
$$

To match parameters, write

$$
 I(z)=\int_0^z\frac{e^t-1}{t}\,dt,\qquad u=L/y,\qquad h=u-1 .
$$

For real $z$ we have $I'(z)=\int_0^1 e^{zt}dt$, hence $I'(\xi(h))=h$ and $\xi'(h)=1/I''(\xi(h))$. With $\lambda=yd(y)$ as before, direct substitution in (12)–(13) gives

$$
 \begin{aligned}
 J(\alpha,y)&=\log(y/a)+I(\lambda)-I(ad),\\
 I'(\lambda)&=h+(e^{ad}-1)/\lambda=h+O(1/y),\\
 V&=y^2I''(\lambda)+O(1).
 \end{aligned}
 \tag{47}
$$

These estimates are uniform for $y\in\mathcal I$, where $h\to\infty$ uniformly. Since $I''(z)\sim e^z/z$ for large positive $z$ by direct differentiation, $I''(z)\asymp h$ on $[\lambda-1,\lambda+1]$. Therefore $\xi(h)$ lies in that interval and $|\lambda-\xi(h)|\ll1/(yh)$ by the mean value theorem. Also $I''(\lambda)\sim I''(\xi(h))$ since $0<I'''(z)\le I''(z)$. Taylor's theorem at the stationary point $\xi(h)$ yields

$$
 \begin{aligned}
 I(\lambda)-h\lambda
   &=I(\xi(h))-h\xi(h)+O(1/(y^2h))\\
   &=-\int_1^h\xi(v)\,dv+o(1),\qquad
 \frac1{\sqrt V}\sim \frac{\sqrt{\xi'(h)}}{y}.
 \end{aligned}
$$

The integral identity follows by differentiating in $h$ and using $\xi(h)\to0$ as $h\downarrow1$. Now $\alpha(L-y)+y/2=L-y/2-h\lambda$. Since $I(ad)=o(1)$, combining (35), (45)–(47) gives

$$
 \frac{W(y)}y
 \sim \frac{x e^{-y/2}}{y}
   \sqrt{\frac{\xi'(h)}{2\pi}}
    \exp\!\left(\gamma_{\!E}-\int_1^h\xi(v)\,dv\right)
 \sim \frac{x e^{-y/2}}{y}\rho(L/y-1).
 \tag{48}
$$

In this computation the factor $a$ from (45) cancels the lower limit in $\log(y/a)$. The shift by one in (48) comes from counting $m\le x/p$.

### The second factor of one half

By (43), (48) and positivity, using the Dickman equation on the support of $w$,

$$
 \begin{aligned}
 S(x)/x
 &\sim \int_{\mathcal I} w(y/B)e^{-y/2}\frac{\rho(L/y-1)}{y}\,dy\\
 &=\int_{\mathcal I} w(y/B)e^{-y/2}\,d\rho(L/y)\\
 &=\int_{\mathcal I}\left(\tfrac12w(y/B)-B^{-1}w'(y/B)\right)
                e^{-y/2}\rho(L/y)\,dy .
 \end{aligned}
 \tag{49}
$$

In fact $(d/dy)\rho(L/y)=\rho(L/y-1)/y$. To compare with $\delta_{1/2}(x)=\int_a^L e^{-y/2}\rho(L/y)\,dy$, recall $\log\rho(u)\sim-u\log u$ from [Ivić, (1.4)][ivic0]. This also follows from (46) and $\xi(u)\sim\log u$. For $y\le B/4$ monotonicity gives $\rho(L/y)\le\rho(4L/B)=\exp(-2B+o(B))$, since $\log(L/B)\sim(\log L)/2$. For $y\ge4B$ the integral of $e^{-y/2}$ alone is at most $2e^{-2B}$. On $B\le y\le B+1$ the integrand is $\exp(-B+o(B))$ uniformly. The discarded ends and the term with $w'$ are therefore $o(\delta_{1/2}(x))$. Thus (49) gives $S(x)\sim x\delta_{1/2}(x)/2$, as in Ivić's Corollary 3. This completes (3). The half here comes from differentiating $e^{-y/2}$ in an integration by parts. It is independent of the change of variable $v\mapsto 2v$ in the prime-square calculation.

We can now quantify the loss of precision mentioned after (3). For $k=l=1$ and $r=1/2$, we have $u_{1/2}\sim B$ by [Ivić, (2.2)–(2.3)][ivicu]. His unconditional expansion in [Corollary 3, (2.13)][iviccor] gives

$$
 \frac{S(x)+1}{x\delta_{1/2}(x)}
 =\frac12+\frac{1-\gamma_{\!E}}4\frac{u_{1/2}}{L}
     +O\!\left(\left(\frac{\log L}{L}\right)^{3/4}\right).
$$

The remainder is $o(B/L)$ since $B/L=\sqrt{\log L/L}$. The lower bound for $\delta_{1/2}(x)$ above gives $1/(x\delta_{1/2}(x))=o(B/L)$. Thus (2) with $A=2$ and $B^{-2}=o(B/L)$ yields

$$
 \frac{f_3(x)-f_1(x)}{x\delta_{1/2}(x)/4}
 =1+\left(\frac{1-\gamma_{\!E}}2+o(1)\right)\frac{B}{L}.
$$

Since $1-\gamma_{\!E}>0$ and $B^2/L=\log L$, the relative error in this comparison multiplied by $B$ tends to infinity.

## 9. Removing the hypothesis on zeta

**Refinement.** Equations (2) and (3) hold assuming RH for $\beta$ alone.

We give the replacement estimates in full. In Sections 3–8 the only required estimates for ordinary primes are (18) and (19), including $\pi(z)\ll z/\log z$ from (18). In particular the pointwise estimate following (29) was explanatory. Both (24) and (29) were arranged to use only a logarithmically weighted integral at high frequencies. Lemma 1 is still used for $\chi$.

We use the classical unconditional prime number theorem in the form

$$
 \pi(z)=\int_2^z\frac{dt}{\log t}+O(z e^{-c\sqrt{\log z}}).
$$

For example, take $\mathbb Q/\mathbb Q$ in the Lagarias–Odlyzko estimate stated in [Dawsey, §2.2, p. 6][pnt]. This gives the second bound in (18) directly. Partial summation with $\log t$ gives the first, decreasing $c$ if necessary.

Fix $I,\sigma$ as in (19), and set $d\nu_\sigma(v)=\mathbf 1_I(v)e^{-\sigma v}\,d\mathcal R(v)$. Its transform is $N_{\sigma,I}$. For every subinterval of $I$, partial integration as in (20) gives a mass of modulus $\ll e^{-c_1\sqrt B}$ with a common $c_1>0$. This uses $v\ge B/8$, $(1-\sigma)v\le84\log B$, and (18) at both endpoints, allowing one-sided limits. Hence a further partial summation gives

$$
 |N_{\sigma,I}(u)|\ll (1+B|u|)e^{-c_1\sqrt B}.
 \tag{50}
$$

This proves the supremum bound and the required integral bound up to $R_0=\exp(c_1\sqrt B/3)$.

At higher frequencies use a second moment. The variation measure $\lambda_\sigma=|\nu_\sigma|$ satisfies

$$
 \lambda_\sigma(\mathbb R)\ll B^C,\qquad
 \lambda_\sigma([v-h,v+h])\ll B^C(h+e^{-B/8})
       \quad(0<h\le1).
 \tag{51}
$$

Indeed the continuous part has density $O(B^C)$, and a prime at $\log p$ has weight at most $B^C/p$. In a logarithmic interval of radius $h$ the number of possible integers is $O(1+he^v)$, each of size at least $e^{v-1}$. If the interval meets $I$ then $v\ge B/8-1$. This proves the local bound, and covering $I$ by unit intervals proves the first.

For any real $b$ and $R\ge1$ expand the square and integrate the exponentials to get

$$
 \begin{aligned}
 \int_b^{b+R}|N_{\sigma,I}(u)|^2\,du
 &\le \iint\min\!\left(R,\frac2{|v-w|}\right)
             d\lambda_\sigma(v)d\lambda_\sigma(w)\\
 &\ll B^C\big(1+\log R+R e^{-B/8}\big).
 \end{aligned}
 \tag{52}
$$

On the diagonal take the minimum to be $R$. For fixed $v$, the part $|v-w|\le1/R$ costs $O(B^C(1+Re^{-B/8}))$ by (51). On the rings $2^k/R<|v-w|\le\min(2^{k+1}/R,1)$ for $k\ge0$ with $2^k<R$, the respective costs are $O(B^C(1+2^{-k}Re^{-B/8}))$. Beyond distance one use total mass. This proves (52).

On $R\le|u|\le2R$ with $R_0\le R\le e^{20B}$, Cauchy–Schwarz now gives

$$
 \int_{R\le|u|\le2R}|N_{\sigma,I}(u)|\frac{du}{1+|u|}
 \ll B^C\big(R^{-1/2}+e^{-B/16}\big).
$$

Here $\log R\le20B$ was absorbed in the polynomial. Summing over $R=2^kR_0$ up to the required height takes $O(B)$ intervals and proves (19) with a possibly smaller $c$.

To check the use of this weaker estimate, the integral defining $C_Y$ stops at $Y=7B$ when $\Re s<1$. The full factor $b(E_Y)$ stays inside a weight of bounded variation in (28), so no error $e^{j/2}|E_Y|^2$ needs to be absorbed. In (24) the interval for $R_j$ depends on $j$ alone and (19) is used after the sum over $p$. In (29) the shift of the frequency is at most one. All remaining estimates for primes with signs involve only $\beta$, and (45) uses the classical pole of $\zeta$ at one. This proves the refinement.

## Lean companion

[SinhaBias.lean](SinhaBias.lean) checks finite identities used in the comparison. The largest prime divisor of an integer greater than one is characterized in `P_spec`. Removing one copy of that prime gives the smooth cofactor, which may still be divisible by the same prime. The lemmas `weighted_regroup`, `largestSum_eq` and `weighted_by_cofactor` give the two summation orders. The fiber at 2 consists of the positive powers of 2.

The lemmas `mangoldt_regroup` and `subtract_squares` separate prime squares and higher powers with arbitrary finite weights. The file also treats the Euler product jump and the strict endpoint in partial summation. Its finite Fourier identity assumes a root of the required order. Continuous inversion, prime estimates, contour shifts, the saddle point argument, the coefficient from the square integral and the conditional asymptotic are parts of the written proof.

## References

- Madeline Locus Dawsey, [*A new formula for Chebotarev densities*](https://arxiv.org/abs/1703.08194v4), arXiv 1703.08194v4, 13 August 2017. See [Theorem 2, (3)][dawsey] and [§2.2][pnt].
- Ofir Gorodetsky, [*Sharp local estimates for smooth numbers*][gorodetsky], arXiv 2609.10324v1, 9 September 2026, p. 1.
- Alia Hamieh, Habiba Kadiri, Greg Martin and Nathan Ng, [*Comparative Prime Number Theory Problem List*][list], arXiv 2407.03530v1, 3 July 2024, p. 7, Problem 18.
- Mounir Hayani, [*Chebyshev's bias without linear independence*][hayani], arXiv 2512.23302v3, 25 June 2026, Corollary 1.2.
- Aleksandar Ivić, [*On sums involving reciprocals of the largest prime factor of an integer II*](https://doi.org/10.4064/aa-71-3-229-251), *Acta Arithmetica* **71** (1995), no. 3, 229–251. See [pp. 229–231][ivic0], [pp. 233–235][ivic2], [p. 241][ivic5] and [p. 245][ivic6].
- Greg Martin and Eric Naslund, [comment 9257701][martin] (9 April 2022) and [comment 9338686][naslund] (25 May 2022), respectively, on Mathematics Stack Exchange question 4423531.
- OpenAI, [`openai/math`](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15), revision `0364b3e06d1c3b91010358658966a9ae79491f15`, [Dirichlet GRH statement, lines 179–182][grh] and [exceptional integers, lines 40–49][trivial].
- Paul Pollack and Akash Singha Roy, [*Benford behavior and distribution in residue classes of large prime factors*][pollack], *Canadian Mathematical Bulletin* **66** (2023), no. 2, 626–642, online 10 October 2022, Theorem 1.1 on p. 627.
- Nilotpal Kanti Sinha, [*Do primes of the form $4k+1$ ever lead the greatest prime factor race?*][question], MathOverflow 433862, 4 November 2022, Questions 1 and 2.
- Nilotpal Kanti Sinha, [*Chebyshev Bias for Largest Prime Factors*][sinha], arXiv 2608.06435v1, 6 August 2026, pp. 1–2, Theorem 1.1, Corollary 1.2 and the paragraph following it.
- Khalid Younis, [*Asymptotics for smooth numbers in short intervals*][younis], arXiv 2409.05761v1, 9 September 2024, §1.3 and [Lemma 2.3](https://arxiv.org/pdf/2409.05761v1#page=10).

[question]: https://mathoverflow.net/questions/433862/do-primes-of-the-form-4k1-ever-lead-the-greatest-prime-factor-race
[list]: https://arxiv.org/pdf/2407.03530v1#page=7
[grh]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L179-L182
[trivial]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L40-L49
[ivic0]: https://matwbn.icm.edu.pl/ksiazki/aa/aa71/aa7133.pdf#page=1
[ivic1]: https://matwbn.icm.edu.pl/ksiazki/aa/aa71/aa7133.pdf#page=2
[ivicdelta]: https://matwbn.icm.edu.pl/ksiazki/aa/aa71/aa7133.pdf#page=3
[ivicu]: https://matwbn.icm.edu.pl/ksiazki/aa/aa71/aa7133.pdf#page=4
[ivic2]: https://matwbn.icm.edu.pl/ksiazki/aa/aa71/aa7133.pdf#page=5
[iviccor]: https://matwbn.icm.edu.pl/ksiazki/aa/aa71/aa7133.pdf#page=6
[ivic3]: https://matwbn.icm.edu.pl/ksiazki/aa/aa71/aa7133.pdf#page=7
[ivic5]: https://matwbn.icm.edu.pl/ksiazki/aa/aa71/aa7133.pdf#page=13
[ivic6]: https://matwbn.icm.edu.pl/ksiazki/aa/aa71/aa7133.pdf#page=17
[dawsey]: https://arxiv.org/pdf/1703.08194v4#page=3
[pnt]: https://arxiv.org/pdf/1703.08194v4#page=6
[pollack]: https://doi.org/10.4153/S0008439522000601
[hayani]: https://arxiv.org/pdf/2512.23302v3#page=3
[sinha]: https://arxiv.org/pdf/2608.06435v1#page=2
[martin]: https://math.stackexchange.com/questions/4423531/#comment9257701_4423531
[naslund]: https://math.stackexchange.com/questions/4423531/#comment9338686_4423531
[younis]: https://arxiv.org/pdf/2409.05761v1#page=5
[gorodetsky]: https://arxiv.org/pdf/2609.10324v1#page=1
