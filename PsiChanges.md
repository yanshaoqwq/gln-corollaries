# How often does the Chebyshev error change sign?

**Abstract.** Let $W_\psi(T)$ count strict sign changes of $\psi(x)-x$ up to $T$. Assume that the first $100$ positive zeta ordinates admit no nonzero integer relation with each coefficient of absolute value at most $80$. We prove $\liminf_{T\to\infty}W_\psi(T)/\log T>9.30$. This gives the bound in Greg Martin’s Problem 1(b) on accepting the indicated finite computation of Best and Trudgian. Under RH we compare two samples of a Gaussian average. Kaczorowski’s theorem covers failure of RH without the finite assumption.

## 1. The question and the finite input

Write

$$
 \psi(x)=\sum_{n\le x}\Lambda(n)=\sum_{p^a\le x}\log p,
 \qquad E(x)=\psi(x)-x ,
$$

where $p$ runs over primes, $a$ over positive integers and all logarithms are natural. For $T>1$ let $W_\psi(T)$ be the largest $n$ for which there are points

$$
 1<t_0<\cdots<t_n<T,\qquad
 E(t_{j-1})E(t_j)<0\quad(1\le j\le n).
$$

This is the strict alternation convention of [Martin et al., §2.7][bib]. Between jumps $E$ decreases with slope $-1$. A strict sign at a jump persists to its right. Thus crossings between jumps and reversals at jumps both count, and merely touching zero does not count. Allowing the endpoint $1$ adds nothing since $E$ is negative just to its right. Allowing $T$ adds at most one. Either convention gives the same

$$
 K=\liminf_{T\to\infty}\frac{W_\psi(T)}{\log T}.
$$

List the positive imaginary parts of the nontrivial zeros of $\zeta$ in nondecreasing order as $\gamma_1,\gamma_2,\ldots$, with multiplicity. [Martin’s question #17, Problem 1(b)][list] asks whether

$$
 K\ge\frac{2\gamma_1}{\pi},
$$

allowing the Riemann hypothesis (RH) as an assumption. Here RH means that every nontrivial zero of $\zeta$ has real part $1/2$. [Grześkowiak, Kaczorowski, Pańkowski and Radziejewski, Theorem 1][gkpr] give the unconditional bound $\gamma_1/\pi+1/60$, writing $\gamma_0$ for our $\gamma_1$.

**Finite input.** We use the following assertion about the initial segment in this precise order.

$$
 \sum_{j=1}^{100} k_j\gamma_j\ne0
 \qquad
 \bigl(k\in\mathbb Z^{100}\setminus\{0\},\quad
       |k_j|\le80\ \text{for every }j\bigr).
 \tag{B}
$$

**Theorem A.** Assume RH and (B). Then

$$
 K>9.30>\frac{2\gamma_1}{\pi}.
$$

If RH fails, the same conclusion holds without (B). Thus (B) alone suffices by cases. In particular, under (B) we have $W_\psi(T)>9.30\log T$ for every sufficiently large real $T$.

The source for (B) is [Best and Trudgian, Appendix A][bt]. The paragraph before [Table 2](https://arxiv.org/pdf/1209.3843v3#page=13) specifies the first $n$ zeros in cardinal order and a bound on each coefficient in absolute value. The row for $n=100$ lists $m=1.83869\times10^{86}$. We read this with the integer convention of [their equation (1.1)](https://arxiv.org/pdf/1209.3843v3#page=1). The real coefficients printed in [Definition 3](https://arxiv.org/pdf/1209.3843v3#page=6) cannot express the intended exclusion, since a real relation between two positive ordinates can be scaled to fit any positive bound. See also [Martin et al., entry 295][bib] for the ordering.

We accept only the finite assertion (B) from the table, independently of the RH and simplicity assumptions made on p. 3 for the Mertens function. Section 2 counts and separates the low zeros without RH. No simplicity at higher ordinates is required. The accompanying calculation does not verify (B).

The key distinction is between low Fourier orders and low ordinates. For a trigonometric polynomial of degree at most $80$ in each of the first hundred angles, (B) gives the same mean as independent uniform phases. At higher orders it still limits how many terms can contribute to the mean. For ordinates beyond the hundredth we allow all relations and pay for the discarded sum in mean square. We use a single fixed spacing in logarithmic time. Our argument does not settle Problem 1(c).

## 2. Counting the low zeros and treating failure of RH

We first establish the two facts about zero locations used in the proof.

* There are exactly $256$ zeros with $0<\Im\rho\le480$, all simple and on the critical line.
* The first satisfies $\gamma_1<14.135$.

The finite inequalities below are certified by [PsiCertificate](PsiCertificate/README.md). Section 7 gives the arithmetic and the error bounds for the function evaluations. The argument for completeness of the list is important even if one assumes RH.

Put

$$
 \begin{aligned}
 \theta(t)&=\Im\log\Gamma(1/4+it/2)-(t/2)\log\pi,\\
 \theta_0(t)&=\tfrac t2\log(t/(2\pi))-\tfrac t2-\pi/8 ,
 \end{aligned}
$$

continuing the logarithm from the positive real axis. For $t\ge13$ we have $|\theta(t)-\theta_0(t)|<0.1$. Indeed, for $z=1/4+it/2$, Euler–Maclaurin gives $\log\Gamma(z)$ as $(z-1/2)\log z-z+\frac12\log(2\pi)$ with error bounded by

$$
 \frac1{12|z|}+\frac1{12}\int_0^\infty\frac{dx}{|z+x|^2}
 \le \frac{2+\pi}{12t}.
$$

Here the correction is $1/(12z)$ and the integral uses $|B_2(\{x\})|\le1/6$ for the periodic Bernoulli polynomial. The elementary changes to the imaginary part cost at most

$$
 \frac t4\log\left(1+\frac1{4t^2}\right)
      +\frac14\arctan\frac1{2t}\le\frac3{16t}.
$$

By the functional equation $e^{i\theta(t)}\zeta(1/2+it)$ is real. Replacing $\theta$ by $\theta_0$ and taking the real part multiplies this real value by a positive cosine. The $256$ proposed midpoints in [ordinates.json](PsiCertificate/ordinates.json) are in units of $10^{-10}$. The intervals extending two such units to each side are disjoint, ordered and contained in $(13,480)$. The first upper endpoint is $14.1347251419$. The rotated real parts have opposite strict signs at the two endpoints of every interval. This supplies $256$ distinct zeros on the line.

For the upper count we need control along a whole horizontal segment. The real partial sums

$$
 \sum_{j=1}^m j^{-1/2}\cos(480\log j)>\frac12
 \qquad(1\le m\le255)
$$

pass the interval test. Multiplication of the summands by $j^{1/2-\sigma}$ for $1/2\le\sigma\le2$ preserves this bound by partial summation. The new sum is a convex combination of the old partial sums. The contribution after $255$ in the continuation formula of §7 has modulus below $0.1$ there. Hence $\Re\zeta(\sigma+480i)>0$ on this segment. The same positivity on $\Re s=2$ follows from $\sum_{j\ge2}j^{-2}<1$. Reflection excludes zeros on the rest of the top edge of the critical strip.

For clarity, set $\xi(s)=s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s)/2$. It has no real zeros. In $0<s<1$ this follows from the positive alternating eta series and $\eta(s)=(1-2^{1-s})\zeta(s)$, and elsewhere from the Euler product, the endpoint limits and reflection. In the rectangle with real parts $-1,2$ and heights $0,480$, the change of argument of $\xi$ along the right edge and the right half of the top is half the total by symmetry. The bottom edge contributes zero. Along the indicated half of the contour the arguments of $s$ and $s-1$ increase in total from $0$ to $\pi$, since at the endpoint $1/2+480i$ their arguments are supplementary. The argument of the gamma and power factors changes by $\theta(480)$. Thus the number of positive ordinates through $480$ is

$$
 1+\frac{\theta(480)}{\pi}
    +\frac{\arg\zeta(1/2+480i)}{\pi}.
$$

The last term lies in $(-1/2,1/2)$. The certified inequalities $255.6<1+\theta_0(480)/\pi<255.8$ and the bound on $\theta-\theta_0$ leave just the integer $256$. This proves both assertions, including simplicity since the argument principle counts multiplicities.

**The branch where RH fails.** Write $\Theta=\sup_\rho\Re\rho$ over nontrivial zeros and let $\gamma^*$ be the least positive ordinate on $\Re s=\Theta$, taking $\gamma^*=+\infty$ if the supremum is unattained. We use [Kaczorowski’s Theorem 2][kacz] in its unconditional form

$$
 K\ge\gamma^*/\pi,
$$

as stated in [Morrill, Platt and Trudgian, (1)–(2)][mpt] and applied in [Grześkowiak et al., pp. 12–13][branch]. The third pair in [Morrill et al., (1)](https://arxiv.org/pdf/1910.14203v3#page=1) gives $x-\psi(x)$ in their order of subtraction, with the same sign changes. [Martin et al., entry 180][bib] state the unconditional lower limit with the strict convention of §1. If RH fails, reflection gives $\Theta>1/2$. If $\Theta$ is attained, the line $\Re s=\Theta$ contains a least positive ordinate by conjugation, discreteness and the absence of real zeros. It exceeds $480$ by the preceding count. In either case $K>480/\pi$, which suffices. Only the unattained case gives infinity by this argument.

## 3. A sign count from two samples

Assume RH for the remaining branch. We will use (B) in §5. Put $\rho_j=1/2+i\gamma_j$. Let $G$ be the closure in the product of unit circles of the one-parameter group

$$
 \omega(u)=(e^{i\gamma_j u})_{j\ge1},\qquad u\in\mathbb R .
$$

Write $Z=(Z_j)$ for a point with Haar probability on $G$ and $S_hZ=\omega(h)Z$. Equal ordinates give identical coordinates. A monomial $\prod_j Z_j^{k_j}$ with finitely many integer exponents has mean one if $\sum_j k_j\gamma_j=0$, and zero otherwise by translation invariance. Its mean along $\omega(u)$ for $0\le u\le L$ tends to the same number by direct integration. The monomials span a self-conjugate algebra separating points. Stone–Weierstrass gives convergence for continuous functions, hence the lower bound by Haar measure for the lower limiting proportion in every open set.

Let $g_b$ be the centered Gaussian density of standard deviation $b>0$. Define

$$
 F_b(Z)=-2\Re\sum_{j\ge1}
      \frac{e^{-b^2\gamma_j^2/2}}{\rho_j}Z_j .
$$

The series converges uniformly. For example, the Hadamard product of the entire function $\xi$ of order one gives, at $2+it$, a bound

$$
 \sum_\rho\frac{2-\Re\rho}{(2-\Re\rho)^2+(t-\Im\rho)^2}
 \ll\log(2+|t|).
$$

Indeed the sum is the real part of $\xi'/\xi$ up to a constant since $\sum_\rho\Re(1/\rho)$ converges absolutely. Use Stirling’s formula and the absolutely convergent logarithmic derivative of $\zeta$ at real part $2$. This bounds the number of ordinates in a unit interval, counting all copies.

**Sampling inequality.** This step uses only RH. For any fixed $b,h>0$,

$$
 K\ \ge\ \frac1h\Pr\bigl(F_b(Z)F_b(S_hZ)<0\bigr).
 \tag{1}
$$

We prove this in two steps. First we transfer the explicit formula to an average supported by data up to $T$. Then we bound the number of zeros of that average by strict alternations in the data.

### The Gaussian average

Put $f(y)=e^{-y/2}E(e^y)$ for $y\ge0$ and $f(y)=0$ otherwise. Since $|f(y)|\ll(1+y)e^{y/2}$ for $y\ge0$, its Laplace transform converges absolutely for $\Re s>1/2$. With $z=s+1/2$ it is

$$
 H(s)=-\frac{\zeta'(z)}{z\zeta(z)}-\frac1{z-1}.
$$

In fact each $\Lambda(n)$ contributes $\Lambda(n)n^{-z}/z$ by integration from $\log n$. Gaussian inversion gives

$$
 (g_b*f)(u)=\frac1{2\pi i}\int_{1-i\infty}^{1+i\infty}
 H(s)e^{su+b^2s^2/2}\,ds .
$$

One can insert the transform before integrating. For fixed $u$ the absolute double integral is bounded by a constant times $\int |f(y)|e^{-y}\,dy\int e^{-b^2t^2/2}\,dt$, and the inner Fourier integral gives $g_b(u-y)$. Thus no choice of a value at a discontinuity enters the inversion.

Shift to $\Re s=-1$. In each $[n,n+1]$ for large integers $n$ choose a height at distance at least $c/\log(n+2)$ from all ordinates. The unit interval bound shows that the excluded intervals about ordinates in $[n-1,n+2]$ have total length less than one for small fixed $c>0$. Use these heights and their negatives. For $z$ on a horizontal side subtract the logarithmic derivative of $\xi$ at $2+i\Im z$ from that at $z$. Zeros at vertical distance exceeding one contribute in total

$$
 O\left(\sum_{j\ge1}\frac{\log(n+j+2)}{j^2}\right)
$$

by the difference of the two reciprocal factors in the product formula. The nearer zeros cost $O(\log^2(n+2))$. Removing the elementary and gamma factors gives the same bound for $\zeta'/\zeta$. On the new vertical line the fixed horizontal separation suffices. Gaussian decay kills the horizontal integrals and bounds the new vertical integral by $O_b(e^{-u})$ for $u\ge1$.

The pole at $z=1$ cancels. At $z=0$ the residue of $H$ is $-\zeta'(0)/\zeta(0)=-\log(2\pi)$ by the functional equation. There are no trivial zeros in the strip. A zero $\rho$ of multiplicity $m$ contributes residue $-m/\rho$ to $H$. The inversion multiplier at this pole is $e^{i\gamma u-b^2\gamma^2/2}$ for $\rho=1/2+i\gamma$. At $z=0$ we have $s=-1/2$, so the multiplier is $e^{-u/2+b^2/8}$. Pairing the conjugate zeros gives

$$
 (g_b*f)(u)=F_b(\omega(u))-\log(2\pi)e^{-u/2+b^2/8}+O_b(e^{-u}).
$$

Set $L=\log T$, $H_L=L^{2/3}$ and $C_L=g_b*(f\,\mathbf 1_{[0,L]})$. On $H_L\le u\le L-H_L$ the cost of discarding $y=L+w>L$ is at most a constant depending on $b$ times

$$
 e^{L/2-H_L^2/(2b^2)}
 \int_0^\infty(1+L+w)
 e^{-(H_L/b^2-1/2)w-w^2/(2b^2)}\,dw=o(1).
$$

Consequently $C_L(u)=F_b(\omega(u))+o(1)$ uniformly on this interior interval.

### Returning to strict alternations

Dividing $C_L(u)$ by the strictly positive $g_b(u)$ gives

$$
 M(u/b^2),\qquad
 M(s)=\int e^{sy}q(y)\,dy,\qquad
 q(y)=f(y)\mathbf 1_{[0,L]}(y)e^{-y^2/(2b^2)}.
$$

Ignore null sets and group the nonzero pieces of $q$ in order into runs of like sign. There are finitely many since $E$ has finitely many jumps on a compact interval and is affine between them. Each run contains a set of positive measure and we can choose one point of strict sign in $(0,L)$ from each. Thus the number of runs minus one is at most $W_\psi(e^L)$.

The transform of a compactly supported integrable function of this kind, nonzero in $L^1$, has at most as many distinct real zeros as transitions between runs. With one run it has strict sign. Otherwise choose a boundary $a$ between successive runs and differentiate $e^{-as}M(s)$. After removing $e^{-as}$ this gives the transform of $(y-a)q(y)$. The earlier signs reverse, the adjacent runs merge and the function is still nonzero in $L^1$. Induction and Rolle’s theorem applied to any finite list of distinct real zeros prove the claim. In our application $f$ is strictly negative just to the right of zero. We have proved a bound on the zeros of $C_L$ on the entire real line.

Fix $\epsilon>0$. Consider starts $u\in[H_L,L-H_L-h]$ at which the two model values at $u,u+h$ have opposite signs and both absolute values exceed $\epsilon$. For large $L$ each interval $(u,u+h)$ then contains a zero of $C_L$. A zero at $v$ can serve only starts in $(v-h,v)$, of length $h$. The measure of these starts is therefore at most $hW_\psi(e^L)$. The condition on $G$ is open and we have discarded only $2H_L+h=o(L)$ of the starting length. Divide by $L$, take the lower limit over all real $L\to\infty$, then let $\epsilon$ decrease to zero. This proves (1) without an assumption on atoms.

## 4. Keeping one hundred ordinates

Fix the rational parameters

$$
 b=0.013,\qquad h=0.021,\qquad d=0.010 .
$$

Here $b$ smooths in time, $h$ separates the samples and $d$ smooths the sign function. Set

$$
 w_j=\frac{2e^{-b^2\gamma_j^2}}{1/4+\gamma_j^2},\qquad
 v=\sum_{j=1}^{100}w_j,\qquad
 U=\frac{F_b(Z)}{\sqrt v},\quad V=\frac{F_b(S_hZ)}{\sqrt v}.
$$

Let $X,Y$ be the corresponding sums restricted to $j\le100$. Absorbing the phase of $-1/\rho_j$ into the angle $\alpha_j$ of each term, we obtain positive amplitudes $a_j$ with

$$
 \begin{aligned}
 X&=\sum_{j=1}^{100}a_j\cos\alpha_j,&
 Y&=\sum_{j=1}^{100}a_j\cos(\alpha_j+h\gamma_j),\\
 a_j^2&=2w_j/v,& c_j&=\cos(h\gamma_j).
 \end{aligned}
$$

Each $\alpha_j$ is uniform on the circle. Distinct positive frequencies are orthogonal, so $X,Y$ are centered with variance one and have the same law by translation. No joint independence is asserted.

### The discarded sum

For indices $101$ through $256$ the squared norm before division by $\sqrt v$ is $\sum_{j=101}^{256}w_j$ by §2 and orthogonality. For the rest we use an absolute bound to allow repeated ordinates. The logarithmic derivatives of the Hadamard product at $1$ and $0$ give, under RH,

$$
 \sum_{j\ge1}\frac{2}{1/4+\gamma_j^2}
 =\sum_\rho\frac1{\rho(1-\rho)}
 =2\frac{\xi'(1)}{\xi(1)}
 =2+\gamma_{\rm E}-\log(4\pi)<0.048 .
$$

The middle equality uses reflection. The last evaluation uses the constant $\gamma_{\rm E}$ in the Laurent expansion at $1$ and $\Gamma'(1/2)/\Gamma(1/2)=-\gamma_{\rm E}-2\log2$. For the numerical bound put

$$
 G_n=\sum_{j=1}^n\frac1j-\log n-\frac1{2n}+\frac1{12n^2}.
$$

This decreases to $\gamma_{\rm E}$. Indeed with $x=1/(2n+1)$, expansion of the logarithm gives

$$
 G_n-G_{n+1}=2\operatorname{atanh}x-\frac{2x}{1-x^2}
        +\frac{4x^3}{3(1-x^2)^2}
 =\sum_{k\ge2}\frac{8k(k-1)}{3(2k+1)}x^{2k+1}>0 .
$$

The interval tests give $G_{100}<0.578$ and $\log(4\pi)>2.53$.

The multiplier $\sqrt{1/4+t^2}\,e^{-b^2t^2/2}$ is decreasing for $t\ge480$ by logarithmic differentiation. Since $0.048\sqrt{1/4+480^2}<24$, the triangle inequality and the interval bounds give

$$
 \begin{aligned}
 a_j&<0.85\quad(j\le100),\\
 \|U-X\|_2&=\|V-Y\|_2\le R_b,\\
 R_b&=\frac{\sqrt{\sum_{j=101}^{256}w_j}+24e^{-(480b)^2/2}}{\sqrt v}
 <0.00080 .
 \end{aligned}
 \tag{2}
$$

### Paying for a possible change of sign

Write $\Phi$ for the standard normal distribution function and define

$$
 g(x)=2\Phi(x/d)-1,\qquad
 P=\frac{1-\mathbb E[g(X)g(Y)]}{2},\qquad
 Q=\mathbb E e^{-X^2/(2d^2)}.
$$

For $\eta\in\{-1,1\}$ with $\eta U\ge0$ we claim

$$
 1-\eta g(X)\le \tfrac32 e^{-X^2/(2d^2)}+(U-X)^2/d^2 .
 \tag{3}
$$

Put $r=|X|/d$. If $\eta X\ge0$, shifting the Gaussian tail integral gives $2\Phi(-r)\le e^{-r^2/2}$. Otherwise $|U-X|\ge |X|$. For $r^2\ge2$ the square alone suffices. For $r^2<2$ the left side is at most $1+0.8r$ by the maximum normal density. The tangent to $1.5e^{-z/2}$ at $z=0.64$ gives

$$
 1.5e^{-r^2/2}+r^2
 \ge 1.08(1.32-r^2/2)+r^2>1+0.8r .
$$

Here $1.5e^{-0.32}>1.08$, the linear factor is positive and the final difference is a quadratic with negative discriminant.

Choose signs $\eta,\nu$ for $U,V$, agreeing whenever either is zero. Then $2\mathbf 1_{\{UV<0\}}=1-\eta\nu$. The error in replacing the product of signs by $g(X)g(Y)$ is at most $1-\eta g(X)+1-\nu g(Y)$ by telescoping. Apply (3) to both terms and take expectations to obtain

$$
 \Pr(UV<0)\ge P-1.5Q-(R_b/d)^2
 \ge P-1.5Q-(0.00080/d)^2 .
 \tag{4}
$$

This step uses the mean square of the tail without conditioning on the first hundred angles.

## 5. What the coefficient bound controls

Define the characteristic function $\phi(s,t)=\mathbb E e^{i(sX+tY)}$. In the comparison model replace $\alpha_1,\ldots,\alpha_{100}$ by independent uniform angles, using the same angle in the two observations of any given term. Its characteristic function is

$$
 \phi_*(s,t)=\prod_{j=1}^{100}J_0(r_j),\qquad
 r_j=a_j|s+t e^{ih\gamma_j}|
    =a_j\sqrt{s^2+t^2+2stc_j}.
$$

Indeed the individual exponents combine to $ir_j$ times a cosine with a shifted angle. The Fourier coefficients of $e^{ir\cos\alpha}$ are $i^kJ_k(r)$, as seen by expanding the two exponentials with arguments $ire^{\pm i\alpha}/2$. For $k\ge0$,

$$
 J_k(r)=\sum_{l=0}^\infty
 \frac{(-1)^l(r/2)^{k+2l}}{l!(k+l)!},
 \qquad J_{-k}(r)=(-1)^kJ_k(r).
$$

The integral for a Fourier coefficient gives $|J_k(r)|\le1$. For $k\ge0$ and $r\ge0$ we also have $|J_k(r)|\le (r/2)^k/k!$, interpreting the bound as one at order zero. Indeed, after extracting $(r/2)^k/k!$ the remaining series is the average of $e^{irx}$ on $[-1,1]$ against the probability density proportional to $(1-x^2)^{k-1/2}$. Its moment of order $2l$ is $(2l)!k!/(4^l l!(k+l)!)$ by the beta integral. In particular the Fourier series converge absolutely.

Haar integration of the product retains precisely the terms with

$$
 \sum_{j=1}^{100}k_j\gamma_j=0 .
$$

Call these vectors resonant. The fixed angle shifts contribute factors of modulus one. We need two estimates with different uses of (B).

### Small arguments

On $|s|,|t|\le12$ each $r_j<20.4$ by (2). Keep orders $-80$ to $80$ in each factor. By $k!\ge(k/e)^k$ the discarded sum of moduli in a factor is bounded by

$$
 \delta=\frac{2q^{81}}{1-q}<10^{-36},
 \qquad q=\frac{10.2e}{81}.
$$

Only the zero vector survives in the truncated mean by (B). Its contribution is exactly $\phi_*$. The full factors have modulus one and the truncated ones have modulus at most $1+\delta$. Telescoping gives

$$
 |\phi(s,t)-\phi_*(s,t)|\le(1+\delta)^{100}-1<10^{-32}.
 \tag{5}
$$

### Large arguments

For $12\le\max(|s|,|t|)\le650$ we will use

$$
 |\phi(s,t)|<10^{-5}.
 \tag{6}
$$

In each coordinate partition the integers into $[-40,40]$ and consecutive blocks of $81$ on each side. Two resonant vectors in the same product of blocks differ by a relation with every coefficient of absolute value at most $80$. Thus (B) permits at most one such vector there. Summing absolute values gives

$$
 |\phi(s,t)|
 \le\sum_{k\ \mathrm{resonant}}\prod_j|J_{k_j}(r_j)|
 \le\prod_{j=1}^{100}
    \left(\sum_{\text{blocks }I}\max_{k\in I}|J_k(r_j)|\right).
 \tag{7}
$$

The last step sums over all products of blocks. One can first do this for finite subfamilies and then take increasing limits. This argument still allows relations of arbitrarily high order.

Section 8 proves the envelope

$$
 |J_k(x)|\le L(x)=\min(1,0.8x^{-1/3})\quad(0<x\le1200),
 \qquad L(0)=1.
 \tag{8}
$$

Here $r_j\le0.85\cdot1300=1105$. Suppose $m_j\le r_j^2\le M_j$ throughout a region and $L(r_j)\le\lambda_j$. Let $p_j$ be the least nonnegative integer for which $(41+81p_j)^2\ge4M_j$. Use $\lambda_j$ for the central block and each of the next $p_j$ blocks on either side. In every remaining block $|k|\ge2r_j$ and $|k|\ge41$, so the factorial estimate gives $|J_k(r_j)|\le(e/4)^{|k|}\le0.68^{|k|}$. The sum over all remaining orders is at most $2(0.68)^{41}/0.32<0.00002$. Thus the factor for coordinate $j$ in (7) is bounded by

$$
 (1+2p_j)\lambda_j+0.00002 .
 \tag{9}
$$

Section 9 checks the product of these bounds on $1152$ rectangles in the larger absolute frequency and the ratio of the smaller to the larger. The radii are symmetric in $s,t$, so the same estimates cover both triangles, irrespective of whether $(X,Y)$ has an exchangeable law.

## 6. The probability bound

Fourier inversion for a Gaussian and integration of the formula for $g'$ give

$$
 g(x)=\frac2\pi\int_0^\infty e^{-d^2s^2/2}\frac{\sin(sx)}s\,ds.
$$

Put $D_\phi(s,t)=\Re(\phi(s,-t)-\phi(s,t))$. Then

$$
 \begin{aligned}
 P&=\frac12-\frac1{\pi^2}
     \int_0^\infty\!\int_0^\infty
     e^{-d^2(s^2+t^2)/2}\frac{D_\phi(s,t)}{st}\,dt\,ds,\\
 Q&=d\sqrt{\frac2\pi}\int_0^\infty
         e^{-d^2s^2/2}\Re\phi(s,0)\,ds.
 \end{aligned}
 \tag{10}
$$

Indeed $D_\phi=2\mathbb E[\sin(sX)\sin(tY)]$. For $s,t>0$ twice the expectation of the absolute product is at most $2\min(st,s,t,1)$ by Cauchy–Schwarz and the unit second moments. This justifies the interchange at the axes and gives the same bound for $D_{\phi_*}$.

Write $P_*,Q_*$ for the **quadrature sums** obtained by replacing $\phi$ with $\phi_*$ and using composite Gauss–Legendre quadrature on $[0,12]^2$ and $[0,12]$ in (10). They include all prefactors and the constant $1/2$ in $P_*$. Section 9 proves

$$
 P_*>0.217,\qquad Q_*<0.00961
 \tag{11}
$$

with error below $10^{-7}$ in each comparison integral due to quadrature. We now bound all other errors.

**The square and its axes.** In $[0,12]^2$ discard strips of width $\tau=10^{-10}$ at the axes when applying (5). The absolute difference of the quotients is bounded by $4$ on the strips. The total substitution cost in $P$ is at most

$$
 \frac{96\tau+2\cdot10^{-32}\log^2(12/\tau)}{\pi^2}
 <10^{-7}.
$$

In $Q$ the cost is at most $12d\sqrt{2/\pi}\,10^{-32}<10^{-32}$.

**The intermediate region.** Set $\epsilon=10^{-5}$ and $S=650$. For $12\le s\le S$ and $0<t\le s$, (6) gives $|D_\phi|\le2\min(t,\epsilon)$. Integrating this bound against $dt/t$ gives $2\epsilon(1+\log(s/\epsilon))$. In the other triangle the same bound holds with the variables interchanged. The two costs for $P$ together are at most

$$
 \frac{4\epsilon}{\pi^2}\log(S/12)\bigl(1+\log(S/\epsilon)\bigr)
 <0.00032.
$$

For $Q$ the bound is $638d\sqrt{2/\pi}\,\epsilon<0.000051$.

**The outer region.** For $s>S$ in the first triangle integrate $2\min(t,1)/t$ up to $s$, retaining the Gaussian in $s$. Bound the other triangle in the same way. Since $(1+\log s)/s^2$ is decreasing here, the cost in $P$ is at most

$$
 \frac4{\pi^2}\int_S^\infty\frac{1+\log s}{s}e^{-d^2s^2/2}\,ds
 \le \frac{4(1+\log S)}{\pi^2(dS)^2}e^{-(dS)^2/2}<10^{-8}.
$$

For $Q$, use $1\le s/S$ to get $\sqrt{2/\pi}\,e^{-(dS)^2/2}/(dS)<10^{-8}$.

Combining the three regions with (11) gives

$$
 \begin{aligned}
 P&>0.217-0.00032-0.00000021>0.2166,\\
 Q&<0.00961+0.000051+0.00000021<0.00967 .
 \end{aligned}
$$

Thus (4) and (1) yield

$$
 \begin{aligned}
 \Pr(UV<0)&>0.2166-1.5(0.00967)-0.0064=0.195695,\\
 K&>\frac{0.195695}{0.021}=\frac{39139}{4200}>9.30 .
 \end{aligned}
$$

Since $2\gamma_1/\pi<28.27/\pi<9.30$ by §2, this proves Theorem A subject to the finite estimates. We give their verification next.

## 7. Arithmetic and zeta evaluations

Keep the complete [certificate directory](PsiCertificate/README.md) beside the paper. From the repository root run the following with Node.js (tested with 22.14.0).

```sh
node PsiCertificate/verify.cjs
```

All decimals in inequalities denote exact rationals. The checks compare integers, using small exact integers for indices and `BigInt` for scaled arithmetic. The only zero data needed are the proposed centers. The [regression tests](PsiCertificate/test.cjs) can be run separately with `node PsiCertificate/test.cjs`. No proximity of a center to a zero is taken on trust.

The [driver](PsiCertificate/verify.cjs#L191-L200) also calls a separate integral test in `packing.cjs`. Theorem A uses no output from that test. The following references locate the checks used here.

| Step | Code |
|---|---|
| Interval operations and elementary series | [intervals.cjs, lines 5–100](PsiCertificate/intervals.cjs#L5-L100) and [109–167](PsiCertificate/intervals.cjs#L109-L167) |
| Bernoulli coefficients, count and sign brackets | [zeros.cjs, lines 10–71](PsiCertificate/zeros.cjs#L10-L71) and [73–121](PsiCertificate/zeros.cjs#L73-L121), with [ordinates.json](PsiCertificate/ordinates.json) |
| Parameters, variance and tail in (2) | [guards.cjs, lines 10–28](PsiCertificate/guards.cjs#L10-L28) and [verify.cjs, lines 19–35](PsiCertificate/verify.cjs#L19-L35) |
| Endpoint bounds in (13) | [bessel.cjs, lines 7–66](PsiCertificate/bessel.cjs#L7-L66) |
| Fourier orders and cells in (5)–(9) | [guards.cjs, lines 30–43](PsiCertificate/guards.cjs#L30-L43) and [verify.cjs, lines 37–92](PsiCertificate/verify.cjs#L37-L92) |
| Nodes, series and sums in (14) | [verify.cjs, lines 94–135](PsiCertificate/verify.cjs#L94-L135) and [137–189](PsiCertificate/verify.cjs#L137-L189) |
| Derivative, sign and integral bounds and final margins | [guards.cjs, lines 45–94](PsiCertificate/guards.cjs#L45-L94) and [96–131](PsiCertificate/guards.cjs#L96-L131) |

### Enclosures

[intervals.cjs](PsiCertificate/intervals.cjs) represents a number by $(v_x\pm e_x)/D$ with integers $e_x\ge0$ and $D=10^{32}$. Addition, subtraction and scaling by integers are exact on centers with radii added or scaled by the absolute multiplier. For an interval of possible outputs in integer units of the form $(A\pm R)/B$ with $B\ne0$ and $R\ge0$, the rule is

$$
 w=\operatorname{trunc}(A/B),\qquad
 e=\left\lceil\frac{|A-wB|+R}{|B|}\right\rceil .
 \tag{12}
$$

The triangle inequality proves inclusion for either sign of $B$. In particular, the center residual is paid for **before** rounding the radius. For multiplication take

$$
 A=v_xv_y,\qquad R=|v_x|e_y+|v_y|e_x+e_xe_y,\qquad B=D.
$$

For division by an integer $B\ne0$ take $A=v_x$ and $R=e_x$. For division by an interval require $|v_y|>e_y$, take $w=\operatorname{trunc}(Dv_x/v_y)$ and use radius

$$
 \left\lceil
 \frac{|Dv_x-wv_y|+De_x+|w|e_y}{|v_y|-e_y}
 \right\rceil .
$$

This follows by subtracting $w$ from the quotient in units and bounding its numerator and denominator separately. Integer roots are checked by adjacent powers. For a square root take the floor of $\sqrt{D(v_x-e_x)}$ and one more than the floor of $\sqrt{D(v_x+e_x)}$. The floor midpoint and its distance to the upper endpoint enclose both endpoints.

The elementary functions use the following error bounds.

* Machin’s identity $\pi=16\arctan(1/5)-4\arctan(1/239)$ and $\log x=2\operatorname{atanh}((x-1)/(x+1))$ after scaling by powers of two use odd series through degree $89$. Compute $\log2$ by the same identity. The argument has absolute value at most $0.34$ and the omitted tail is at most $0.34^{91}/(91(1-0.34^2))<1/D$.
* Reduce cosine by an integer multiple of $2\pi$, keeping the interval for $\pi$, and check the reduced bound $3.2$. The degree $51$ Taylor polynomial has last nonzero term of degree $50$. The remainder is at most $3.2^{52}/52!<1/D$. Sine uses the complementary angle.
* Divide the exponential argument by $64$ and check its absolute value is at most one. The degree $36$ error is at most $e/37!<1/D$. Widen by one unit before the six squarings. Throughout, $e<2.72$ follows by summing through $1/9!$ and bounding the tail by $10/(9\cdot10!)$.

Each Taylor allowance is made at the series evaluation itself. Subsequent arithmetic propagates it with the other errors.

### A uniform continuation formula

[zeros.cjs](PsiCertificate/zeros.cjs) uses Euler–Maclaurin at $N=256$. Write $(s)_j=s(s+1)\cdots(s+j-1)$ and $\sigma=\Re s$. For $\sigma>0$ and $s\ne1$,

$$
 \zeta(s)=\sum_{j=1}^{N-1}j^{-s}
 +N^{-s}\left(\frac N{s-1}+\frac12+
       \sum_{k=1}^{16}\frac{B_{2k}}{(2k)!}
                  \frac{(s)_{2k-1}}{N^{2k-1}}\right)+R .
$$

The Bernoulli numbers are generated from $B_0=1$ and $\sum_{j=0}^m\binom{m+1}{j}B_j=0$ for $m\ge1$, with exact divisions. On $1/2\le\sigma\le2$ and $|\Im s|\le480$, all $32$ factors in $(s)_{32}$ have modulus at most $\sqrt{480^2+33^2}<482$. The Fourier series of the periodic Bernoulli polynomial bounds $|B_{2k}(\{x\})|/(2k)!$ by $2\zeta(2k)/(2\pi)^{2k}<4/(2\pi)^{2k}$. Integrating $x^{-\sigma-32}$ from $N$ to infinity in the remainder gives

$$
 |R|\le \frac{4N^{1-\sigma}}{\sigma+31}
       \left(\frac{482}{2\pi N}\right)^{32}<10^{-14}.
$$

Rotation by $e^{i\theta_0}$ preserves this bound. For instance the first $255$ terms in the rotated real part on the line are $j^{-1/2}\cos(\theta_0(t)-t\log j)$. For the correction, multiply the bracket by $N^{-1/2}e^{i(\theta_0(t)-t\log N)}$ before taking the real part. The program widens by $10^{-14}$ and tests both signs in each bracket, with absolute values exceeding $10^{-12}$.

At height $480$ use $482/(2\pi N)<0.300$ and sum the odd powers in the corrections. The entire contribution following the first $255$ terms has modulus at most

$$
 \frac1{16}\left(\frac{256}{480}+\frac12+
       \frac4{2\pi}\frac{0.300}{1-0.300^2}\right)+10^{-14}<0.1 .
$$

This supplies the uniform bound used with partial summation in §2.

## 8. A uniform bound for the Bessel coefficients

We prove (8) using one rational test point for each of $1201$ orders. At any fixed $x>0$ the factorial bound ensures a largest $|J_n(x)|$ exists. It is positive since the Fourier series represents a function of modulus one. Take $n\ge0$ at such a maximum. The recurrence

$$
 2nJ_n(x)=x(J_{n-1}(x)+J_{n+1}(x))
$$

forces $n\le x$. Thus we need only bound $x^{1/3}|J_n(x)|$ for $0\le n\le1200$ and $x\ge n$.

For a fixed $n$ put

$$
 y=x^{1/3}J_n(x),\qquad q_n(x)=1-\frac{n^2-1/9}{x^2},
 \qquad \mathcal E_n=y^2+\frac{(y')^2}{q_n}.
$$

The recurrence and Bessel’s equation follow by differentiating or matching powers in the series in §5. Substitution gives

$$
 y''+\frac{y'}{3x}+q_n y=0,\qquad
 \mathcal E_n'=-\left(\frac{2q_n}{3x}+q_n'\right)\frac{(y')^2}{q_n^2}.
$$

For $n\ge1$ and $x\ge n$, both $q_n$ and $2q_n/(3x)+q_n'$ are positive. This holds also for $n=0$ on $x\ge1$, since the second expression is then $2/(3x)-4/(27x^3)$. Thus the energy decreases weakly on these intervals. For $0\le x\le1$ the alternating series gives $0\le J_0(x)\le1-15x^2/64$. The maximum of $x^{1/3}(1-15x^2/64)$ there is $(64/105)^{1/6}(6/7)<0.8$.

Use $x_0=1$ if $n=0$. For $1\le n\le1200$ put

$$
 x_0=n+\Delta,\qquad \Delta=0.08\lfloor(1000n)^{1/3}\rfloor .
$$

The endpoint tests in [bessel.cjs](PsiCertificate/bessel.cjs) give

$$
 \mathcal E_n(x_0)<0.617<0.8^2,\qquad
 y'(x_0)>0\quad\text{for }n\ge1,
 \tag{13}
$$

where the energy test includes $n=0$. This settles $x\ge x_0$.

For positive orders we must also control $[n,x_0]$. The leading series term is positive near zero and $(xJ_n')'=(n^2/x-x)J_n$ implies $J_n,J_n'>0$ up to and including $n$. Indeed $xJ_n'$ increases as long as $0<x<n$ and $J_n>0$, precluding a first zero. Set

$$
 A(x)=y(n)+n^{1/3}y'(n)\int_n^x u^{-1/3}\,du .
$$

Integrating $(x^{1/3}y')'=-x^{1/3}q_n y$ twice gives

$$
 y(x)=A(x)-\int_n^x\int_n^u(t/u)^{1/3}q_n(t)y(t)\,dt\,du .
$$

Up to a possible first zero we have $y(t)\le A(t)\le A(x)$ for $n\le t\le x$. Since $q_n$ is increasing, $y(x)\ge A(x)(1-q_n(x_0)\Delta^2/2)$. But $q_n(x_0)\le 2\Delta/n+1/(9n^2)$, so

$$
 q_n(x_0)\Delta^2/2\le \Delta^3/n+\Delta^2/(18n^2)
 \le 0.512+0.64/18<1.
$$

There is no such zero. Thus $x^{1/3}y'$ decreases throughout this interval and is positive at the right endpoint by (13). Hence $0<y(x)\le y(x_0)<0.8$, completing the analytic argument for (8).

### Error in the endpoint tests

Compute $J=J_n(x_0)$ and $T_n=x_0J_n'(x_0)$ as alternating sums with respective term magnitudes

$$
 u_j=\frac{(x_0/2)^{n+2j}}{j!(n+j)!},\qquad (n+2j)u_j .
$$

At scale $10^{720}$ the code forms $u_0$ by $n$ successive multiplications by $x_0/(2i)$, $1\le i\le n$, and each subsequent term by $x_0^2/(4j(n+j))$. Each division loses less than one unit. A consecutive product of the ratios involving $l$ initial steps and $j$ later steps is at most

$$
 \frac{(x_0/2)^{l+2j}}{(l+j)!\,j!}
 \le\frac{x_0^{l+2j}}{(l+2j)!}\le e^{x_0}<10^{526}.
$$

The denominators are smallest when their indices start as early as possible, and the second bound uses $\binom{l+2j}{j}\le2^{l+2j}$. Here $x_0\le1210$ and $2.72^{1210}<10^{526}$. With at most $5200$ divisions, the error in each term is at most $B=5200\cdot10^{526}$ units.

The loop stops at a rounded zero with $1200<j\le4000$. The true magnitude there is at most $B$ units. Later ratios are below $1210^2/(4\cdot1201^2)<0.26$. Even with the derivative multiplier the remaining sum costs at most

$$
 B\sum_{l\ge1}(10000+2l)(0.26)^l<4000B .
$$

The accumulated and omitted errors together cost at most $(4001\cdot10000+4000)B$ units, less than $10^{-60}$ in value for either sum. The tests allow this last error in each. The derivative sign is that of $3T_n+J$, and the energy equals

$$
 x_0^{2/3}\left(J^2+\frac{(3T_n+J)^2}{9x_0^2-9n^2+1}\right).
$$

The code uses upper bounds on both absolute numerators and cubes the positive comparison to check (13) by integer arithmetic.

## 9. The frequency cover and the quadrature

[verify.cjs](PsiCertificate/verify.cjs) forms intervals for $w_j,v,a_j^2,c_j$ directly from the brackets in §2. In particular $|c_j|<1$ on the first hundred brackets. It tests every amplitude in (2) and gives

$$
 \begin{aligned}
 0.027390834205&<v<0.027390834207,\\
 0.000795787164&<R_b<0.000795787165 .
 \end{aligned}
$$

The second interval encloses the upper estimate for the norm. Its lower endpoint gives no lower bound for the norm itself.

### Checking (6)

Set $s_0=\max(|s|,|t|)$ and $u=\min(|s|,|t|)/s_0$. Start at $12$ and take successive endpoints in ratio $5/4$, capping the last at $650$. There are $18$ bands since

$$
 12(5/4)^{17}<650<12(5/4)^{18}.
$$

All endpoints used are exact at scale $D$. Indeed $12(5/4)^i$ for $1\le i\le17$ has denominator $2^{2i-2}$, dividing $D$. For left endpoint $a$ the code compares $5a$ with $4\cdot650$ before dividing. Only the cap is used for the last right endpoint. Take both signs of $st$ and intervals $[i/32,(i+1)/32]$ for $0\le i<32$, covering the axes as well. This gives $18\cdot2\cdot32=1152$ cells.

On a cell,

$$
 r_j^2=a_j^2s_0^2(1+u^2+2uc),\qquad c=\pm c_j .
$$

The quadratic is nonnegative and increases weakly in $c$. At the lower endpoint of $c$, minimize it by projecting $-c$ onto the $u$ interval. At the upper endpoint of $c$, maximize it by taking the larger of the two endpoint values in $u$. Combine these extrema with the corresponding endpoints for $s_0$ and the intervals for $a_j^2$ to get $0<m_j\le r_j^2\le M_j<1200^2$.

Write $m_j=A_j/D$ with $A_j$ a positive integer. For (9) use $\lambda_j=b_j/10^6$, where

$$
 b_j=\min\left(10^6,\ 1+\left\lfloor
  \left(\frac{800000^6 D}{A_j}\right)^{1/6}\right\rfloor\right).
$$

Taking the integer part before the integer sixth root preserves the floor of the root. Hence $\lambda_j$ bounds $\min(1,0.8m_j^{-1/6})$ from above. For each cell the code multiplies the $100$ integers $(1+2p_j)b_j+20$ and divides by $10^{600}$ with outward rounding. The largest upper bound is below $0.000007234613$. This proves (6).

### Computing the sums in (11)

On each of eight panels of length $\ell=3/2$ in $[0,12]$ use the eight-point Gauss–Legendre rule. With $P_8$ the Legendre polynomial normalized at $1$, the code verifies four disjoint sign brackets inside $(0,1)$ by the three-term recurrence

$$
 jP_j(x)=(2j-1)xP_{j-1}(x)-(j-1)P_{j-2}(x),
 \qquad P_0=1,\quad P_1=x .
$$

Reflection gives the other four roots, exhausting the degree. Differentiating the recurrence encloses the weights $2/((1-x^2)P_8'(x)^2)$ on $[-1,1]$. Panel $i$ for $0\le i<8$ maps $x$ to $3(2i+1+x)/4$ and multiplies the weight by $3/4$.

For $z=r_j^2/4$ use

$$
 J_0(2\sqrt z)=\sum_{k=0}^\infty\frac{(-z)^k}{(k!)^2},
 \qquad 0\le z<110.
$$

The code checks this domain for the whole interval. Moving from the midpoint to any point in the interval costs at most its radius. Indeed, in the circular mean of $\cos(2\sqrt z\cos\alpha)$ the absolute derivative for $z>0$ is bounded after averaging by the mean of $2\cos^2\alpha$, which is one. Continuity gives the same Lipschitz estimate at zero.

At the midpoint $v_z/D$ start with the term one. To pass from term $k-1$ with center $v$ and radius $e_0$ in units to term $k$, use (12) with

$$
 A=-v_z v,\qquad R=|v_z|e_0,\qquad B=Dk^2.
$$

Sum the resulting intervals. Once $k^2>v_z/D$ all later ratios have modulus below one. The code stops by $k=90$ with the last magnitude, including its error, below $10^9$ units. It widens by this magnitude for the alternating remainder and by the original input radius for the midpoint shift. All term errors are already included in the sum.

The product rule for the double integral uses the $64$ nodes in each variable. Only the comparison product is used here, and $\phi_*(s,-t)-\phi_*(s,t)$ is symmetric in $s,t$. Thus the off-diagonal terms in one triangle have weight two and the diagonal terms weight one. With the Gaussian factors and the normalizations in (10) the resulting enclosures are

$$
 \begin{aligned}
 0.21707379507&<P_*<0.21707379519,\\
 0.009600650331&<Q_*<0.009600650333 .
 \end{aligned}
 \tag{14}
$$

### Error of the quadrature rule

Add independent $N(0,d^2)$ random variables to the two independent-phase observations, also independent of the angles. Call the results $U_*,V_*$. This incorporates the Gaussian multipliers in (10). Each even moment of either marginal of order $2k$ is at most $(2k-1)!!(1+d^2)^k$. To see this, the coefficient of $t^{2k}$ in the moment generating function for a uniform cosine of amplitude $a$ is $(a^2/4)^k/(k!)^2$, bounded by the corresponding coefficient of $\exp(a^2t^2/4)$. Multiply the series with nonnegative coefficients, use $\sum_j a_j^2=2$ and include the Gaussian factor.

Before the prefactor the double integrand now equals

$$
 2\mathbb E\left[\frac{\sin(sU_*)}{s}\frac{\sin(tV_*)}{t}\right].
$$

Using $\sin(sx)/s=\int_0^x\cos(su)\,du$ controls the sixteenth derivative of the first factor by $|x|^{17}/17$ even at $s=0$. The moment bounds justify differentiation under the expectation. Cauchy–Schwarz gives a bound for either sixteenth partial derivative of

$$
 \frac2{17}\sqrt{33!!}\,(1+d^2)^9<4\cdot10^8.
$$

For the single integrand $\mathbb E\cos(sU_*)$ a bound is $15!!(1+d^2)^8<4\cdot10^8$.

On one panel interpolate values and first derivatives at the eight nodes by a polynomial of degree at most $15$. The rule integrates this polynomial exactly. Indeed, division by the shifted $P_8$ leaves a remainder of degree at most seven, which the interpolatory weights integrate exactly. The multiple of $P_8$ vanishes at the nodes and has integral zero by orthogonality. At the nodes the interpolant agrees with the original integrand. The pointwise Hermite error is bounded by $4\cdot10^8/16!$ times the square of the monic polynomial with the eight roots. Its squared norm follows from $\int_{-1}^1P_8^2=2/17$ and the leading coefficient $2^{-8}\binom{16}{8}$. The panel error is thus at most

$$
 E_{\rm panel}=\frac{4\cdot10^8\,\ell^{17}}
 {16!\,17\,\binom{16}{8}^2}.
$$

The single error is at most $8E_{\rm panel}$. For the product rule, change one integration to a quadrature at a time. Both the remaining integration and the positive composite rule have mass $12$, giving an error at most $2\cdot12\cdot8E_{\rm panel}<10^{-7}$. The prefactors are smaller than one. This proves the error bounds used with (11) and completes the proof.

**Numerical margin.** [guards.cjs](PsiCertificate/guards.cjs) checks the scalar inequalities and repeats the last estimate with $\epsilon=0.00000724$ in §6. The intermediate costs are then below $0.00023$ and $0.000037$, respectively. In either integral all other errors together cost less than $0.00000021$. Using (14) and $R_b<0.000795788$ in the first inequality of (4) gives

$$
 \begin{aligned}
 \Pr(UV<0)
 &>0.21707379-0.00023-0.00000021\\
 &\quad-1.5(0.009600651+0.000037+0.00000021)
       -(0.000795788/0.010)^2\\
 &>0.196054 .
 \end{aligned}
$$

Thus the same finite test even gives $K>0.196054/0.021>9.3359$.

## 10. Lean companion

[PsiChanges.lean](PsiChanges.lean) uses `Init` and proves finite statements in the namespace `PsiChanges` over abstract fields, with order assumptions for the inequalities. The source can be checked with `lean PsiChanges.lean` (tested with Lean 4.34.1). With `Independent γ 80`, `constant_mode` reduces a finite sum in the coefficient box to the constant term given distinct indices including zero, unit mean there and vanishing means at nonzero frequencies. With block radius $40$, `box_unique` gives uniqueness at fixed frequency within each product of blocks. For $100$ frequencies, `cell_sum` bounds the sum over any finite list of distinct resonant vectors by the product of (9), given nonnegative coefficients bounded by one, the envelope and factorial bounds, the squared argument intervals and the rounding and cutoff inequalities. `hundred_factors` bounds the product error by $10^{-32}$ given the inequalities in `Modulus`, original factors of size at most one and individual errors at most $10^{-36}$.

For §4 take the four observations in units of $d$. Use `Profile` with $r\mapsto 2\Phi(r)-1$ and $r\mapsto e^{-r^2/2}$. Under the scalar hypotheses proved in §4, `pair_test` gives the pointwise inequality behind (4). With nonnegative weights on a finite list, `finite_margin` gives a weighted sum of strict changes above $0.195695$ if the weighted sums of `soft`, `near` and `loss` are respectively above $0.2166$, below $0.00967$ and at most $0.0064$. These functions represent the smoothed change, the average of the two Gaussian penalties and the average squared error in the scaled observations. The lemma `integration_budget` deduces the bounds on $P,Q$ in §6 from the input bounds on the quadrature sums, the two errors and the scalar parameters. For our parameters the logarithm bounds required are $0\le\log(650/12)\le4$ and $\log(650/10^{-5})\le18$.

On a grid with $n>0$ starts, mesh $\Delta$ and positive integer lag $l$ with $l\Delta=0.021$, `grid_alternations` gives more than $9.30n\Delta$ strict alternations between the first start and the last sampled endpoint, inclusive, under `Profile` and the same three bounds with weight $1/n$ per start. The quantity $n\Delta$ assigns length $\Delta$ to each start. The time between the first and last observations is $(n-1+l)\Delta$. These are discrete implications. The zeta estimates, (B), the numerical enclosures, Haar integration and the continuous sampling and limit arguments remain outside the module.

## References

* D. G. Best and T. S. Trudgian, [*Linear relations of zeroes of the zeta-function*][bt], Mathematics of Computation **84** (2015), 2047–2058. See [arXiv 1209.3843v3](https://arxiv.org/abs/1209.3843v3), Appendix A, pp. 12–13, especially [Table 2](https://arxiv.org/pdf/1209.3843v3#page=13).
* M. Grześkowiak, J. Kaczorowski, Ł. Pańkowski and M. Radziejewski, [*On the sign changes of $\psi(x)-x$*](https://doi.org/10.1090/mcom/4053), Mathematics of Computation **94** (2025), 3083–3100. See [arXiv 2408.10399v2][gkpr], Theorem 1 and [pp. 12–13][branch].
* A. Hamieh, H. Kadiri, G. Martin and N. Ng, [*Comparative Prime Number Theory Problem List*][list], arXiv 2407.03530v1, p. 7, #17.
* J. Kaczorowski, [*On sign-changes in the remainder-term of the prime-number formula, II*][kacz], Acta Arithmetica **45** (1985), 65–74, Theorem 2. The form used in §2 is quoted in the two papers on sign changes cited there.
* G. Martin et al., [*An annotated bibliography for comparative prime number theory*][bib], arXiv 2309.08729v3, §2.7 and entries 180 and 295.
* T. Morrill, D. Platt and T. Trudgian, [*Sign changes in the prime number theorem*][mpt], arXiv 1910.14203v3, pp. 1–2, equations (1) and (2).

[bt]: https://arxiv.org/pdf/1209.3843v3#page=12
[gkpr]: https://arxiv.org/pdf/2408.10399v2
[branch]: https://arxiv.org/pdf/2408.10399v2#page=12
[list]: https://arxiv.org/pdf/2407.03530v1#page=7
[kacz]: https://doi.org/10.4064/aa-45-1-65-74
[bib]: https://arxiv.org/pdf/2309.08729v3
[mpt]: https://arxiv.org/pdf/1910.14203v3#page=2
