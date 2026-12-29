# Joint Sato–Tate in logarithmic dimension

**Abstract.** Under hypotheses on automorphic lifts, their completed $L$-functions and qualitative Sato–Tate equidistribution, we estimate relative errors for primes in sharp products of angular intervals. The estimates allow short prime intervals and a conjugacy condition in a finite Galois group. A positive approximation with a common bound on the sum of resolution levels gives relative error $O(X^{-1/4}(\log X)^{d-1/2})$ for fixed data on $(X,2X]$. For strict signs a power saving persists up to $d\le c\log X$ under mild growth conditions. We also prove that a test of integral one supported on a sign orthant has minimum central Fourier algebra norm $(4+256/(15\pi))^d$, with a unique minimizer. This gives a separate quantitative bound for hitting every word.

The arithmetic assertions are conditional on the inputs specified in [Section 2](#2-arithmetic-hypotheses). We use the indicated statements of [`constantterm/gln` at `9924a353b78b2920c20fdf585ae0e302d6206451`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean) as hypotheses throughout. The approximation and norm minimization arguments are independent of those hypotheses.

## 1. Main results

Let $E_1,\ldots,E_d$ be non-CM elliptic curves over $\mathbb Q$, pairwise non-isogenous over $\overline{\mathbb Q}$, with $d\ge1$. Denote the conductor of $E_i$ by $N(E_i)$ and write $N=\operatorname{rad}(\prod_i N(E_i))$ for the product of the distinct primes of bad reduction. At a good prime define

$$
 a_p(E_i)=p+1-\#E_i(\mathbb F_p)=2\sqrt p\cos\theta_i(p),
 \qquad 0\le\theta_i(p)\le\pi.
$$

Let $K/\mathbb Q$ be finite Galois with group $G$ and root discriminant $r_K=|\operatorname{disc}K|^{1/[K:\mathbb Q]}$. In prime counts we always require good reduction for every curve and no ramification in $K$. We call these primes admissible and use $g_p$ for the class of **geometric** Frobenius in $G$. For an arithmetic Frobenius condition replace the target set by its inverse. We impose no disjointness condition on $K$.

For a nonempty union $U$ of conjugacy classes put

$$
 \alpha=\frac{|U|}{|G|},\qquad
 A=\sum_{\tau\in\widehat G}(\dim\tau)
       |\langle 1_U,\chi_\tau\rangle_G|,\qquad F=A/\alpha.
$$

Here $\widehat G$ indexes the irreducible complex characters, and the inner product averages the first argument times the conjugate of the second. Evaluation on $U$ gives $A\ge1$. Cauchy–Schwarz and character orthogonality give $A\le\sqrt{|G|\alpha}=\sqrt{|U|}$. Take $K=\mathbb Q$ for no finite condition.

Write $d\mu(\theta)=(2/\pi)\sin^2\theta\,d\theta$ on $[0,\pi]$. In a box $I=\prod_i I_i$ each interval $I_i\subseteq[0,\pi]$ of positive length $w_i$ may include or exclude either endpoint. Set

$$
 \begin{aligned}
 s_i&=\sup_{\theta\in I_i}\sin\theta, & w_*&=\min_i w_i,\\
 P&=\prod_i\mu(I_i), & R&=\prod_i\frac{s_i}{w_i}, & Q&=\frac{R}{P}.
 \end{aligned}
$$

Concavity, applied on either side of a maximum on the closed interval, gives

$$
 \frac{2}{3\pi}w_i s_i^2\le\mu(I_i)\le\frac{2}{\pi}w_i s_i^2,
 \qquad s_i\ge\sin(w_i/2)\ge w_i/\pi.
$$

Thus the $i$th factor of $Q$ is comparable to $(w_i^2s_i)^{-1}$ with absolute constants. We keep the exact product when $d$ varies. All logarithms are natural unless a base is indicated.

### Sharp boxes

For $X\ge4$ and $0<H\le X$ put

$$
 \mathcal L=1+\log N+2\log r_K+\log(X/H)+\log(2+d/w_*),
 \qquad B_d(L)=\binom{L+d-1}{d-1}.
$$

Write $\boldsymbol\theta(p)=(\theta_1(p),\ldots,\theta_d(p))$. Let $S(I,U)$ denote the sum of $\log p$ over admissible $X<p\le X+H$ with $g_p\in U$ and $\boldsymbol\theta(p)\in I$. Write $\Pi(I,U)$ for the corresponding number of primes and $J_X(H)=\int_X^{X+H}dt/\log t$.

**Theorem 1 (sharp boxes).** Under the arithmetic hypotheses, there is an effective absolute $C>1$ such that for every integer $L\ge0$,

$$
 \begin{aligned}
 &\max\left\{
 \left|\frac{S(I,U)}{\alpha PH}-1\right|,
 \left|\frac{\Pi(I,U)}{\alpha P J_X(H)}-1\right|
 \right\}\\
 &\hspace{1cm}\le C^d B_d(L)
 \left(2^{-L}+2^L FQ\frac{\sqrt X}{H}(\mathcal L+L)\right).
 \end{aligned}
 \tag{1}
$$

In particular the bound holds simultaneously for all the boxes, including endpoints that coincide with observed angles.

**Corollary 1 (dimension and scale).** Suppose for a fixed $\eta>0$ that

$$
 FQ\mathcal L\,\frac{\sqrt X}{H}\le X^{-\eta}.
 \tag{2}
$$

For $d=o(\log X)$ both relative errors are at most $X^{-\eta/2+o(1)}$. They are $O_\eta(X^{-\eta/4})$ for $d\le c_\eta\log X$, with some $c_\eta>0$ depending only on $\eta$. In particular, when $H=X$ and $F\mathcal L=X^{o(1)}$, every strict sign word has relative error $O(X^{-\delta_0})$ for $d\le c\log X$ with some absolute $c,\delta_0>0$.

*Proof.* Take $L=\lfloor(\eta/2)\log_2 X\rfloor$. The parentheses in (1) are $O_\eta(X^{-\eta/2}(1+\log X))$. Since

$$
 B_d(L)\le\binom{L+d}{d}\le [e(1+L/d)]^d,
$$

the logarithm of the prefactor divided by $\log X$ is bounded by $t\log(Ce(1+\eta/(2t\log 2)))$ for $t=d/\log X$. Choose $c_\eta$ so that this bound is at most $\eta/8$ for $0<t\le c_\eta$, which is possible since it tends to zero with $t$. The factor $1+\log X$ is $O_\eta(X^{\eta/8})$.

For signs take $[0,\pi/2)$ or $(\pi/2,\pi]$ in every coordinate. Then $P=2^{-d}$ and $Q=(4/\pi)^d$, so (2) holds with $\eta=1/4$ for large $X$ if $c\log(4/\pi)<1/4$. Taking also $c\le c_{1/4}$ gives $\delta_0=1/16$. This order of growth in $d$ is sharp up to the constant. Each prime realizes at most one strict word, so $2^d\le\pi(2X)$ is necessary for all to occur. $\square$

For $H=X$, $F\mathcal L=X^{o(1)}$ and $d=o(\log X)$ a sufficient condition for a power saving is

$$
 \sum_i\log\frac{1}{w_i^2s_i}\le(1/2-\epsilon)\log X
$$

for fixed $\epsilon>0$. Indeed the comparison factors contribute $O(d)$ to $\log Q$. For angular lengths $X^{-b_i}$, intervals staying uniformly away from the poles cost $2b_i$ each in this inequality after division by $\log X$, and caps meeting a pole cost $3b_i$, up to $O(d/\log X)$ in total. A cap of width $t$ in the normalized trace $a_p/(2\sqrt p)$ contributes a factor comparable to $t^{-3/2}$ to $Q$, since $t=1-\cos w\asymp w^2$. For fixed data and $H=X$, choosing $2^L\asymp X^{1/4}/\sqrt{\log X}$ in (1) gives the rate in the abstract.

**Corollary 2 (first prime in a box).** Put $\mathcal L_0=1+\log N+2\log r_K+\log(2+d/w_*)$. Every $(X,2X]$ with

$$
 X\ge C_1^d(FQ)^2\mathcal L_0^2
 \tag{3}
$$

contains a prime counted by $S(I,U)$, for an effective absolute $C_1$. The least such prime is $\ll C_1^d(FQ)^2\mathcal L_0^2$.

*Proof.* Set $L=kd$ with a fixed integer $k$ so large that $Ce(k+1)2^{-k}\le1/4$. The first term on the right of (1) is at most $1/4$. The second is at most $[Ce(k+1)2^k]^d(1+kd)FQ\mathcal L_0/\sqrt X$. Absorb $1+kd\le(1+k)^d$ in the exponential and choose $C_1$ large enough to make this at most $1/4$. Since $F\ge1$ and $Q\ge\pi^{-d}$ we may ensure $X\ge4$ at the threshold itself. $\square$

### Strict signs and the norm of a supported test

For $k\ge1$ let

$$
 u_k(\theta)=\frac{\sin(k\theta)}{\sin\theta}
     =\sum_{j=0}^{k-1} e^{i(k-1-2j)\theta},
 \qquad U_{\mathbf k}(\boldsymbol\theta)=\prod_{i=1}^d u_{k_i}(\theta_i).
$$

The sum specifies the continuous endpoint values. These are the characters of the symmetric powers of the standard $\mathrm{SU}(2)$ representation and their products. The $u_k$ form an orthonormal basis for $L^2(\mu)$ by the sine series theorem after multiplication by $\sin\theta$. In particular $u_1=1$ and $|u_k|\le k$. Define $\mathcal A_d$ by the absolutely convergent expansions

$$
 q=\sum_{\mathbf k\in\mathbb N_{\ge1}^d}c_{\mathbf k}U_{\mathbf k},
 \qquad
 \|q\|_{\mathcal A_d}=\sum_{\mathbf k}|c_{\mathbf k}|\prod_i k_i<\infty.
$$

They converge uniformly, and orthogonality makes the coefficients unique. This is the central Fourier algebra norm, with the dimensions of the representations as weights.

For $\sigma\in\{1,-1\}^d$ write $O_\sigma=\{\boldsymbol\theta\mid \sigma_i\cos\theta_i\ge0\ \text{for all }i\}$ and let $y_+=\max(y,0)$. Define

$$
 B=4+\frac{256}{15\pi}=9.4324887\ldots,\qquad
 \mathcal L_s=1+\log N+2\log r_K+\log(X/H)+\log(d+2).
$$

**Theorem 2 (supported tests and hitting).**

*Extremal assertion.* Among all complex $q\in\mathcal A_d$ supported in $O_\sigma$ with $\int q\,d\mu^d=1$, the minimum norm is $B^d$. The unique minimizer is

$$
 q_\sigma(\boldsymbol\theta)=8^d\prod_i(\sigma_i\cos\theta_i)_+^2.
 \tag{4}
$$

*Arithmetic assertion.* Under the arithmetic hypotheses, let $S_\sigma(U)$ count admissible $X<p\le X+H$ with weight $\log p$, $g_p\in U$ and $\sigma_i a_p(E_i)>0$ for every $i$. With an effective absolute $C_2$,

$$
 S_\sigma(U)\ge 8^{-d}
 \left(\frac{\alpha H}{2}-C_2 A B^d\sqrt X\,\mathcal L_s\right).
 \tag{5}
$$

Thus the least such prime satisfies

$$
 p\ll F^2 B^{2d}
       (1+\log N+2\log r_K+\log(d+2))^2
$$

with an absolute implied constant, by taking $H=X$ and making the bracket in (5) positive. For $H=X$ and $F\mathcal L_s=X^{o(1)}$ all words occur in $(X,2X]$ whenever

$$
 d\le\left(\frac{1}{2\log B}-\epsilon\right)\log X,
 \qquad \frac{1}{2\log B}=0.2228005\ldots
$$

for fixed $\epsilon>0$ and sufficiently large $X$. Continuity forces a supported test to vanish on the faces $\cos\theta_i=0$, which accounts for strict inequalities even when a trace is zero. The extremal assertion concerns the stated support and norm. It leaves open the best hitting threshold for primes, including what could be obtained by tests allowed to be negative outside the target.

### Context

For the character expansion and explicit formula in effective Sato–Tate estimates, see Murty's work on the Lang–Trotter conjecture and Rouse and Thorner, *The explicit Sato–Tate conjecture and densities pertaining to Lehmer-type questions*. Thorner, *Effective forms of the Sato–Tate conjecture*, also treats joint distribution for two modular forms. The finite character sum $A$ is the Littlewood complexity used in effective Chebotarev estimates by Bellaïche.

The first prime with opposite signs for two curves is a central example in Bucur and Kedlaya, *An application of the effective Sato–Tate conjecture*. Further comparisons for least primes and effective equidistribution are Chen, Park and Swaminathan, *Elliptic curve variants of the least quadratic nonresidue problem and Linnik's theorem*, and Bucur, Fité and Kedlaya, *Effective versions of the Sato–Tate conjecture*. Here the dependence on the number of curves and on each target interval is essential.

A useful benchmark comes from resolving each of $d$ fixed interior intervals separately to scale $1/T$. With relative boundary error $O(1/T)$ per coordinate and character cost $O(T)$ per coordinate, an equal-resolution product estimate gives terms of size $O_d(1/T+T^d/\sqrt X)$ up to logarithms. They balance at $T=X^{1/(2d+2)}$. The total-level truncation below is akin to Smolyak's sparse grids. Positivity controls the part discarded at the first coordinate where the level bound is reached, even for measures charging the boundary. For fixed dimension, Byoungwoo Lee's [*Location-Sensitive Sato–Tate Localization*](https://doi.org/10.5281/zenodo.24733411) already gives the corresponding geometric rate and logarithmic power for recovery from noisy angular moments, including matching lower bounds. We focus on the dependence on $d$ as it grows, the joint arithmetic estimates and the exact norm problem for supported sign tests. See also the [literature comparison](RELATED.md#joint-satotate-estimates).

## 2. Arithmetic hypotheses

We spell out the interface in ordinary mathematical language. All declaration links below refer to the same pinned `Challenge.lean`. Only the specified clauses of [`Results.words`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37621-L37625) and [`Results.riemann_hypothesis_automorphic_and_sato_tate`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37664-L37670) are assumed from that package. We use the usual identifications of number fields, local parameters, periods and automorphic representations in these statements. In Sections 4–6 the only estimate about primes used in the proofs is (6).

**H1. Models and parameters.** Use the existence of local Langlands data in [`LocalCorrespondence.LLC`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8289-L8291), the [model dictionary](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23653-L23654) and [`Field.Choices`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L24303-L24304) from `Results.words`. Fix such data. In particular [`OneRepresentation` and `Forms`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23571-L23597) identify a unitary cuspidal representation with a singleton [unitary isobaric list](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L6018-L6030) of the same rank. [`FamPar`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9098-L9102) matches its local parameters at finite and infinite places. For the de Rham condition use the [comparison of definitions](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9593-L9604) in `Results.words`.

**H2. Lifts.** Use [`GrandRiemannLifts`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22075-L22079) and the Euler factor identification in [`Lift.GrandRiemann`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22006-L22015), both in `MainClauses.ArithmeticGeometry`. We need just the case of unitary isobaric inputs over $\mathbb Q$, with every input field equal to the base field. Each [embedding set](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9974-L9983) is a singleton, so the permutation action is trivial. For inputs of ranks $n_i$ the homomorphism allowed in the hypothesis is any continuous

$$
 r\colon \left(\prod_i\mathrm U(n_i)\right)\times
 \operatorname{Gal}(\overline{\mathbb Q}/\mathbb Q)\longrightarrow\mathrm U(D).
$$

There exist [local parameter maps](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L21938-L21962) with the prescribed traces. Composing with $r$ gives [constituent lists](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L21964-L21976) described by [`IsArtinFactor`, `IsSum` and `IsRealWeilSum`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L21920-L21930). A unitary isobaric list $Y$ of rank $D$ has the resulting finite and infinite parameters and satisfies `Riemann` with $x=0$ and the multiset $T=\operatorname{poles}(Y)$. The inverse local factors of $Y$ are given by [`euler`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9838) on the Artin lists. Indeed, for a single choice of the parameter maps, both lift clauses characterize the full list by the same equivalence `ListsConstituents`. Substituting the list from one clause in both equivalences proves equality of the lists. We take $Y$ and its analytic properties from `GrandRiemannLifts` alone.

**H3. Analytic content of H2.** Let $L_Y(s)$ be the product of the finite local factors and $G_Y(s)$ the product of gamma factors, with inverses as in [the local definitions](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9939-L9950). For the [finite multiset of real numbers](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L21812) $T=\operatorname{poles}(Y)$ put

$$
 P_T(s)=\prod_{t\in T}(s-it)(s-1-it).
$$

By [`polar`, `IsEntireCompletedLFunction`, `IsConductor` and `Riemann`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22044-L22060), there is an entire function $\Xi_Y$ of [order at most one](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L21843) such that

$$
 \begin{aligned}
 \Xi_Y(s)&=P_T(s)G_Y(s)L_Y(s) &&(\Re s>1),\\
 \Xi_Y(s)&=\omega C_Y^{1/2-s}\Xi_{Y^\vee}(1-s)
     &&(s\in\mathbb C),\qquad |\omega|=1.
 \end{aligned}
$$

All zeros of $\Xi_Y$ lie on $\Re s=1/2$. The dual completion has dual local parameters and multiset $-T$. Over $\mathbb Q$ we have $C_Y=\prod_p p^{a_p(Y)}$ with only finitely many nonzero exponents. The hypothesis provides Frobenius-semisimple Weil–Deligne realizations of the finite parameters and identifies the exponents by [`IsArtinExponent`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L19613-L19617) and [`artin`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L7133-L7143). The zero assertion applies **after multiplication by $P_T$**. Determining $T$ will be part of the proof.

**H4. Qualitative distribution.** Use the first implication of [`Field.SatoTate`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L24297-L24301) for a [geometric representation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23677-L23681) over $\mathbb Q$, meaning continuous, finitely ramified and [de Rham](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L2775-L2781). Fix a prime $\ell$ and an embedding $\overline{\mathbb Q}_\ell\hookrightarrow\mathbb C$. Form the Zariski closure of the representation together with the cyclotomic character, and take the fiber at cyclotomic coordinate one, as in [`algebraicGroup`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L6594-L6605). For a maximal compact subgroup of this fiber, [`Law.equidistributed` and `Represents`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L6607-L6619) give a [natural prime mean equal to probability Haar integral](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L6580-L6592) for every continuous class function. Away from $\ell$ and ramification, the class is specified up to conjugacy in the fiber by the [unitary part](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L6572-L6573) of geometric Frobenius. This acts on each generalized eigenspace by the eigenvalue divided by its complex modulus. No rate is assumed.

**Classical inputs.** Separately we use the following standard results, recording the normalizations needed here.

- Modularity of elliptic curves over $\mathbb Q$ with local compatibility gives a unitary cuspidal $\mathrm{GL}_2$ representation for each $E_i$. In unitary normalization the finite parameters are bounded representations of the local Weil group times $\mathrm{SU}(2)$. They correspond to the Frobenius-semisimplified elliptic Weil–Deligne parameters with the weight removed, including monodromy at bad primes. At good $p$ the eigenvalues are $e^{\pm i\theta_i(p)}$ by the elliptic Frobenius polynomial and Hasse's bound. At infinity the weight-two parameter restricts to $z/|z|$ and its inverse on $\mathbb C^\times$.
- We use local ramification theory, including upper numbering and the conductor-discriminant formula. The elliptic conductor exponent is at most $8$ at $2$ and $5$ at $3$, and its Swan part vanishes at every $p\ge5$. The determinant of the unitary elliptic parameter is trivial on inertia.
- We use smooth proper de Rham comparison, descent of the de Rham property under finite extension, Serre's open image theorem for non-CM elliptic curves, and Faltings' identification of homomorphisms up to isogeny with Galois-equivariant maps of rational Tate modules over number fields. Section 6 also uses the Néron–Ogg–Shafarevich criterion and the Tate module description of quadratic twisting.
- The analytic background consists of the prime number theorem, the Chebyshev bound, Hadamard factorization, Stirling's formula and ordinary Fourier and Mellin inversion. The quantitative estimate for mixed moments is derived below.

## 3. A uniform estimate for mixed moments

For $\mathbf k=(k_1,\ldots,k_d)$ with $k_i\ge1$ and $\tau\in\widehat G$ put

$$
 m_i=k_i-1,\qquad M=\sum_i m_i,\qquad D=(\dim\tau)\prod_i k_i,
 \qquad b_p=\chi_\tau(g_p)U_{\mathbf k}(\boldsymbol\theta(p)).
$$

Write $\delta=1$ if $\mathbf k=\mathbf 1$ and $\tau$ is trivial, and $\delta=0$ otherwise. A prime on a summation sign restricts it to admissible primes.

**Proposition 3.** Let $0<h\le1$ and let $W$ be smooth on $\mathbb R$, supported in $[1/2,3]$ on a set of length at most $C_0 h$, with $\|W^{(j)}\|_\infty\le C_0 h^{-j}$ for $0\le j\le4$. Under H1–H4 and the classical inputs,

$$
 \begin{aligned}
 &\left|\sum_p' b_p\log p\, W(p/X)-\delta X\int_{\mathbb R} W(t)\,dt\right|\\
 &\qquad\ll_{C_0} D\sqrt X
 \left(1+\log N+2\log r_K+\log(2+M)+\log(1/h)\right).
 \end{aligned}
 \tag{6}
$$

The implied constant is effective and independent of the number of factors. In particular the estimate costs only a logarithm in the reciprocal length of the smoothing interval.

### Local factors

Apply H1 and H2 to the elliptic inputs and the map

$$
 ((h_i),g)\longmapsto
 \left(\bigotimes_i\operatorname{Sym}^{m_i}h_i\right)
                    \otimes\tau(g|_K).
$$

Use invariant Hermitian forms on the symmetric powers and on $\tau$. This is a continuous homomorphism on the full product $\mathrm U(2)^d\times\operatorname{Gal}(\overline{\mathbb Q}/\mathbb Q)$.

At a finite place take the identity embedding representative in `IsFin`. The [input character](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9915-L9924) is the character on the Weil group times the auxiliary $\mathrm{SU}(2)$, with [symmetric power](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L2622-L2623) of degree $j$ for a monodromy block of length $j+1$. Every real exponent of the output in `IsSum` is zero. The character identities identify the local representation of $Y$ with the displayed tensor construction on the input parameters. Indeed all these representations are unitarizable, and one may compare characters on the compact closure of their joint image. This comparison retains the auxiliary $\mathrm{SU}(2)$ action.

We detail the passage to inertia used in the conductor calculation. For a Frobenius-semisimple realization $(V,\rho,N_{\rm mon})$ in [the given convention](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1191-L1208) put $K_j=\ker N_{\rm mon}\cap\operatorname{im}N_{\rm mon}^j$. By [`prim` and `par`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1225-L1241), the terms of index $j$ describe $K_j/K_{j+1}$ after removal of a norm twist. Such twists are trivial on inertia.

For clarity, the [character decomposition](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1178-L1182) into bounded irreducibles times real norm powers exists here. A positive power of Frobenius centralizes the finite inertia image and acts semisimply. On each of its eigenspaces one can remove a real norm power making the scalar eigenvalue have modulus one. The resulting Weil image has compact closure, since it is contained in finitely many translates of a scalar circle. Complete reducibility there gives the decomposition, also on each primitive quotient.

To recover the inertia character of the full space, observe that $N_{\rm mon}^j$ induces an inertia-equivariant isomorphism

$$
 \ker N_{\rm mon}^{j+1}/\ker N_{\rm mon}^j\simeq K_j .
$$

Indeed inertia commutes with $N_{\rm mon}$ and the image of this map is exactly $K_j$. Thus in the inertia character of $V$ the character of $K_j/K_{j+1}$ occurs with weight $j+1$, as in the auxiliary $\mathrm{SU}(2)$ description at its identity. Also $K_0=\ker N_{\rm mon}$ and $K_1=0$ if all indices are zero. In particular the trace comparison determines the inertia dimensions needed below.

In `IsArtinFactor` each pair $(z,j)$ has $|z|=1$ and contributes $j+1$ to the dimension of the inertia invariants by evaluation at the identity. Its local inverse polynomial factor is $1-zp^{-j/2}p^{-s}$. Hence at every prime

$$
 L_{Y,p}(s)^{-1}=\prod_{a=1}^{D_p}(1-\beta_{p,a}p^{-s}),
 \qquad D_p\le D,\qquad |\beta_{p,a}|\le1.
$$

At an admissible prime both inertia and the auxiliary $\mathrm{SU}(2)$ act trivially. Thus $D_p=D$ and all $j=0$ by character orthogonality. The [arithmetic Frobenius](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1018-L1019) has [degree one](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1121-L1133), so $z^{-\deg}$ at its inverse is $z$. This agrees with [`IsFrobenius`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L6590-L6592) in H4. Consequently $\sum_a\beta_{p,a}=b_p$.

At infinity `IsInf` and `IsReal` give the [two parts of the real Weil character](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9926-L9933). The finite representation contributes only the action of complex conjugation. On $\mathbb C^\times$ the circle weights of the tensor have absolute value at most $M$, and the radial character is trivial. The [restriction to $\mathbb C^\times$](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L825-L828) in `IsRealWeilSum` therefore has no radial twists, by linear independence of characters. By the [real local factors](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L394-L400), weight zero contributes parity shifts $0$ or $1$, and a pair of weights $\pm n$, $n>0$, contributes $\Gamma_{\mathbb C}(s+n/2)$. Using $\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)$ and $\Gamma_{\mathbb C}(s)=\Gamma_{\mathbb R}(s)\Gamma_{\mathbb R}(s+1)$ gives

$$
 G_Y(s)=\prod_{a=1}^D\Gamma_{\mathbb R}(s+\lambda_a),
 \qquad 0\le\lambda_a\le 1+M/2.
$$

In particular the [dual parameter operation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L330-L344) gives conjugate local factors, with conjugation also applied to the argument. For finite places this follows from [`locOf`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1458-L1470), since bounded Weil representations are unitarizable and duality preserves $j$. The real shifts are unchanged.

### The conductor per dimension

Call a coordinate active if $m_i>0$ and write $N_{+}=\operatorname{rad}(\prod_{i\ \mathrm{active}}N(E_i))$, with empty product one. We claim

$$
 \frac{\log C_Y}{D}
 \le\log N_{+}+2\log r_K+4\log 2+\frac52\log 3.
 \tag{7}
$$

Indeed for a local realization $V$ as in H3, with inertia $I_p$ and upper groups $I_p^u$, the formula is

$$
 a_p(Y)=D-\dim(\ker N_{\rm mon})^{I_p}
               +\int_0^\infty\operatorname{codim}_V V^{I_p^u}\,du.
$$

To see the normalization, in `artin` use a finite Galois level through which inertia acts and let $J_j$ be the lower ramification groups there. Counting the levels containing each element, then averaging traces on each group, gives $\sum_{j\ge0}(|J_j|/|J_0|)\operatorname{codim} V^{J_j}$. The identity contributes zero before interchanging sums. The terms $j\ge1$ give the integral by the change to upper numbering. The correction in `IsArtinExponent` adds $\dim V^{I_p}-\dim(\ker N_{\rm mon})^{I_p}$ to the Artin conductor.

Divide by $D$. The first term costs at most one where some active curve is bad or $K$ ramifies, and is zero elsewhere. The integrand is bounded by one and vanishes wherever every active input and the quotient in $G$ are trivial on $I_p^u$. For an elliptic input, finite inertia image and determinant one imply that any nonidentity matrix in the image has no fixed vector in dimension two. The set of $u>0$ with nontrivial image is therefore an initial interval of length $\operatorname{Swan}_p(E_i)/2$. The union of these intervals costs their maximum, bounded by $4$ at $2$, by $5/2$ at $3$, and by zero elsewhere.

For the regular representation of $G$, a nontrivial subgroup $J$ has normalized fixed-space codimension $1-1/|J|\ge1/2$. Apply this both to the image of inertia and to the images of the upper groups. By the conductor-discriminant formula the sum over $p$, weighted by $\log p$, of the ramification indicators of $K$ plus the lengths of its active upper intervals is at most $2\log r_K$. Adding these bounds proves (7) and also gives

$$
 \sum_{p\ \mathrm{inadmissible}}\log p\le\log N+2\log r_K.
$$

### Identifying every pole

Fix the moment for now. Apply H4 to the representation on

$$
 \bigoplus_{i=1}^d H^1_{\mathrm{\acute{e}t}}
       (E_{i,\overline{\mathbb Q}},\mathbb Q_\ell)
       \ \oplus\ \mathbb Q_\ell[G],
$$

extended to $\overline{\mathbb Q}_\ell$, with the regular action through $K$ on the last summand. It is continuous and unramified outside finitely many primes. The cohomology summands are de Rham by comparison, and the finite summand becomes trivial after a finite extension, so is de Rham by descent. These properties persist under direct sum. The regular action realizes $G$ faithfully.

We verify that the fiber in H4 is

$$
 \mathrm{SL}_2^d\times G.
 \tag{8}
$$

First omit the finite summand and adjoin the cyclotomic coordinate $z$. Work over an algebraic closure in characteristic zero. The Zariski closure lies in

$$
 \mathscr H=\{(h_1,\ldots,h_d,z)\in\mathrm{GL}_2^d\times\mathbb G_m
                         \mid \det h_i=z^{-1}\ \text{for every }i\},
$$

since $H^1$ is dual to the rational Tate module. This group is connected, as is seen by writing each $h_i$ as a determinant-one matrix times $\operatorname{diag}(z^{-1},1)$. Let $\mathfrak h$ be the Lie algebra of the identity component of the closure. Each projection to $\mathfrak{gl}_2$ is onto by Serre's theorem, since restriction to a subgroup of finite index preserves Zariski density in the connected group $\mathrm{GL}_2$. The cyclotomic projection is also onto.

The derived algebra $\mathfrak h'$ is a subalgebra of $\bigoplus_i\mathfrak{sl}_2$ surjecting onto every factor. Its radical projects to a solvable ideal in every factor and hence vanishes. In the decomposition of $\mathfrak h'$ into simple ideals, precisely one ideal maps isomorphically onto each factor, since the images are commuting ideals. If two factors use the same ideal, their projections on $\mathfrak h'$ agree after a change of basis, by innerness of automorphisms of $\mathfrak{sl}_2$. In these bases the difference of the two projections of any $x\in\mathfrak h$ commutes with $\mathfrak{sl}_2$, by applying the agreement to $[x,y]$ for $y\in\mathfrak h'$. It is scalar and has trace zero by the common determinant, hence is zero.

The resulting intertwiner is fixed by the identity component, since its stabilizer has the full Lie algebra there. The inverse image of this component is a closed finite-index subgroup of the absolute Galois group, hence corresponds to a number field. Nonvanishing of its space of intertwiners descends to $\mathbb Q_\ell$ by linear equations in a finite-dimensional space. Dualizing and using Faltings' theorem would give an isogeny over a finite extension, contrary to hypothesis. Thus $\mathfrak h'$ is the full sum, and the cyclotomic projection now gives $\dim\mathfrak h=\dim\mathscr H$. The closure is all of $\mathscr H$.

The kernel of the finite quotient to $G$ still has dense image in $\mathscr H$, since finitely many translates of its closure cover this connected algebraic group. Thus each finite coset has the full closure in the first coordinates. Extending scalars to $\mathbb C$ preserves this description, since polynomial relations of any fixed degree are linear conditions on their coefficients. Taking $z=1$ proves (8).

A maximal compact in (8) is $\mathrm{SU}(2)^d\times G$. Indeed any compact overgroup preserves, by averaging, a Hermitian form on each two-dimensional projection, necessarily scalar by the $\mathrm{SU}(2)$ action. At admissible $p\ne\ell$ the unitary part has eigenvalues $e^{\pm i\theta_i(p)}$ on the elliptic blocks. On the finite block it is the regular matrix of $g_p$ itself. Conjugacy in (8) retains the $G$-conjugacy class, even when two regular matrices have the same eigenvalues. Evaluating the product character in H4 gives

$$
 \frac{1}{\pi(y)}\sum_{p\le y}' b_p\longrightarrow
 \left(\int U_{\mathbf k}\,d\mu^d\right)
 \frac1{|G|}\sum_{g\in G}\chi_\tau(g)=\delta.
$$

Here $\mu$ is the angle distribution of Haar measure on $\mathrm{SU}(2)$, equivalently the distribution of the polar angle on the unit three-sphere.

By partial summation and the prime number theorem, $A_b(y)=\sum_{p\le y}' b_p\log p=\delta y+o(y)$. At $s=\sigma+it$ with $\sigma>1$, the contribution of first powers at admissible primes to $-L_Y'/L_Y$ is $s\int_1^\infty A_b(y)y^{-s-1}\,dy$. The other terms are bounded as $\sigma\downarrow1$ for this fixed representation by the local root bound. For fixed real $t$, the contribution of $o(y)$ is $o((\sigma-1)^{-1})$ by splitting at a sufficiently large fixed point. The linear term gives $\delta s/(s-1)$. Therefore

$$
 \lim_{\sigma\downarrow1}(\sigma-1)
 \left(-\frac{L_Y'}{L_Y}(\sigma+it)\right)
       =\delta\,1_{\{t=0\}}.
$$

By the gamma shifts and H3, $G_Y$ and $\Xi_Y$ are regular and nonzero at $1+it$. Hence $L_Y=\Xi_Y/(P_T G_Y)$ has a pole there of order equal to the multiplicity of $t$ in $T$, with order zero denoting a regular nonzero value. The limit is exactly this order. In particular $P_T(s)=[s(s-1)]^\delta$. This argument uses the qualitative limit only to identify integers, so its rate has no influence on the constants in (6).

### Proof of Proposition 3 by Mellin inversion

Write $\Xi=\Xi_Y$, $L=L_Y$ and $G_\infty=G_Y$. On $\Re s>1$ the conjugate local data and the dual polar polynomial give $\Xi_{Y^\vee}(s)=\overline{\Xi(\bar s)}$, hence the same holds everywhere by continuation. Consequently

$$
 Z(s)=C_Y^{s/2}\Xi(s),\qquad
 Z(s)=\omega\overline{Z(1-\bar s)}.
$$

This entire function of order at most one is nonzero on $\Re s>1$ by absolute convergence of the Euler product. Write its zeros with multiplicity as $\rho=1/2+i\gamma$. For $s,s_0$ away from the zeros, Hadamard factorization gives the absolutely convergent difference

$$
 \frac{Z'}{Z}(s)-\frac{Z'}{Z}(s_0)
       =\sum_\rho\left(\frac1{s-\rho}-\frac1{s_0-\rho}\right).
 \tag{9}
$$

Take $s_0$ on the critical line away from the zeros. By reflection the real part of $Z'/Z$ vanishes there, as does that of each subtracted reciprocal. At $s=2+it$ this gives

$$
 \sum_\gamma\frac{3/2}{(3/2)^2+(t-\gamma)^2}
       =\Re\frac{Z'}{Z}(2+it)
       \ll \mathcal D(t),\qquad
 \mathcal D(t)=\log C_Y+D\log(3+M+|t|).
$$

In fact the absolute value of the logarithmic derivative on this line is $\ll\mathcal D(t)$. The Euler term is $O(D)$ by the root bound, the polar terms are bounded, and the digamma estimate in $\Re z\ge1/4$ gives the indicated bound on the gamma terms. Thus the number of ordinates in $[t-1,t+1]$ is $O(\mathcal D(t))$.

For $J(s)=X^s\int_0^\infty W(v)v^{s-1}\,dv$, four integrations by parts in $\log v$ and the trivial integral estimate give

$$
 |J(\sigma+it)|\ll_{C_0} X^\sigma h(1+h|t|)^{-4}
           \qquad(-1\le\sigma\le2).
$$

Write $\int_{(a)}$ for the upward line integral on $\Re s=a$ divided by $2\pi i$. Then

$$
 \int_{(2)}-\frac{L'}{L}(s)J(s)\,ds
     =\sum_p\sum_{\nu\ge1}(\log p)
        \left(\sum_{a=1}^{D_p}\beta_{p,a}^{\nu}\right)W(p^\nu/X),
$$

where the sum is over all primes and positive integer exponents. This follows by absolute convergence and Mellin inversion. On the integration line use

$$
 -\frac{L'}{L}=-\frac{\Xi'}{\Xi}
       +\delta\left(\frac1s+\frac1{s-1}\right)
       +\frac{G_\infty'}{G_\infty}.
$$

Move the rational and gamma terms to $\Re s=1/2$, picking up just $\delta J(1)$. Move the term involving $\Xi$ to $\Re s=-1$, picking up $-\sum_\rho J(\rho)$. This separation avoids moving a gamma derivative across its poles.

For the latter shift, in each interval $[n,n+1]$ of large positive or negative height choose $t$ at distance $\gg 1/\mathcal D(n)$ from every ordinate. Such a height exists by the local count on $[n-1,n+2]$ and deletion of intervals with sufficiently small absolute radius factor. Apply (9) with $s_0=2+it$ and $s=\sigma+it$, $-1\le\sigma\le2$. For $|t-\gamma|\le1$ there are $O(\mathcal D(t))$ terms of size $O(\mathcal D(t))$. The remaining differences are $O(|t-\gamma|^{-2})$ and sum to $O(\mathcal D(t))$ by the unit-interval bound and $\mathcal D(t+u)\le\mathcal D(t)+D\log(1+|u|)$. The horizontal integrals tend to zero. Reflection bounds $\Xi'/\Xi$ on $\Re s=-1$ by $O(\mathcal D(t))$. The rational and gamma terms on $\Re s=1/2$ satisfy the same bound directly.

Let $\mathcal E$ denote the sum of the absolute values of the two new integrals and $\sum_\rho |J(\rho)|$. By the preceding bounds,

$$
 \begin{aligned}
 \mathcal E&\ll_{C_0}\sqrt X\sum_{n\in\mathbb Z}
              h(1+h|n|)^{-4}\mathcal D(n)\\
 &\ll_{C_0}\sqrt X\left(\log C_Y+D\log(3+M+1/h)\right).
 \end{aligned}
$$

Indeed $3+M+|n|\le(3+M+1/h)(1+h|n|)$, and the weight sums to $O(1)$ even with an extra $\log(1+h|n|)$. This is where the factor $h$ from support length compensates for the number of unit intervals of height up to $1/h$.

The terms with $\nu\ge2$ cost $O_{C_0}(D\sqrt X)$, since the Chebyshev bound gives $\sum_{2\le\nu\le\log_2(3X)}(3X)^{1/\nu}\ll\sqrt X$ after summation over primes. Dropping inadmissible first powers costs $O_{C_0}(D(\log N+2\log r_K))$. Using (7) and $J(1)=X\int W$ proves (6). $\square$

## 4. Proof of Theorem 1

### Positive cutoffs in one variable

For an interval with endpoints $a<b$ and length $w=b-a$, write $b_I=1_I$. Fix a smooth nondecreasing $\phi$ with values in $[0,1]$, zero on $(-\infty,0]$ and one on $[1,\infty)$. For definiteness take $\phi(t)=\omega(t)/(\omega(t)+\omega(1-t))$ with $\omega(t)=e^{-1/t}$ for $t>0$ and $\omega(t)=0$ otherwise. For $j\ge0$ set

$$
 \rho_j=w2^{-j}/8,\qquad
 T_j(t)=\phi((t-a)/\rho_j)\phi((b-t)/\rho_j),
 \qquad
 g_0=T_0,\quad g_j=T_j-T_{j-1}\ \ (j\ge1).
$$

Let $h_j(t)=\phi(2-|t-a|/\rho_j)+\phi(2-|t-b|/\rho_j)$. Each summand is smooth, equals one within $\rho_j$ of its center and vanishes beyond $2\rho_j$. Put $v=g_0+h_0$. On the real line

$$
 g_j\ge0,\qquad 0\le b_I-\sum_{l=0}^j g_l\le h_j,
 \qquad b_I\le v.
 \tag{10}
$$

Indeed the $T_j$ increase, vanish outside the open interval, and equal one on its part at distance at least $\rho_j$ from the ends. The inequalities include all possible endpoint values of $b_I$.

For angular intervals periodize the smooth pieces with period $2\pi$ and add their reflections about zero. Continue to use the same letters on $[0,\pi]$. No extra copy contributes to the lower sum, since the $g_j$ vanish at and outside the ends of $[0,\pi]$. Extra upper copies are nonnegative. This preserves (10) and gives smooth even periodic functions.

For $f=g_j,h_j$, or $v$ at level zero, the support in $[0,\pi]$ has total length $O(\rho_j)$ and lies within $O(\rho_j)$ of $I$. Indeed $g_j$ for $j\ge1$ is confined to the two strips of width $\rho_{j-1}$, and $w=8\rho_0$. Derivatives of order $l\le4$ are $O_l(\rho_j^{-l})$. On the support $|\sin\theta|\ll s=\sup_I\sin\theta$, since $\rho_j\ll w\ll s$. Thus

$$
 \begin{aligned}
 \int f\,d\mu&\ll 2^{-j}\mu(I),\\
 |c_k(f)|&=\left|\frac2\pi\int_0^\pi
         f(\theta)\sin\theta\sin(k\theta)\,d\theta\right|
        \ll s\rho_j(1+k\rho_j)^{-4}.
 \end{aligned}
 \tag{11}
$$

For the second bound, $f(\theta)\sin\theta$ is smooth odd periodic with $l$th derivative of $L^1$ norm $\ll_l s\rho_j^{1-l}$ for $0\le l\le4$. The terms differentiating the sine use $\rho_j\ll s$. Apply the trivial bound and four integrations by parts on the circle. Summing first for $k\rho_j\le1$, then on dyadic blocks above one, gives

$$
 \sum_{k\ge1} k|c_k(f)|\big(1+\log(1+k\rho_j)\big)
       \ll \frac{s}{\rho_j}\ll \frac{s}{w}2^j.
 \tag{12}
$$

Indeed a block $2^r<k\rho_j\le2^{r+1}$ costs $O((s/\rho_j)(1+r)2^{-2r})$. The series represents $f$ everywhere by uniform convergence, $L^2$ completeness and continuity, including at the poles.

For the prime variable $t=p/X$, use (10) on the real line with interval $(1,1+H/X]$ and no reflections. Each level-$j$ piece $W$ has support in $[1/2,3]$ and satisfies the assumptions of (6) with $h=2^{-j}H/X$ and an absolute $C_0$. In particular $\int W\ll2^{-j}H/X$.

### A single product

For bounded measurable $f(\boldsymbol\theta,t)$ supported in $1/2\le t\le3$, define two positive linear functionals by

$$
 \begin{aligned}
 \mathcal S(f)&=\sum_p'1_U(g_p)\log p\,
                         f(\boldsymbol\theta(p),p/X),\\
 \mathcal M(f)&=\alpha X\int_{\mathbb R}\int_{[0,\pi]^d}
                         f(\boldsymbol\theta,t)\,d\mu^d\,dt .
 \end{aligned}
$$

Write $b$ for the product of the $d$ angular indicators and the time indicator. Then $\mathcal S(b)=S(I,U)$ and $\mathcal M(b)=D_0=\alpha PH$. For $f=W\prod_i f_i$ consisting of one piece in each variable, let the angular levels be $l_i$, $n=\sum_i l_i$ and the time level $j$. Uniformly in all the choices,

$$
 \begin{aligned}
 \mathcal M(f)&\le C^d D_0\,2^{-n-j},\\
 |(\mathcal S-\mathcal M)(f)|
    &\le C^d A R\sqrt X\,2^n(\mathcal L+n+j).
 \end{aligned}
 \tag{13}
$$

Here and below an absolute base $C$ may increase. The first bound follows by integration. For the second expand $1_U$ in irreducible characters and $f_i$ in $u_{k_i}$. The $\delta$ term of (6) is precisely $\mathcal M(f)$ after summation. The dimension weights sum against the absolute values of the finite coefficients to give $A$. With $\rho_i=w_i2^{-l_i}/8$,

$$
 2+M\le (2+8d\,2^n/w_*)\prod_i(1+k_i\rho_i).
$$

Apply (12) once in each coordinate, using its logarithmic weight in one coordinate at a time for the sum of the individual logarithms. The factor $d$ is absorbed by increasing $C$. This proves absolute summability of all errors and yields (13). There is no factor $2^j$ in the second bound.

### Truncation with a common level bound

Distinguish coordinates by a first subscript, using $t$ for the time variable. For $i\le d+1$ let $b^{(i)}$ be the product of the indicators in coordinates $i,\ldots,d$ and time, and put $V^{(i)}=v_t\prod_{a=i}^d v_a$. For each remaining level $r\ge0$ start the recursion at the time variable with

$$
 D^{(d+1)}_r=\sum_{j=0}^{2r}g_{t,j},\qquad
 E^{(d+1)}_r=h_{t,2r}.
$$

For $i=d,\ldots,1$ set

$$
 \begin{aligned}
 D^{(i)}_r&=\sum_{l=0}^r g_{i,l}D^{(i+1)}_{r-l},\\
 E^{(i)}_r&=h_{i,r}V^{(i+1)}
             +\sum_{l=0}^r g_{i,l}E^{(i+1)}_{r-l}.
 \end{aligned}
 \tag{14}
$$

Then $0\le D^{(i)}_r\le b^{(i)}\le D^{(i)}_r+E^{(i)}_r$. In fact (10) gives the base case. At step $i$ subtract the lower sum from $b^{(i)}$. The difference is

$$
 \left(1_{I_i}-\sum_{l=0}^r g_{i,l}\right)b^{(i+1)}
 +\sum_{l=0}^r g_{i,l}\left(b^{(i+1)}-D^{(i+1)}_{r-l}\right).
$$

Both terms are nonnegative. Bound the first by $h_{i,r}V^{(i+1)}$ and use induction on the second. This proves the assertion also for $r=0$.

Write $D_*=D^{(1)}_L$ and $E_*=E^{(1)}_L$. Positivity for both functionals gives

$$
 |(\mathcal S-\mathcal M)(b)|
 \le \mathcal M(E_*)+
     |(\mathcal S-\mathcal M)(D_*)|+
     |(\mathcal S-\mathcal M)(E_*)|.
 \tag{15}
$$

Thus only the extra terms contribute to the integral error. We now estimate the two kinds of terms in (14).

**Terms ending at an angular coordinate.** A prefix $l_1,\ldots,l_{i-1}$ of total $k\le L$ gives the product of its lower pieces, $h_{i,L-k}$, and $V^{(i+1)}$. Its total angular level is $L$. There are $\binom{L+i-1}{i-1}\le B_d(L)$ such prefixes for a fixed $i$, by counting nonnegative solutions after adjoining $L-k$. Summing (13) and absorbing the $d$ choices of $i$ into the base, their integral is at most $C^d D_0 B_d(L)2^{-L}$. Their total error is at most $C^d A R\sqrt X\, B_d(L)2^L(\mathcal L+L)$.

**Terms reaching the time variable.** For a complete tuple of angular levels of sum $n\le L$ the lower terms run through time levels $0,\ldots,2(L-n)$. The extra term has time level $2(L-n)$. There are $B_d(n)$ tuples. The integral of the extra terms uses

$$
 \sum_{n=0}^L B_d(n)2^{-n-2(L-n)}
       \le 2 B_d(L)2^{-L}.
$$

For the error of all these terms $n+j\le2L$, and

$$
 \sum_{n=0}^L B_d(n)2^n\big(2(L-n)+2\big)
       \le 8 B_d(L)2^L.
$$

Both bounds follow by writing $r=L-n$, using $B_d(n)\le B_d(L)$ and summing the geometric series with weights $1$ and $2r+2$. The doubled time level makes the first series summable without an additional factor $L+1$.

Inserting these estimates into (15) and dividing by $D_0$ gives (1) for log weights. For the unweighted assertion, multiply the tests in both functionals by $\log X/\log(Xt)$ on $[1/2,3]$. This multiplier is positive and bounded above and below by absolute positive constants there, with its first four derivatives bounded absolutely since $X\ge4$. All product bounds persist with an absolute change of base. For the target the two functionals now give $(\log X)\Pi(I,U)$ and $\alpha P(\log X)J_X(H)$ respectively, the latter comparable to $D_0$. This proves the other assertion of Theorem 1. $\square$

## 5. Proof of Theorem 2

### A one-dimensional extremizer and its dual functional

Write $x=\cos\theta$ and $f(\theta)=x_+^2$. Its coefficients are

$$
 \begin{aligned}
 c_1=c_3&=1/8,\qquad c_k=0 &&(k\ge5\ \text{odd}),\\
 c_k&=\frac{4(-1)^{k/2}k}{\pi(k^2-1)(k^2-9)}
                   &&(k\ \text{even}).
 \end{aligned}
 \tag{16}
$$

Indeed $4\cos^2\theta\sin\theta=\sin\theta+\sin3\theta$, so $c_k$ is $1/(2\pi)$ times the integral of $(\sin\theta+\sin3\theta)\sin(k\theta)$ from zero to $\pi/2$. For odd $k$ the integral is half the full orthogonality integral. For even $k$ and $a=1,3$ the integral of $\sin(a\theta)\sin(k\theta)$ over this half interval is $-(-1)^{k/2}\sin(a\pi/2)k/(k^2-a^2)$. This gives (16). In particular $\sum_k k^{3/2}|c_k|<\infty$, and the series equals $f$ by continuity and completeness.

For $q\in\mathcal A_1$ define

$$
 \begin{aligned}
 T(q)&=B\int q\,d\mu+8\int(x-|x|)q\,d\mu
                +\lambda q(\pi/2)+q'(\pi/2),\\
 \lambda&=-3-\frac{32}{5\pi}.
 \end{aligned}
$$

The derivative is with respect to $\theta$. Each such $q$ is continuously differentiable in $(0,\pi)$, since on compact subintervals $|u_k'|\ll k$ by the quotient rule. This also justifies termwise evaluation of $T$. If $q$ vanishes for $\theta>\pi/2$, its value and derivative at $\pi/2$ are zero, and $(x-|x|)q=0$. Therefore $T(q)=B\int q\,d\mu$ on the supported subspace.

We prove the exact dual bound $|T(u_k)|\le k$. For even $k$ the $|x|$ integral vanishes by reflection, $x=u_2/2$, and differentiation gives

$$
 T(u_k)=4\,1_{\{k=2\}}+k(-1)^{k/2}.
$$

For odd $k$ the $x$ integral and the derivative vanish. Product-to-sum gives

$$
 \int |x|u_k\,d\mu
 =\frac2\pi\int_0^{\pi/2}\sin(2\theta)\sin(k\theta)\,d\theta
 =-\frac{4\sin(k\pi/2)}{\pi(k^2-4)},
$$

and hence

$$
 T(u_k)=B\,1_{\{k=1\}}
       +\sin(k\pi/2)\left(\lambda+\frac{32}{\pi(k^2-4)}\right).
$$

In particular $T(u_1)=1$ and $T(u_3)=3$. At $k=5$ the absolute value is $3+32/(5\pi)-32/(21\pi)<5$, and for odd $k\ge7$ it is below $3+32/(5\pi)<7$. Thus the bound is strict at every odd $k\ge5$. For every $k$ in (16) we have $c_kT(u_k)=k|c_k|$, including $k=2$ where $T(u_2)=2$. We conclude that

$$
 \|f\|_{\mathcal A_1}=T(f)=B/8,\qquad
 \|q\|_{\mathcal A_1}\ge B\left|\int q\,d\mu\right|
 \quad\text{if }\operatorname{supp}q\subset[0,\pi/2].
 \tag{17}
$$

### Tensorization and equality

Reflection in a coordinate is an isometry since $u_k(\pi-\theta)=(-1)^{k-1}u_k(\theta)$. It suffices to consider the all-positive word. Applying $T$ to one coordinate of a joint series gives a series in the others of norm at most the original norm, by $|T(u_k)|\le k$ and absolute summability. This is also the slice-wise action of $T$, since the bound on the derivative near $\pi/2$ is uniform in the other variables after summing against their rank weights. On a supported function the result is $B$ times the partial integral and retains the support restrictions in the remaining variables. Iterating gives

$$
 B^d\left|\int q\,d\mu^d\right|
 =\left|\sum_{\mathbf k}c_{\mathbf k}\prod_i T(u_{k_i})\right|
 \le\sum_{\mathbf k}|c_{\mathbf k}|\prod_i|T(u_{k_i})|
 \le\|q\|_{\mathcal A_d}.
 \tag{18}
$$

The product of $d$ copies of $8f$ attains equality by (17).

Suppose equality holds with integral one. The last inequality of (18) forces $c_{\mathbf k}=0$ whenever some $k_i$ is odd and at least five. Regard $q$ as a function of $x_i=\cos\theta_i$ and average it over independent reflections $x_i\mapsto\pm x_i$. Only tuples with every $k_i$ odd survive. As $u_1=1$ and $u_3=4x^2-1$, the average is a polynomial of degree at most one in each $x_i^2$. It vanishes when any $x_i=0$, by continuity and the support of $q$. It must therefore be a multiple of $\prod_i x_i^2$. In the open positive orthant the average is $2^{-d}q$, since only one reflected point contributes. Support and continuity now determine $q$ everywhere, and its integral fixes the constant in (4). This proves uniqueness even among coupled complex tests.

### Application to primes

Using the cutoff of Section 4, take $W_0(t)=\phi(8t-1)\phi(7-8t)$. This gives $0\le W_0\le1$, support in $(0,1)$ and $\int W_0\ge1/2$ since it equals one on $[1/4,3/4]$. Put

$$
 W(t)=W_0((t-1)X/H),\qquad
 Z_\sigma=\sum_p'1_U(g_p)q_\sigma(\boldsymbol\theta(p))\log p\,W(p/X).
$$

Then $0\le Z_\sigma\le8^d S_\sigma(U)$. The main term in (6) after expansion is $m=\alpha H\int W_0\ge\alpha H/2$. For the error normalize $k|c_k|$ from (16) to a probability distribution by dividing by $B/8$. For independent $k_i$ with this law and $M=\sum_i(k_i-1)$, Jensen's inequality gives

$$
 \mathbb E\log(2+M)
 \le 2\log\mathbb E\sqrt{2+M}
 \le 2\log\left(\sqrt2+d\,\mathbb E\sqrt{k_1}\right)
 \ll\log(d+2).
 \tag{19}
$$

The expectation of $\sqrt{k_1}$ is an absolute finite constant by (16). Reflections preserve the absolute coefficients, so the sum of rank weights for $q_\sigma$ is exactly $B^d$. Thus the expansions converge absolutely in the error estimate, and (6) gives $|Z_\sigma-m|\ll A B^d\sqrt X\,\mathcal L_s$. The implied constant is absolute, with no further dependence on $d$. This proves (5). $\square$

## 6. Consequences for sign patterns

### Missing words and parity conditions

Let $b_0=4$ and $b_1=256/(15\pi)$. By (16) and (17) these are the parts of $\|8f\|_{\mathcal A_1}$ from odd and even ranks respectively. For $J\subseteq\{1,\ldots,d\}$ let $\sigma_J=\prod_{i\in J}\sigma_i$. These characters form an orthonormal basis on the sign group with its uniform probability measure. Write

$$
 Z_\sigma-m=\sum_J e_J\sigma_J .
$$

Reflection shows that $e_J$ uses exactly the tuples with $k_i$ even for $i\in J$ and odd otherwise, with the main term subtracted for $J=\varnothing$. Apply (6) as before. Conditioning the law in (19) on either parity still gives a bounded square-root moment, so the same argument for independent variables with the prescribed parities gives

$$
 |e_J|\ll A\sqrt X\,\mathcal L_s\, b_0^{d-|J|}b_1^{|J|}.
$$

If a word is missing, then $Z_\sigma=0$. By Parseval and $m\ge\alpha H/2$ the fraction missing satisfies

$$
 \frac{\#\{\sigma\mid S_\sigma(U)=0\}}{2^d}
 \ll \left(F\,\frac{\sqrt X}{H}\mathcal L_s\right)^2
                    (b_0^2+b_1^2)^d.
 \tag{20}
$$

In particular for fixed $\epsilon>0$, $H=X$ and $F\mathcal L_s=X^{o(1)}$, the fraction tends to zero for $d\le(1/\log(b_0^2+b_1^2)-\epsilon)\log X$, with $1/\log(b_0^2+b_1^2)=0.2619189\ldots$.

More generally, for a subgroup $V$ of the sign group let $V^\perp=\{J\mid \sigma_J=1\text{ on }V\}$. Averaging over any coset kills all characters outside $V^\perp$. Hence every coset contains a realized word if

$$
 \frac{\alpha H}{2}>C_3 A\sqrt X\,\mathcal L_s
              \sum_{J\in V^\perp} b_0^{d-|J|}b_1^{|J|}
$$

for an absolute $C_3$. Both conclusions use only individual moment bounds. All $d$ coordinates must have nonzero trace even if the coset leaves some signs free. Removing those coordinates from the test would allow primes with trace zero there.

### Families of quadratic twists

Retain the $d$ base curves of Section 1, and assume the arithmetic hypotheses. For each $i$ let $\eta_{ij}$, $1\le j\le n_i$, $n_i\ge1$, be a finite list of quadratic characters, allowing repetitions and the trivial character. Take $K$ to be the compositum of their fields. In this subsection there is no further finite condition. Keep the admissibility convention for $K$ and the base curves. A twist by an unramified character at a good prime is good there by the Néron–Ogg–Shafarevich criterion, and the twist identity on Tate modules gives

$$
 a_p(E_i^{\eta_{ij}})=\eta_{ij}(g_p)a_p(E_i).
$$

Let $r$ be the dimension over $\mathbb F_2$ of the span of $\xi_{ij}=\eta_{ij}\eta_{i1}$ for $j>1$ in $\widehat G$. A strict sign array $(\sigma_{ij})$ is realized at an admissible prime if and only if every multiplicative relation among the $\xi_{ij}$ also holds among the $\sigma_{ij}\sigma_{i1}$. There are $2^{d+r}$ such arrays. Each compatible array has main-term density $2^{-d-r}$ and obeys (1) with $P=2^{-d}$, $Q=(4/\pi)^d$, $\alpha=2^{-r}$ and $F=2^r$. Its least admissible prime satisfies

$$
 p\ll 4^r B^{2d}
          (1+\log N+2\log r_K+\log(d+2))^2.
 \tag{21}
$$

For $H=X$ and $\mathcal L_s=X^{o(1)}$, all compatible arrays occur in $(X,2X]$ if $r\log 2+d\log B\le(1/2-\epsilon)\log X$ for fixed $\epsilon>0$ and sufficiently large $X$.

*Proof.* The required ratios of signs impose $\xi_{ij}(g)=\sigma_{ij}\sigma_{i1}$ for $j>1$. These equations imply the relation condition. Conversely, the condition defines a linear functional on the span of the ratios, identifying $\{\pm1\}$ with $\mathbb F_2$. Extend it to $\widehat G$. Since $G$ is elementary abelian of exponent dividing two, finite duality gives a solution, and all solutions form a coset $U$ of index $2^r$. The indicator has $2^r$ nonzero Fourier coefficients of modulus $2^{-r}$, indexed by the characters trivial on the underlying subgroup. Hence $A=1$. The $2^r$ ratio assignments and $2^d$ free first signs determine the candidate arrays.

Change angles by $\cos\theta_i'=\eta_{i1}(g)\cos\theta_i$. In (6) this replaces $\tau$ by $\tau\otimes\prod_i\eta_{i1}^{k_i-1}$, by reflection. The degree and the uniform bound are unchanged. For $\mathbf k=\mathbf 1$ the change is trivial, so the main term is also unchanged for every tuple. The proofs of (1) and (5) apply to the new angles with the coset condition and the $d$ first signs. This gives the density and (21), proving sufficiency and the count of realizable arrays. $\square$

There is also an exact norm statement for each compatible array. On $[0,\pi]^d\times G$ use the product probability measure and the norm

$$
 \left\|\sum_{\mathbf k,\chi} c_{\mathbf k,\chi}U_{\mathbf k}\chi\right\|
      =\sum_{\mathbf k,\chi}|c_{\mathbf k,\chi}|\prod_i k_i,
      \qquad \chi\in\widehat G.
$$

Support means vanishing outside the closure of the region satisfying the strict array. The angle change permutes the basis preserving the weights and the integral. In the changed coordinates the closure is $O_\sigma\times U$ for the first-sign word $\sigma$. Every slice at a fixed $g$ has angular norm bounded by the joint norm, since $|\chi(g)|=1$. An integral-one test supported there has a slice with absolute integral at least $2^r$ by averaging over $U$. By (18) the joint norm is at least $2^r B^d$. Equality holds for $2^r1_U q_\sigma$ in the changed coordinates, since $A=1$.

## 7. What Lean checks

Run `lake build JointSatoTate` in this repository. The [Lean file](JointSatoTate.lean) imports only `Init`. It works with functions on an arbitrary sample space and two positive additive functionals. There is no independence assumption on the observed coordinates.

| Argument in Section 4 | Declarations in `JointSatoTate` | What is checked |
|---|---|---|
| One-coordinate bounds | `Cutoff.ofApproximants_good`, `Cutoff.good`, `Good.pull` | Construct the pointwise inequalities in (10) from profiles with the required bounds and monotonicity, including arbitrary indicator values in the unit interval at the endpoints. |
| Truncation | `lower_step`, `extra_step`, `sandwich` | The two recurrences in (14) give lower and upper bounds, including the empty tail and zero budget. |
| Counting | `B_sum`, `prefix_le`, `charge_lower`, `charge_extra`, `lower_fits`, `extra_fits` | Count the terms by angular level and bound the time level by twice the unused angular budget. |
| Summation | `budget_mass`, `budget_time`, `Integral.bracket`, `transfer`, `timed` | Sum the geometric bounds and transfer the pointwise inequalities to both functionals as in (15). |
| Relative error | `sharp_relative` | Given positive model mass $D$ and estimates on each individual product, deduce the form of (1) with an explicit exponential dependence on the dimension. |

For the last line, the hypotheses at angular level $n$ and time level $j$ bound the model mass by $C^dD2^{-n-j}$ and the absolute error by $C^dDe2^n(\ell+n+j)$. The conclusion bounds the relative error by

$$
(18C)^d B_d(L)\big(2^{-L}+2^L e(\ell+L)\big).
$$

In the application $D=\alpha PH$, $e=FQ\sqrt X/H$ and $\ell=\mathcal L$. The file also proves a version without a time coordinate. `Budget.B_exponential` proves $B_d(L)\le [4(k+1)]^d$ whenever $L\le kd$. For Corollary 2, `Budget.choose_level` and `Budget.hit` give a choice of $k$ and prove positivity from a single estimate at $L=kd$ and a size condition on $\sqrt X$.

### Strict signs

The following statements use finite sums over an ordered field. In `Sign` the parameter $p$ stands for $\pi$. The inequalities require only $p>3$.

| Argument | Declarations | What is checked |
|---|---|---|
| Dual bound in (18) | `Sign.dual_bound`, `Sign.tensor_alignment`, `Sign.finite_dual` | The displayed dual values are bounded by the ranks. They attain the bound against the specified signed coefficients, including reflected products. The dual inequality holds for arbitrary finite coefficient arrays. |
| Norm in (17) | `Sign.norm_identity`, `Sign.norm_gap` | For the coefficients in (16) normalized by a factor of eight, the rank-weighted absolute sum through rank $2N+3$ differs from $4+256/(15p)$ by an explicit positive remainder of at most $16/(2N+1)$. |
| All signs and missing words | `Walsh.inversion`, `Walsh.parseval`, `Walsh.Smoothed.all_hit`, `Walsh.Smoothed.missing_bound` | Invert the finite transform and prove Parseval. From the parity estimates and support inequality, deduce positivity under the strict threshold and the mean-square bound behind (20). |
| Prescribed parities | `Walsh.Smoothed.coset_hit` | Average over a parametrized subgroup. Only characters in its annihilator contribute to the error on a coset. |

Here `Walsh.Smoothed` takes a lower bound $m$ on the main term, an error bound $e b_0^{d-|J|}b_1^{|J|}$ on each parity coefficient, and domination of the resulting smoothed sum by $8^d$ times the sharp count. Thus $e B^d<m$ suffices for all words. These inputs come from the written argument in Sections 5 and 6.

The analytic estimates for individual products, the explicit formula, the evaluation of the integrals defining the coefficients and dual, the infinite series and uniqueness argument, and the arithmetic applications remain written proofs. This module imports no upstream code.
