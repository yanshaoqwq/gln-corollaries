# Joint Sato–Tate in logarithmic dimension

**Abstract.** Under hypotheses on automorphic lifts, their completed $L$-functions and qualitative Sato–Tate equidistribution, we estimate relative errors for primes in sharp products of angular intervals. The estimates allow short prime intervals and a conjugacy condition in a finite Galois group. A positive approximation with a common bound on the sum of resolution levels gives relative error $O(X^{-1/4}(\log X)^{d-1/2})$ for fixed data on $(X,2X]$. For strict signs a power saving persists for $d\le(\log X)/40$ under mild growth conditions. We also prove that a test of integral one supported on a sign orthant has minimum central Fourier algebra norm $(4+256/(15\pi))^d$, with a unique minimizer. This gives a separate quantitative bound for hitting every word.

The arithmetic assertions are conditional on the inputs specified in [Section 2](#2-arithmetic-hypotheses). We use the indicated statements of [`constantterm/gln` at `9924a353b78b2920c20fdf585ae0e302d6206451`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean) as hypotheses throughout. The approximation and norm minimization arguments are independent of those hypotheses.

There are two different dimension bounds. The first controls **relative error** for sharp boxes and pays for approximating their boundaries. The second guarantees **occurrence** of every strict sign word. Its explicit exponent comes from a single supported test. In both arguments the same prime estimate is uniform in the rank and the number of factors, with the dependence shown in (6).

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

In particular the bound holds simultaneously for all the boxes, including endpoints that coincide with observed angles. The proof gives a more precise version. For one effective absolute $K_0$ the left side of (1) is at most

$$
 K_0(d+16)^2 B_d(L)
 \left(2^{4d-L}
      +2^{12d+L}FQ\frac{\sqrt X}{H}(\mathcal L+L)\right).
 \tag{1a}
$$

Only one angular factor will need a logarithmically weighted Fourier estimate. This permits a smaller exponential cost on all the other factors.

**Corollary 1 (dimension and scale).** Suppose for a fixed $\eta>0$ that

$$
 FQ\mathcal L\,\frac{\sqrt X}{H}\le X^{-\eta}.
 \tag{2}
$$

For $d=o(\log X)$ both relative errors are at most $X^{-\eta/2+o(1)}$. They are $O_\eta(X^{-\eta/4})$ for $d\le c_\eta\log X$, with some $c_\eta>0$ depending only on $\eta$. In particular, when $H=X$ and $F\mathcal L=X^{o(1)}$, every strict sign word has relative error $O(X^{-\delta_0})$ for $d\le c\log X$ with, for example, $c=1/40$ and $\delta_0=1/64$.

*Proof.* Take $L=\lfloor(\eta/2)\log_2 X\rfloor$. The parentheses in (1) are $O_\eta(X^{-\eta/2}(1+\log X))$. Since

$$
 B_d(L)\le\binom{L+d}{d}\le [e(1+L/d)]^d,
$$

the logarithm of the prefactor divided by $\log X$ is bounded by $t\log(Ce(1+\eta/(2t\log 2)))$ for $t=d/\log X$. Choose $c_\eta$ so that this bound is at most $\eta/8$ for $0<t\le c_\eta$, which is possible since it tends to zero with $t$. The factor $1+\log X$ is $O_\eta(X^{\eta/8})$.

For signs take $[0,\pi/2)$ or $(\pi/2,\pi]$ in every coordinate. Then $P=2^{-d}$ and $Q=(4/\pi)^d$, so (2) holds with $\eta=1/4$ for large $X$ if $c\log(4/\pi)<1/4$. Taking also $c\le c_{1/4}$ gives $\delta_0=1/16$ for this unspecified small $c$. We verify the explicit pair below. This order of growth in $d$ is sharp up to the constant. Each prime realizes at most one strict word, so $2^d\le\pi(2X)$ is necessary for all to occur.

For a more precise way of using (1a), put $t=d/\log X$, $u=L/\log X$ and

$$
 \mathcal H(t,u)=(t+u)\log(t+u)-t\log t-u\log u
 \qquad (0\log 0=0).
$$

For bounded $t,u$, if the left side of (2) is at most $X^{-\eta+o(1)}$, the relative errors are bounded by

$$
 X^{\,\mathcal H(t,u)+
      \max\{(4t-u)\log 2,\,(12t+u)\log 2-\eta\}+o(1)} .
$$

Indeed $B_d(L)\le\binom{L+d}{d}\le X^{\mathcal H(t,u)}$ by the binomial theorem with probabilities $d/(L+d)$ and $L/(L+d)$. Also $(\mathcal L+L)/\mathcal L\le1+L$. For strict signs with $H=X$ and $F\mathcal L=X^{o(1)}$ use $\eta=1/2-t\log(4/\pi)$ in this calculation. Take $u_0=1/(4\log 2)-1/10$ and $L=\lfloor u_0\log X\rfloor$. For $t\le1/40$, monotonicity in both arguments gives $\mathcal H(t,u)\le\mathcal H(1/40,u_0)\le(1+\log(1+40u_0))/40$. In the maximum, rounding $L$ changes the exponent by $O(1/\log X)$, which is absorbed in $o(1)$. With $u_0$ in place of $u$ the exponent before $o(1)$ is at most

$$
 -\tfrac14+
 \frac{1+\log(1+40u_0)+8\log 2+\log(4/\pi)}{40}
 <-0.018 .
$$

This proves the stated saving of $1/64$. The exponential losses in (1a) were included before taking this limit. $\square$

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

In fact the estimate for the supported test works whenever $F B^d\mathcal L_s\sqrt X/H$ tends to zero. For the displayed bound on $d$ with $H=X$, this quantity is at most $X^{-\epsilon\log B+o(1)}$. This is a bound relative to the smoothed main term. The lower bound (5) alone does not give an asymptotic for the sharp count.

### Context

For the character expansion and explicit formula in effective Sato–Tate estimates, see Murty's work on the Lang–Trotter conjecture and Rouse and Thorner, *The explicit Sato–Tate conjecture and densities pertaining to Lehmer-type questions*. Thorner, *Effective forms of the Sato–Tate conjecture*, also treats joint distribution for two modular forms. The finite character sum $A$ is the Littlewood complexity used in effective Chebotarev estimates by Bellaïche.

The first prime with opposite signs for two curves is a central example in Bucur and Kedlaya, *An application of the effective Sato–Tate conjecture*. Further comparisons for least primes and effective equidistribution are Chen, Park and Swaminathan, *Elliptic curve variants of the least quadratic nonresidue problem and Linnik's theorem*, and Bucur, Fité and Kedlaya, *Effective versions of the Sato–Tate conjecture*. Here the dependence on the number of curves and on each target interval is essential.

A useful benchmark comes from resolving each of $d$ fixed interior intervals separately to scale $1/T$. With relative boundary error $O(1/T)$ per coordinate and character cost $O(T)$ per coordinate, an equal-resolution product estimate gives terms of size $O_d(1/T+T^d/\sqrt X)$ up to logarithms. They balance at $T=X^{1/(2d+2)}$. The total-level truncation below is akin to Smolyak's sparse grids. Positivity controls the part discarded at the first coordinate where the level bound is reached, even for measures charging the boundary. For related work on fixed-dimensional recovery from noisy angular moments, see Byoungwoo Lee's [*Location-Sensitive Sato–Tate Localization*](https://doi.org/10.5281/zenodo.24733411). We focus on the dependence on $d$ as it grows, the joint arithmetic estimates and the exact norm problem for supported sign tests. See also the [literature comparison](RELATED.md#joint-satotate-estimates).

## 2. Arithmetic hypotheses

We state the hypotheses in ordinary mathematical language. All declaration links below refer to the same pinned `Challenge.lean`. Only the specified clauses of [`Results.words`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37621-L37625) and [`Results.riemann_hypothesis_automorphic_and_sato_tate`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37664-L37670) are assumed from that package. We separate the clauses used from classical facts, and describe the transport of the elliptic input below. In Sections 4–6 the only estimate about primes used in the proofs is (6).

**H1. Models and parameters.** Use the existence of local Langlands data in [`LocalCorrespondence.LLC`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8289-L8291), the [model dictionary](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23653-L23654) and [`Field.Choices`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L24303-L24304) from `Results.words`. Fix such data. In particular [`OneRepresentation` and `Forms`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23571-L23597) identify a unitary cuspidal representation with a singleton [unitary isobaric list](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L6018-L6030) of the same rank. [`FamPar`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9098-L9102) specifies how a family satisfying the local correspondence for the cuspidal representation matches the list, at finite and infinite places. For the de Rham condition use the [comparison of definitions](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9593-L9604) in `Results.words`.

More precisely, choose $(a,\varepsilon,\mathrm{rec})$ from `LLC`. `Results.words` provides `Forms` for these data and any [number field model](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8929-L8930). Use `Choices` with the abstract field $\mathbb Q$ to take a model $k$ inside $\overline{\mathbb Q}$ with an isomorphism to $\mathbb Q$. This is the rational subfield. We also have a field isomorphism from $\overline{\mathbb Q}_\ell$ to $\mathbb C$ when needed. The dictionary concerns both representations and parameter families. Given a rank-two cuspidal `Rep`, `Forms.bijection` supplies the corresponding `Cusp`, and `Forms.cuspidal` supplies `OneRepresentation`. Its `parameters` field is an equivalence between [`Rep.Rec`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8795-L8813) for a family and `Has` for the singleton. We will exhibit such a family. No elliptic curve is part of this dictionary.

**H2. Lifts.** Use [`GrandRiemannLifts`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22075-L22079) and the Euler factor identification in [`Lift.GrandRiemann`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22006-L22015), both in `MainClauses.ArithmeticGeometry`. We need just the case of unitary isobaric inputs over $\mathbb Q$, with every input field equal to the base field. Each [embedding set](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9974-L9983) is a singleton, so the permutation action is trivial. For inputs of ranks $n_i$ the homomorphism allowed in the hypothesis is any continuous

$$
 r\colon \left(\prod_i\mathrm U(n_i)\right)\times
 \operatorname{Gal}(\overline{\mathbb Q}/\mathbb Q)\longrightarrow\mathrm U(D).
$$

There exist [local parameter maps](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L21938-L21962) with the prescribed traces. Composing with $r$ gives [constituent lists](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L21964-L21976) described by [`IsArtinFactor`, `IsSum` and `IsRealWeilSum`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L21920-L21930). A unitary isobaric list $Y$ of rank $D$ has the resulting finite and infinite parameters and satisfies `Riemann` with $x=0$ and the multiset $T=\operatorname{poles}(Y)$. The inverse local factors of $Y$ are given by [`euler`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9838) on the Artin lists. Indeed, for a single choice of the parameter maps, both lift clauses characterize the full list by the same equivalence `ListsConstituents`. Substituting the list from one clause in both equivalences proves equality of the lists. We take $Y$ and its analytic properties from `GrandRiemannLifts` alone.

Here the continuity condition is on the displayed product by [the definition of the action](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9974-L9983). Each Galois coordinate used below factors through a finite quotient. We use no assertion that the two clauses choose the same completion, conductor, or isobaric representation.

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

To read the normalization, at $x=0$ the `HasProd` in `IsEntireCompletedLFunction` gives the Euler product over the finite places, with value $\Xi_Y(s)G_Y(s)^{-1}/P_T(s)$. For our factors it is absolutely convergent on $\Re s>1$ and the denominators there are nonzero. The conductor power in the functional equation comes from `Riemann.conductor`. The discriminant in `IsConductor` belongs to the base field, here of discriminant one. `Riemann.equation` supplies the completion for the dual with the polynomial for $-T$ directly. We need no separate assertion about recognition of norm powers.

**H4. Qualitative distribution.** Use the first implication of [`Field.SatoTate`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L24297-L24301) for a [geometric representation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23677-L23681) over $\mathbb Q$, meaning continuous, finitely ramified and [de Rham](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L2775-L2781). Fix a prime $\ell$ and an embedding $\overline{\mathbb Q}_\ell\hookrightarrow\mathbb C$. Form the Zariski closure of the representation together with the cyclotomic character, and take the fiber at cyclotomic coordinate one, as in [`algebraicGroup`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L6594-L6605). For a maximal compact subgroup of this fiber, [`Law.equidistributed` and `Represents`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L6607-L6619) give a [natural prime mean equal to probability Haar integral](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L6580-L6592) for every continuous class function. Away from $\ell$ and ramification, the class is specified up to conjugacy in the fiber by the [unitary part](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L6572-L6573) of geometric Frobenius. This acts on each generalized eigenspace by the eigenvalue divided by its complex modulus. No rate is assumed.

The [maximality](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L6569-L6570) here is by inclusion. `Law.equidistributed` applies to every such compact. The implication about geometric representations does not require purity, which is important for a direct sum of weights zero and one.

**Classical inputs.** Separately we use the following standard results, recording the normalizations needed here.

- Use the modularity theorem over $\mathbb Q$ in its weight-two newform version, the classical theory of the associated adelic cusp representation and its local components, and the Hasse bound. For $E$ the central character is trivial and the level is $N(E)$. At good $p$ the unitary parameters are $e^{\pm i\theta(p)}$. At the real place the component is discrete series of lowest absolute weight two. In unitary normalization the classical completion has factor $\Gamma_{\mathbb C}(s+1/2)$ at infinity and conductor $N(E)$. Its functional equation reflects $s$ about $1/2$. Its finite inverse factors have roots in the convention $1-\beta p^{-s}$ with $|\beta|\le1$, including the multiplicative value $\pm p^{-1/2}$ and the empty additive factor. These are standard consequences of modularity and newform theory, with $s$ on the unitary side corresponding to $s+1/2$ for the elliptic curve. We will recover the conductor of the rank-two input used for lifting by comparison of functional equations.

- Use ordinary local ramification theory, upper numbering and the conductor-discriminant formula. For the elliptic conductor $v_p(N(E))\le8$ at $2$, $\le5$ at $3$ and $\le2$ for $p\ge5$. A prime divides the conductor exactly at bad reduction.

- We use smooth proper de Rham comparison, descent of the de Rham property under finite extension, Serre's open image theorem for non-CM elliptic curves, and Faltings' identification of homomorphisms up to isogeny with Galois-equivariant maps of rational Tate modules over number fields. Section 6 also uses the Néron–Ogg–Shafarevich criterion and the Tate module description of quadratic twisting.
- The analytic background consists of the prime number theorem, the Chebyshev bound, Hadamard factorization, Stirling's formula and ordinary Fourier and Mellin inversion. The quantitative estimate for mixed moments is derived below.

### The elliptic input to H1 and H2

We explain which local identifications are necessary. This also gives a route that does not require identifying the full ramified elliptic parameter with a parameter in a particular model of local Langlands.

Take the smooth finite adelic and archimedean compact-finite vectors in the unitary cuspidal realization attached to $E$. This gives [`Rep` with zero lower submodule](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8631-L8659). Indeed these classical cusp forms have the [smoothness, invariance, central finiteness, growth and cuspidality](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8611-L8629) required there. Irreducibility is for the finite adelic action and the Lie algebra and compact group at infinity. The central action is trivial. In the restricted tensor product one fixes vectors outside any chosen place to realize its component. Thus each finite irreducible component satisfies `Loc`. Define the finite family by applying $\mathrm{rec}$ to these components, so `RecFin` holds by construction.

At the real place take the usual two-dimensional parameter on the [real Weil group](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8720-L8721). The two characters on $\mathbb C^\times$ are $z/|z|$ and its inverse. The quaternionic element $\mathbf j$ exchanges their basis vectors with $\mathbf j e_1=e_2$, $\mathbf j e_2=-e_1$. In [`IsRealParameterOf`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8747-L8766) take ordered weights $(1,-1)$, radial exponents $(0,0)$ and parities $(0,0)$. The inducing powers are $1/2,-1/2$ before the normalized induction factor. The discrete series condition removes rotation modes $|m|\le1$. In the classical compact picture the even modes $|m|\ge2$ in this principal series give exactly the weight-two discrete series module for $\mathrm{GL}_2(\mathbb R)$, with both signs of the weight. Equivalently the two lowest absolute weight vectors generate the two tails under the Lie algebra, and reflection interchanges them. Its realization in the cusp representation gives `Receives`. A linear map on the specified subspace can be extended linearly to the ambient function space since the equivariance is required only on that subspace. This proves `RecAt` for the unique real place. There is no completion isomorphism to $\mathbb C$ there.

Now apply H1. The [real trace comparison](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9014-L9025) gives the stated character in the list since [`complexQuasiCharacter`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8734) and [`chC`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L796) both mean $(z/|z|)^l |z|^{2u}$. At a real embedding [`pE`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L6087) uses [restriction to complex units](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1768-L1771). At a finite place [`FinPar`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8919-L8925) is quantified over the matching local models. `Forms.places` supplies one. Its [transport](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8321-L8346) identifies the Weil groups, respects degree and residue cardinality, and keeps the nilpotent operator. In particular it identifies inertia as the kernel of degree. We use the place chosen by [`ptV`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1513-L1524). Constructing `ptP` back from its prime gives the same data since the contracted prime is the given place. Thus we need no identification of the chosen $\mathrm{rec}$ with the separately defined [`rec'`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1597-L1604) on arbitrary representations. It is `OneRepresentation.parameters` that compares our family's parameters with the singleton list.

At a good prime the local representation is the irreducible normalized principal series of the two unitary unramified characters with values $e^{\pm i\theta(p)}$ on a uniformizer. In [`Ind`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8167-L8175) with two blocks of size one, the extra powers for zero twisting are $1/2,-1/2$. The [`cc` and `lang` clauses](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8244-L8257) apply. In rank one the Weil character is the inducing character composed with $a$, with zero nilpotent operator. It satisfies [`IsEssentiallyDiscreteParameter`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8088-L8092) at zero by taking block index zero. Thus `lang` gives their direct sum. By [`IsArt`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8124-L8126) the image of an element of degree $-1$ has absolute value $p^{-1}$, so the two eigenvalues at geometric Frobenius are the required ones. At **every** finite prime `cc` in rank two gives determinant one, in particular on inertia. For the argument below these facts suffice at the input. The trace formula at a bad place drops real norm powers, and we check precisely what survives in Section 3.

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

Here is a refinement and one explicit choice of constants. Call a coordinate active if $m_i>0$ and set

$$
 \begin{aligned}
 N_+&=\operatorname{rad}\Big(\prod_{i\ \mathrm{active}}N(E_i)\Big),\\
 \mathcal B_W&=\sum_{\substack{p\ \mathrm{inadmissible}\\p/X\in\operatorname{supp} W}}\log p,\\
 \Lambda_h&=1+\log N_++2\log r_K+\log(2+M)+\log(1/h),\\
 K_6(C_0)&=2^{38}(1+C_0)^2 .
 \end{aligned}
$$

The empty product is one. The left side of (6) is at most

$$
 D\left(2^{36}(1+C_0)^2\sqrt X\,\Lambda_h+C_0\mathcal B_W\right).
 \tag{6a}
$$

In (6) we can consequently use $K_6(C_0)$ as the implied constant. In particular, when every $k_i=1$ there is no elliptic conductor in $\Lambda_h$. The sum $\mathcal B_W$ still ranges over the bad primes of **all** the curves as well as the primes ramifying in $K$.

### Local factors

Apply H1 and H2 to the elliptic inputs and the map

$$
 ((h_i),g)\longmapsto
 \left(\bigotimes_i\operatorname{Sym}^{m_i}h_i\right)
                    \otimes\tau(g|_K).
$$

Use invariant Hermitian forms on the symmetric powers and on $\tau$. This is a continuous homomorphism on the full product $\mathrm U(2)^d\times\operatorname{Gal}(\overline{\mathbb Q}/\mathbb Q)$.

Write $P$ temporarily for the chosen prime above $p$. In [the local definitions](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1018-L1019) an arithmetic Frobenius acts by $p$th powering on the residue field. [`WW`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1121-L1133) is the subgroup generated by these lifts. They form a coset of inertia, so `WW` contains inertia and has infinite cyclic quotient. This is algebraic subgroup generation. The [residue cardinality](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1103) is $p$, and `IsDeg` measures the power of the arithmetic residue automorphism, unique since the residue field upstairs is $\overline{\mathbb F}_p$. In particular `Phi` is geometric of degree $-1$ and `nrm` at degree $a$ and exponent $u$ is $p^{au}$. For the chosen representatives the predicates themselves are supplied by the degree and Frobenius clauses of [`LocalConstantsAreDeligne`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L19589-L19593) in `Results.words`.

At a finite place take the identity embedding representative in `IsFin`. The [input character](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9915-L9924) is the character on the Weil group times the auxiliary $\mathrm{SU}(2)$, with [symmetric power](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L2622-L2623) of degree $j$ for a monodromy block of length $j+1$. The input character uses only the bounded part of each Weil constituent. Every real exponent of the output in `IsSum` is zero. First the trace identity in `IsFin` identifies each left projection with its bounded input representation. Then `IsSum` identifies the bounded parameter of $Y$ with the displayed tensor construction. Indeed all these representations are unitarizable, and one may compare characters on the compact closure of their joint image. This comparison retains the auxiliary $\mathrm{SU}(2)$ action.

We detail the passage to inertia used in the conductor calculation. For a Frobenius-semisimple realization $(V,\rho,N_{\rm mon})$ in [the given convention](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1191-L1208) put $K_j=\ker N_{\rm mon}\cap\operatorname{im}N_{\rm mon}^j$. By [`prim` and `par`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1225-L1241), the terms of index $j$ describe $K_j/K_{j+1}$ with the following rule. The exponent recorded in `par` is the exponent in `dec` of the primitive character **minus** $j/2$. Thus if the recorded exponent is zero, the primitive Weil character has twist $\mathrm{nrm}^{j/2}$, giving $p^{-j/2}$ at `Phi`. All these twists are trivial on inertia.

For clarity, the [character decomposition](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1178-L1182) into bounded irreducibles times real norm powers exists here. [Smoothness](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1140-L1158) makes the inertia image finite. A positive power of Frobenius centralizes the finite inertia image and acts semisimply. On each of its eigenspaces one can remove a real norm power making the scalar eigenvalue have modulus one. The resulting Weil image has compact closure, since it is contained in finitely many translates of a scalar circle. Complete reducibility there gives the decomposition, also on each primitive quotient. The characters extend by zero outside the Weil group, as required in the definition of the decomposition. Distinct irreducible characters are linearly independent, and the real exponent of a bounded irreducible times a norm power is determined by the modulus of its determinant at Frobenius. Thus the character decomposition gives the same bounded pieces for isomorphic parameters.

To recover the inertia character of the full space, observe that $N_{\rm mon}^j$ induces an inertia-equivariant isomorphism

$$
 \ker N_{\rm mon}^{j+1}/\ker N_{\rm mon}^j\simeq K_j .
$$

Indeed inertia commutes with $N_{\rm mon}$ and the image of this map is exactly $K_j$. Thus in the inertia character of $V$ the character of $K_j/K_{j+1}$ occurs with weight $j+1$, as in the auxiliary $\mathrm{SU}(2)$ description at its identity. Also $K_0=\ker N_{\rm mon}$ and $K_1=0$ if all indices are zero. In particular the trace comparison determines the inertia dimensions needed below.

The bounded input at an elliptic place has determinant one on inertia by `cc` and this calculation. The same calculation applied to a realization supplied by H3 identifies its entire inertia character with that of the bounded lift at auxiliary identity. It also detects the absence of monodromy. If the auxiliary action is trivial, evaluation at Weil identity and orthogonality on $\mathrm{SU}(2)$ force every index $j$ to be zero, so $N_{\rm mon}=0$ by nilpotence. Conversely if $N_{\rm mon}=0$, the primitive pieces involve only $j=0$.

In `IsArtinFactor` each pair $(z,j)$ has $|z|=1$ and contributes $j+1$ to the dimension of the inertia invariants by evaluation at the identity. The subspace in `invariants` is stable since inertia is normal in the Weil group and the auxiliary factor commutes with it. Thus `trOn` here really is the restricted trace. The pair contributes the inverse polynomial factor $1-zp^{-j/2}p^{-s}$. Hence at every prime

$$
 L_{Y,p}(s)^{-1}=\prod_{a=1}^{D_p}(1-\beta_{p,a}p^{-s}),
 \qquad D_p\le D,\qquad |\beta_{p,a}|\le1.
$$

At a good elliptic prime the two unramified parameters of Section 2 have $j=0$ and real exponents zero. At an admissible prime both inertia and the auxiliary $\mathrm{SU}(2)$ act trivially. Thus $D_p=D$ and all $j=0$ by character orthogonality. The [arithmetic Frobenius](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1018-L1019) has [degree one](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1121-L1133), so $z^{-\deg}$ at its inverse is $z$. This agrees with [`IsFrobenius`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L6590-L6592) in H4. Consequently $\sum_a\beta_{p,a}=b_p$.

At infinity `IsInf` and `IsReal` give the [two parts of the real Weil character](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9926-L9933). The finite representation contributes only the action of complex conjugation. On $\mathbb C^\times$ the circle weights of the tensor have absolute value at most $M$, and the radial character is trivial. The [restriction to $\mathbb C^\times$](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L825-L828) in `IsRealWeilSum` therefore has no radial twists, by linear independence of characters. More explicitly each real constituent restricts with exponent $a+it$ in $|z|^{2(a+it)}$. `IsComplexWeilSum` forces $a=0$, and independence on the positive real axis forces $t=0$. Evaluation at one counts the dimensions with multiplicity. By the [real local factors](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L394-L400), weight zero contributes parity shifts $0$ or $1$, and a pair of weights $\pm n$, $n>0$, contributes $\Gamma_{\mathbb C}(s+n/2)$. Using $\Gamma_{\mathbb C}(s)=2(2\pi)^{-s}\Gamma(s)$, $\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)$ and $\Gamma_{\mathbb C}(s)=\Gamma_{\mathbb R}(s)\Gamma_{\mathbb R}(s+1)$ gives

$$
 G_Y(s)=\prod_{a=1}^D\Gamma_{\mathbb R}(s+\lambda_a),
 \qquad 0\le\lambda_a\le 1+M/2.
$$

In particular the [dual parameter operation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L330-L344) gives conjugate local factors, with conjugation also applied to the argument. For finite places this follows from [`locOf`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1458-L1470), since bounded Weil representations are unitarizable and duality preserves $j$. The real shifts are unchanged.

### A rank-two check at all primes

Apply H2 and H3 also with one elliptic input and the projection to its $\mathrm U(2)$, ignoring the Galois factor. Write $Y_E$ for this rank-two output. The preceding local arguments apply without any conductor estimate or pole identification. In particular its bounded local character at every finite place is exactly the input character used in the mixed tensor. Its finite factors agree with the classical ones at the good primes, and its infinite factor is $\Gamma_{\mathbb C}(s+1/2)$.

We claim $C_{Y_E}=N(E)$. For this step alone write $\Lambda_E$ for the classical unitary completion without a conductor power. Divide the equation of H3 by the polar polynomial. Indeed $P_{-T}(1-s)=P_T(s)$ for **any** $T$. The dual completion is $\overline{\Xi_{Y_E}(\bar s)}$ by the local dual identities and analytic continuation. Consequently the quotient

$$
 R_E(s)=\frac{\Xi_{Y_E}(s)}{P_T(s)\Lambda_E(s)}
$$

satisfies the meromorphic identity

$$
 R_E(s)=\omega_E'
       \left(\frac{C_{Y_E}}{N(E)}\right)^{1/2-s}
       \overline{R_E(1-\bar s)},\qquad |\omega_E'|=1 .
$$

On $\Re s>1$ it is a finite product of rational functions of $p^{-s}$, each of value one at the variable zero, from the bad primes. This identity continues meromorphically. Every nonzero root or pole of a local rational function has modulus at least one, by the root bounds for both sets of factors. Hence the quotient has no zero or pole on $\Re s>0$. Reflection now rules them out everywhere. If a reduced local factor were nonconstant, a nonzero root or pole would give a vertical progression of zeros or poles with spacing $2\pi/\log p$. Any progression for a different prime could meet it at most once since the logarithms have irrational ratio. Finitely many such progressions cannot cancel it. Thus $R_E=1$ and the identity proves the claim. Unique factorization and H3 give

$$
 a_p(Y_E)=v_p(N(E))\qquad\text{at every }p .
$$

This recovers the needed ramification bound even though the finite input character ignores the real exponents. The proof only compared ordinary elliptic and rank-two functional equations. It did not use (6), (7), or an identification of $T$.

### The conductor per dimension

With $N_+$ as in (6a), the following slightly stronger estimate implies (7). Put $\epsilon_p=1$ if $p\mid N_+$ and zero otherwise. Then

$$
 \begin{aligned}
 \frac{\log C_Y}{D}
 &\le\log N_++2\log r_K+3\epsilon_2\log 2+\tfrac32\epsilon_3\log 3\\
 &\le\log N_++2\log r_K+4\log 2+\tfrac52\log 3 .
 \end{aligned}
 \tag{7}
$$

Indeed for a local realization $V$ as in H3, with inertia $I_p$ and upper groups $I_p^u$, the formula is

$$
 a_p(Y)=D-\dim(\ker N_{\rm mon})^{I_p}
               +\int_0^\infty\operatorname{codim}_V V^{I_p^u}\,du.
$$

Here and below we use upper numbering for the absolute inertia groups, which passes to the corresponding upper groups of finite quotients. To verify the formula take the [level in `IsArtinExponent`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L19613-L19617), a finite Galois field over the base cutting out the inertia action, and let $J_j$ be the lower ramification groups at the chosen prime. The quotient in `artin` is $J_0$. The [test `InRam`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L7133-L7143) is precisely membership in $J_j$, since integral elements of the number field are dense in the ring of integers of the completion. Thus for a nonidentity element `iOf` counts the levels containing it. At the identity the character difference is zero, so its contribution is zero regardless of how an infinite cardinal is converted to a natural number. Interchanging the finite sums and averaging the traces gives

$$
 \sum_{j\ge0}\frac{|J_j|}{|J_0|}\operatorname{codim}_V V^{J_j}.
$$

The terms with $j\ge1$ give the integral by the lower to upper change of variables. The correction adds $\dim V^{I_p}-\dim(\ker N_{\rm mon})^{I_p}$ to the Artin conductor, giving exactly the displayed formula for $a_p(Y)$.

For a bounded rank-two input use $Y_E$ above. Every inertia element has finite order and determinant one. A nonidentity matrix then has no eigenvalue one. Consequently the set of $u>0$ where the upper groups have nontrivial image is an initial interval of length $\operatorname{Swan}_p(Y_E)/2$. If this length is positive, $V^{I_p}=0$ on the rank-two space, so the first term of its conductor is exactly two. The length is therefore at most

$$
 \tfrac12\max\{v_p(N(E))-2,0\}.
$$

This is at most $3$ at $2$, $3/2$ at $3$ and zero elsewhere. Only the positive upper groups are used for this argument. Unipotent monodromy need not give a nontrivial finite inertia image.

For the mixed $Y$, divide the conductor formula by $D$. The first term costs at most one and vanishes outside the union of the active bad primes and the primes ramifying in $K$. Indeed the auxiliary group and inertia act trivially there. Symmetric power zero ignores even a ramified factor. The normalized integrand is at most one. It vanishes wherever each active input and the quotient in $G$ are trivial on $I_p^u$, by the inertia character comparison. At a fixed prime the union of the active elliptic intervals has length their **maximum**, also for arbitrarily many coincident bad primes. This upper bound allows for the possibility that tensoring kills some ramification.

For the regular representation of $G$, a subgroup $J$ fixes a space of dimension $|G|/|J|$, even when the decomposition subgroup is proper. Thus the normalized codimension is at least $1/2$ for each nontrivial image of inertia or an upper group. Write $\kappa_p$ for the ramification indicator of $K$ and $b_{K,p}$ for the length of its nontrivial upper interval in $u>0$. The conductor-discriminant formula for this regular representation gives

$$
 \sum_p(\kappa_p+b_{K,p})\log p
 \le\frac{2}{|G|}\sum_p a_p(\mathbb C[G])\log p
 =2\log r_K.
$$

This proves (7) and gives the different union bound needed to delete first powers

$$
 \sum_{p\ \mathrm{inadmissible}}\log p\le\log N+2\log r_K.
$$

For instance $\mathbf k=\mathbf 1$ and trivial $\tau$ give an everywhere unramified parameter with zero monodromy, even if all the curves are bad at primes in the support of $W$. Deleting those primes is still required. A bound with $\log N_+$ alone in place of $\log N$ in (6) would in general be false. Take $K=\mathbb Q$, $d=1$, a fixed nonnegative, nonzero smooth $W$ supported in $(1,2)$ with $h=1$, and twist a fixed non-CM curve by the quadratic character of the squarefree product of all primes in $(X,2X]$. For large $X$ they are odd good primes of the original curve and become bad by the inertia action on a Tate module and the Néron–Ogg–Shafarevich criterion. The admissible sum is zero while the main term has size $X$.

### Identifying every pole

Fix the moment for now. Apply H4 to the representation on

$$
 \bigoplus_{i=1}^d H^1_{\mathrm{\acute{e}t}}
       (E_{i,\overline{\mathbb Q}},\mathbb Q_\ell)
       \ \oplus\ \mathbb Q_\ell[G],
$$

extended to $\overline{\mathbb Q}_\ell$, with the regular action through $K$ on the last summand. It is continuous and unramified outside finitely many primes. The cohomology summands are de Rham by comparison, and the finite summand becomes trivial after a finite extension, so is de Rham by descent. These properties persist under direct sum. The regular action realizes $G$ faithfully.

In detail, for each embedding into $\overline{\mathbb Q}_\ell$ in `DeRhamDefinitionsAgree` the subgroup fixing the rational base is the full local Galois group. The compatible global automorphism is given by restriction to the embedded algebraic numbers. Hence every allowed local function there is the usual restriction of this representation. It is defined over $\mathbb Q_\ell$ before scalar extension. In [`DeR` and `Adm`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L2087-L2113) a de Rham period matrix over $B_{\rm dR}$ gives the required invertible invariant matrix by extension to the coefficient tensor product. In that product the action on the coefficient factor is trivial. The tensor over $\mathbb Z_\ell$ agrees here with that over $\mathbb Q_\ell$ since $\ell$ is invertible. We use the ordinary period action, with the [comparison of period rings](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9600-L9604) in H1. Thus the classical comparison and descent statements apply with precisely these coefficients.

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

This computation also applies to the polynomial definition of the fiber in H4. Invertible matrices and a nonzero cyclotomic coordinate form an open subset of affine space. Intersecting the affine closure with it gives the closure there, and the fiber at one inside the general linear group lies in this open subset.

A maximal compact in (8) is $\mathrm{SU}(2)^d\times G$. Indeed any compact overgroup preserves, by averaging, a Hermitian form on each two-dimensional projection, necessarily scalar by the $\mathrm{SU}(2)$ action. At admissible $p\ne\ell$ the unitary part has eigenvalues $e^{\pm i\theta_i(p)}$ on the elliptic blocks. On the finite block it is the regular matrix of $g_p$ itself. Conjugacy in (8) retains the $G$-conjugacy class, even when two regular matrices have the same eigenvalues. Evaluating the product character in H4 gives

$$
 \frac{1}{\pi(y)}\sum_{p\le y}' b_p\longrightarrow
 \left(\int U_{\mathbf k}\,d\mu^d\right)
 \frac1{|G|}\sum_{g\in G}\chi_\tau(g)=\delta.
$$

Here $\mu$ is the angle distribution of Haar measure on $\mathrm{SU}(2)$, equivalently the distribution of the polar angle on the unit three-sphere.

Indeed for the chosen compact, `AreFrobeniusClasses` implies `Represents` for the assigned element itself by reflexivity. The unitary part on generalized eigenspaces commutes with taking direct sums, even when eigenvalues coincide across blocks. In the above conjugacy calculation conjugators are block diagonal with the finite part in the regular copy of $G$. This justifies use of an arbitrary $\chi_\tau$, including nonreal characters. Discarding the finitely many exceptional primes, including $\ell$ for this argument only, does not change the qualitative mean.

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

Here are explicit bounds sufficient for the rest of the proof. On $\Re z\ge1/4$,

$$
 |\Gamma'(z)/\Gamma(z)|\le 7+\log(1+|z|).
$$

Indeed the digamma expansion starts with $-\gamma_{\rm Euler}-1/z$. For its sum of $1/n-1/(n+z)$, use $1/n$ in absolute value through $\lceil|z|\rceil$ since $|n+z|\ge|z|$ and $|z|/n^2$ thereafter. For $1/2\le\Re s\le2$, take $z=(s+\lambda_a)/2$. Each real gamma logarithmic derivative costs at most $8\log(3+M+|t|)$ including the $\pi$ factor. The rational terms together cost at most four on the two lines $1/2,2$. The Euler derivative on the line $2$ is at most $D\sum_{n\ge2}(\log n)n^{-2}\le2D$. It follows that

$$
 |Z'/Z(2+it)|\le16\mathcal D(t),\qquad
 \#\{\gamma\mid |\gamma-t|\le1\}\le40\mathcal D(t),
$$

with multiplicity. Each summand counted has real kernel at least $6/13$. No unknown Hadamard constant or bound from `OrderLeOne` enters these inequalities.

For $J(s)=X^s\int_0^\infty W(v)v^{s-1}\,dv$, four integrations by parts in $\log v$ and the trivial integral estimate give

$$
 |J(\sigma+it)|\ll_{C_0} X^\sigma h(1+h|t|)^{-4}
           \qquad(-1\le\sigma\le2).
$$

The implied constant can be $2^{20}(1+C_0)^2$. Indeed in $u=\log v$ the support has length at most $2C_0h$ and $v^\sigma\le9$. For $a=0,1,2,3,4$ the bounds on $|\partial_u^a W(e^u)|$ in units of $C_0h^{-a}$ are $1,3,12,57,309$, from the powers of $v\partial_v$ on $v\le3$. For the fourth derivative of $e^{\sigma u}W(e^u)$ the resulting coefficient after factoring out $9C_0h^{-4}$ is at most $16+96+288+456+309=1165$. Multiply the integral bounds by at most $16$ to replace $\min(1,(h|t|)^{-4})$ by $(1+h|t|)^{-4}$.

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

For the latter shift, in each interval $[n,n+1]$ of large positive or negative height choose $t$ at distance $\gg 1/\mathcal D(n)$ from every ordinate. Such a height exists by the local count on $[n-1,n+2]$ and deletion of intervals with sufficiently small absolute radius factor. Apply (9) with $s_0=2+it$ and $s=\sigma+it$, $-1\le\sigma\le2$. For $|t-\gamma|\le1$ there are $O(\mathcal D(t))$ terms of size $O(\mathcal D(t))$. The remaining differences are $O(|t-\gamma|^{-2})$ and sum to $O(\mathcal D(t))$ by the unit-interval bound and $\mathcal D(t+u)\le\mathcal D(t)+D\log(1+|u|)$. On these segments $\Xi'/\Xi$ is consequently $O(\mathcal D(t)^2)$. The horizontal integrals tend to zero for each choice of data. The rational and gamma shift uses only the fixed-width strip $1/2\le\Re s\le2$, with the horizontal segments at large height. Reflection bounds $\Xi'/\Xi$ on $\Re s=-1$ by $O(\mathcal D(t))$. By the preceding numerical estimates we can use $20\mathcal D(t)$ both for this reflected bound and for the combined rational and gamma terms on $\Re s=1/2$.

Let $\mathcal E$ denote the sum of the absolute values of the two new integrals and $\sum_\rho |J(\rho)|$. By the preceding bounds,

$$
 \begin{aligned}
 \mathcal E&\ll_{C_0}\sqrt X\sum_{n\in\mathbb Z}
              h(1+h|n|)^{-4}\mathcal D(n)\\
 &\ll_{C_0}\sqrt X\left(\log C_Y+D\log(3+M+1/h)\right).
 \end{aligned}
$$

Indeed $3+M+|n|\le(3+M+1/h)(1+h|n|)$, and the weight sums to $O(1)$ even with an extra $\log(1+h|n|)$. This is where the factor $h$ from support length compensates for the number of unit intervals of height up to $1/h$.

For clarity, write $\mathcal D_*=\log C_Y+D\log(3+M+1/h)$. On $[n,n+1]$ the weight costs at most $16$ times its value at $n$, and $\mathcal D(t)\le2\mathcal D(n)$. Also $X^{-1}\le\sqrt X$. Thus after extracting the Mellin constant the coefficient of the first sum is bounded by

$$
 16(40+2\cdot 2\cdot20)\le 2^{11}
$$

from the zeros and the two integrals, even on dropping the factors $1/(2\pi)$ from the integral bounds. Use $\mathcal D(n)\le\mathcal D_*(1+\log(1+h|n|))$ and

$$
 \sum_{n\in\mathbb Z}h(1+h|n|)^{-3}
 \le h+2\int_0^\infty(1+x)^{-3}\,dx\le2 .
$$

This gives $\mathcal E\le2^{32}(1+C_0)^2\sqrt X\,\mathcal D_*$. By (7) and $3+M+1/h\le2(2+M)/h$ we have $\mathcal D_*\le7D\Lambda_h$.

Finally $\sum_{p\le y}\log p\le4y$ by the central binomial coefficient bound on dyadic intervals. For $y=3X$,

$$
 \sum_{2\le\nu\le\log_2 y} y^{1/\nu}
 \le\sqrt y+y^{1/3}\log_2 y
 \le\left(1+\frac{6}{e\log 2}\right)\sqrt y .
$$

The terms with $\nu\ge2$ therefore cost at most $40C_0D\sqrt X$. Dropping inadmissible first powers costs at most $C_0D\mathcal B_W$. Together with $J(1)=X\int W$ these bounds prove (6a) and (6). The argument applied with fixed data to identify poles or pass to a contour limit left no data-dependent error in the result. $\square$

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

We give absolute constants to keep track of the cost of this construction. Write

$$
 T_\phi=1+\max_{0\le l\le4}\|\phi^{(l)}\|_\infty,\qquad
 K_\phi=2^{30}T_\phi^2,\qquad C_t=2^{42}T_\phi^2 .
$$

These numbers refer only to the fixed profile. For example $T_\phi\le2^{140}$ is more than sufficient. To see this, on $0<t<1$ the $l$th derivative of $\omega$ is $e^{-y}P_l(y)$ with $y=1/t$, $P_0=1$, $P_{l+1}=y^2(P_l-P_l')$. For $l\le4$ the degree is at most $2l$ and the coefficient absolute sum at most $1\cdot3\cdot5\cdot7$. Thus for $y\ge1$ the derivatives are bounded by $105(8/e)^8<2^{20}$. The denominator of $\phi$ is at least $e^{-2}$. Differentiating the identity $\phi(t)(\omega(t)+\omega(1-t))=\omega(t)$ bounds each successive derivative through order four by $2^{30}$ times the previous maximum including one.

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

Here are details on uniformity in (11)–(12). Before periodization the support length is at most $12\rho_j$ even for $v$. The derivative bound is $32T_\phi^2\rho_j^{-l}$ by the product rule, including the two terms of a difference. The pieces lie in $[a-2\rho_j,b+2\rho_j]$, of length at most $3\pi/2$. Periodization and reflection give total length at most $24\rho_j$ on the circle and derivative bound $64T_\phi^2\rho_j^{-l}$. On that support $|\sin\theta|\le s+2\rho_j\le2s$ and $\rho_j\le s\le1$. Thus

$$
 \int f\,d\mu\le K_\phi 2^{-j}\mu(I),\qquad
 \|\partial_\theta^l(f\sin\theta)\|_{L^1(\mathrm{circle})}
 \le2^{16}T_\phi^2 s\rho_j^{1-l}.
$$

For the first bound use the lower estimate on $\mu(I)$ in Section 1. In the second use Leibniz's rule, gaining at least one $\rho_j$ whenever the sine is differentiated. Passing from the minimum of the two Fourier bounds to the factor $(1+k\rho_j)^{-4}$ costs at most $16$, so the second estimate of (11) holds with $2^{20}T_\phi^2$. In units of $2^{20}T_\phi^2 s/\rho_j$ the left side of (12) costs at most

$$
 2+\sum_{r\ge0}4(3+r)2^{-2r}<32 .
$$

In particular (12) holds with $K_\phi$ multiplying $(s/w)2^j$. This proof covers intervals arbitrarily close to a pole.

### Keeping the angular constants small

For (1a) we also use two bounds with smaller constants,

$$
 \int f\,d\mu\le 16\cdot2^{-j}\mu(I),\qquad
 \sum_{k\ge1}k|c_k(f)|\le 2^{12}\frac{s}{w}2^j .
 \tag{12a}
$$

For the integral we can unfold the reflection and periodization exactly against $\sin^2\theta$. Before reflection $h_j$ has height at most one and support length at most $8\rho_j$. The same bounds hold for $g_j$. Since $|\sin\theta|\le2s$ there, the mass is at most $12\cdot2^{-j}\mu(I)$. At level zero use $g_0\le b_I$ when estimating $v=g_0+h_0$.

For the second inequality, the chosen profile satisfies $|\phi'|\le2$ and $|\phi''|\le27$. By symmetry work at $0<t\le1/2$. Put $z=1/t-1/(1-t)$, so that $\phi=(1+e^z)^{-1}$, and

$$
 D(z)=-dz/dt=4+z^2+2\sqrt{4+z^2}\le8+\tfrac32 z^2 .
$$

Here $D(z)$ is local to this computation. Differentiation gives $\phi'=D(z)/(2+2\cosh z)$ and $\phi''=\phi'(D(z)\tanh(z/2)-D'(z))$. Since $0\le D'(z)\le3z\le D(z)$, both assertions follow from $2+2\cosh z\ge4+z^2+z^4/12$ and $(8+3z^2/2)^2\le27(4+z^2+z^4/12)$.

Write $\rho=\rho_j$ and $f_0$ for the real-line piece before periodization. The two transition regions in each $T_j$ are disjoint, as are the two bumps in $h_j$. Thus $|f_0|\le2$, $\rho|f_0'|\le4$ and $\rho^2|f_0''|\le54$ even for a difference or for $v$. Put $F_0(\theta)=f_0(\theta)\sin\theta$. Then $|F_0|\le4s$ and $\rho^2|F_0''|\le120s$, using $\rho\le s\le1$. The product $f\sin\theta$ is the odd periodization of $F_0$. At most two copies overlap, and unfolding on $[0,\pi]$ integrates the sum of the squared copies over the real line. This applies also to the second derivative. Sine Parseval and two integrations by parts, with $f\sin\theta$ zero at both endpoints, give

$$
 \begin{aligned}
 \sum_{k\ge1}\big(1+(k\rho/4)^4\big)|c_k(f)|^2
 &\le\frac4\pi\,12\rho\,s^2(16+120^2/4^4)\\
 &\le1200\rho s^2 .
 \end{aligned}
$$

For $T=4/\rho\ge1$, splitting at $T$ yields $\sum_{k\ge1}k^2/(1+(k/T)^4)\le3T^3$, since $\sum_{k>T}k^{-2}\le2/T$. Cauchy–Schwarz now gives at most $\sqrt{1200\cdot3\cdot4^3}\,s/\rho\le512s/\rho$, as required.

For the prime variable $t=p/X$, use (10) on the real line with interval $(1,1+H/X]$ and no reflections. Each level-$j$ piece $W$ has support in $[1/2,3]$ and satisfies the assumptions of (6) with $h=2^{-j}H/X$ and an absolute $C_0$. In particular $\int W\ll2^{-j}H/X$.

In fact the support length is at most $3h/2$ and the derivatives through order four are bounded by $2^{18}T_\phi^2 h^{-l}$. We may take $C_0=C_t$, also for the time tests multiplied by

$$
 R_X(t)=\frac{\log X}{\log(Xt)},\qquad 1/2\le t\le3 .
$$

Indeed $1/2\le R_X\le2$. In $R_X(t)=(\log X)\int_0^\infty(Xt)^{-u}\,du$ the $l$th derivative brings a factor bounded by $2^4\cdot6(1+u)^4$ for $l\le4$. Since $\log(Xt)\ge\log 2>1/2$, integrating these powers gives a bound $2^{18}$ for each derivative. Apply the product rule. The pieces vanish in a neighborhood of the ends of $[1/2,3]$ and we extend the products by zero.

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

More precisely, (13) holds with $C=C_\times=5K_\phi K_6(C_t)$, also when $W$ is replaced by $R_X W$. The time integral is bounded by $C_t^2 h$ from support and size. For the error, before absorbing factors in the base the bound is

$$
 K_6(C_t) K_\phi^d A R\sqrt X\,2^n
 \left(\mathcal L+\log 8+(n+j)\log 2+d\right).
$$

Indeed the logarithm of the product above is a **sum**. Its $i$th summand uses (12) in that coordinate with the logarithm and in all others without it. The time logarithm contributes $\log(X/H)+j\log 2$. Use $d+4\le5^d$ and $\mathcal L\ge1$. The prime sums on the supports are finite, and these estimates justify summing (6) over all angular ranks.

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

In particular the total model excess in (15) costs at most

$$
 (d+2)C_\times^d D_0 B_d(L)2^{-L},
$$

and the combined error costs at most

$$
 (d+16)C_\times^d A R\sqrt X\,B_d(L)2^L(\mathcal L+L).
$$

Here $16$ allows for $\mathcal L+2L\le2(\mathcal L+L)$. Divide by $D_0$ and use $AR/(\alpha P)=FQ$. For the unweighted assertion multiply the tests in both functionals by $R_X$ on the common support. Positivity preserves (15) and we have already allowed this multiplier in (13). The two target values are $(\log X)\Pi(I,U)$ and $\alpha P(\log X)J_X(H)$, the latter at least $D_0/2$. Thus $C=36C_\times$ is valid in (1), since $2(d+16)\le36^d$. It remains to give the finer constants in (1a).

Repeat (13) with (12a). In the integral use $C_t^2\,16^d$ in place of $C_\times^d$. In the error we can use

$$
 (d+4)K_6(C_t)K_\phi\,2^{12d}
$$

in its place. Indeed the term independent of the individual logarithms uses the unweighted bound in (12a) throughout. Each of the $d$ remaining terms uses (12) in just one factor and (12a) in the others. Thus $K_\phi$ is paid only once. Keeping the factors $d+2,d+16$ in the summation above and allowing the factor two for the unweighted count proves (1a) with

$$
 K_0=2\max\{C_t^2,K_6(C_t)K_\phi\}.
$$

This completes the proof of Theorem 1. $\square$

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

Using the cutoff of Section 4, take $W_0(t)=\phi(8t-1)\phi(7-8t)$. This gives $0\le W_0\le1$, support in $[1/8,7/8]$ and $W_0=1$ on $[1/4,3/4]$. In fact $\int W_0=5/8$ by $\phi(t)+\phi(1-t)=1$, though we use only the lower bound $1/2$. Put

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

Here is a uniform choice for the constants. The probability mass at $k$ is $8k|c_k|/B$. Since $|c_k|\le4/k^3$ for even $k\ge4$ and $c_2=8/(15\pi)$,

$$
 \sum_k k^{3/2}|c_k|
 \le (1+3^{3/2})/8+2^{3/2}\frac8{15\pi}
         +4\sum_{k\ge4}k^{-3/2}<7.
$$

The odd and even parts of $\sum k|c_k|$ are $1/2$ and $B/8-1/2\ge1/2$. Hence $\mathbb E\sqrt{k_1}\le16$, even after conditioning on either parity. Thus $2\log(\sqrt2+16d)$ in the bound (19) is at most $8\log(d+2)$. This fractional moment is useful because the same probability law has infinite first moment.

Reflections preserve absolute coefficients. The sum of the rank weights times absolute coefficients of $q_\sigma$ is **exactly** $B^d$. The time cutoff satisfies (6) for $h=H/X$, $C_0=C_t$, by the same product and scaling estimates as in Section 4. Thus the errors are absolutely summable and

$$
 |Z_\sigma-m|\le 8K_6(C_t) A B^d\sqrt X\,\mathcal L_s.
$$

One may take $C_2=8K_6(C_t)$ in (5). This single constant is outside the $d$th power. Domination by $8^d S_\sigma(U)$ divides the main term and error by the same quantity in (5), so $8^d$ does not enter the positivity condition. $\square$

For example, if $H=X$ then every word occurs provided

$$
 d\log B+\log(2 C_2 F\mathcal L_s)<\tfrac12\log X .
$$

This also gives the asserted least-prime bound by taking $X=(4C_2 F B^d\mathcal L_s)^2$ with $\log(X/H)=0$. At the asymptotic endpoint with no margin this argument gives no general guarantee.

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

The implied constant here can again be $C_2$. The rank mass at prescribed parity in each coordinate is used exactly, and the square-root bound in (19) is uniform over all such choices.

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

with $C_3=C_2$. The implied constant in (20) can be $4C_2^2$. Both conclusions use only individual moment bounds. All $d$ coordinates must have nonzero trace even if the coset leaves some signs free. Removing those coordinates from the test would allow primes with trace zero there.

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

## 7. Scope of the Lean verification

Both [JointBudget.lean](JointBudget.lean) and [JointSatoTate.lean](JointSatoTate.lean) import only `Init`. They can be checked together with `lake build`. The first file treats the finite estimates for individual products. The second starts the truncation argument with bounds for those products as hypotheses.

### Conductors and a single product

In `JointBudget` the scalars form a linearly ordered field. A `Ledger` lists distinct places with nonnegative weights. For the application use $\log p$ and subdivide positive upper numbering at all the relevant breaks. A row records dimension losses, the lower bound on mixed fixed dimension from tensoring fixed spaces, and the regular fixed fraction $1/|J|$ for a subgroup of order $|J|$. These are numerical inputs. The first row uses the inertia invariants in the monodromy kernel. The local data also specify that a zeroth symmetric power incurs no loss, that good inputs have zero first loss and that each wild loss vanishes beyond its break. A positive wild interval requires first loss two in rank two.

* `Ledger.normalized_sum` bounds the conductor cost per dimension by the sum of the normalized costs for $\tau$ and the individual factors. For the sharper bound `Place.local_bound` uses the longest active interval at a prime. Given the rank-two exponent bounds $8,5,2$ at $2,3,p\ge5$ respectively, `Ledger.conductor` gives the first line of (7), including the corrections at $2$ and $3$.
* `Ledger.bad_primes` and `Ledger.first_powers` use **all** the curves for deletion. Given the support, $|W|\le C_0$ and at most $D$ reciprocal roots of modulus at most one at each excluded prime, the absolute cost is at most $C_0D\mathcal B_W$. In particular `Ledger.inactive` makes the active contribution and correction zero when every $m_i=0$. The deletion term can still be positive.
* With the logarithm laws and weight bounds, `Ledger.star_bound` gives $\mathcal D_*\le7D\Lambda_h$. The structure `Ledger.Input` includes the local bounds, the contour estimate with constant $2^{32}(1+C_0)^2$, the higher-power estimate $40C_0D\sqrt X$ and the triangle inequality for the error. From these inputs `Ledger.moment` deduces the bounds in (6a) and (6) with the displayed constants.

For a finite truncation of each angular expansion, `mixed_product` applies this last implication at every character and rank tuple, with common $\log N$ and $\log r_K$. It takes the plain and logarithmically weighted coefficient bounds and the width constraints as inputs. Summing with absolute weights gives the finite majorant for the error in (13). With the plain bound from (12a), `fine_constant` gives the factor $(d+4)K_6(C_t)K_\phi 2^{12d}$ of Section 4. The logarithmic weight is used in one coordinate at a time.

For strict signs `sign_product_range` gives a separate numerical implication for **one** product. With dyadic size index $a$, $2^a\le X$, $40d\le a$, $16n\le a$ and $Q\le2^d$, it turns $e\sqrt X\le Z(d+4)2^{12d}Q2^n$ into $e\,2^{\lfloor7a/80\rfloor}\le4Z$ for $Z\ge0$. This precedes the count of products and the boundary estimate. The size index here is independent of the truncation level $L$.

### Truncation and relative error

The namespace `JointSatoTate` uses functions on an arbitrary sample space and two positive additive functionals. There is no independence assumption on the observed coordinates.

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

The arithmetic interpretation of the rows, the rank-two comparison, the conductor-discriminant identity and the identification of the poles remain on paper. So do the explicit formula and its analytic estimates, the model integral, the coefficient and dual integrals, the infinite series and the uniqueness argument. Neither file derives the arithmetic inputs from H1–H4. The final dimension bounds for sharp relative error and for occurrence of every word are separate deductions in the text.
