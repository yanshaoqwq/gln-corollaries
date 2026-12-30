# Frobenius classes at growing division level and shrinking heat time

**Abstract.** For a non-CM elliptic curve over the rationals, how finely can primes sample both a division field and the Sato–Tate angle? Assuming cuspidal transfers with the local data specified below, we prove joint convergence without a Riemann hypothesis when the prime-power level divided by the angular heat width is at most $(\log X)^{1/2-\epsilon}$. Character squares give a common zero-free region for mixed twists. We treat the quadratic characters separately. A sampling bound forces total variation to tend to one in a sparse range. With a Riemann hypothesis for the nonconstant modes we obtain a power range and, at fixed level and time, a smooth chi-square bound of $O(X^{-1})$.

## 1. How fast may the level grow and the heat time decrease?

In [§18, p. 36][lee18], Lee asks for an admissible relation between division level, angular cutoff, heat scale and prime range, with the costs of the finite group made explicit. The end of [§19, p. 38][lee19] singles out growing torsion level and vanishing heat time as separate problems. We treat them together.

There are two competing costs. At higher level the finite characters can have larger dimension, which weakens the zero-free region used to estimate their prime averages. At shorter times heat suppresses fewer angular frequencies, so more such averages must be controlled. We choose the cutoff to balance these costs. In the other direction, a finite sample can cover too little of the reference measure for convergence to be possible.

Fix an elliptic curve $E/\mathbb Q$ without complex multiplication, of conductor $N_E$, and a prime $\ell$, possibly 2. For each integer $m\ge1$ put

$$
 M=\ell^m,\qquad K=\mathbb Q(E[M]),\qquad
 G=\operatorname{Gal}(K/\mathbb Q)\subseteq\mathrm{GL}_2(\mathbb Z/M\mathbb Z).
$$

We use the actual image. Fix a finite set $S$ of primes containing the divisors of $\ell N_E$. For $p\notin S$ let $C_p$ be the geometric Frobenius class in $G$ and define $\theta_p\in[0,\pi]$ by

$$
 2\sqrt p\cos\theta_p=p+1-\#E(\mathbb F_p).
$$

Inversion permutes the classes, preserves their sizes and exchanges each character with its conjugate. Thus the arithmetic Frobenius convention gives the same bounds. Take $X$ large and form a probability $\lambda$ on conjugacy classes times $[0,\pi]$ by normalizing the masses at $(C_p,\theta_p)$. Choose any one of

$$
 (\log p)\phi(p/X),\qquad
 (\log p)\mathbf 1_{p\le X},\qquad
 \mathbf 1_{p\le X}.
 \tag{1}
$$

Here $\phi$ is a fixed nonnegative, nonzero member of $C_c^\infty((0,\infty))$. We call the first weight smooth and the other two sharp. We always require positive total mass. Write

$$
 q(C)=\frac{|C|}{|G|},\qquad
 d\mu(\theta)=\frac{2}{\pi}\sin^2\theta\,d\theta,\qquad Q=q\otimes\mu.
$$

Only the angle evolves under heat. We use round heat on the unit three-sphere, restricted to central functions on $\mathrm{SU}(2)$. At time $0<t\le1$ it gives a probability $\lambda_t$ with multipliers $e^{-tk(k+2)}$ on

$$
 U_k(\theta)=\sum_{j=0}^k e^{\mathrm i(k-2j)\theta}
 =\frac{\sin((k+1)\theta)}{\sin\theta}\qquad(k\ge0),
$$

where the finite sum gives the periodic extension to all real arguments and the continuous values at multiples of $\pi$. The angular width is of order $\sqrt t$. We measure the discrepancy by

$$
 u=\chi^2(\lambda_t\Vert Q)=\int (f-1)^2\,dQ,\qquad
 f=\frac{d\lambda_t}{dQ}.
$$

Write $\mathrm{KL}=\int f\log f\,dQ$ with $0\log0=0$ and $\mathrm{TV}=\tfrac12\int |f-1|\,dQ$. At time zero the empirical law has finite support, so its relative entropy against $Q$ is infinite and its total variation distance is one.

For $\tau\in\widehat G$, the set of complex irreducibles, write $\chi_\tau$ for its character and $d_\tau$ for its dimension. For a **nonnegative integer** $J$ put

$$
 b_{\tau k}=\int\overline{\chi_\tau(C)}U_k(\theta)\,d\lambda,\qquad
 \mathcal D_J=\sum_{\tau\in\widehat G,\ 0\le k\le J}'|b_{\tau k}|^2.
$$

The prime deletes only $(\mathbf1,0)$, whose coefficient is exactly one. In particular $\mathcal D_J$ is undamped and retains the finite marginal.

### Inputs

For an integer $h\ge0$, **A through $h$** requires the following for every $\tau\in\widehat G$ and every integer $0\le k\le h$. Use the finite representation through $G$ and the geometric representation

$$
 W_{\tau k,v}=\tau_v\otimes
 \operatorname{Sym}^k H^1_{\mathrm{\acute et}}
 (E_{\overline{\mathbb Q}},\overline{\mathbb Q}_v),
 \qquad n=d_\tau(k+1).
 \tag{2}
$$

For each auxiliary rational prime $v$ choose an abstract field isomorphism $\iota_v\colon\overline{\mathbb Q}_v\simeq\mathbb C$ and transport an algebraic model of $\tau$ back to $\tau_v$. Assume that for each such $v$ there is a cuspidal automorphic transfer to $\mathrm{GL}_n(\mathbb A_{\mathbb Q})$ with the following local data.

* At every finite $p\ne v$ use the Frobenius-semisimplified Weil–Deligne parameter of (2), retaining monodromy. The common good factors identify the transfers as $v$ varies, so this specifies the parameter at every finite place as explained in §2.
* At infinity use the Hodge pairs $(i,k-i)$ for $0\le i\le k$, each $d_\tau$ times, with real signs on the middle type.
* Pass to unitary normalization by twisting the transfer by $|\det|_{\mathbb A}^{k/2}$. The standard function then has argument shifted by $+k/2$. We use the classical standard $L$-function theorem in the precise form in §2. The constant pair uses $\zeta$.

**R through $h$** additionally requires every zero of the full completed standard function in this normalization for $(\tau,k)\ne(\mathbf1,0)$ through $h$ to have real part $1/2$. No zero hypothesis for the scalar denominator is needed. Neither input posits a uniform explicit formula.

In a varying family the hypotheses apply at each $X$ with its own level and cutoff. The range in $k$ includes degree zero for every finite irreducible. The only exception to the zero condition is the constant pair.

### A conditional bound without R

**Theorem 1.** Fix $0<\epsilon<1/2$. Suppose that

$$
 \frac{M}{\sqrt t}\le(\log X)^{1/2-\epsilon},\qquad
 s=\left(\frac{t\log X}{M^2}\right)^{1/3},\qquad
 J=\left\lceil\sqrt{s/t}\right\rceil.
 \tag{3}
$$

Under **A through $2J+8$**, each law in (1) satisfies, for some $c>0$,

$$
 \mathcal D_J+u+\mathrm{KL}+\mathrm{TV}\ll e^{-cs}.
 \tag{4}
$$

The constants and the threshold for $X$ may depend on $E,\ell,S,\epsilon$ and on $\phi$ when used. They are uniform in $m,t$. For example $M\ll(\log X)^a$ and $t\gg(\log X)^{-2b}$ suffice when $a,b\ge0$ and $a+b<1/2$, choosing $\epsilon$ with slack. The proof in §§3–5 also permits $M/\sqrt t\le c_*\sqrt{\log X}/(\log\log X)^{3/2}$ with a sufficiently small fixed $c_*>0$ and the same definitions of $s,J$.

**Sampling obstruction.** Independently of A and R, for a probability on at most $P$ points of this class and angle space,

$$
 1+u\gg_E\frac{M^2}{P\sqrt t}.
$$

If $P\sqrt t/M^2\to0$, then $\mathrm{TV}\to1$ and both $u$ and $\mathrm{KL}$ tend to infinity. For (1) it suffices that $X\sqrt t/(M^2\log X)\to0$. The reason is geometric. Heat preserves the sampled classes, and a bounded multiple of the heat width captures most of each sample on its own class. Section 6 bounds the reference mass of their union.

### The estimate with R

Put $\operatorname{rd}(K)=|\operatorname{disc}K|^{1/[K:\mathbb Q]}$ and

$$
 B=2+\log N_E+\sum_{p\in S}\log p+2\log\operatorname{rd}(K),
 \qquad L_X=
 \begin{cases}
 1 & \text{smooth},\\
 1+\log X & \text{sharp},
 \end{cases}
 \qquad B_X=B+L_X-1.
$$

**Theorem 2.** For any integer $J\ge0$, under **A and R through $J$**,

$$
 \begin{aligned}
 \mathcal D_J
 &\ll\frac{|G|(J+1)^3}{X}L_X^2(B_X+\log(J+2))^2,\\
 u&\ll |G|t^{-3/2}\left\{
 \frac{L_X^2}{X}\big(B_X+\log(2/\sqrt t)\big)^2
       +e^{-t(J+1)^2}\right\}.
 \end{aligned}
 \tag{5}
$$

The constants are uniform in $m,J,t$ for fixed $E,\ell,S$ and weight. In particular take $J=\lceil\sqrt{2\log X/t}\rceil$ and assume A and R through this $J$. If $M\ll X^a$ and $t\gg X^{-2b}$ with fixed $a,b\ge0$, then

$$
 \chi^2(\lambda_t\Vert Q)
 \ll X^{4a+3b-1}
 \begin{cases}
 (1+\log X)^2 & \text{smooth},\\
 (1+\log X)^4 & \text{sharp}.
 \end{cases}
 \tag{6}
$$

Thus $4a+3b<1$ suffices for joint convergence. The same upper bound applies to KL, and TV is at most $\sqrt u/2$. The bound from (5) for $\mathcal D_J$ at this cutoff has an extra factor $(1+\log X)^{3/2}$. At fixed level and fixed positive time the smooth estimate in (5) gives **$u\ll X^{-1}$** with the indicated growing cutoff. Controlling a fixed list of coefficients alone would leave a fixed tail bound.

For comparison, if $M\asymp X^a$ and $t\asymp X^{-2b}$, the sampling obstruction applies already at $2a+b=1$ and throughout $2a+b>1$. Neither statement locates the transition. Section 7 specifies the changes for general division levels.

## 2. The arithmetic hypotheses and their cost

### The same curve in both coordinates

There is a reason to check irreducibility before using A. The finite extension comes from the very curve whose traces we are averaging. The abstract field isomorphisms used in (2) exist by the classification of algebraically closed fields. Both fields have characteristic zero and transcendence degree the cardinality of the continuum, as follows by counting rational functions over $\mathbb Q$ and their algebraic extensions. No continuity of $\iota_v$ is required.

By [Serre's open image theorem][serre], the image on $H^1$, the dual of the rational Tate module, is open in $\mathrm{GL}_2(\mathbb Q_v)$. Restricting to the absolute Galois group of $K$ leaves an open subgroup. A polynomial over $\overline{\mathbb Q}_v$ vanishing on an open matrix ball vanishes identically, by varying one entry at a time. Hence the Zariski closure of the joint image contains $\mathrm{GL}_2\times\{1\}$. It meets every finite component, so translation gives the whole product. This works even for $v=\ell$.

The characteristic-zero symmetric power is irreducible for $\mathrm{GL}_2$. An invariant subspace of (2) for this factor therefore consists of copies indexed by a subspace of the multiplicity space of dimension $d_\tau$. That subspace must be $G$-invariant, proving irreducibility also when $k=0$. The determinant congruence remains encoded in $G$. Zariski density here supplies irreducibility. Distribution of the prime sample still requires estimates.

### Completion and normalization

Let $\mathfrak q_{\tau k}$ be the finite conductor. For the unitary standard function $L_{\tau k}(z)$ write, suppressing the pair when convenient,

$$
 \Gamma_{\mathbb R}(z)=\pi^{-z/2}\Gamma(z/2),\qquad
 \Xi(z)=[z(z-1)]^\delta\,\mathfrak q_{\tau k}^{z/2}
 \prod_{j=1}^n\Gamma_{\mathbb R}(z+\mu_j)L_{\tau k}(z),
$$

where $\delta=1$ for $(\mathbf1,0)$ and zero otherwise. The normalized local determinant at $p$ is taken on $(\ker T)^I$, with inertia $I$ and monodromy $T$. The twist multiplies geometric Frobenius by $p^{-k/2}$. At $p\notin S$ the normalized elliptic eigenvalues are $e^{\pm\mathrm i\theta_p}$, so the determinant of the normalized transfer has modulus one there. The modulus of a Hecke character is a real power of the norm since the norm-one idele class group is compact. The good determinants force this power to be zero for the central character. For a nonconstant pair the shift moves a zero at $z_0$ of the unshifted completion to $z_0-k/2$ with the same multiplicity. In the unshifted convention the line in R would be $\Re z=(k+1)/2$.

The only rank-one pairs have $k=0$. Global class field theory gives a finite-order Hecke character with the prescribed geometric Frobenius values for each such pair. Uniqueness from almost all places identifies it with the transfer. Thus we use the primitive Dirichlet function, and only the trivial character can be an imaginary norm power, as checked below.

We use the standard cuspidal $L$-function theory of [Godement and Jacquet][gj] and the classical degree-one theorem, with the finite conductor, standard local factors and archimedean factors specified in this section. The analytic inputs are as follows. The completed function before pole removal continues to an entire function except in the zeta case, where it has simple poles at 0 and 1 and no other poles. After removal $\Xi$ is entire of order at most one and

$$
 \Xi(z)=\omega\,\overline{\Xi(1-\bar z)},\qquad |\omega|=1.
$$

A cusp with unitary central character is unitarizable. Reflection uses unitarity to identify the contragredient with the complex conjugate. For the order assertion it suffices to use the classical boundedness in closed vertical strips after pole removal. On the right of $\Re z=2$ the Euler product and Stirling give growth at most $\exp(O_{\tau,k}(R\log(2+R)))$ on $|z|\le R$. Reflect on the left of $\Re z=-1$ and use this strip bound between the two lines. We use no uniform constant from this argument.

We use strong multiplicity one for $\mathrm{GL}_n$ in the following form. Two cuspidal representations with isomorphic unramified local components at almost all primes are isomorphic. Apply this to the normalized transfers at different coefficient primes. The common good parameters agree because the elliptic polynomials and the prescribed complex character are independent of $v$. Thus at each $p$, including $\ell$, we can compute the factor using $v\ne p$. If $\Phi_p$ denotes the geometric Frobenius operator before shifting, the reciprocal local factor is

$$
 L_{\tau k,p}(z)^{-1}
 =\det\big(1-p^{-z-k/2}\Phi_p\mid(\ker T)^I\big).
$$

Strong multiplicity one also identifies the unitary transfer for $(\bar\tau,k)$ with the conjugate transfer, since the normalized symmetric-power multiset at good primes is invariant under conjugation.

### Relation to the project statements

Here is one conditional interpretation of A and R. All project references use [constantterm/gln at revision `9924a35`][pin]. We take the cited implications as hypotheses and fix local Langlands data satisfying their common antecedent. Assume the usual identifications of the Galois models, de Rham and Hodge–Tate data, Frobenius-semisimplified local parameters, conductors, twists and standard factors with their classical counterparts. In particular we use compatibility with local determinants, the real Weil group description, the usual singleton cuspidal sum and its Satake parameters. We assume the auxiliary data in the completed Euler product exist with the classical local factors and the empty edge polynomial equal to one. These comparisons and the classical analytic theorem just stated are separate inputs to the interpretation.

For A use [`galois_to_automorphic`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37661-L37662) over $\mathbb Q$, specifically [`PureRepresentations`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L24284-L24285) with the isomorphism $\iota_v$, rank $n$ and weight $k$. The [geometric and Frobenius conventions](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23677-L23685) require continuity, finite ramification, de Rham comparison and inverse arithmetic Frobenius. Work first over a finite coefficient extension. Smooth proper comparison for $H^1$, potential triviality of the finite factor and stability under tensor operations give the de Rham property. Both factors are continuous and unramified outside finitely many primes. At every common good prime away from $v$ the elliptic eigenvalues on cohomology have modulus $\sqrt p$ and the finite eigenvalues have modulus one. The squared modulus is therefore $p^k$ in (2), giving the [purity requirement](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L24164-L24167) even on a cofinite set. The predicate asks for frequent occurrence in the cofinite filter, which follows since there are infinitely many primes.

The [function and Galois clauses](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L24241-L24264) give isobaric exponent $-k/2$. Enlarge the allowed exponents to the universal set, keeping the same witness. Reflexivity of parameter isomorphism in the matching equivalence gives matching for this family itself. The cuspidality equivalence then applies by the irreducibility just proved. Mere isobaric existence would leave this step open. Apply [place compatibility](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L32017-L32018) with its [finite and infinite conditions](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L31992-L32002). For $p\ne v$ use the pure clause on the local Weil–Deligne representation. Frobenius semisimplification retains $T$, which is essential for the determinant above. At infinity the finite factor has Hodge–Tate weight zero. Taking the symmetric power of the elliptic weights $0,1$ gives first Hodge indices $0,\ldots,k$ each repeated $d_\tau$ times, and purity makes each pair sum to $k$. On $\mathbb C^\times$ the character $z^{-i}\bar z^{-(k-i)}$ has radial factor $|z|^{-k}$. Since the local norm here is $|z|^2$, the same twist $|\cdot|^{k/2}$ removes this factor and effects the finite shift above.

For R use the standard part of [`riemann_hypothesis_standard_and_pairs`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37634-L37636) and [`GrandRiemann`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23636-L23637) on the **twisted** [singleton sum](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8817-L8821) with central exponent zero. The [`IsAbs` test and edge multiset](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9318-L9326) are applied to this sum. At each real $y$ the multiplicity in the pole multiset is the number of summands whose Satake multiset agrees at almost all primes with $\{p^{\mathrm i y}\}$. Rank rules this out for $n>1$. In rank one, raising to a fixed finite order $h$ gives $p^{\mathrm i h y}=1$ at almost every prime. Two distinct primes force $y=0$ since the ratio of their logarithms is irrational, and Chebotarev forces the trivial character. All counts vanish for our nontrivial pairs, so the edge polynomial is one.

In the [`Riemann` predicate](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23629-L23630) take the standard global additive character over $\mathbb Q$, degree $-1$ geometric lifts and the real embedding. For a nontrivial pair the entire test function is

$$
 \mathcal E(z)=\mathfrak q_{\tau k}^{-z/2}\Xi(z),
$$

up to the fixed nonzero constant converting conventions for $\Gamma_{\mathbb C}$. Indeed the product in the predicate includes the finite and infinite local factors. They give $\mathcal E$ for $\Re z>1$ by the local comparisons and absolute convergence proved below. Entire differentiability follows from classical continuation. Restoring the conductor factor preserves the zeros. This uses only the standard function clause. The two theorems can equally be read directly with the classical A and R in §1.

### Local bounds

Write $a_{\tau k}(r)$ for the coefficients of $-L'_{\tau k}/L_{\tau k}$ in the Dirichlet series. They vanish off prime powers. The bounds needed uniformly are

$$
 \begin{aligned}
 \log\mathfrak q_{\tau k}&\le n(\log N_E+2\log\operatorname{rd}(K)),\\
 \mu_j&\in\tfrac12\mathbb Z_{\ge0},\qquad \mu_j\le1+k/2,\\
 |a_{\tau k}(p^r)|&\le n\log p\qquad(r\ge1).
 \end{aligned}
 \tag{7}
$$

For a local parameter $V$ put $b(V)=\dim V-\dim(\ker T_V)^I$. Its conductor exponent is $b(V)+\operatorname{Sw}(V)$. Write $V_E$ for the elliptic parameter and $\mathrm{reg}$ for the regular representation of $G$. With $W$ the local parameter in (2),

$$
 \frac{b(W)}{n}\le b(V_E)+
 2\frac{\operatorname{codim}(\mathrm{reg}^I)}{|G|}.
$$

If $b(V_E)>0$ it pays for the entire left side. Otherwise elliptic inertia and monodromy are trivial. A nonidentity inertia image in $G$ fixes at most half the regular dimension, and a trivial image has no cost. The same argument applies to the ordinary invariant codimension for every positive upper ramification group. Integrating in upper numbering gives the Swan inequality. The conductor-discriminant formula for $\mathrm{reg}$ now gives (7), including wild primes. The normalization is unramified and does not alter these exponents.

At infinity the two Hodge indices $i$ and $k-i$ with $i<k-i$ give **one** complex factor with shift $(k-2i)/2$ per copy. Duplication gives two real shifts $(k-2i)/2$ and $1+(k-2i)/2$. When $k$ is even the standard lift of conjugation in the real Weil group squares to $-1$, which acts trivially on the middle type. Each middle eigenline gives shift 0 for sign $+1$ or 1 for sign $-1$. We need no prescribed multiplicities of the two signs. This counts exactly $n$ real factors.

At potentially good reduction the normalized Frobenius-semisimple elliptic parameter is bounded. After passage to good reduction the Frobenius eigenvalues have modulus one, and only finitely many cosets are needed. At potentially multiplicative reduction the Tate curve parameter is a special block up to a unitary character. In a basis with $Te_2=e_1$, $Te_1=0$, the normalized eigenvalue on $e_1$ has modulus $p^{-1/2}$. The derivation on $e_1^{k-j}e_2^j$ replaces one $e_2$ by $e_1$ with coefficient $j$. The kernel is the line spanned by $e_1^k$, with eigenvalue of modulus $p^{-k/2}$, also valid for $k=0$. Tensoring with the finite parameter and taking inertia invariants keeps all contributing moduli at most one. Thus absolute convergence holds in $\Re z>1$, and logarithmic differentiation gives (7). More precisely, at $p\notin S$,

$$
 a_{\tau k}(p^r)=(\log p)\chi_\tau(C_p^r)U_k(r\theta_p).
$$

There is no factor $r$ since differentiation cancels the denominator in the logarithm series. The conjugated coefficient in §1 uses $\bar\tau$.

Put $H_k(y)=B+\log(k+2)+\log(3+|y|)$. In particular

$$
 \log\left(\mathfrak q_{\tau k}\prod_{j=1}^n(3+\mu_j+|y|)\right)
 \ll n H_k(y).
 \tag{8}
$$

### Finite costs

Let $D=\max_{\tau\in\widehat G}d_\tau$. We have

$$
 |G|\le M^4,\qquad \#\widehat G\le |G|,\qquad
 \min_C q(C)=|G|^{-1},\qquad
 B\ll_{E,\ell,S}1+\log M,\qquad D\le4\ell M.
 \tag{9}
$$

The first three claims use the matrix entries, $\sum_\tau d_\tau^2=|G|$ and the identity class. There are $(J+1)\#\widehat G-1$ coefficients in $\mathcal D_J$. Good reduction away from $\ell$ gives ramification only in $S$. Locally, after the unramified part, use the Eisenstein polynomial of a uniformizer of ramification index $e$. Its derivative generates the different. Its nonzero terms of degree $i-1$ have distinct valuations modulo $e$, so the leading term bounds the different exponent by $e-1+e v_p(e)$. Dividing by $e$ and using $e\mid |G|$ at each prime gives

$$
 \log\operatorname{rd}(K)\le \sum_{p\in S}\log p+\log|G|.
$$

For the degree bound we give a short argument for fixed $\ell$. Every irreducible of a subgroup occurs in the restriction of some irreducible of the full group, by induction and reciprocity. Work in $F_m=\mathrm{GL}_2(\mathbb Z/\ell^m\mathbb Z)$. At $m=1$ the square root of the order suffices. For $m\ge2$ put $r=\lceil m/2\rceil$, $a=m-r$, and write $\Gamma_i$ for the kernel of reduction to level $\ell^i$. The group $\Gamma_r$ is additive since $2r\ge m$. By the perfect trace pairing its characters are

$$
 \lambda_A(1+\ell^r Y)=
 \exp(2\pi\mathrm i\operatorname{tr}(AY)/\ell^a),
 \qquad A\in\operatorname{Mat}_2(\mathbb Z/\ell^a\mathbb Z).
$$

In an irreducible the occurring characters form one orbit since the sum of the spaces in an orbit is invariant. If $A$ reduces to a scalar modulo $\ell$, all conjugates agree on $\Gamma_{m-1}$ and there factor through the determinant $1+\ell^{m-1}\operatorname{tr}Y$. Extend that character of a subgroup of units to all units by finite abelian character extension. Twisting by the inverse determinant character reduces to $m-1$ without changing dimension.

Otherwise lift $A$ to $\widetilde A$ at level $\ell^m$. The units $C$ in the algebra generated by $\widetilde A$ preserve $\lambda_A$. Extend its restriction on $C\cap\Gamma_r$ to a character $\alpha$ of $C$. The rule $ch\mapsto\alpha(c)\lambda_A(h)$ on $C\Gamma_r$ is well defined by agreement on the intersection and multiplicative by invariance. Twisting the selected character space by its inverse leaves an action of an abelian quotient. There is therefore a $C\Gamma_r$-eigenline, whose translates span. The dimension is at most $[F_m:C\Gamma_r]$.

At every level the algebra is free on $1,\widetilde A$ by independence modulo $\ell$ and Cayley–Hamilton. Modulo $\ell$ it is split, a quadratic field or the dual numbers, so its unit fraction is at least $(1-1/\ell)^2$. Units lift since the reduction kernel in the algebra is nilpotent. Reducing modulo $\ell^r$ gives at least $\ell^{2r}/4$ units and hence index at most $4\ell^{2r}\le4\ell M$. This proves (9) without any surjectivity hypothesis.

## 3. A common zero-free region without R

We first derive two estimates for a single pair under A. All zeros in §§3–4 are zeros of the full, pole-cleared completion $\Xi$, counted with multiplicity, unless we explicitly specify a different function. The Euler product and reflection place every zero $\rho=\beta+\mathrm i\gamma$ of $\Xi$ in $0\le\beta\le1$. For $z=\sigma+\mathrm i y$ with $\sigma>1$,

$$
 \Re\frac{\Xi'}{\Xi}(z)
 =\sum_\rho\frac{\sigma-\beta}{(\sigma-\beta)^2+(y-\gamma)^2}.
 \tag{10}
$$

To see why the real part has no unknown constant, center the genus-one Hadamard product at $1/2$. Divide out the central zero of multiplicity $a$ first. Reflection with conjugation makes the logarithmic derivative of the remaining germ at the center purely imaginary. This derivative is the linear coefficient in the exponential of the centered product. For $w=\rho-1/2\ne0$, the real parts of the compensating terms $1/w$ are absolutely summable, since $\Re w$ is bounded and $\sum |w|^{-2}<\infty$. They cancel under $w\mapsto-\bar w$. Restoring the $a$ zeros proves (10), also for complex characters.

At $\sigma=2$ the full Euler logarithmic derivative is $O(n)$ by (7), and each gamma derivative costs $O(\log(3+k+|y|))$ by Stirling and compactness. Each zero with $|\gamma-y|\le1$ contributes at least $1/5$. Hence

$$
 \#\{\rho\mid |\gamma-y|\le1\}\ll n H_k(y).
 \tag{11}
$$

For $1<\sigma\le2$ set $x=\sigma-1$ and omit the Euler factors in $S$, writing $L^S$ for the result. Removing their prime powers costs at most $n\sum_{p\in S}\log p/(p-1)$. Separating the conductor, gamma and pole terms in (10) gives

$$
 -\Re\frac{(L^S)'}{L^S}(\sigma+\mathrm i y)
 \le \delta\frac{x}{x^2+y^2}+C n H_k(y)
       -\sum_\rho\Re\frac{1}{\sigma+\mathrm i y-\rho}.
 \tag{12}
$$

Here $\delta\Re(1/z)$ is in the error. The zeros on the right belong to the **full** completion. Retaining the height in the pole term will matter for real characters.

### The auxiliary squares

**Lemma.** Suppose A holds through $2J+8$. In the fixed-prime setting of §1, every zero for a nontrivial pair with $k\le J$ satisfies

$$
 1-\beta\ge\frac{c_S}{D^2(k+1)^2 H_k(\gamma)}.
 \tag{13}
$$

*Proof.* Fix a target $V=\chi_\tau U_k$ and a zero $\beta+\mathrm i\gamma$. At $p^r$ with $p\notin S$ evaluate characters at $(C_p^r,r\theta_p)$ and put $z=p^{-\mathrm i r\gamma}$. Consider a square $|P|^2$ with $P$ a sum of characters times powers of $z$. All multiplicities in the expansion are nonnegative integers by finite tensor decomposition and the weight-string identity

$$
 U_a U_b=\sum_{j=0}^{\min(a,b)} U_{a+b-2j}.
$$

Multiply by $(\log p)p^{-r\sigma}$ and sum over $p,r$. By the good coefficient formula a term $z^h\chi_\eta U_b$ gives the negative logarithmic derivative at height $h\gamma$. Taking real parts, the **total** is nonnegative. The sum of the ranks, with multiplicities, is the square of the value of $P$ at both identities and phase one.

We seek three unshifted copies of the trivial character and at least two copies each of $zV$ and $z^{-1}\bar V$. The latter give four zero contributions in (12), since the conjugate completion has the conjugate zero. These are multiplicities in the character expansion. They remain valid when $\gamma=0$ or $V$ is real.

* For $k\ge1$ and $V\ne U_2$, take $P=1+U_2+zV$. These are three distinct underlying irreducibles, hence there are three diagonal trivial terms and no shifted trivial terms. The product $U_2U_k$ contains $U_k$ even for $k=1$, giving a second copy in each cross term.
* For $V=U_2$, take $P=U_2+z(1+U_4)$. The three underlying characters are distinct again. Now $U_2(1+U_4)=2U_2+U_4+U_6$. Reusing the first square here would have introduced shifted poles.
* For $k=0$ and $d_\tau>1$, first choose a constituent $\eta\ne\mathbf1,\tau$ of $\tau\otimes\bar\tau$. Otherwise the dimension would satisfy $d_\tau^2=1+b d_\tau$ for an integer $b$, impossible. Take $P=1+\chi_\eta+z\chi_\tau$. By reciprocity $\bar\eta\otimes\tau$ contains $\tau$. The choice of $\eta$ rules out shifted trivial terms.
* For a nonreal linear character $\chi=\chi_\tau$ at $k=0$, take $P=1+z\chi+z^2\chi^2$. The three characters are distinct even at order three. The two adjacent products give two copies at each target height.

In the first case the largest angular degree is at most $\max(4,k+2,2k)$, in the second it is 8, and the other two cases use degree zero. Thus the $(2J+9)\#\widehat G$ pairs in A through $2J+8$ cover every constituent. All shifts have $|h|\le2$, the corresponding height costs are $O(H_k(\gamma))$, and the value of $P$ at the identities is $O(D(k+1))$. Discard all negative zero terms except the four indicated ones. With $A_1=D^2(k+1)^2 H_k(\gamma)$, (12) gives

$$
 0\le \frac3x-\frac4{x+1-\beta}+C A_1.
$$

Choose $x=c_1/A_1\le1$ with $C c_1<1/4$. If $1-\beta<x/10$, multiplication by $x$ gives an upper bound $3-40/11+1/4<0$.

It remains to handle nontrivial real linear characters at $k=0$. They are quadratic. In the last square above the two terms at heights $\pm2\gamma$ now contribute an additional $2x/(x^2+4\gamma^2)$, bounded for $|\gamma|\ge1$. Decreasing $c_1$ gives the same conclusion there. For $|\gamma|\le1$ the list of possible quadratic fields is finite. Each is defined by a signed squarefree product of primes in the fixed set $S$. Classical nonvanishing on $\Re z=1$ for the corresponding primitive Dirichlet functions and compactness give a positive gap for this list. This proves (13). $\square$

The finiteness argument cannot be applied with a growing set of ramified primes. Section 7 supplies the replacement in that case.

## 4. From completed zeros to prime averages

Throughout this section $(\tau,k)\ne(\mathbf1,0)$ and $k\le J$. For the contour estimate we need A through $J$ only. We then use either R through $J$ or the region (13) from A through $2J+8$. We derive the needed prime estimates from the preceding bounds so that the height cost of smoothing remains visible.

### A uniform contour estimate

For the smooth sum take $Y=X$, $g=\phi$ and $\Delta=1$. For sharp sums work first on $(Y/2,Y]$ with $Y\ge10$. Convolve $\mathbf 1_{(1/2,1]}$ with a nonnegative smooth bump of integral one supported on $[-\Delta,\Delta]$, obtained by dilation of a fixed bump, where $0<\Delta\le1/10$. This gives $g$ for the logarithmic weight. For plain counting multiply the convolution on its support by $\log Y/\log(Yv)$ at argument $v$. Its support lies in $[1/3,3/2]$, where this multiplier and its first three derivatives are uniformly bounded.

For $\widehat g(z)=\int_0^\infty g(v)v^{z-1}\,dv$ we have throughout $-1/4\le\Re z\le2$,

$$
 |\widehat g(z)|\ll
 \frac{1}{(1+|\Im z|)(1+\Delta|\Im z|)^2}.
 \tag{14}
$$

In the variable $w=\log v$, the first and third derivatives of $e^{\sigma w}g(e^w)$ have $L^1$ norms $O(1)$ and $O(\Delta^{-2})$. Indeed the first derivative of the convolution is a difference of translated bumps and the third uses their second derivatives. The trivial estimate and integration by parts once and three times give (14).

Set $H_*=B+\log(k+2)$, $d=\log(1/\Delta)$ and $m_0=\#\{j\mid\mu_j=0\}$. With the full zeros of $\Xi$,

$$
 \begin{aligned}
 \sum_{r\ge1}a_{\tau k}(r)g(r/Y)
 &=-\sum_\rho Y^\rho\widehat g(\rho)-m_0\widehat g(0)\\
 &\quad+O\big(nY^{-1/4}(1+d)(H_*+d)\big).
 \end{aligned}
 \tag{15}
$$

Start by Mellin inversion of $(-L'/L)(z)Y^z\widehat g(z)$ on $\Re z=2$. Move to $\Re z=-1/4$. Reflection gives $|L'/L|\ll nH_k(\Im z)$ on the new line by the absolutely convergent dual series at $5/4$, (7) and Stirling. The nonnegative half-integer shifts keep this line at distance at least $1/4$ from all gamma poles. Among the points crossed, only $z=0$ can give a pole of a gamma factor. Since $\delta=0$,

$$
 \operatorname{ord}_0 L=\operatorname{ord}_0\Xi+m_0.
$$

The completed zero sum already includes the first term, if present. The additional residue is $-m_0\widehat g(0)=O(n)$. This argument needs no assertion of endpoint nonvanishing for the auxiliary pairs.

For the horizontal segments choose heights in $[T,T+1]$ and $[-T-1,-T]$, $T\ge3$, at distance at least $c/(nH_k(T))$ from every zero ordinate. By (11) on the enlarged intervals the excluded lengths are less than one for small absolute $c$. At such a height $y$ subtract the full Hadamard logarithmic derivative at $2+\mathrm i y$ from that at $\sigma+\mathrm i y$. This cancels the unknown constant. The zeros with $|\gamma-y|>1$ cost at most

$$
 Cn\sum_{j\ge1}j^{-2}(H_k(y)+\log(2+j))\ll n H_k(y)
$$

by subtraction and (11). The closer zeros cost $O(n^2 H_k(y)^2)$ by the distance choice. The reference derivative and the separate conductor and gamma derivatives are $O(nH_k(y))$. Cubic decay in (14) therefore kills the horizontal integrals for each fixed choice of data. The squared degree in this justification does not enter the resulting estimate.

Both the integral and the sum over integer bins for $v\ge0$ of

$$
 \frac{H_*+\log(3+v)}{(1+v)(1+\Delta v)^2}
$$

are $O((1+d)(H_*+d))$. Up to $1/\Delta$ sum a logarithm against the harmonic weight. Beyond it each doubling gives a geometric decrease with at most linear growth of the numerator in the doubling index. This bounds the new line as in (15) and proves absolute convergence of the zero sum by (11).

### Removing prime powers and the transitions

First remove all powers of exponent at least two. With $C$ fixed by the support, Chebyshev's bound gives

$$
 \sum_{r\ge2,\ p^r\le CY}\log p
 \ll \sqrt Y+Y^{1/3}\log Y\ll\sqrt Y.
$$

By (7) the cost is $O(n\sqrt Y)$. Removing the remaining first powers in $S$ costs $O(n\sum_{p\in S}\log p)$. Each sharp transition touches $O(1+Y\Delta)$ integers, including possible endpoints, so its cost is $O(n(1+Y\Delta)\log Y)$. For the unweighted sum divide the **whole** local estimate by $\log Y$ after using the modified transform. At a prime $p$ the factor $\log Y/\log p$ then cancels the logarithmic weight.

For both sharp laws sum the intervals with $Y=X2^{-j}\ge\sqrt X$, $j\ge0$. The remaining segment has upper endpoint at most $\sqrt X$, so costs $O(n\sqrt X)$ with the logarithm and $O(n\sqrt X/\log X)$ without it. On the retained intervals $\log Y\ge(\log X)/2$. The three total weights in (1) are asymptotic to

$$
 X\widehat\phi(1),\qquad X,\qquad X/\log X
$$

by the ordinary prime number theorem for fixed $S$. We only use a lower bound of half the corresponding main term.

### Critical-line estimate

Under R the zero sum in (15) has absolute value at most

$$
 C n\sqrt Y(1+d)(H_*+d)
 \tag{16}
$$

by the same bin estimate, since $|Y^\rho|=\sqrt Y$. The fixed smooth transform has $d=0$, so there is no $\log Y$ cost in (16). For a sharp interval take $\Delta=Y^{-1/2}$ for large $X$. The transition cost is absorbed by the right side of (16). The same expression absorbs $O(n\sum_{p\in S}\log p)$ on each block since $H_*\ge B$. Summing $\sqrt Y$ geometrically and normalizing gives, using the dual finite character for $b_{\tau k}$,

$$
 |b_{\tau k}|\ll
 \frac{d_\tau(k+1)}{\sqrt X}L_X(B_X+\log(k+2))
 \qquad ((\tau,k)\ne(\mathbf1,0),\ k\le J).
 \tag{17}
$$

This proof uses (11) for the indicated pairs only. Neither the auxiliary squares nor a family estimate for strip growth is needed.

### Estimate without R

Set $Y_0=\log X$. The choice in (3) balances the heat tail at $tJ^2$ with the saving from the zero-free region at height $e^s$. Indeed $J^2$ is of order $s/t$ and the strip then saves an exponent of order at least $tY_0/(M^2s^2)$, equal to $s$ on our scale. To include the refinement of (3), first suppose only $s\ge\log Y_0$, where $s^3=tY_0/M^2$. Then

$$
 s\le Y_0^{1/3},\quad M^2/t=Y_0/s^3,\quad
 J+1\le3\sqrt{s/t},\quad
 B+\log(J+2)\ll s,\quad D^2(J+1)^2\ll M^2s/t.
$$

In particular $M,J,1/t$ are bounded by fixed powers of $Y_0$. These constants are chosen before any endpoint constant $c_*$. Take $T=e^s$. For $|\gamma|\le T$ and $Y\ge\sqrt X$, (13) gives

$$
 (1-\beta)\log Y\gg\frac{tY_0}{M^2s^2}=s.
$$

Use $\Delta=1$ for the smooth case and $\Delta=e^{-s/2}$ for the sharp intervals. Up to $T$, (11) and the first decay factor of (14) bound the zero contribution in (15) by $O(nY(1+s)^2 e^{-c_1s})$. In the shell $2^jT<|\gamma|\le2^{j+1}T$ there are $O(n2^jT(H_*+s+j))$ zeros. Using both factors of (14) and $Y^\beta\le Y$, the total above $T$ is

$$
 \ll nY(\Delta T)^{-2}(H_*+s)\ll nY e^{-s}(H_*+s).
$$

After division by $nY$, the sharp transition costs $O((e^{-s/2}+Y^{-1})Y_0)$. The line integral, the correction at zero, prime powers and excluded primes together cost $O(Y^{-1/3})$ after this division for large $X$. The sharp sums use $\sum Y\le2X$ and the normalization already described. The discarded segment is negligible since $s\le Y_0^{1/3}$. Thus for some uniform $c_2>0$ we have $|b_{\tau k}|\ll nY_0^3 e^{-c_2s}$ before absorbing powers of $Y_0$.

In (3) we have $s\ge Y_0^{2\epsilon/3}$. Decreasing the exponential constant gives

$$
 |b_{\tau k}|\ll d_\tau(k+1)e^{-c_3s}
 \qquad ((\tau,k)\ne(\mathbf1,0),\ k\le J).
 \tag{18}
$$

At the refined endpoint we retain the factor $Y_0^3$ until the final summation.

## 5. Summing the characters

The finite characters are orthonormal and complete for $q$. Multiplication by $\sin\theta$ reduces the angular assertion for $\mu$ to the sine basis on $[0,\pi]$. The radial Laplacian on the unit three-sphere is $\partial_\theta^2+2\cot\theta\,\partial_\theta$, with eigenvalue $-k(k+2)$ on $U_k$. Heat preserves constants and is positive by the maximum principle. Thus it acts on probabilities without moving mass between finite classes.

We recall the heat identity of [Lee, Theorem 6.3][lee]. For any input probability, $|b_{\tau k}|\le d_\tau(k+1)$ by the character bounds. The density series

$$
 \sum_{\tau,k}e^{-tk(k+2)}b_{\tau k}\chi_\tau(C)U_k(\theta)
$$

converges absolutely and uniformly for each $t>0$, by comparison with $|G|\sum_{k\ge0}(k+1)^2 e^{-tk(k+2)}$. Testing on the product characters identifies the heated measure since polynomials in $\cos\theta$ are uniformly dense in the continuous angular functions. Parseval gives

$$
 u=\sum_{\tau,k}'e^{-2tk(k+2)}|b_{\tau k}|^2.
 \tag{19}
$$

Jensen under $\lambda_t$ gives $\mathrm{KL}\le\log\int f^2\,dQ=\log(1+u)\le u$, and Cauchy–Schwarz gives $\mathrm{TV}\le\sqrt u/2$.

For $k>J$ we have $k\ge J+1$ by integrality. Use $k(k+2)\ge(J+1)^2$ for one half of the exponent and $k(k+2)\ge k^2$ for the other. Thus

$$
 \sum_{\tau,\ k>J}e^{-2tk(k+2)}|b_{\tau k}|^2
 \ll |G|t^{-3/2}e^{-t(J+1)^2}.
 \tag{20}
$$

Indeed on $j\le k\sqrt t<j+1$ there are at most $2/\sqrt t$ indices, $k+1\le(j+2)/\sqrt t$ and $e^{-tk^2}\le e^{-j^2}$. On the same block $\log(k+2)\le\log(2/\sqrt t)+\log(j+2)$. Consequently, for $A_0\ge1$,

$$
 \sum_{k\ge0}(k+1)^2e^{-2tk(k+2)}(A_0+\log(k+2))^2
 \ll t^{-3/2}(A_0+\log(2/\sqrt t))^2.
$$

In both estimates the sum of squared dimensions is exactly $|G|$. There is no further character count or reciprocal class mass in this joint norm.

**Proof of Theorem 2.** Square (17) and use $\sum_{k\le J}(k+1)^2\le(J+1)^3$ for the first bound in (5). For the second, apply the last block estimate with $A_0=B_X$ to the controlled part of (19), then add (20). For the specified growing cutoff the tail multiplier is at most $X^{-2}$. Under the power bounds on $M,t$, (9) gives $|G|t^{-3/2}\ll X^{4a+3b}$ and $B_X+\log(2/\sqrt t)\ll1+\log X$. This proves (6). At fixed $M,t$ the smooth factor $B_X+\log(2/\sqrt t)$ stays bounded. $\square$

**Proof of Theorem 1.** Equation (18) gives $\mathcal D_J\ll |G|(J+1)^3e^{-2c_3s}$. The controlled part of (19) is at most $\mathcal D_J$ and $t(J+1)^2\ge s$. For clarity, already under $s\ge\log Y_0$ we have

$$
 |G|(J+1)^3\ll Y_0^2\sqrt t\,s^{-9/2},
 \qquad |G|t^{-3/2}\le Y_0^2\sqrt t\,s^{-6},
 \qquad Y_0=\log X.
$$

This follows by substituting $M^2=tY_0/s^3$ into $|G|\le M^4$. Under (3) all polynomial costs are absorbed by decreasing the positive exponential constant. For the refinement use the provisional bound before (18), giving

$$
 \mathcal D_J+u\ll Y_0^8 e^{-2c_2s}+Y_0^2e^{-s}.
$$

Choose $c_*$ so small that $c_*^{-2/3}\min(2c_2,1)>10$. Then $s\ge c_*^{-2/3}\log Y_0$ absorbs the powers with room even for one more factor $|G|\le Y_0^2$. The information bounds following (19) give (4), with a further decrease of the exponent for TV. $\square$

### Conditioning on a class

Let $f_C(\theta)=f(C,\theta)$ and $m_C=\int f_C\,d\mu=\lambda(C)/q(C)$, using $\lambda(C)$ for the marginal. Retaining one term in the integral over classes and splitting off its mean gives

$$
 \|f_C-m_C\|_{L^2(\mu)}^2+(m_C-1)^2
 \le \frac{u}{q(C)}.
 \tag{21}
$$

If $h_C=\sqrt{u/q(C)}<1$, then $m_C\ge1-h_C>0$ and $\|f_C/m_C-1\|_2\le h_C/(1-h_C)$. In fact the conditional chi-square is at most $h_C^2/(1-h_C^2)=u/(q(C)-u)$. Indeed (21) gives a variance at most $h_C^2-(m_C-1)^2$, and

$$
 h_C^2m_C^2-(1-h_C^2)\big(h_C^2-(m_C-1)^2\big)
 =(m_C-1+h_C^2)^2\ge0.
$$

Divide the variance by $m_C^2$ to obtain the claim.

Uniform conditioning thus follows when $|G|u=o(1)$, since the smallest reference mass is exactly $1/|G|$. This holds in Theorem 1 and, for example, under $8a+3b<1$ in Theorem 2. Joint convergence alone does not guarantee that every class occurs. For example, omit a class of mass $q_0\to0$ from $Q$ and renormalize. Heat leaves this law unchanged and $u=q_0/(1-q_0)\to0$.

## 6. What a finite sample can cover

The angular displacement estimate behind the obstruction also relates heat to the original sample. For a heat step starting anywhere, let $d$ be the geodesic distance moved on the unit sphere. By translation invariance and the eigenfunction $U_1/2$ started at the identity,

$$
 \mathbb E(1-\cos d)=1-e^{-3t}\le3t,\qquad
 \Pr(d>r)\le\frac{3\pi^2 t}{2r^2}\quad(0<r\le\pi).
$$

Here $1-\cos r\ge2r^2/\pi^2$. The angle is the distance to the identity, so its change is at most $d$. For any intervals $I_C\subset[0,\pi]$, compare the raw event with its heated enlargement and erosion by $r$ on each class. The reference mass within $r$ of the endpoints is $O(r)$ after averaging by $q$, since $\mu$ has bounded density. More precisely, except on the displacement event $d>r$, membership before the step implies membership in the enlargement afterwards. Membership in the erosion afterwards implies membership before the step. Taking both comparisons with $Q$ gives, with arbitrary endpoint conventions,

$$
 \left|\lambda\{(C,\theta)\mid \theta\in I_C\}
      -\sum_C q(C)\mu(I_C)\right|
 \le\mathrm{TV}+O(r+t/r^2).
 \tag{22}
$$

For $t\to0$ one may take $r=t^{1/3}$. This concerns interval tests even though the raw sample stays singular.

**Proof of the sampling obstruction.** By open image let $I_E$ bound the index of the actual image in the full matrix group at every level. For $g\in G$,

$$
 q(C_g)=\frac1{|\operatorname{Cent}_G(g)|}\le\frac{4I_E}{M^2}.
$$

Indeed if $g$ is nonscalar modulo $\ell^m$, write $g=aI+\ell^h A$ with $h$ maximal, lifting $A$ to level $\ell^m$. Then $A$ is nonscalar modulo $\ell$. The quadratic algebra of §2 generated by $A$ commutes with $g$ and supplies at least $M^2/4$ units. For a scalar the whole group commutes. Intersection with $G$ costs at most the index $I_E$.

For each of the at most $P$ atoms take an angular interval of radius $R\sqrt t$ about it on its own class, with $R\ge1$. Let $A_R$ be the union and write $\alpha=\lambda_t(A_R)$, $v=Q(A_R)$. The displacement bound and the maximum class mass give

$$
 \alpha\ge1-\frac{3\pi^2}{2R^2},\qquad
 v\le\frac{16 I_E}{\pi}\frac{P R\sqrt t}{M^2}.
$$

The first estimate is automatic for radius greater than $\pi$. It uses the weights only through their sum, while the second uses the number of atoms. At a fixed sufficiently large $R$, Cauchy–Schwarz gives $1+u=\int f^2\,dQ\ge\alpha^2/v\gg M^2/(I_E P\sqrt t)$. When $P\sqrt t/M^2\to0$, let $R$ grow slowly enough that $v\to0$. Then $\mathrm{TV}\ge\alpha-v\to1$. Jensen on the event and its complement gives

$$
 \mathrm{KL}\ge\alpha\log(\alpha/v)
 +(1-\alpha)\log((1-\alpha)/(1-v))
 \ge\alpha\log(1/v)-\log 2\longrightarrow\infty.
$$

For (1) the number of sample points is at most the number of primes up to a fixed multiple of $X$, hence $P\ll_\phi X/\log X$. This proves the assertion in §1. $\square$

## 7. Uniformity for general division levels

Allow any integer $M\ge2$, take $K=\mathbb Q(E[M])$ and its actual group $G$, and set $S=S_0\cup\{p\mid p\text{ divides }M\}$ with $S_0$ fixed and containing all bad primes. Define

$$
 D_0(M)=M\prod_{p\mid M}(1+1/p).
$$

**General level version.** In Theorem 1, including its endpoint refinement, replace $M$ by $D_0(M)$ in the size restriction and in the definition of $s$. Recompute $J$ from this $s$ and require A through $2J+8$. In Theorem 2 keep the actual $M$ and require A and R through $J$. For (5) require the chosen total weight to be at least half of $X\widehat\phi(1)$, $X$ or $X/\log X$, respectively, in the order of (1). The constants in both theorems are independent of the prime divisors of $M$, with fixed data $E,S_0$, the weight and, when used, $\epsilon$. In the sampling statement replace $M^2$ by $\varphi(M)^2$, where $\varphi$ is Euler's totient. In particular the sufficient condition for $\mathrm{TV}\to1$ for (1) becomes $X\sqrt t/(\varphi(M)^2\log X)\to0$.

Indeed the lost weight from $S$ is $O(1+\log M)$ for each law, so the denominator condition is automatic in the stated logarithmic and polynomial ranges. The different calculation still gives $B\ll 1+\log M$. The bounds $|G|\le M^4$ and

$$
 D_0(M)\le M\sum_{d\mid M}\frac1d\le M(1+\log M)
$$

show why the sufficient exponents $a+b<1/2$ and $4a+3b<1$ are unchanged. For the former choose $\epsilon$ strictly inside the available slack. The product of the centralizer lower bounds in §6 is at least $\prod_{p^j\parallel M}p^{2j}(1-1/p)^2=\varphi(M)^2$ in the full group. Intersection costs at most the adelic open image index. This proves the stated sampling modification.

Two points still require proof for Theorem 1. We need $D\le D_0(M)$ and (13) with $D_0(M)$ in place of $D$. Once these are known, §§4–5 apply with $M$ replaced by $D_0(M)$ in the scale, since $|G|\le D_0(M)^4$.

### A degree bound with uniform local constants

By the Chinese remainder theorem, irreducibles of the full matrix group are tensor products over prime powers. Restriction by reciprocity as in §2 suffices for the actual subgroup, which need not be a product. We prove the local degree bound $p^j(1+1/p)$ for $F_j=\mathrm{GL}_2(\mathbb Z/p^j\mathbb Z)$.

At $j=1$ let $U$ be the upper unitriangular group. A nonzero $U$-fixed space contains an eigenline for the diagonal group. Its translates span and the Borel has index $p+1$. If there are no fixed vectors, each nontrivial character $\psi$ of $U$ occurs at most once. To see this set

$$
 e_\psi=\frac1{|U|}\sum_{u\in U}\overline{\psi(u)}u
 \quad\text{in }\mathbb C[F_1].
$$

Reflection in the antidiagonal is a complex-linear anti-involution on the group algebra fixing $U$ pointwise. Each $U$ double coset with nonzero lower-left entry has an antidiagonal representative by row and column addition. The others have diagonal representatives. For a nonscalar diagonal $g$, conjugation by $g$ changes $\psi$ since the field is prime, so $e_\psi g e_\psi=0$. All surviving representatives are fixed by reflection. Their corners span $e_\psi\mathbb C[F_1]e_\psi$ since left and right $U$ factors act there by scalars. Thus this algebra is fixed pointwise by an anti-involution and is commutative. In each irreducible matrix block the corner is the full matrix algebra on the $\psi$-space, proving the multiplicity assertion. This gives degree at most $p-1$ in the second case.

For $j\ge2$ use the congruence groups of §2 with $\ell=p$, $m=j$, $a=\lfloor j/2\rfloor$, $r=j-a$ and $H=\Gamma_r$. If $A$ is scalar modulo $p$, the determinant twist of §2 and induction apply. Otherwise let $W$ be the $\lambda_A$-space. Its stabilizer is

$$
 J_0=C\Gamma_a,\qquad C=(\mathbb Z/p^j\mathbb Z)[\widetilde A]^\times,
$$

where $C$ denotes the units of the algebra generated by $\widetilde A$. In fact the stabilizer is the inverse image of the centralizer of $A$ modulo $p^a$ by the trace pairing. Modulo $p$ a nonscalar endomorphism has a vector independent of its image, since an endomorphism preserving every line is scalar. This cyclic basis lifts through every level. An endomorphism commuting with $\widetilde A$ is determined by the image of that vector and hence is a polynomial of degree at most one in $\widetilde A$. Units lift as in §2. Consequently

$$
 [F_j:J_0]\le
 \frac{p^{4a}(1-1/p)(1-1/p^2)}{p^{2a}(1-1/p)^2}
 =p^{2a}(1+1/p).
$$

The representation on $W$ is irreducible for $J_0$. Translates of any proper nonzero invariant subspace would yield a proper nonzero subrepresentation in the direct sum of the orbit spaces. For even $j$, $J_0=CH$ and the character extension of §2 gives $\dim W=1$.

Suppose $j=2a+1$. Put $V=\Gamma_a$ and let $C_1$ consist of the elements of $C$ scalar modulo $p$. They act by scalars on $W$. Indeed for $c\in C_1$, $x=1+p^aY\in V$,

$$
 cxc^{-1}x^{-1}\equiv 1+p^a(cYc^{-1}-Y)\pmod {p^{2a+1}}.
$$

The difference in parentheses is divisible by $p$, so all omitted terms vanish and the commutator lies in $H$. Its character is one since $\operatorname{tr}(\widetilde A(cYc^{-1}-Y))=0$ modulo $p^{2a+1}$ before division by $p$. After division the trace is zero modulo $p^a$, as required by $\lambda_A$. It follows that $c$ commutes on $W$ with $V$ and with $C$. Apply Schur's lemma to $J_0=CV$.

Identify $V/H$ with the additive matrices modulo $p$. The commutator of two lifts is $1+p^{2a}[Y,Z]$ modulo $p^{2a+1}$, giving the character pairing

$$
 (Y,Z)\longmapsto
 \exp(2\pi\mathrm i\operatorname{tr}(\bar A[Y,Z])/p)
$$

with $\bar A$ the reduction of $A$. By cyclicity of trace and the perfect trace pairing on **all** matrices, the radical is exactly the two-dimensional centralizer of $\bar A$. Its inverse image is $R_0=H(C\cap V)$, since the polynomials in $\bar A$ lift to polynomials in $\widetilde A$. Here $C\cap V\subset C_1$, so $R_0$ acts on $W$ by a common scalar character.

For an irreducible $V$-summand, the character vanishes off $R_0$ by conjugating with an element giving nontrivial commutator character. On $R_0$ its modulus equals its dimension. Character norm one gives dimension $\sqrt{[V:R_0]}=p$, and the characters of all summands coincide. Write $W=W_0\otimes\mathbb C^e$ for this isotypic action. The quotient $C/C_1$ is cyclic. Modulo scalars it is a quotient of a finite field unit group in the field case, a copy of $\mathbb F_p^\times$ in the split case, and the additive group of $\mathbb F_p$ in the dual-number case. A lift of a generator acts by an intertwiner on $W_0$ times an invertible operator on the multiplicity space, by Schur's lemma. An eigenline of the latter would give a proper $J_0$-submodule if $e>1$. Thus $\dim W=p$. Multiplying by the orbit size proves the local bound also for odd $j$, including $p=2$.

### Quadratic zeros with varying ramification

It remains to justify (13) for the varying real linear characters. The conductor $F$ of the primitive quadratic character $\chi$ divides $8\prod_{p\in S,\ p\ne2}p$, so $F\ll M$ and $\log F\ll B$. For $|\gamma|\ge c_0/B$ take $P=1+z\chi+z^2$ as in §3. The sum of ranks in the square is exactly nine. Thus the error in (12) summed over the square is $O(H_0(\gamma))$ independently of $D$. Put $x=c_1/H_0(\gamma)$. The extra pole term satisfies

$$
 x\frac{2x}{x^2+4\gamma^2}\le\frac{c_1^2}{2c_0^2}.
$$

After fixing a small $c_0>0$, choose $c_1$ sufficiently small. The three-versus-four inequality still excludes $1-\beta<x/10$.

Consider $|\gamma|<c_0/B$ and $\beta>1-c_0/B$. At the real point $1+x$, $x=10c_0/B$, add (12) for $\zeta$ and $L(z,\chi)$. The left side is nonnegative because $1+\chi(p)^r\ge0$ at the retained prime powers. The pole and error terms give at most $1/x+O(B)$. Two zeros of the full completions in this box, counted with multiplicity across both functions, would contribute at least

$$
 \frac{2x}{(1.1x)^2+(0.1x)^2}>\frac{1.6}{x}.
$$

This is impossible for sufficiently small absolute $c_0$. Conjugation therefore forces any zero of the quadratic function in the box to be real and simple.

For such a zero the quadratic class number formula gives $L(1,\chi)\gg F^{-1/2}$. The class number is positive, the imaginary quadratic unit group has bounded order and the real quadratic regulator is bounded below. Indeed a real quadratic unit greater than one has integral trace and norm $\pm1$, bounding it away from one. The real zero lies in $(0,1]$, where the conductor and gamma factors are finite and nonzero. On $1-c_0/B\le\sigma\le1$, $F^{1-\sigma}=O(1)$. The first $F$ terms of the differentiated series give $O((1+\log F)^2)$ in absolute value. Partial summation using character sums bounded by $F$ gives $O(F^{1-\sigma}(1+\log F))$ for the rest. The mean value theorem gives

$$
 1-\beta\gg\frac{1}{\sqrt F(1+\log F)^2}
 \gg\frac{1}{D_0(M)^2 B}.
$$

Outside the box at these small heights the required gap is immediate. This proves the general level version. The moving quadratic argument does not assume a uniform fixed gap from one.

## 8. Scope of the Lean companion

[`FrobeniusHeat.lean`](FrobeniusHeat.lean) imports only `Init` in Lean 4.34.1. It works over a linearly ordered field with a finite list of labels. In `FrobeniusHeat` take coefficient magnitudes with **zero substituted at the constant pair**. Write $S_d=\sum_i d_i^2$. For the bounds through $J$ assume $0\le b_{ik}\le d_i(k+1)cL(k+2)$ with $c\ge0$, and above $J$ assume $0\le b_{ik}\le d_i(k+1)$. On positive integers $L$ is nonnegative, nondecreasing and satisfies $L(mn)\le L(m)+L(n)$. The multiplier $D'$ is nonnegative and nonincreasing with $D'(0)=1$ and $D'(a+b)=D'(a)D'(b)$. For an integer $H>0$ with $32D'(H^2)\le1$, the resulting bounds, with the projection hypotheses below for $u$, are

$$
 \mathcal D_J\le S_d(J+1)^3[cL(J+2)]^2,\qquad
 u\le 2S_d H^3\big([cL(2H)]^2+D'((J+1)^2)\big).
$$

* [`modeMass_le`](FrobeniusHeat.lean#L110-L116) and [`moment_le`](FrobeniusHeat.lean#L129-L147) give the degree and moment bounds. [`heatEnergy_le`](FrobeniusHeat.lean#L335-L346) bounds every finite prefix $0\le k<N$ by the second right side. [`heatTail_le`](FrobeniusHeat.lean#L349-L369) needs only the bounds above $J$ and omits the first term in parentheses. For the paper take $D'(a)=e^{-ta}$, $H=\lceil2/\sqrt t\rceil$. Then $32D'(H^2)\le32e^{-4}<1$ and $H^3\le27t^{-3/2}$. In (17) take $c=C L_X/\sqrt X$ and $L(a)=B_X+\log a$ for $a\ge1$. In (18) take $c=C e^{-c_3s}$ and $L=1$, with $C$ a suitable constant in each case.
* [`expansion_coefficient`](FrobeniusHeat.lean#L444-L456), [`heatParseval`](FrobeniusHeat.lean#L460-L476) and [`projectionIdentity`](FrobeniusHeat.lean#L494-L512) handle finite orthogonal expansions. [`chiSquare_le`](FrobeniusHeat.lean#L526-L556) gives the bound for $u$ given a positive semidefinite symmetric bilinear pairing, distinct labels, orthonormal modes, the heated coordinates of $f-1$ and mean-square approximation by finite expansions. Indeed, use the real part of the complex inner product. For each nonzero coefficient multiply the corresponding product character by $b_{\tau k}/|b_{\tau k}|$, using phase one at zeros. This preserves orthonormality and makes the coordinates of $f-1$ the damped magnitudes with the constant slot zero. Uniform convergence in §5 supplies the required approximation.
* [`Pairing.cauchy`](FrobeniusHeat.lean#L569-L583), [`eventDiscrepancy`](FrobeniusHeat.lean#L593-L611) and [`eventVariation`](FrobeniusHeat.lean#L615-L622) use the same type of positive semidefinite pairing. For an event they give squared error at most $q(1-q)u\le u/4$ under the pairing identities $\langle a,1\rangle=\langle a,a\rangle=q$ for the indicator and $\langle f,1\rangle=\langle1,1\rangle=1$. Taking a supremum over events is a separate step. [`componentSplit`](FrobeniusHeat.lean#L646-L655) and [`conditionalComponent`](FrobeniusHeat.lean#L679-L700) use nonnegative class weights and a unit constant to give (21) and, if $u<q(C)$, positive class mass and conditional chi-square at most $u/(q(C)-u)$.
* [`samplingCover`](FrobeniusHeat.lean#L745-L763) and [`samplingObstruction`](FrobeniusHeat.lean#L768-L789) use a list of $P$ samples with nonnegative weights summing to one. The reference and transition masses vanish on the empty set, dominate each part of a union and are subadditive. Given window hit probabilities at least $1-\eta\ge0$, reference masses at most $q_i w$ with $w\ge0$ and $q_i M^2\le4I_E$, the union has mixture mass at least $1-\eta$ and reference mass times $M^2$ at most $4I_E P w$. If every indicator has squared norm equal to its reference mass and pairing against the normalized density equal to its mixture mass, Cauchy–Schwarz for the same pairing gives the second theorem’s bounds $(\alpha-v)M^2\ge(1-\eta)M^2-4I_E P w$ and $(1+u)4I_E P w\ge(1-\eta)^2M^2$. In §6 use $w=4R\sqrt t/\pi$ and $\eta=3\pi^2/(2R^2)$ with $R$ sufficiently large.

The specialization of the multiplier and cost, the prime estimates, group theory, heat kernel, orthogonality and approximation hypotheses, geometric window bounds, entropy and asymptotic conclusions are supplied by the paper.

## 9. Comparison and sources

**Lee.** Lee Byoungwoo, [*Mixed Frobenius Character Energies for Joint Chebotarev–Sato–Tate Data*][lee], subtitle *Normally Monomial Realizations and Heat-Smoothed Entropy Decay*, v0.6r2, 2 August 2026, [§18][lee18] and [§19][lee19].

Proposition 5.3, Theorem 6.3 and Corollary 6.4 give raw singularity, the heat identity and the information bounds. Propositions 8.1–8.2 treat the mixed trace and invariants. Theorem 11.2 and Proposition 12.1 already square and sum the coefficients and retain the full heat tail. The growing angular cutoff also occurs in the fixed-field arguments.

Assumptions 9.1 and 12.2 include a zero hypothesis and zero count, with uniform explicit-formula constants and polynomial growth of the log conductor in the all-degree version. Theorem 12.3 gives $O(X^{-1}\log^2 X)$ for fixed field, fixed positive time and smooth weight. Remark 12.4 sets aside varying time. Let $B_L\ge1$ be the exponent in Lee's (12.3). Under his uniform bounds, apply the block argument of §5 to the squares of his (11.3) in his (6.4). For a fixed field this gives

$$
 u\ll X^{-1}\left(t^{-B_L-1/2}+(\log X)^2t^{-3/2}\right)
 \qquad(0<t\le1).
$$

Indeed $(k+1)^{2B_L}$ contributes $O(t^{-B_L-1/2})$ after summation, and the term with $(\log X)^2$ uses the power two of $k+1$. Thus some shrinking times already follow at fixed field. Moreover the proof of Theorem 10.1 on p. 14 explicitly enlarges the zero sum by inserting $X$ in a logarithm. Keeping the smaller bound and the separate errors in the proof of Lemma 10.3, with uniform control in degree, explains the fixed-time smooth saving in (5). The uniformity in both level and degree requires the estimates of §§2–4.

Theorems 1.1 and 16.10 give decay for fixed normally monomial groups and fixed heat with sharp logarithmic weights without a critical-line assumption. Theorem 16.11 gives qualitative joint distribution. In the fixed abelian case Theorem 13.4 gives $\exp(-c_t(\log X)^{2/5})$, faster at fixed time than the exponent $1/3$ in (4). Even a decreasing-time range is implicit in Lee's (13.4)–(13.6) for sharp logarithmic weights. For fixed modulus put $Y_0=\log X$, $s_0=(tY_0)^{1/3}$ with $s_0$ growing as a positive power of $Y_0$ or faster. The cutoff of order $\sqrt{Y_0}/s_0$ lies inside Lee's range. The three saving exponents in Lee's (13.5) are then at least constant multiples of $\sqrt{Y_0}s_0$, $s_0^2/\log Y_0$ and $Y_0^{1/4}\sqrt{s_0}$, respectively. Each dominates $s_0$. At this cutoff the exponent in the heat tail is of order $tY_0/s_0^2=s_0$. Polynomial factors in $Y_0$ are absorbed. This argument uses the fixed modulus in degree zero via Lee's (13.6).

**Amri.** Mohammed Amin Amri, [*Effective Chebotarev-Sato-Tate distribution for abelian varieties with applications*][amri], arXiv 2610.36464v2, (3.1), Conjecture 3.4, Lemma 3.1 and Proposition 3.1.

For a non-CM elliptic curve over $\mathbb Q$ the Zariski closure in §2 is connected on the elliptic factor, so Amri's connectedness field is $\mathbb Q$ and the disjointness condition is automatic. His arithmetic Frobenius gives $\chi_\tau(C_p^{-1})=\overline{\chi_\tau(C_p)}$, as needed for our coefficient. Choose his auxiliary prime to divide $M$ so his excluded set is contained in $S$. For the standard representation $V$ of $\mathrm{SU}(2)$, the inclusion $\operatorname{Sym}^k V\subseteq V^{\otimes k}$ allows the choice

$$
 w_\chi=k,\qquad d_{\chi,\xi}=d_\tau(k+1)=n,\qquad
 Q_{E,K}=2N_E|G|\prod_{p\text{ ramified in }K}p.
$$

For a nonconstant pair, assume his Conjecture 3.4 for its completed function, including entire continuation of order one, nonvanishing at 0 and 1, the dual functional equation and the critical-line assertion. His Proposition 3.1 then gives the two sharp errors before normalization as

$$
 \ll n\sqrt X\log\big(Q_{E,K}(X+k)\big)
 \begin{cases}
 \log X & \text{logarithmic weights},\\
 1 & \text{plain counts}.
 \end{cases}
$$

The constants there depend only on the base field and the dimension of the abelian variety. His proposition includes the Abel summation step. Additional excluded primes cost at most $n\sum_{p\in S}\log p$ for log weights and $n|S|$ for counts. For polynomial levels and degrees the logarithm above is $O(\log X)$ since $\prod_{p\text{ ramified in }K}p\le N_E M$ and $|G|\le M^4$. With the denominators of §4 both normalized errors are therefore $O(nX^{-1/2}\log^2 X)$. Thus the sharp power range in (6) also follows under Amri's hypothesis from his character bounds and Lee's summation. The argument here emphasizes the simultaneous estimate without R, the sampling restriction and the smooth height dependence.

### Arithmetic and analytic references

* J.-P. Serre, [*Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*][serre], Inventiones Mathematicae **15** (1972), 259–331, for open image. See also [*Local Fields*](https://doi.org/10.1007/978-1-4757-5673-9), Chapters III, IV and VI, for the different, ramification and Artin conductors.
* J. H. Silverman, [*The Arithmetic of Elliptic Curves*](https://doi.org/10.1007/978-0-387-09494-6), second edition, Chapters V and VII, and [*Advanced Topics in the Arithmetic of Elliptic Curves*](https://doi.org/10.1007/978-1-4612-0851-8), Chapter V, for reduction, good Frobenius and the Tate curve.
* R. Godement and H. Jacquet, [*Zeta Functions of Simple Algebras*][gj], Lecture Notes in Mathematics **260** (1972), for the standard analytic theory. For the classical prime number theorem, Dirichlet functions and quadratic class number formula see H. Davenport, [*Multiplicative Number Theory*](https://doi.org/10.1007/978-1-4757-5927-3), third edition, revised by H. L. Montgomery.
* [`constantterm/gln`, `Challenge.lean`][pin], revision `9924a353b78b2920c20fdf585ae0e302d6206451`. Section 2 links the specific statements assumed and describes the comparison hypotheses.

[lee]: https://zenodo.org/records/21743631/files/Mixed_Frobenius_Character_Energies_v0_6r2.pdf
[lee18]: https://zenodo.org/records/21743631/files/Mixed_Frobenius_Character_Energies_v0_6r2.pdf#page=36
[lee19]: https://zenodo.org/records/21743631/files/Mixed_Frobenius_Character_Energies_v0_6r2.pdf#page=38
[amri]: https://arxiv.org/abs/2610.36464v2
[serre]: https://doi.org/10.1007/BF01405086
[gj]: https://doi.org/10.1007/BFb0070263
[pin]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean
