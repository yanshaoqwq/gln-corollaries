# Simultaneous edge values in all quadratic subfields of a multiquadratic field

**Abstract.** For distinct primes $q_1,\ldots,q_r\in(X,2X]$ in a fixed arithmetic progression, consider the $2^r-1$ quadratic subfields of $\mathbb{Q}(\sqrt{q_1},\ldots,\sqrt{q_r})$. We twist a fixed list of mixed symmetric powers of elliptic curves by the corresponding quadratic characters and study the values at the unitary edge $s=1$. The curves are non-CM and pairwise geometrically nonisogenous. Each mixed power has odd total degree. A pattern specifies, for each mixed power and each nontrivial character, whether the value should be large or small. Under the hypotheses of §2, the largest common signed logarithmic margin for the twisted values in the worst pattern is asymptotic to

$$
\frac{c}{D_r}\bigl(\log\log\log X-\log(r\log 2)\bigr)
\qquad (2\le r=o(\log\log X)).
$$

Here $c$ is a joint trace integral and $D_r$ is a Walsh norm, equal to $(2^r-1)2^{-r/2}$ in even rank. The same asymptotic holds for logarithms relative to the untwisted values, which encode quadratic base change. For $B=\log\log X$ and sufficiently large fixed $C$, it also describes the unscaled interpolation radius at sup-norm tolerance $CB^{-3}/D_r$. Our lower bounds give many prime tuples for each target. For the converse we fix the pattern before deleting the classes occupied by small primes from a dual test. In growing even rank an additive formula determines when the scaled margin loses $c\log(r\log 2)+O(1)$ from $c\log\log\log X$ and when the loss stays bounded.

## 1. Statements

### Curves, fields and coordinates

Let $E_1,\ldots,E_d$ be non-CM elliptic curves over $\mathbb{Q}$, pairwise nonisogenous over $\overline{\mathbb{Q}}$. Fix $k\ge1$ distinct nonzero multi-indices $m(j)\in\mathbb{Z}_{\ge0}^d$ of **odd total degree**. Write $\Pi_j$ for the unitary normalization of

$$
\bigotimes_{i=1}^d\operatorname{Sym}^{m(j)_i} H^1(E_i).
$$

We use the full finite $L$-function, including bad primes. For weight $h=\sum_i m(j)_i$ the edge $s=1$ corresponds to $1+h/2$ in motivic coordinates. The center in unitary coordinates is $1/2$.

Fix a finite set $S$ of primes containing $2$ and every prime of bad reduction of any $E_i$. Put $M=8\prod_{p\in S,\,p>2}p$. For an integer $r\ge1$ let $\boldsymbol{q}$ range over ordered $r$-tuples of distinct primes $X<q_i\le 2X$ with $q_i\equiv1\bmod M$. Set

$$
G=\mathbb{F}_2^r,\qquad G^{\ast}=G\setminus\{0\},\qquad
N=2^r,\qquad \chi_b(g)=(-1)^{b\cdot g}.
$$

For $b\in G^{\ast}$ let $d_b=\prod_{i:b_i=1}q_i$ and let $\xi_b$ be the Kronecker character $\left(\frac{d_b}{\,\cdot\,}\right)$. Our two arrays are

$$
Z_{jb}=\log\frac{L(1,\Pi_j\otimes\xi_b)}{L(1,\Pi_j)},\qquad
Z^{\mathrm{raw}}_{jb}=\log L(1,\Pi_j\otimes\xi_b).
$$

The $L$-values are positive under our hypotheses. The fields $K_b=\mathbb{Q}(\sqrt{d_b})$ exhaust the quadratic subfields of $\mathbb{Q}(\sqrt{q_1},\ldots,\sqrt{q_r})$ without repetition. Quadratic base change gives

$$
Z_{jb}=\log\frac{L(1,\mathrm{BC}_{K_b}\Pi_j)}{L(1,\Pi_j)^2}.
$$

Write $l_j=\log L(1,\Pi_j)$ and let $\mathbf{l}$ have the column $l=(l_j)_{j=1}^k$ at every $b$. Then $Z^{\mathrm{raw}}=Z+\mathbf{l}$.

### The two constants

On $[-2,2]^d$ take the product probability measure $\mu$ with marginal $\sqrt{4-x^2}\,dx/(2\pi)$. Define $U_m$ by $U_m(\cos\theta)=\sin((m+1)\theta)/\sin\theta$ with the continuous endpoint values. For the vector $A=(A_1,\ldots,A_k)$ define its entries and the constant $c$ by

$$
A_j(x)=\prod_i U_{m(j)_i}(x_i/2),\qquad
c=\min_{\substack{v\in\mathbb{R}^k\\ \|v\|_1=1}}\int |v\cdot A(x)|\,d\mu(x).
$$

All entries use the same $x$. For instance $x_1,x_2,x_3,x_1x_2x_3$ can occur together. The polynomials $A_j$ are orthonormal by sine orthogonality with measure $(2/\pi)\sin^2\theta\,d\theta$ in each angle. For $\|v\|_1=1$ this gives

$$
1/k\le\|v\|_2^2=\int (v\cdot A)^2\,d\mu
\le\max_j\|A_j\|_\infty\int|v\cdot A|\,d\mu.
$$

Thus $c>0$, and the minimum exists by compactness.

For $s_b\in\{-1,1\}$ on $G^{\ast}$ define

$$
J_s(g)=\sum_{b\ne0}s_b\chi_b(g),\qquad
D_r=\max_s\mathbb{E}_g|J_s(g)|,\qquad
\mathbb{E}_g=N^{-1}\sum_{g\in G}.
$$

We prove $D_r\asymp\sqrt N$ in §4.1, with $D_1=1$ and $D_r=(N-1)/\sqrt N$ for even $r$. For a single standard trace, $c=\pi^{-1}\int_0^2 x\sqrt{4-x^2}\,dx=8/(3\pi)$. In rank two the three simultaneous twists therefore have worst unscaled leading coefficient $16/(9\pi)$.

### The worst margin and the interpolation radius

Use natural logarithms and put

$$
Y=\log X,\qquad B=\log Y,\qquad L_N=\log N=r\log 2,\qquad H=\log(B/L_N).
$$

The arithmetic assertions of all four theorems assume the hypotheses in §2. Unless otherwise specified, $X$ is sufficiently large and

$$
r\ge2,\qquad N\le Y/B^{12}. \tag{1}
$$

In particular $L_N\le B-12\log B$, $H>0$ and $r=O(B)$. All estimates are uniform in this range with constants depending only on the fixed data unless further dependence is indicated. For $Q=Z$ or $Z^{\mathrm{raw}}$ and a sign array $\sigma\in\{\pm1\}^{k\times G^{\ast}}$ put

$$
t_\sigma(Q)=\min_{j,b}\sigma_{jb}D_r Q_{jb},\qquad
P_Q=\min_{\sigma}\max_{\boldsymbol{q}} t_\sigma(Q(\boldsymbol{q})).
$$

The tuple may depend on the entire pattern. We will also approximate prescribed targets. For $\eta\ge0$ call $R\ge0$ admissible for $Q$ if every real target $t$ with $\|t\|_\infty\le R$ admits a tuple with $\|D_r Q(\boldsymbol q)-t\|_\infty\le\eta$. Write $I_Q(\eta)$ for the supremum of admissible radii, with value zero if there are none. The scaled quantities are $P_Q$ and $I_Q(\eta)$. In the original logarithmic coordinates the margin is $P_Q/D_r$ and the radius at tolerance $\eta/D_r$ is $I_Q(\eta)/D_r$.

For every admissible $R$ and every $\sigma$, approximating $R\sigma$ gives a tuple with $t_\sigma(Q)\ge R-\eta$. Thus $R\le P_Q+\eta$. The convention for the empty case gives $I_Q(\eta)\le\max(0,P_Q+\eta)$. This argument does not require attainment of the supremum. A lower bound on signed margins alone does not give simultaneous approximation.

**Theorem 1 (simultaneous law).** Let $\eta=CB^{-2}$ or $CB^{-3}$ for a sufficiently large fixed $C$. For either array, if $H\to\infty$, equivalently $r=o(B)$, then

$$
P_Q\sim cH,\qquad I_Q(\eta)\sim cH. \tag{2}
$$

For the additive estimates in this range put

$$
V_0=\max(8,N/H),\qquad J_0=\log(B/\log V_0).
$$

In either parity $P_Q$ and $I_Q(\eta)$ are each at least $cJ_0-O(1)$. In **even rank** we have

$$
P_Q=cJ_0+O(1),\qquad I_Q(\eta)=cJ_0+O(1). \tag{3}
$$

In either parity, $H\ge c_0N$ for fixed $c_0>0$ gives $c\log B+O_{c_0}(1)$ for both quantities. For every fixed $r\ge1$ both quantities equal $c\log B+O_r(1)$. Section 8.2 gives the extension to $r=1$.

For **ratios**, if both $H\to\infty$ and $N/H\to\infty$, the two-sided approximation bounds sharpen to

$$
\begin{aligned}
 I_Z(\eta)&\ge cJ_0-o(1) &&\text{in either parity},\\
 I_Z(\eta)&\le cJ_0+c\log 2+o(1) &&\text{in even rank}.
\end{aligned}
$$

Each interpolation lower bound in this theorem comes from an admissible cube of the indicated radius up to the stated error. For each target in that cube there are at least as many tuples as in Theorem 2. The tuples may depend on the target.

### When the growth penalty applies

At fixed rank, replacing $\log B$ by $H$ changes the answer by a bounded amount. In particular, at fixed even rank the **unscaled** worst margin is $c\sqrt N\,\log B/(N-1)+O_r(1)$. At fixed odd rank the corresponding coefficient is $c/D_r$.

For **growing even rank** with $H\to\infty$, (3) makes the loss from $c\log B$ in either scaled quantity equal to

$$
c\log\log V_0+O(1).
$$

This loss is $c\log(r\log 2)+O(1)$ precisely along sequences on which $H\le N^{1-\epsilon}$ eventually for some fixed $\epsilon>0$. Indeed $J_0-H=\log(L_N/\log V_0)$ stays bounded exactly when $\log V_0\asymp L_N$. As $L_N\to\infty$, this is equivalent to $V_0=N/H\ge N^\epsilon$ eventually for some $\epsilon>0$. In this range both quantities are $cH+O_\epsilon(1)$. This covers $H=O(r\sqrt N)$, in particular $H=O(\sqrt N)$, and gives $c(1-\alpha)\log B+O(1)$ for even $r\asymp B^\alpha$, $0<\alpha<1$.

The loss is bounded exactly when $N/H=O(1)$ in this growing even regime. Intermediate losses occur. For example $H=N/\log N$ gives $c\log\log\log N+O(1)$. On taking $\log B=N^2$ and $r\to\infty$, condition (1) holds and $H=N^2-\log L_N$. Here the loss is bounded in **both** parities although $c\log(r\log 2)$ diverges.

For **growing odd rank**, (2) controls relative error. The error in the one-sided obstruction (30) depends on the convergence of finite Walsh maxima, from which we draw no general $O(1)$ additive bound. Two-sided approximation permits a different test. For example, §6.2 proves $I_Q(\eta)=cH+O_\epsilon(1)$ for either parity if $H\to\infty$ and $H\le N^{1/2-\epsilon}$ with fixed $\epsilon>0$. The distinction between relative and additive precision applies to both arrays.

### Quantitative lower bounds

**Theorem 2 (interpolation).** Throughout (1), there are constants $C_1,C_2,C_3>0$ such that every real target $t$ with

$$
\|t\|_\infty\le cH-C_1\frac{\log(2r)}{r}-\Delta_Q,\qquad
\Delta_Z=0,\qquad \Delta_{Z^{\mathrm{raw}}}=2\|l\|_\infty \tag{4}
$$

admits at least $\exp(rY-C_2rY/B)=X^{r(1-o(1))}$ ordered tuples, each satisfying

$$
\|D_r Q(\boldsymbol{q})-t\|_\infty\le C_3 B^{-3}.
$$

The constants depend only on the fixed data. The count is per target. A negative radius makes no assertion. For $r>B/(3\log 2)$ the same conclusion holds for $Z$ with radius $(6c\log B-O(1))/B$. In particular $L_N/B\to\rho\in(0,1)$ allows ratio interpolation to radius $c\log(1/\rho)-o(1)$. We do not obtain a matching constant for bounded $H$.

### Fixed demands for upper bounds

Fix a minimizer $v$ for $c$. For any frequency signs $s_b$ set $\sigma_{jb}=\operatorname{sgn}(v_j)s_b$, choosing either sign at zeros. Each demand below may depend on $r$ and the list. It is fixed before the tuple is chosen and works for **every** tuple.

**Theorem 3 (obstructions).** Assume (1). In even rank split $b=(b',b'')$ in equal halves and use $s_b=(-1)^{b'\cdot b''}$. For both arrays,

$$
t_\sigma(Q)\le
 c\log\frac{2B+L_N}{L_N/2}
 +O\left(\frac{1+H}{r\sqrt N}+\frac{1}{r}+\frac{\log B}{B}\right). \tag{5}
$$

If $\|D_r Q-a\sigma\|_\infty\le\eta$, $a,\eta\ge0$, then

$$
a\le c\log\frac{2B+L_N}{L_N}
  +O\left(\frac{1+H}{r}+\frac{\log B}{B}+\eta\right). \tag{6}
$$

In every rank a maximizing $s$ for $D_r$ gives the uniform bound $t_\sigma(Q)\le c\log B+O(1)$, including the above even demand. For this maximizing demand and either array, if $a,\eta\ge0$ and $\|D_r Q-a\sigma\|_\infty\le\eta$, then

$$
a\le c\log\frac{2B+L_N}{L_N}
 +O\left(\frac{1+H}{\sqrt r}+\frac{\log B}{B}+\eta\right). \tag{7}
$$

Here $(1+H)/\sqrt r$ may be replaced by $(1+H+\log r)/r$. In growing odd rank there is a possibly different fixed demand with $t_\sigma(Q)\le (1+o_r(1))(cH+O(1))$ for both arrays. Section 6 gives the dependence on a finite spectral maximum. No rate of convergence for that maximum is assumed.

Testing a single vertex bounds the interpolation radius. In particular, if $r\to\infty$, $H=o(r)$ and $\eta$ is as in Theorem 1, (4) and the sharper form of (7) give in either parity

$$
cH-o(1)\le I_Z(\eta)\le cH+c\log(2+L_N/B)+o(1).
$$

This includes bounded $H$. When $H\to\infty$, §6.2 extends the bound with limiting gap at most $c\log 2$ to $\log H=o(\log N)$ in either parity. The even-rank estimate around $cJ_0$ in Theorem 1 covers the wider range $N/H\to\infty$ with $H\to\infty$. None of these bounds identifies an optimal additive constant.

### Fixed rank and individual patterns

For real arrays $\lambda$ with columns $\lambda_b\in\mathbb{R}^k$ define

$$
\begin{aligned}
W(g)&=\sum_{b\ne0}\lambda_b\chi_b(g),\qquad R=\max_g\|W(g)\|_1,\\
h_{\mathcal{K}}(\lambda)&=\int\max_{g\in G} A(x)\cdot W(g)\,d\mu(x).
\end{aligned} \tag{8}
$$

By the finite-dimensional support function theorem this continuous sublinear function is the support function of a unique compact convex set $\mathcal{K}$. The inradius computation in §4 shows that it has interior. Here $R=R(\lambda)$ is a bound on the Walsh sum in the dual direction $\lambda$. We use the entrywise $\ell^1$ norm of arrays.

**Theorem 4 (fixed rank).** For each fixed $r\ge1$, $\mathcal{K}$ is centrally symmetric with exact centered sup-norm inradius $c/D_r$. The actual set of arrays $Q(\boldsymbol{q})$ has sup-norm Hausdorff distance $O_r(1)$ from $(\log B)\mathcal{K}$. For each pattern,

$$
\max_{\boldsymbol{q}}\min_{j,b}\sigma_{jb}Q_{jb}
=(\log B)\min_{\substack{p_{jb}\ge0\\\sum p_{jb}=1}}
 h_{\mathcal{K}}\big((\sigma_{jb}p_{jb})_{jb}\big)+O_r(1). \tag{9}
$$

### Relation to Artin values

In *Extreme values of Artin $L$-functions at $s=1$* ([arXiv:2610.40267v1](https://arxiv.org/abs/2610.40267v1), Theorems 1.4 and 4.1), Asif Zaman and Haonan Zhao study simultaneous edge values of Artin $L$-functions for fixed nontrivial finite abelian groups. The point of contact is the prescription of Frobenius classes at small primes, in particular for elementary abelian $2$-groups. Here each character twists a list of nonzero mixed elliptic coefficient systems of odd total degree. We prescribe large or small values separately for each system and nontrivial character. The conditional law allows $r=o(\log\log X)$, with quantitative interpolation throughout (1). This comparison supplies context only.

### Plan of the proof

Sections 2 and 3 give a uniform short Euler product and a joint harmonic trace estimate. Section 4 determines the exact cube constant and controls the error in growing dimension. Section 5 realizes targets with prime tuples. Section 6 chooses the demands before any prime classes are known. Section 7 exchanges mass between an early prime interval and a continuous distribution of classes to obtain the additive refinement. Section 8 completes the proofs and interprets the unscaled values. Section 9 describes the finite inequalities and conditional deductions verified in Lean.

## 2. Arithmetic hypotheses and normalization

We assume only the conclusions identified below from [`constantterm/gln`, revision `9924a353b78b2920c20fdf585ae0e302d6206451`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37619-L37670) in their usual mathematical interpretation. All source links in this section refer to statements in the pinned `Challenge.lean`. The finite Walsh inequalities in §4.1 and the support bounds (19) are unconditional. We use classical theorems in their standard forms. Section 3 derives uniform estimates in degree and conductor from the assertions about individual completions.

Section 3 needs the untwisted products for **every nonzero multi-index of either parity**, with no degree bound. For the fixed target list it also needs all the quadratic twists in §1. In each case, with the full local factors described below, the completion

$$
F(s)=C^{s/2}\prod_{\nu=1}^{n}\Gamma_{\mathbb{R}}(s+\mu_\nu)L(s),
\qquad \Gamma_{\mathbb{R}}(s)=\pi^{-s/2}\Gamma(s/2)
$$

is entire of order at most one, satisfies $F(s)=\varepsilon\overline{F(1-\bar s)}$ with $|\varepsilon|=1$, and has all its zeros on $\Re s=1/2$. Here $C$ denotes the conductor. We need the analogous input for all primitive nonprincipal Dirichlet characters, including nonreal ones, and RH for the Riemann zeta function in the prime count. No uniform constant in the entire-function order bound is needed.

### 2.1. Irreducibility and cuspidality

Use étale $H^1$ with **geometric** Frobenius. Its good polynomial is $t^2-a_i(p)t+p$ where $a_i(p)=p+1-\#E_i(\mathbb{F}_p)$. Work over $\overline{\mathbb{Q}}_\ell$. The Weil pairing identifies each determinant with the inverse cyclotomic character. By Serre's open image theorem the connected algebraic monodromy of the joint representation projects onto every $\mathrm{GL}_2$. The derived Lie algebra lies in the product of the $\mathfrak{sl}_2$ and surjects on each. Its solvable radical has solvable ideal image in each projection, hence vanishes. Exactly one simple summand maps onto each factor, isomorphically, since distinct images commute.

If a simple summand covered two factors, their projection would be diagonal after conjugation, by innerness of automorphisms of $\mathfrak{sl}_2$. Any pair $(X,Y)$ in the projection of the full Lie algebra normalizes that diagonal, so $[X-Y,Z]=0$ for all traceless $Z$. The difference is scalar and is traceless by equality of the two determinant characters. Thus the two standard representations admit an intertwiner fixed by the connected group in characteristic zero. The inverse image of the identity component in Galois is closed of finite index, hence open. Faltings's isogeny theorem over the corresponding finite extension contradicts geometric nonisogeny. Invariants in this Hom space commute with scalar extension since finitely many linear equations suffice in finite dimension. It follows that the derived group contains the full product of the special linear groups.

For a nonzero $m$ set $h=\sum_i m_i$ and $n=\prod_i(m_i+1)>1$. The external tensor product of the irreducible symmetric powers of these special linear groups is irreducible, allowing trivial factors. Zariski density gives absolute Galois irreducibility. Scalar twisting preserves it. Continuity comes from étale cohomology. Smooth proper base change gives unramifiedness outside $\ell$ and the bad primes, and de Rham comparison for smooth proper varieties gives the de Rham condition at $\ell$. Tensor operations and passage to summands preserve these properties. The finite order twisting characters become trivial after finite extension, hence are de Rham by descent. We also exclude their ramified primes when asserting unramifiedness. The good roots have modulus $\sqrt p$ by Hasse's theorem, so all the product roots have modulus $p^{h/2}$ away from a finite set.

Use [`Results.words`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37621-L37625) to fix common local correspondence data via [`LocalCorrespondence.LLC`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8289), the [automorphic dictionary](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23653-L23654), [`Model.MultiplicityOne`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23634) and [`Field.Choices`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L24303-L24304). In particular we may choose a number field chart and a field isomorphism $\iota:\overline{\mathbb{Q}}_\ell\simeq\mathbb{C}$. The representation just constructed satisfies [`Geometric`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23677-L23685) and [`Field.IsPure`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L24164-L24167). In the latter statement the inverse of an arithmetic Frobenius lift acts on the representation.

Apply [`Results.purity_and_riemann_hypothesis`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37643-L37645), specifically [`Field.PureRepresentations`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L24284-L24285), to the full tensor product, with the finite twist when present. It supplies a parameter family $\psi$, factor data and a multiplicity satisfying [`IsLFunction`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L24241-L24245) and [`IsGaloisSide`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L24258-L24264). The family is isobaric with exponent set $\{-h/2\}$. By irreducibility, `IsGaloisSide.cuspidal` gives a cuspidal representation with this parameter. Consequently [`Forms.unique` and `Forms.isobaric`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23587-L23597) identify its isobaric multiset as a singleton of rank $n$.

Normalize by the **real** norm twist $+h/2$. In [`Results.functoriality_all_representations`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37658-L37659) use [`SectionsAndComplements.Close.FunctorialLifts.Result` and `OverField`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L32878-L32881). The clause [`Operations.twist`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L32757) shifts the local arguments by $+h/2$ and sends the exponent set to $\{0\}$. By [`Models` with `Along.twist`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L32807-L32816), the multiset is mapped by `normTwist`, preserving its cardinality. This gives a unitary singleton. The separate clause [`Commutes.twist`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L32792) concerns integral Tate twists and cannot perform this normalization for odd $h$. A quadratic character enters as a tensor factor.

The [`poles`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L21812-L21820) multiset counts purely imaginary norm characters. Our singleton has rank $n>1$, so none occurs. An arbitrary isobaric sum of rank greater than one could contain such a character. Equivalently, the multiplicity in `IsGaloisSide.pole` is zero by [`IsTateMultiplicity`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L24169), directly for odd weight and by irreducibility in dimension greater than one for even weight. This last point is needed for the even moments in §3.

### 2.2. Local factors and conductor

**Compatibility at every place.** Before normalizing, [`Corresponds`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L32312-L32313) asks for geometricity, semisimplicity, isobaricity and [matching](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23713-L23714). Irreducibility gives semisimplicity here, and the singleton in §2.1 is in particular isobaric with unrestricted exponent. The last condition is [unramified Frobenius matching](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9400-L9401) outside a finite set and follows from `IsGaloisSide.matching` applied to the family itself.

Use [`Galois`, `Commutes.composite` and `Commutes.tensor`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L32786-L32804) with [`Lifts` and `Operations.product`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L32760-L32772). Apply the symmetric power in the monomial basis, a polynomial representation over $\mathbb{Q}$, to each curve with $m_i>0$. Form the [Galois tensor product](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23448-L23449) successively and include the quadratic factor when present. The latter comes from the weight-zero finite character by the same purity clause. The resulting parameter family corresponds to the same Galois representation as in §2.1, so `IsGaloisSide.matching` identifies the two families up to isomorphism.

At every finite place [`IsLift`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L32302-L32305) intertwines the Weil actions and the exponentials of monodromy, hence monodromy by differentiation. For products [`Fam.IsTensorFamily`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8851-L8852) and [`IsTensorProductWD`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8081-L8083) use the tensor of the Weil actions and the monodromy $N_1\otimes 1+1\otimes N_2$. See also [`Model.LocalFactors`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23599-L23608). We take the inertia invariants in the monodromy kernel **after** forming the tensor. In particular the good factors come from the full tensor of unramified parameters.

Run the construction with two auxiliary primes. The unnormalized Frobenius polynomials are rational and agree outside a finite set by the common good roots and quadratic signs. At those places the roots determine the semisimple unramified parameters. Multiplicity one identifies the two families. Thus at any finite $p$ we may use an auxiliary prime $\ell\ne p$. Use the same chart and correspondence data throughout. In the [compatible models](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L24249-L24256), `IsCompatible.factors` uses the [chart version of `IsSerreFactors`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L19564-L19578), while `IsGaloisSide.factors` uses the [intrinsic predicate and its compatibility with charts](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L24137-L24156). In particular `IsCompatible.weilDeligne` identifies the Frobenius semisimplification of the local Galois parameter with the model of the automorphic one. The clause [`Forms.places`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23587-L23588) supplies local models, and [`Model.Has`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23573-L23575) compares parameters through [`FamPar`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9101-L9102) and [`FinPar`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8924-L8925). Both [Frobenius semisimplification](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1210-L1212) and the [real norm twist](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L32297-L32298) preserve inertia and monodromy up to isomorphism. This comparison includes the Artin exponents and leaves no exceptional factor at the auxiliary prime.

**Uniform bounds.** By [`Forms.bijection`, `Forms.cuspidal` and `OneRepresentation`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23579-L23590) the normalized family is the parameter of a unitary cuspidal representation. Thus [`Results.ramanujan_selberg`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37630-L37632), specifically [`Model.Ramanujan`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23632), gives temperedness. The [`Words` clause](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22785-L22786) also gives finite and infinite temperedness for unitary multisets. Write each normalized finite factor as $\prod_{\nu=1}^n(1-\alpha_{p,\nu}p^{-s})^{-1}$, padding the list of roots with zeros. With $d'$ the twist discriminant, or $1$ in the untwisted case, we claim

$$
|\alpha_{p,\nu}|\le1,\qquad 0\le\mu_\nu\le h+2,\qquad
\log C=n\log d'+O(n). \tag{10}
$$

In the [tempered block decomposition](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8088-L8094), the [Weil–Deligne relation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8061-L8067) gives successive norm exponents $-a/2,-a/2+1,\ldots,a/2$ on a block of length $a+1$. Indeed, starting with the indicated irreducible image, the successive nonzero images under monodromy are irreducible twists, pairwise inequivalent by their determinant moduli. They span by definition, so dimension forces exactly $a+1$ terms. The sum of their exponents is zero, so the determinant condition gives the underlying irreducible Weil representation a determinant of modulus one. Its inertia invariants vanish unless it is unramified, in which case it is a character. The monodromy kernel is the last term. Since geometric Frobenius has [norm](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8037-L8039) $p^{-1}$, each surviving root is a phase times $p^{-a/2}$. The equivalent description by a bounded Weil action and $\mathrm{SU}(2)$ gives the same rule in [`IsArtinFactor`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L21922-L21923) and [`euler`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9838).

For $p\notin S$ write $x_i(p)=a_i(p)/\sqrt p=2\cos\theta_i$. The two normalized roots $e^{\pm i\theta_i}$ give the untwisted first trace $\prod_i U_{m_i}(x_i(p)/2)$.

At infinity the Hodge types of $H^1$ are $(1,0),(0,1)$. Its normalized real Weil parameter has circle weights $1,-1$ and trivial radial part. For the product singleton, [`IsCompatible.compatible`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L24249-L24252) invokes [`IsExact.weights`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L19510-L19512). A [Hodge–Tate index](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L24131-L24135) $j$ gives the pair $(h-2j,-h/2)$ on $\mathbb{C}^\times$, with second component the exponent of $|z|^2$. The norm twist sends it to $(h-2j,0)$. Thus the circle weights are sums of $h$ weights $\pm1$ and there are no imaginary shifts. Each pair of nonzero weights $\pm b$ with $b>0$ gives shifts $b/2,b/2+1$ by gamma duplication. At weight zero the real characters give shifts $0$ or $1$. Equivalently [`Factors.gamma`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L24119-L24123) uses the Hodge indices, sums of zeros and ones paired about $h/2$. This controls the shifts uniformly in the degrees.

For [`IsConductor`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22049-L22053) use [`IsArtinExponent`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L19613-L19617) and the [ramification sum](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L7133-L7143). For each bad prime $p$ choose an auxiliary $\ell\ne p$. The finitely many original Weil parts have finite inertia image, so a single sufficiently high upper ramification group acts trivially on all of them. The same group acts trivially on every symmetric power and tensor product, independently of the degrees. Bounding codimensions by $n$ in the Swan integral gives $O(n)$ there. The tame term and the extra drop from the inertia invariants to their monodromy kernel are each at most $n$. At primes of $S$ the twisting character is locally trivial since $d'$ is a square locally by the congruences modulo $8$ and the odd primes of $S$. At each $q_i\mid d'$ a nontrivial tame scalar twist of an unramified parameter removes all inertia invariants, giving exponent exactly $n$. All other exponents vanish, and the base field has discriminant $1$. This proves (10) with the constant in $O(n)$ depending only on the fixed curves and $S$.

### 2.3. Completion and positivity

Apply [`Results.riemann_hypothesis_standard_and_pairs`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37634-L37637), specifically [`GrandRiemannIsobaric`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22064-L22065), to the unitary singleton. In [`polar`, `IsEntireCompletedLFunction` and `Riemann`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22044-L22060) the polar polynomial is $1$ and $\Xi$ includes the gamma factors without the conductor power. The dual has conjugate factors in unitary normalization. Indeed dualizing the bounded Weil part conjugates its phases and leaves the lengths of the special blocks unchanged. On each underlying Weil part, invariants commute with duality by averaging over the finite inertia image. Taking the last term of each block then supplies the same real damping factor $p^{-a/2}$ on both sides. The archimedean shifts are real and unchanged by duality. Comparison on the Euler half-plane therefore identifies the dual completion with $\overline{\Xi(\bar s)}$. The equation becomes

$$
\Xi(s)=\varepsilon C^{1/2-s}\overline{\Xi(1-\bar s)}.
$$

Multiplication by $C^{s/2}$ gives the asserted equation for $F$, preserving [order at most one](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L21843) and the zero line. At each finite prime, the determinant of the curve parameter before normalization is the inverse cyclotomic parameter by the Weil pairing, with geometric Frobenius value $p$. The norm twist by $1/2$ makes the determinant trivial, so the alternating pairing makes the normalized parameter self-dual. Symmetric powers, tensor products and quadratic twists preserve self-duality. Thus the finite roots at each prime are stable under conjugation, including on the invariant parts of each block length. By (10) real roots contribute positive factors for real $s>1$, and nonreal roots occur in conjugate pairs. Absolute convergence gives positivity there. Nonvanishing and regular gamma factors at $1$ then give positivity at the edge.

The same input also follows from `IsLFunction.completed` and `IsLFunction.analytic` via [`Field.IsCompleted`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L24158-L24162) and [`Field.IsAnalytic`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L24175-L24181). With multiplicity zero [`LocalLanglandsTheory.Completes`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9833-L9836) already includes $C^{s/2}$ and conjugate reflection after shifting the motivic argument to $s+h/2$. The clause `IsCompatible.conductor` specifies the [Artin conductor](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L19619-L19623).

**Relation to the compact lift formulation.** The proof above suffices. For comparison, [`Results.riemann_hypothesis_automorphic_and_sato_tate`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37664-L37670) contains [`Lift.GrandRiemann`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22006-L22015) and [`GrandRiemannLifts`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22075-L22079). With all fields equal to the base, the [coset permutation action](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9974-L9983) is trivial. Symmetric powers and tensor products of the unitary factors, with invariant Hermitian metrics and, when needed, the quadratic character on the Galois factor, give a continuous representation. The [local trace conditions](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L21920-L21962) and [`ListsConstituents`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L21974-L21976) specify the semisimple unitary parameters, including the nonidentity coset of $\mathbb{C}^\times$ in the real Weil group. The common constituent specification determines the same constituents in both clauses. Agreement at almost all finite places identifies the unitary lift with the singleton above. Cuspidality relies on the irreducibility argument of §2.1. Existence of an isobaric lift or the assertion [`GrandRiemannPairs`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22069-L22073) alone would not supply it.

### 2.4. Rank one and quadratic base change

Use [`Model.StrongArtin`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23645-L23649) in [`Results.base_change_induction_strong_artin`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37639-L37641). For a primitive nonprincipal Dirichlet character $\chi$ modulo $q$, compose the action on the $q$th roots of unity with $\chi^{-1}$. Geometric Frobenius at $p\nmid q$ then gives $\chi(p)$. The clause [`Fam.Gal`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8854-L8859) gives the local data. For $p\mid q$ inertia maps onto the unit group of the $p$-primary factor of $q$ and acts trivially on the other factors. Primitivity makes each such component nontrivial, so the invariant space is zero and the local factor is $1$. In fact if $p^a\Vert q$ the component has conductor $p^a$, since otherwise the character would factor through a proper divisor of $q$. At infinity complex conjugation acts by $\chi(-1)=(-1)^\kappa$, $\kappa\in\{0,1\}$. For the quadratic characters of §2.2 this family agrees with the one obtained by purity, by matching almost everywhere with the same finite character over $\overline{\mathbb{Q}}_\ell$.

Global invariants vanish, so [`Model.Riemann`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23629-L23630) applies with empty polar list. Choose auxiliary data with `Aux.c` equal to $1$ by [`CompletedLDataExist`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9328-L9329) in `Results.words`. By the [finite](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8115) and [archimedean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9262-L9268) factor formulas with [geometric Frobenius](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9284-L9299), the classical entire function $E(s)=\Gamma_{\mathbb{R}}(s+\kappa)L(s,\chi)$ satisfies `HasCompletedEulerProduct` for $\Re s>1$. Hence $E$ has order at most one and all its zeros are on the critical line. Here $\kappa$ is the sole gamma shift. Restore $q^{s/2}$, so $C=q$, and use the classical primitive character equation $F(s)=\varepsilon_\chi\overline{F(1-\bar s)}$, also for nonreal $\chi$. For zeta use the explicit RH clause in [the standard and pairs assertion](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37637).

Finally the $q_i$ have independent square classes by their valuations. Each $d_b$ is squarefree and $1\bmod 4$, hence a fundamental discriminant. The index-two subgroups give precisely the fields in §1. By [`Model.Transfers`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23641-L23643) and [`Fam.Res`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8840-L8842) we may restrict the local parameters to $K_b$. The local calculation is Artin formalism with $\operatorname{Ind}_{K_b}^{\mathbb{Q}}1=1\oplus\xi_b$, as in the [base change and induction parameters](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22922-L22928) and the [transfer assertions](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22941-L22954). Split primes give two copies of the original factor. At inert primes the roots $\alpha,-\alpha$ pair to give $1-\alpha^2p^{-2s}$ in the inverse factor. At ramified primes $q_i\mid d_b$ only the original factor survives. All primes in $S$ split. Thus

$$
L(s,\mathrm{BC}_{K_b}\Pi_j)=L(s,\Pi_j)L(s,\Pi_j\otimes\xi_b)
$$

on the Euler half-plane and by continuation at $1$. This proves the formula for $Z$.

## 3. Uniform prime estimates

### 3.1. From the zero line to a short Euler product

Let $L$ be any of the mixed products for nonzero multi-indices in §2, one of the prescribed twists or a primitive nonprincipal Dirichlet $L$-function. Set $\mathcal{Q}(t)=\log C+n\log(h+|t|+3)$, taking $n=1,h=0$ in the Dirichlet case. Let $\Lambda_L(p^a)=(\log p)\sum_\nu\alpha_{p,\nu}^a$, zero elsewhere, be the coefficients of $-L'/L$. Write $\Psi_L(u)=\sum_{m\le u}\Lambda_L(m)$. In particular $|\Lambda_L(m)|\le n\Lambda(m)$ for the ordinary von Mangoldt function $\Lambda$. With absolute implied constants, for $u,T\ge8$ we have

$$
\begin{aligned}
|\Psi_L(u)|&\ll\sqrt u\,\log^2u\,\mathcal{Q}(u), \\
\log L(1)&=\sum_{p\le T}\sum_{a\ge1}
  \frac{\sum_\nu\alpha_{p,\nu}^a}{a p^a}
  +O\left(T^{-1/2}\log T\,\mathcal{Q}(T)\right).
\end{aligned} \tag{11}
$$

For complex characters the logarithm is continued from the Euler branch.

The Euler product shows that $F$ is not identically zero, and the zero line gives $F(0)\ne0$. For $s,s_0$ away from the zeros, Hadamard factorization gives

$$
\frac{F'}{F}(s)-\frac{F'}{F}(s_0)
=\sum_\rho\left(\frac{1}{s-\rho}-\frac{1}{s_0-\rho}\right).
$$

The exponential constant cancels, and the difference series converges absolutely since $\sum_\rho(1+|\rho|)^{-2}<\infty$. We use this convergence for each completion separately. Choose $s_0$ on the critical line away from the zeros. Reflection makes $F'(s_0)/F(s_0)$ purely imaginary, as is each $1/(s_0-\rho)$. Taking real parts at $s=2+it$ gives, with multiplicities,

$$
\sum_{\rho=1/2+i\gamma}\frac{3/2}{9/4+(t-\gamma)^2}
 =\Re\frac{F'}{F}(2+it)\ll\mathcal{Q}(t).
$$

Indeed $|L'/L(2+it)|\ll n$ by absolute convergence. On $1/2\le\Re s\le2$ the logarithmic derivatives of the $n$ gamma factors total $O(n\log(h+|t|+3))$ in absolute value by (10) and the digamma estimate for real part at least $1/4$. The conductor contributes $(\log C)/2$. Thus the positive zero sum has a uniform bound with no Hadamard constant. Now use the difference formula with base point $2+it$. For $1/2+\delta\le\sigma\le2$, $0<\delta\le1/2$, each reciprocal difference is $\ll\delta^{-1}/(1+(t-\gamma)^2)$ by splitting at $|t-\gamma|=1$. Removing completion terms yields

$$
\left|\frac{L'}{L}(\sigma+it)\right|\ll\delta^{-1}\mathcal{Q}(t).
$$

Average $\Psi_L(ue^v)$ over $0\le v\le a_0=u^{-1/2}$. The absolutely convergent Mellin inversion of $\max(\log x,0)$ on the line $\Re s=2$ has kernel $x^s/s^2$. Take the difference at $x=ue^{a_0}/m$ and $x=u/m$ and divide by $a_0$. This gives the average of $1_{m\le ue^v}$, including the correct endpoint values. Since $\sum_m|\Lambda_L(m)|/m^2<\infty$, summation under the integral gives

$$
\frac{1}{a_0}\int_0^{a_0}\Psi_L(ue^v)\,dv
=\frac{1}{2\pi i}\int_{\Re s=2}
  -\frac{L'}{L}(s)\,u^s\frac{e^{a_0s}-1}{a_0s^2}\,ds.
$$

The integral is absolutely convergent. Move to $\Re s=1/2+1/\log u$ without crossing poles. On the strip the multiplier satisfies

$$
\left|\frac{e^{a_0s}-1}{a_0s^2}\right|
\ll\min\big((1+|t|)^{-1},\sqrt u(1+|t|)^{-2}\big)
$$

by the integral and difference expressions for the numerator. For each fixed $u$ and completion the horizontal integrals vanish as the height tends to infinity, by the second bound and logarithmic growth of $\mathcal Q$. Here $u\ge8$ ensures $1/\log u\le1/2$. On the new line $|u^s|=e\sqrt u$. Integrating the bound for the multiplier times $\mathcal{Q}(t)$ up to $\sqrt u$ costs $O(\mathcal{Q}(u)\log u)$ and beyond costs $O(\mathcal{Q}(u))$ by integration by parts. The remaining factor $\delta^{-1}$ costs $\log u$. Undoing the average crosses $O(\sqrt u)$ integers with individual cost $O(n\log u)$. This proves the first bound.

For the edge logarithm, use partial summation against $t^{-\sigma}/\log t$ for real $1\le\sigma\le2$. First sum to a finite upper cutoff $Z'$. The boundary there is $O((Z')^{-1/2}\log Z'\,\mathcal Q(Z'))$, which tends to zero for each completion uniformly in $\sigma$. Passing to the limit gives

$$
\left|\sum_{m>T}\frac{\Lambda_L(m)}{m^\sigma\log m}\right|
\ll T^{-1/2}\log T\,\mathcal Q(T)
  +\int_T^\infty t^{-3/2}\log t\,\mathcal Q(t)\,dt
\ll T^{-1/2}\log T\,\mathcal Q(T),
$$

using $\mathcal Q(t)\le\mathcal Q(T)+n\log(t/T)$ for $t\ge T$. Thus the series $\sum_{m\ge2}\Lambda_L(m)/(m^\sigma\log m)$, equal to the Euler logarithm for $\sigma>1$, passes continuously to the chosen logarithm at $1$ where $L$ is regular and nonzero. In the sum through $m\le T$, restoring powers above $T$ for primes $p\le T$ costs $O(n/T)$ per prime for $p\le\sqrt T$ by a geometric tail and $O(n/p^2)$ per larger prime. Their total is $O(n/\sqrt T)$, giving the second formula of (11).

### 3.2. Joint harmonic moments

In sums over $p$ involving $x(p)$ or local classes, omit $S$. Write $\|f\|_{\mathrm{Lip}}=\|f\|_\infty+\operatorname{Lip}(f)$. Put $\mathcal{L}(z,y)=\log(\log y/\log z)$. For any real Lipschitz function on the box with its sup metric and $y\ge z\ge8$,

$$
\sum_{z<p\le y}\frac{f(x(p))}{p}
=\mathcal{L}(z,y)\int f\,d\mu+O\left(\frac{\|f\|_{\mathrm{Lip}}}{(\log z)^2}\right). \tag{12}
$$

On a possibly partial interval $(u,u']$, $u'\le2u$, rescale to the unit box and use the product Bernstein polynomial of degree $J=\lceil(\log u)^6\rceil$ per coordinate. The binomial expectation formula bounds its sup norm by $\|f\|_\infty$ and the approximation error by $O_d(\operatorname{Lip}(f)/\sqrt J)$ using variance. After undoing the affine rescaling we still have degree at most $J$ in each variable. In the full orthonormal product basis $\prod_i U_{m_i}(x_i/2)$ with $0\le m_i\le J$, all coefficients have modulus at most $\|f\|_\infty$, by Cauchy–Schwarz in $L^2(\mu)$, and the constant coefficient is the integral of the polynomial. There are $(J+1)^d$ terms, $n\le(J+1)^d$, $h\le dJ$ and $\log C\ll n$.

For a nonconstant term apply (11) on every $(u,t]$ with $t\le u'$. Remove higher prime powers at cost $O(n\sqrt u\log^2u)$ and the fixed exceptional primes at cost $O_S(n)$. The bound in (10) gives $\mathcal Q(t)\ll_d n\log u$ for $u\le t\le2u$, uniformly in these indices. The log-weighted bound is $O_d(n\sqrt u\log^3u)$ and partial summation with $1/(t\log t)$ gives $O_d(nu^{-1/2}\log^2u)$ with harmonic weight. The combined contribution is $O_d(\|f\|_\infty u^{-1/2}(\log u)^{12d+2})$. This step requires mixed degrees of both parities growing with $u$.

For the constant term the classical prime number theorem with the error from its zero-free region gives $\mathcal{L}(u,u')+O((\log u)^{-4})$ for the harmonic mass by partial summation, allowing for the fixed set $S$. The harmonic mass is $O(1/\log u)$, so the approximation costs $O_d(\|f\|_{\mathrm{Lip}}(\log u)^{-4})$ in the sum and integral together. For fixed $d$ the error from the nonconstant terms is also $O_d(\|f\|_\infty(\log u)^{-4})$. Summing over $u=2^jz$ up to the last partial interval costs at most a constant times

$$
\|f\|_{\mathrm{Lip}}\sum_{j\ge0}(\log z+j\log 2)^{-4}
 \ll \|f\|_{\mathrm{Lip}}(\log z)^{-3}.
$$

This implies (12) uniformly in the upper endpoint. We used only finite polynomial expansions on each interval. The function may vary with $X$ and $r$ since the estimate depends only on its indicated norm. In particular $|\max_g f_g(x)-\max_g f_g(x')|\le\max_g|f_g(x)-f_g(x')|$ for a finite family, with no factor for its size.

### 3.3. The logarithmic array

Take

$$
T=NY^2B^{10}\le Y^3B^{-2}<X,\qquad
\log T=2B+L_N+10\log B.
$$

For $p\le T$ outside $S$ define $g_p\in G$ by $(-1)^{(g_p)_i}=(q_i/p)$. Here $(q_i/p)$ is a Legendre symbol with odd denominator, and $q_i>p$. Multiplicativity in the numerator gives $\xi_b(p)=\chi_b(g_p)$ directly. For all $p\notin S$ let $P_j(p)$ be the normalized untwisted Satake matrix. Put

$$
a_{p,j}=\sum_{\substack{a\ge1\\a\ \mathrm{odd}}}
 \frac{\operatorname{tr}(P_j(p)^a)}{a p^a},\qquad
T_g(u)_{jb}=u_j(\chi_b(g)-1)\quad (u\in\mathbb{R}^k).
$$

The real vector $a_p=(a_{p,j})_j$ satisfies $a_p=A(x(p))/p+O_\infty(p^{-3})$ by (10) and the uniform geometric tail from $a=3$ onward. No generator occurs up to $T$. The local factors at $S$ cancel in the ratio, as do all even powers in the remaining truncated factors. For the fixed list $\log C\ll1+rY$, so the error in the second formula of (11) is $\ll (1+rY)B/(\sqrt N\,Y B^5)$. Since $r=O(B)$ we obtain

$$
Z=\sum_{p\le T}T_{g_p}(a_p)+O_\infty(B^{-3}/\sqrt N), \tag{13}
$$

where the error denotes a uniform entrywise bound. Keeping the odd powers avoids a fixed error per entry before scaling. Since $\int A\,d\mu=0$, (12) gives

$$
\left\|\sum_{z<p\le y}a_p\right\|_\infty\ll(\log z)^{-2},
\qquad
\left\|\sum_{p\le y}a_p\right\|_\infty\ll1. \tag{14}
$$

The first estimate is for $y\ge z\ge8$. For the minimizing $v$, (12) applied to $|v\cdot A|$ also gives

$$
S(P_0)=\sum_{P_0<p\le T}|v\cdot a_p|
=c\mathcal{L}(P_0,T)+O((\log P_0)^{-2})\qquad(8\le P_0\le T). \tag{15}
$$

## 4. The exact finite constant and the convex body

### 4.1. A sharp half-range inequality

For real functions $f$ on $G$ set $\widehat f(b)=\mathbb{E}_g f(g)\chi_b(g)$. Orthogonality gives inversion and Parseval with probability measure on the original space and counting measure on frequencies. Maximizing in either order gives

$$
\max_{|f|\le1}\sum_{b\ne0}|\widehat f(b)|
=\max_{|f|\le1}\max_s\mathbb{E}_g f(g)J_s(g)
=\max_s\mathbb{E}_g|J_s(g)|=D_r. \tag{16}
$$

For real coefficients $u_b$ put $U(g)=\sum_{b\ne0}u_b\chi_b(g)$ and take $s_b$ the sign of $u_b$, arbitrary at zero. Then $\sum|u_b|=\mathbb{E} UJ_s$. Subtract the midpoint of the range of $U$ since $\mathbb{E} J_s=0$. This proves

$$
\sum_{b\ne0}|u_b|\le D_r\frac{\max U-\min U}{2}. \tag{17}
$$

For maximizing $s$ take $f=\operatorname{sgn}J_s$ and $w_b=\widehat f(b)$. The odd integers $J_s(g)$ have mean zero, so $f$ takes both signs. Now $D_r=\sum_{b\ne0}s_bw_b\le\sum_{b\ne0}|w_b|\le D_r$. Thus $s_bw_b\ge0$ at each nonzero frequency, and $U=f-w_0$ gives equality in (17).

For even rank write $K=\sqrt N$. It is an even integer. The pointwise gap $(|J_s|-K)^2\ge1$ and $\mathbb{E} J_s^2=N-1$ give $K\mathbb{E}|J_s|\le N-1$. For the quadratic bent signs $s_b=(-1)^{b'\cdot b''}$ on **all** of $G$,

$$
\sum_{b\in G}s_b\chi_b(g)=K s_g, \tag{18}
$$

since summing over $b''$ leaves just $b'=g''$. Thus $J_s(g)=K s_g-1$ makes the gap an equality everywhere and $D_r=(N-1)/K$. In any rank Cauchy–Schwarz gives $D_r\le\sqrt{N-1}$. For odd $r\ge3$ retain the optimal signs on the nonzero frequencies in the subspace with last bit zero, of order $N/2$. Extend the signs arbitrarily to the other frequencies. Averaging $J_s$ over the last spatial bit kills precisely the new terms. The triangle inequality for that average gives $D_r\ge(N/2-1)/\sqrt{N/2}$. Directly $D_1=1$.

As a check $D_3=9/4$. For odd integers $j$, $4|j|\le j^2+3$. Summing bounds the absolute sum on eight points by $20$. Equality requires six absolute threes and two absolute ones by the second moment. All values are congruent modulo four since a change of point flips four terms. The six threes must therefore have one sign and the two ones the opposite sign, contradicting the zero mean. The absolute sum is even, hence at most $18$. One minus sign among seven gives values $5,-3,-3,-3,1,1,1,1$ in some order, attaining $18$.

### 4.2. Support bounds

The common reversal $x\mapsto-x$ preserves $\mu$ and sends $A$ to $-A$ by odd total degree. Averaging the integrands at $x$ and $-x$ shows that $h_{\mathcal K}$ is even and that

$$
h_{\mathcal K}(\lambda)
=\frac12\int\big(\max_g A(x)\cdot W(g)-\min_g A(x)\cdot W(g)\big)\,d\mu(x).
$$

Apply (17) pointwise with $u_b=A(x)\cdot\lambda_b$ and integrate the resulting finite sum of absolute values. By homogeneity $\int |A\cdot u|\,d\mu\ge c\|u\|_1$ for every vector $u$, including zero. Also $\mathbb E_g W(g)=0$, so at each $x$ the minimum is nonpositive and the maximum nonnegative. Their difference dominates $|A(x)\cdot W(g_0)|$ for any fixed $g_0$. Choose $g_0$ attaining $R$ before integration. These arguments give respectively

$$
h_{\mathcal{K}}(\lambda)\ge c\|\lambda\|_1/D_r,\qquad
h_{\mathcal{K}}(\lambda)\ge cR/2. \tag{19}
$$

To attain equality in the first bound take $\lambda_b=w_bv$ with $w$ from the extremizer in (16) and $v$ minimizing $c$. Then $W(g)=v(f(g)-w_0)$ and $\|\lambda\|_1=D_r$. Since $f$ takes both signs, the pointwise half-range is $|v\cdot A(x)|$ and $h_{\mathcal{K}}(\lambda)=c$. By support comparison the centered cube radius is exactly $c/D_r$. Evenness gives $\mathcal K=-\mathcal K$. Repeated indices can force $c=0$, and geometric isogenies can invalidate the product measure.

For $0\le z\le y\le T$ let $K(z,y)$ be the Minkowski sum over $z<p\le y$ outside $S$ of the convex hulls of $\{T_g(a_p):g\in G\}$. This relaxation allows all classes even beyond $Y$. We will prescribe classes only up to $Y$. For the array pairing $\langle\lambda,Q\rangle=\sum_{b\ne0}\lambda_b\cdot Q_{\cdot b}$, we have $\langle\lambda,T_g(u)\rangle=u\cdot(W(g)-W(0))$ for a vector $u$. Supports add under finite Minkowski sums and a linear functional has the same supremum on a set and its convex hull. Thus the support at $\lambda$ is

$$
\begin{aligned}
h_{K(z,y)}(\lambda)
&=\sum_{z<p\le y}\big(\max_g a_p\cdot W(g)-a_p\cdot W(0)\big)\\
&=\mathcal{L}(z,y)h_{\mathcal{K}}(\lambda)+O(R/(\log z)^2)
\quad(z\ge8).
\end{aligned} \tag{20}
$$

Indeed $x\mapsto\max_g A(x)\cdot W(g)$ has Lipschitz norm $O(R)$ in (12), since the fixed polynomial vector $A$ is bounded and Lipschitz. Replacing $a_p$ by $A(x(p))/p$ inside this maximum costs $O(Rp^{-3})$ per prime, hence $O(R/z^2)$ in total. Use (14) on the subtraction. These estimates hold simultaneously for every direction, including when the number of columns grows.

Let $l_Q=0$ for $Z$ and $l_Q=l$ for $Z^{\mathrm{raw}}$. Denote the constant-column array with column $l_Q$ by $\mathbf{l}_Q$. By the **second** bound in (19), (20) implies

$$
h_{K(z,y)}(\lambda)\ge
\left(\mathcal{L}(z,y)-\frac{C_4}{(\log z)^2}\right)h_{\mathcal{K}}(\lambda)
$$

for some fixed $C_4$. A nonnegative coefficient gives containment of that multiple of $\mathcal K$. Translation by $\mathbf l_Q$ adds $l_Q\cdot W(0)$ to the support. Its magnitude is at most $\|l_Q\|_\infty R\le(\Delta_Q/c)h_{\mathcal K}(\lambda)$. Consequently

$$
h_{D_r(\mathbf l_Q+K(z,y))}(\lambda)
\ge D_r\left(\mathcal L(z,y)-\frac{C_4}{(\log z)^2}-\frac{\Delta_Q}{c}\right)
 h_{\mathcal K}(\lambda).
$$

When the parenthesis is nonnegative, the first bound of (19) cancels $D_r$. Since the support of the unit sup-norm cube is $\|\lambda\|_1$, separation gives a centered cube in the scaled translated body of radius

$$
c\left(\mathcal{L}(z,y)-\frac{C_4}{(\log z)^2}\right)-\Delta_Q \tag{21}
$$

whenever this radius is nonnegative. In particular even a zero radius asserts membership of the origin. Comparing both errors with the support before passing to the cube keeps the losses independent of the number of columns.

## 5. Realizing the cube

### 5.1. Rounding twice

We first choose the classes $g_p$ freely. Section 5.2 will realize the resulting prescription by primes. All rounding errors in this subsection are measured **after** multiplication by $D_r$. Take a large constant $C_0$ to be fixed below and put

$$
z=C_0 N r^6,\qquad U=Y^{1-1/r}.
$$

If $r\le B/(3\log 2)$, then $\log z\le B/3+O(\log B)$ and $\log U\ge B/2$. Otherwise $U\ge Y/8$ and $\log z\le B-6\log B+O(1)$ by (1). Thus $8\le z<U<Y$ uniformly. Set $g_p=0$ through $z$, giving exactly zero in (13) there. On $(z,U]$ formula (21) gives the following radius whenever it is nonnegative.

$$
c\left[H+\log(1-1/r)
 -\log\left(1+\frac{6\log r+\log C_0}{L_N}\right)
 -\frac{C_4}{(\log z)^2}\right]-\Delta_Q. \tag{22}
$$

This is at least the right side of (4) for a suitable $C_1$, since $-\log(1-1/r)\le 2/r$ and $L_N=r\log 2$. In the second range of $r$, $\mathcal{L}(z,U)\ge(\log U-\log z)/\log U\ge(6\log B-O(1))/B$, proving the extra ratio assertion at the upper end. On $(U,Y]$ use (21) without translation. It gives at least $c/(2r)$ since $-\log(1-1/r)\ge1/r$, $r=O(B)$ and $(\log U)^{-2}=O(B^{-2})$.

For a point of $K(w,y)$ with $8\le w\le y$ choose a representing probability distribution on $G$ at each prime in the block. Draw one label per prime, independently across primes. The resulting sum has the chosen point as its expectation. After scaling, the range of any one coordinate at $p$ has length at most $2D_r|a_{p,j}|\ll\sqrt N/p$. The sum of squared lengths is $O(N/w)$. Hoeffding's inequality and a union bound show that the probability of a sup-norm error exceeding $C_5\sqrt{Nr/w}$ is at most

$$
2k(N-1)\exp(-c_5 C_5^2r)
$$

for a fixed $c_5>0$. Choose $C_5$ to make this less than one for all $r\ge1$, using $N=2^r$. This gives a deterministic choice for every specified point. Coordinates within a draw may be dependent.

Now choose $C_0$ so that $C_5 C_0^{-1/2}r^{-5/2}\le c/(4r)$ for all $r\ge2$, then fix $C_1$ in (4). Round the first block to the target, including its translation when applicable. Substituting $w=z$ gives scaled error at most $c/(4r)$. Fix a successful choice before choosing distributions on the second block, whose untranslated cube contains the negative of the entire error vector. Rounding there costs $O(\sqrt{Nr/U})$, bounded in the two ranges respectively by $O(\sqrt B\,e^{-B/12})$ and $O(B^{-11/2})$. Thus for any target in (4) we have classes up to $Y$ with

$$
\left\|D_r\left(\mathbf{l}_Q+\sum_{p\le Y}T_{g_p}(a_p)\right)-t\right\|_\infty
\ll B^{-11/2}.
$$

The translation occurs only once. The correction on $(U,Y]$ always uses the untranslated body.

### 5.2. Prime generators and the unprescribed tail

Fix **any** prescription $(g_p)_{p\le Y,\,p\notin S}$. Write $\mathcal P$ for this set of primes and $m_0=|\mathcal P|$. For $1\le i\le r$ put $\epsilon_{ip}=(-1)^{(g_p)_i}$. Let $\mathcal A_i$ consist of primes $X<q\le2X$ with $q\equiv1\bmod M$ and $\lambda_p(q)=\epsilon_{ip}$ for $p\in\mathcal P$, where $\lambda_p(q)=(q/p)$ is the Legendre symbol. We will show that

$$
n_i:=|\mathcal A_i|
 =\frac{\operatorname{Li}(2X)-\operatorname{Li}(X)}{\varphi(M)2^{m_0}}
   +O(\sqrt X\,Y^2)
 \ \ge\ \exp(Y-O(Y/B)). \tag{23}
$$

**Character sums in a single pool.** Put $s=\lceil B\rceil$. For any $J$ consisting of at most $2s$ primes in $(Y,T]$, possibly empty, consider the sum of $\prod_{p\in J}\lambda_p(q)$ over $\mathcal A_i$. At each prime $q$ in the full interval its summand with the pool indicator is

$$
1_{\mathcal A_i}(q)\prod_{p\in J}\lambda_p(q)
=\frac{1}{\varphi(M)2^{m_0}}\sum_{\psi\bmod M}
 \sum_{D\subseteq\mathcal P}
 \left(\prod_{p\in D}\epsilon_{ip}\right)
 \psi(q)\prod_{p\in D\cup J}\lambda_p(q).
$$

Indeed this expands the progression by character orthogonality and the signs by $(1+\epsilon_{ip}\lambda_p(q))/2$. The absolute coefficients sum to one. If $f_\psi$ is the conductor of $\psi$, the character in a term has conductor exactly

$$
f_\psi\prod_{p\in D\cup J}p.
$$

Each selected prime is odd, occurs once and is coprime to $M$. On its unit group the Legendre character is nontrivial, and the Chinese remainder theorem allows variation of that component alone. The component at $M$ has conductor $f_\psi$. Thus the only principal term has $J=D=\varnothing$ and $\psi$ principal. These are statements about characters of the residue groups. Distribution on the interval of primes still requires an estimate.

By Chebyshev's bounds $m_0\ll Y/B$ and the common modulus $M\prod_{p\in\mathcal P\cup J}p$ has logarithm at most $\log M+O(Y)+2s\log T=O(Y)$, since $B^2=o(Y)$. Every prime divisor is below $X$ for large $X$. Thus replacing a character by its inducing primitive character preserves each summand at the primes under consideration, even if the modulus exceeds $X$.

For a nonprincipal term apply (11) to the primitive character with $C$ its conductor. Uniformly for $X\le u\le2X$, $\mathcal Q(u)\ll Y$, giving $O(\sqrt X\,Y^3)$ for the von Mangoldt sum. Removing higher powers costs $O(\sqrt X\,Y^2)$ and partial summation with $1/\log u$ gives $O(\sqrt X\,Y^2)$ for the unweighted prime sum. The principal character counts all primes in the interval, with error $O(\sqrt X\,Y)$ from the logarithmic integral by the von Koch bound under RH. The absolute coefficient sum of one gives the stated error in (23) for $J=\varnothing$. The main term is $\asymp X/(Y\varphi(M)2^{m_0})$, with logarithm $Y-B-m_0\log 2+O_M(1)=Y-O(Y/B)$, so it dominates the error. For $J\ne\varnothing$ division by $n_i$ gives

$$
\left|\frac{1}{n_i}\sum_{q\in\mathcal A_i}\prod_{p\in J}\lambda_p(q)\right|
 \le C'\frac{\sqrt X\,Y^2}{n_i}
 \le \exp(-Y/2+O(Y/B))\le X^{-1/3}
$$

for a fixed $C'$ and all sufficiently large $X$. All constants are uniform in the prescription, the index and $J$.

**Moments before requiring distinctness.** Draw $q_i$ independently and uniformly from $\mathcal A_i$, allowing repetitions. For $Y<p\le T$ define $g_p$ by the symbols as in §3.3, even on outcomes where the quadratic subfields of §1 would no longer be distinct. Fix $b\ne0$, so $\chi_b(g_p)=\prod_{i:\,b_i=1}\lambda_p(q_i)$. In a product of at most $2s$ signs $\chi_b(g_p)$ let $J$ be the set of primes occurring an odd number of times. After pair cancellation the expectation is

$$
\prod_{i:\,b_i=1}
 \left(\frac{1}{n_i}\sum_{q\in\mathcal A_i}\prod_{p\in J}\lambda_p(q)\right).
$$

It is $1$ if $J=\varnothing$. Otherwise one active index suffices for the bound $X^{-1/3}$ in absolute value, since the remaining factors have modulus at most one. This argument uses independence of the draws even when pools coincide. It requires no independence across primes $p$ or columns $b$.

Expand the even moment of the real sum. If all multiplicities in a prime tuple are even, the $2s$ positions can be paired so that paired primes agree. Summing absolute weights over all pairings may count such a tuple more than once, and each pairing contributes $(\sum |a_{p,j}|^2)^s$. There are at most $(2s)^s$ pairings. For every other tuple use the preceding expectation bound. Thus

$$
\begin{aligned}
\mathbb{E}\left|\sum_{Y<p\le T}a_{p,j}\chi_b(g_p)\right|^{2s}
&\le (2s)^s\left(\sum_{Y<p\le T}|a_{p,j}|^2\right)^s\\
&\quad +X^{-1/3}\left(\sum_{Y<p\le T}|a_{p,j}|\right)^{2s}\\
&\le (C_6s/Y)^s+X^{-1/3}C_7^{2s}.
\end{aligned} \tag{24}
$$

Here $|a_{p,j}|\ll1/p$ and $\sum_{p>Y}p^{-2}\ll1/Y$. The absolute sum is bounded by Mertens's estimate since $\log T/\log Y\le3$. Thus $C_6,C_7$ are independent of $r$ and $s$. Markov's inequality at $B/\sqrt Y$ and a union bound over the $k(N-1)\le kY$ coordinates give failure probability at most

$$
kY\left[\left(\frac{C_6s}{B^2}\right)^s+
X^{-1/3}\left(\frac{C_7\sqrt Y}{B}\right)^{2s}\right]=o(1).
$$

The logarithms of the two contributions are at most $-B\log B+O(B)$ and $-Y/3+O(B^2)$ respectively.

**Centering, collisions and counting.** For the deterministic subtraction in (13) apply the second formula of (11) at $Y,T$ to the fixed untwisted products. For these products $\mathcal Q(Y),\mathcal Q(T)\ll B$. Subtracting the two estimates and removing even powers at cost $O(1/Y)$ gives $\|\sum_{Y<p\le T}a_p\|_\infty\ll B^2/\sqrt Y$. Estimate (14) alone would be too weak. Whenever all the random sums in (24) have absolute value at most $B/\sqrt Y$,

$$
\left\|D_r\sum_{Y<p\le T}T_{g_p}(a_p)\right\|_\infty
 \ll \sqrt{N/Y}\,(B+B^2)\ll B^{-4}
$$

by (1). The random part alone costs $O(B^{-5})$.

For $i\ne i'$ the collision probability is $|\mathcal A_i\cap\mathcal A_{i'}|/(n_i n_{i'})$. In fact the two pools are identical if the rows of signs agree and disjoint otherwise. The probability of any collision is at most $\binom r2/\min_i n_i=o(1)$ by (23) and $r=O(B)$. We discard both failure events by a union bound, without conditioning the moment calculation on distinctness. Only on distinct tuples do we invoke (13), whose scaled error is $O(B^{-3})$.

Every ordered tuple in $\prod_i\mathcal A_i$ has probability $(\prod_i n_i)^{-1}$. Thus for the fixed prescription at least

$$
(1-o(1))\prod_{i=1}^r n_i
 \ \ge\ \exp(rY-C_2rY/B)
$$

ordered tuples of distinct primes realize it with the tail bound above. The uniform failure bounds apply separately to every prescription. For each target in §5.1 fix one successful prescription and add the rounding, tail and truncation errors. This gives $C_3 B^{-3}$ with a fixed $C_3$ and proves Theorem 2. There is no union bound over targets. This argument for a fixed prescription also works for $r=1$.

The top field ramifies at precisely the finite primes $q_1,\ldots,q_r$. Each ramifies in a generator field, and a compositum of local unramified extensions is unramified. At most $r!$ orderings therefore give the same field. Since $\log(r!)\ll r\log(2r)=o(rY/B)$, the count holds also for distinct top fields admitting a suitable ordering, after increasing $C_2$.

## 6. Fixed demands and deletion of occupied classes

For a real function $F$ on $G$ put $w_b=\widehat F(b)$. Inversion gives

$$
\sum_{b\ne0}w_b(\chi_b(g)-1)=F(g)-F(0),\qquad
\sum_{b\ne0}w_b=F(0)-w_0. \tag{25}
$$

In particular the absent column at frequency zero matters for translations. Contract (13) with $D_r w_bv_j$. Using the translation from §4.2 gives

$$
\begin{aligned}
\mathcal{T}_Q&=\sum_{b\ne0}w_b v\cdot(D_r Q_{\cdot b})\\
&=D_r\sum_{p\le T}(v\cdot a_p)(F(g_p)-F(0))\\
&\quad +D_r(F(0)-w_0)v\cdot l_Q
  +O\left(B^{-3}\sum_{b\ne0}|w_b|\right).
\end{aligned} \tag{26}
$$

Set $L_{\ast}=\sum_{b\ne0}s_bw_b$ and $M_{\ast}=\sum_{b\ne0}|w_b|$. Recall that $\sigma_{jb}=\operatorname{sgn}(v_j)s_b$. If $s_bw_b\ge0$ for every $b\ne0$, the coefficients of the scaled entries in $\mathcal T_Q$ are $\sigma_{jb}|v_j||w_b|$. Thus $\mathcal T_Q\ge t_\sigma(Q)L_{\ast}$ since $M_{\ast}=L_{\ast}$ and $\|v\|_1=1$. For $\|D_r Q-a\sigma\|_\infty\le\eta$ we always have $\mathcal T_Q\ge aL_{\ast}-\eta M_{\ast}$ by linearity and the triangle inequality. This second inequality allows sign changes. In either case we divide by the signed mass only after proving it positive.

For a maximizing $s$, the unmodified $F=\operatorname{sgn}J_s$ has aligned weights of total absolute mass $D_r$ by (16). Bound the first term of (26) by (15) above a fixed cutoff and use (14) on the $-F(0)$ subtraction. The translation costs $O(D_r)$. Since $\log\log T=\log B+O(1)$, division gives the uniform untrimmed bound in Theorem 3.

Fix a cutoff $8\le P_0\le T$. For a given tuple let $E$ consist of 0 and the occupied classes $g_p$ with $p\le P_0$ outside $S$. Put $e=|E|\le1+\pi(P_0)$. By making $F$ vanish on $E$, the prime term in (26) becomes at most $D_r\|F\|_\infty S(P_0)$. Repeated locations contribute only once to $e$. The function after deletion may depend on the tuple. In the arguments below **all signs of the demand are selected before the tuple**.

### 6.1. Even rank

Use the full signs of (18) and $F(g)=K s_g 1_{g\notin E}$. Orthogonality, (18) and Parseval give

$$
\begin{aligned}
w_b&=s_b-K^{-1}\sum_{g\in E}s_g\chi_b(g),&
|w_b-s_b|&\le e/K,\\
L_{\ast}&=N-e-w_0,&
\sum_b w_b^2&=N-e,\qquad \sum_b|w_b|\le N.
\end{aligned} \tag{27}
$$

Indeed pairing $F$ with the full sign transform gives $N-e$ before removing the term at zero. The last estimate follows by Cauchy–Schwarz from the sum of squares. In particular $L_{\ast}=N-1-e+O(e/K)$ and $M_{\ast}\le N$, even for deletions that change signs. By (26) and $D_rK=N-1$,

$$
\mathcal{T}_Q\le(N-1)S(P_0)-D_r w_0\, v\cdot l_Q+O(NB^{-3}). \tag{28}
$$

First take $r$ sufficiently large and $P_0=K\ge8$. Chebyshev's estimate gives $e\ll K/r$, hence $e<K$ and every sign persists. We have $w_0=1+O(e/K)$ and $(N-1)/L_{\ast}=1+O(e/N)$. The translation costs $O(N^{-1/2})$ after division. Formula (15) has error $O(r^{-2})$, and replacing $\log T$ by $2B+L_N$ inside the logarithm costs $O(\log B/B)$. The main logarithm is $H+\log(4+2L_N/B)$. Thus division by the signed mass contributes $O((1+H)/(r\sqrt N))$ to the error, proving (5).

For approximation take $P_0=N$. Then $e=O(N/r)$, $|w_0|\le1+e/K$ and $L_{\ast}=N(1+O(1/r))$. Apply the two-sided lower estimate $aL_{\ast}-\eta N$ to (28). The translation costs $O(N^{-1/2}+e/N)$ after division. Since $N/L_{\ast}=O(1)$, the tolerance contributes $O(\eta)$ even when $\eta$ varies. This proves (6). Bounded exceptional ranks in both arguments are covered by the untrimmed bound, since $\operatorname{sgn}J_s=s$ for (18) and approximation implies $t_\sigma(Q)\ge a-\eta$.

A one-sided test needs control of individual signs. In rank four take $u=(1,0)$, $b=(0,u)$ and $E=\{(x,0):x\in\mathbb{F}_2^2\}\cup\{(u,u)\}$. Here $s_b=1$ and $s_g\chi_b(g)=1$ at all five deleted points. Formula (27) gives $w_b=1-5/4=-1/4$. Thus arbitrary deletion can invalidate the one-sided test even though (28) still applies to a two-sided target.

### 6.2. Approximation in either parity

Take a maximizing $s$ and $F=1_{G\setminus E}\operatorname{sgn}J_s$. By (16) the punctured absolute mass is at most $D_r$. The signed mass is $\mathbb E_g F(g)J_s(g)$. Thus by Cauchy–Schwarz and $\mathbb E J_s^2=N-1$,

$$
D_r-L_{\ast}=\mathbb{E}_g 1_E(g)|J_s(g)|\le\sqrt{(e/N)(N-1)}.
$$

For a tuple approximating $a\sigma$ in the ratio array, (26) therefore gives

$$
aL_{\ast}\le D_r\big(S(P_0)+\eta+O(B^{-3})\big),
\qquad 0\le 1-L_{\ast}/D_r\ll\sqrt{e/N}.
$$

For large $r$ and $P_0=N$ we lose $O(D_r/\sqrt r)$ in signed mass, so $D_r/L_{\ast}=1+O(1/\sqrt r)$. Apply (15) and use $S(N)\ll 1+H$, so the loss on the prime term is $O((1+H)/\sqrt r)$ and the tolerance contributes $O(\eta)$. This gives (7), using the untrimmed estimate for bounded ranks. Taking $P_0=N/r$ instead gives $e=O(N/r^2)$ and changes the main logarithm by $O(\log r/r)$, proving the sharpening.

For raw values we must bound the translation. Put $f=\operatorname{sgn}J_s$ before deletion. Multiplication of $f$ by $\chi_b$ permutes its Fourier coefficients, moving $\widehat f(b)$ to zero. If $|\widehat f(b)|<|\widehat f(0)|$, this would increase its punctured absolute mass beyond $D_r$, contradicting (16). Thus $|\widehat f(0)|\le N^{-1/2}$ by Parseval. Deletion changes it by at most $e/N$. Since $F(0)=0$, the additional term in (26) after division by $L_{\ast}\asymp D_r$ is $O(N^{-1/2}+e/N)$. This is absorbed in (7) and its sharpening. The raw lower estimate still has the allowance $\Delta_{Z^{\mathrm{raw}}}$.

**A further range for two-sided approximation.** Suppose $H\to\infty$ and $V_1=N/H^2\to\infty$. Use $P_0=V_1$ and put $J_1=\log(B/\log V_1)$. Chebyshev's estimate gives

$$
\sqrt{e/N}\ll\frac{1}{H\sqrt{\log V_1}},\qquad
J_1=H+\log\left(1+\frac{2\log H}{\log V_1}\right)=O(H).
$$

Hence the loss from division by $L_{\ast}$ and the cost of translation are both $o(1)$ on the additive scale. Since $\log T/B\to2$, (15) and the preceding comparison yield, at either tolerance of Theorem 1,

$$
I_Q(\eta)\le cJ_1+c\log 2+o(1).
$$

Thus for growing rank of either parity with $H\to\infty$ and $H\le N^{1/2-\epsilon}$ for some fixed $\epsilon>0$, (4) and $\log V_1\ge2\epsilon L_N$ give $I_Q(\eta)=cH+O_\epsilon(1)$. If $\log H=o(L_N)$ then $J_1=H+o(1)$ and (4) gives the following bounds for ratios.

$$
cH-o(1)\le I_Z(\eta)\le cH+c\log 2+o(1).
$$

These deductions concern interpolation. The deleted coefficients need not have the signs required for a one-sided upper bound.

### 6.3. Growing odd rank

For each dimension $a\ge1$ write

$$
M_a=\max_{f:\mathbb{F}_2^a\to\{\pm1\}}\sum_b|\widehat f(b)|,\qquad
\beta_a=2^{-a/2}M_a .
$$

Here the zero frequency is included. By Parseval $\beta_a\le1$. The witness for $D_a$ in (16) is sign-valued, so $M_a\ge D_a$. Multiplication by a character translates the spectrum. Thus a maximizer for $M_a$ can have its smallest absolute coefficient at zero, of size at most $2^{-a/2}$ by Parseval. Omitting that coefficient and using (16) gives

$$
0\le M_a-D_a\le 2^{-a/2}.
$$

Tensoring with the rank-two signs of (18) multiplies the full mass by 2 because the Fourier coefficients multiply. Hence $\beta_{a+2}\ge\beta_a$ and along odd dimensions $\beta_a$ tends to a positive limit $\beta$. The preceding comparison gives $0\le\beta_r-D_r/\sqrt N\le 1/N$, so $D_r/\sqrt N\to\beta$ for odd $r$. We use neither its value nor a convergence rate.

For large odd $r$ let $a$ be the largest odd integer at most $r/3$, $m=2^a\asymp N^{1/3}$. In a maximizer for $M_a$ change the value at the origin to zero. Each Fourier coefficient changes by a number of absolute value $1/m$, costing at most one in total mass. Every numerator is now a sum of $m-1$ signs, hence odd. Tensor this modified function with the bent sign on the remaining even-dimensional factor to obtain $F_0$, with $\|F_0\|_\infty\le1$. Then

$$
\min_b|\widehat F_0(b)|\ge\frac{1}{\sqrt{mN}}\ge N^{-2/3},
\qquad
\sum_{b\ne0}|\widehat F_0(b)|\ge
\sqrt N(\beta_a-m^{-1/2})-1. \tag{29}
$$

Indeed the normalized transform of the bent factor has constant modulus $\sqrt{m/N}$ and total absolute mass $\sqrt{N/m}$. The short factor has minimum modulus at least $1/m$ and mass at least $M_a-1$. The last subtraction in (29) allows for the missing frequency zero. Fix $s_b=\operatorname{sgn}\widehat F_0(b)$ now.

Take $P_0=N^{1/4}$ and $F=F_0 1_{G\setminus E}$. Each coefficient changes by at most $e/N=O(N^{-3/4})$, smaller than the minimum in (29) for large $r$. Summing the coefficientwise bound over all $N$ frequencies costs at most $e$ in absolute mass. Thus the signs survive. Since $D_r\le M_r=\sqrt N\,\beta_r$ and $e/\sqrt N\ll N^{-1/4}$, (16) and (29) give

$$
0\le 1-L_{\ast}/D_r\ll\beta_r-\beta_a+N^{-1/6}=o_r(1).
$$

In (26) the translation costs $O(1)$ after division since $F(0)=0$ and $|w_0|\le1$. The main logarithm of (15) is $H+\log(8+4L_N/B)+O(\log B/B)$. Therefore

$$
t_\sigma(Q)\le cH+O\big(1+H(\beta_r-\beta_a+N^{-1/6})\big). \tag{30}
$$

This proves Theorem 3. The factor multiplying $H$ in the error tends to zero, with no rate assumed for $\beta_r-\beta_a$. Its product with $H$ need not be bounded by this argument.

## 7. The additive estimate and the approximation limit

### 7.1. Exchanging mass to include smaller primes

Assume $H\to\infty$ and $r\ge2$. Section 5 assigned all primes outside $S$ through $z=C_0Nr^6$ to class zero. We will use some of those primes as well. Work in **unscaled** coordinates throughout the exchange. For each finite $r$ we have the following representation of the body in (8).

$$
\mathcal{K}=\left\{\sum_g\int T_g(A(x))\,d\nu_g(x)
       \ \bigg|\ \nu_g\ge0,\ \sum_g\nu_g=\mu\right\}. \tag{31}
$$

Here the $\nu_g$ are finite Borel measures on the box. Each is dominated by $\mu$. The family of admissible tuples is compact in the finite product of weak topologies, by weak compactness of positive measures of mass at most one on a compact metric space and closedness of the sum constraint tested against continuous functions. Its image is compact by continuity of the integrands, and convex by linearity.

For any $\lambda$ the pairing of an image point with $\lambda$ is

$$
\sum_g\int A(x)\cdot W(g)\,d\nu_g(x)
 -\int A(x)\cdot W(0)\,d\mu(x).
$$

The last integral vanishes. The first sum is at most (8) by replacing every integrand by the same pointwise maximum and using $\sum_g\nu_g=\mu$. For equality, order $G$ and partition the box according to the first maximizing label. These sets are Borel by finite comparisons of continuous functions. Restricting $\mu$ to the respective sets gives admissible measures. Equality of supports proves (31). With total measure $\tau\mu$ we get $\tau\mathcal K$ for every $\tau\ge0$. All compactness and separation arguments are at a single rank.

Keep $z,U$ from §5. Put $V=\max(8,C_{\ast}N/H)$ with $C_{\ast}\ge1$ a sufficiently large fixed constant. Then $V_0\le V\le C_{\ast}V_0$. Eventually $V<z$, since $C_{\ast}N/(Hz)=C_{\ast}/(C_0 H r^6)$. By (20)–(22),

$$
W_{\ast}=\mathcal{L}(z,U)-C_4/(\log z)^2=H+O(\log(2r)/r),
\qquad W_{\ast}\mathcal{K}\subseteq K(z,U).
$$

Reserve $\kappa_V=C_8/\log V$ of this coefficient for a correction. We will choose $C_8$ from a uniform error estimate. For any such fixed choice the balance $\tau=W_{\ast}-\kappa_V$ is at least $H/2$ eventually, since the subtracted terms are bounded. We claim that every point of

$$
K(V,z)+\tau\mathcal{K} \tag{32}
$$

is a sum of one actual choice $T_{g_p}(a_p)$ per prime in $(V,z]$ and a point of $K(z,U)$. All primes up to $V$ will be assigned class zero.

Fix a point of (32). Represent its first summand by probabilities $\theta_{p,g}\ge0$ with $\sum_g\theta_{p,g}=1$ at each prime, and the second by measures with sum $\tau\mu$. Process the primes $V<p\le z$ outside $S$ one at a time. Keep a running sum of the assigned contributions, the averaged contributions at the unprocessed primes and the array represented by the current measures. Put

$$
\gamma=2/(3d),\qquad \delta_p=(V/p)^\gamma,\qquad
Q_p=\{x\in[-2,2]^d:\|x-x(p)\|_\infty\le\delta_p\}.
$$

There is a constant $b_d>0$ with $\mu(Q_p)\ge b_d\delta_p^{3d/2}=b_d V/p$. Since $0<\delta_p\le1$, each coordinate intersection contains an interval of length $\delta_p$. Its middle half has distance at least $\delta_p/4$ from both endpoints of $[-2,2]$. There $4-x^2=(2-|x|)(2+|x|)\ge\delta_p/2$, giving mass $\gg\delta_p^{3/2}$. Multiply over coordinates. Before processing $p$, the current measures have $\sum_g\nu_g(Q_p)=\tau\mu(Q_p)$. Hence one label $g_p$ satisfies

$$
\nu_{g_p}(Q_p)\ge \frac{\tau b_d V}{pN}\ge\frac{1}{p}
$$

if $C_{\ast}\ge2/b_d$, since $\tau\ge H/2$ and $V\ge C_{\ast}N/H$. Define $\zeta_p=\nu_{g_p}|_{Q_p}/(p\,\nu_{g_p}(Q_p))$ using these current measures. It is a submeasure of $\nu_{g_p}$ of mass exactly $1/p$, even if the restriction has much larger mass. Assign the prime wholly to $g_p$ and update

$$
\nu_g\ \longleftarrow\ \nu_g+(\theta_{p,g}-1_{g=g_p})\zeta_p.
$$

Only the measure at $g_p$ can decrease, by $(1-\theta_{p,g_p})\zeta_p\le\nu_{g_p}$. The increments sum to the zero measure. In particular, on **every** Borel set the sum of the current measures remains $\tau\mu$ by induction. This gives the same lower bound for the next box even if previous boxes overlap it or coincide with it. The step redistributes mass among labels and leaves previously assigned primes fixed.

By linearity the change of the running sum at this step is

$$
\sum_g(1_{g=g_p}-\theta_{p,g})\,
 T_g\left(a_p-\int A\,d\zeta_p\right).
$$

The argument of $T_g$ has sup norm $O(p^{-3}+\delta_p/p)$ by the mass and support of $\zeta_p$ and the Lipschitz bound on $A$. The absolute sum of the displayed coefficients is $2(1-\theta_{p,g_p})\le2$, so pairing the change with $\lambda$ costs $O(R(p^{-3}+\delta_p/p))$ by §4.2. Extend the bound to all $p>V$ using the same formula for $\delta_p$. Chebyshev's bound on $(2^jV,2^{j+1}V]$ gives

$$
\sum_{p>V}(p^{-3}+\delta_p/p)
 \ll_d V^{-2}+\sum_{j\ge0}\frac{2^{-j\gamma}}{\log(2^jV)}
 \ll_d \frac{1}{\log V}.
$$

Write $u$ for the original point of (32), $u_{\mathrm{pr}}$ for the sum now assigned to primes in $(V,z]$, and $u_{\mathrm{cont}}\in\tau\mathcal K$ for the point represented by the final measures. The finite procedure is independent of $\lambda$. Its total change $E'=u_{\mathrm{pr}}+u_{\mathrm{cont}}-u$ satisfies, simultaneously for all $\lambda$,

$$
|\langle\lambda,E'\rangle|\le C'\frac{R}{\log V}
 \le \frac{2C'}{c\log V}\,h_{\mathcal K}(\lambda).
$$

Choose $C_8\ge2C'/c$, independent of $V,\tau,r$. Separation gives $-E'\in\kappa_V\mathcal K$. Thus $u=u_{\mathrm{pr}}+(u_{\mathrm{cont}}-E')$ with

$$
u_{\mathrm{cont}}-E'\in\tau\mathcal K+\kappa_V\mathcal K
 =W_{\ast}\mathcal K\subseteq K(z,U),
$$

where the equality uses convexity. This proves the claim before any scaling or rounding.

### 7.2. The two lower bounds

Apply the lower support estimate from (20) to $K(V,z)$ and add $\tau h_{\mathcal{K}}$. By separation the set (32) contains the multiple of $\mathcal{K}$ with coefficient

$$
\begin{aligned}
A_{\ast}&=\mathcal{L}(V,U)-\kappa_V-\frac{C_4}{(\log z)^2}-\frac{C_4}{(\log V)^2}\\
   &=J_0+O\left(\frac{1}{r}+\frac{1}{\log V_0}\right).
\end{aligned}
$$

Indeed $\log U=(1-1/r)B$ and $0\le\log V-\log V_0\le\log C_{\ast}$, so the change in $\log\log V$ from $\log\log V_0$ is at most $(\log C_{\ast})/\log V_0$. The support coefficient from $K(V,z)$ can be negative. Only the sum $A_{\ast}$ needs to be positive, and this holds eventually since $\log V_0\le\max(\log 8,L_N)$ for $H\ge1$ and $J_0\ge H-O(1)$. Apply (19) with the translation allowance from (21). For every target $t$ with $\|t\|_\infty\le cA_{\ast}-\Delta_Q$ the unscaled point $t/D_r-\mathbf l_Q$ belongs to (32).

Apply the exchange to that point. Leave primes up to $V$ at class zero and keep the assigned primes in $(V,z]$. Round only the remaining point of $K(z,U)$ in scaled coordinates as in §5.1, correct on $(U,Y]$ and apply §5.2. The count and final tolerance are unchanged. Taking the larger of the radii in (22) and $cA_{\ast}-\Delta_Q$ is legitimate since each construction covers its entire cube. This proves the lower radius $cJ_0-O(1)$ in either parity and, if $N/H\to\infty$, the ratio radius $cJ_0-o(1)$ since both $r$ and $V_0$ then tend to infinity. Taking signed vertices and subtracting the tolerance gives the corresponding one-sided lower bounds.

### 7.3. Matching the scale in even rank

If $V_0=8$, then $J_0=\log B+O(1)$ and the untrimmed bound in §6 applies in either parity, also to $I_Q(\eta)$ by the vertex argument of §1. More generally the same conclusion holds with $O_{c_0}(1)$ whenever $H\ge c_0N$. This covers bounded ranks as $H\to\infty$.

For $V_0>8$ and sufficiently large even rank take $P_0=\min(\sqrt N,V_0)$ in §6.1. Eventually $V_0=N/H\le N$, so $\log P_0\ge(\log V_0)/2$. Also $e\le1+\pi(\sqrt N)<\sqrt N$, so all signs persist and $L_{\ast}=N-1+O(e)\asymp N$. By (15) and (27)–(28),

$$
\begin{aligned}
S(P_0)&=cJ_0+O(1),\\
t_\sigma(Q)&\le \left(1+O(e/N)\right)S(P_0)+O(N^{-1/2}+B^{-3}).
\end{aligned}
$$

Here $\log T/B$ is bounded above and below. The denominator loss is $O(1)$ because $J_0-H=\log(L_N/\log V_0)=O(1+\log r)$, $e\ll\min(\sqrt N,V_0)$ and

$$
\frac{e}{N}(1+H+\log r)
\ll\frac{1+\log r}{\sqrt N}+\frac{H V_0}{N}\ll1.
$$

Testing the same vertex bounds $I_Q(\eta)$ up to the tolerance. Together with §7.2 this proves (3).

### 7.4. Two-sided ratio approximation

Let $H\to\infty$ and $N/H\to\infty$. In even rank take $P_0=V_0=N/H$ in the two-sided test (27)–(28), without the restriction $P_0\le\sqrt N$. Chebyshev's bound and (27) give

$$
\frac{e}{N}\ll\frac{1}{H\log V_0},\qquad
L_{\ast}=N-1+O(e),\qquad
J_0=H+\log\left(1+\frac{\log H}{\log V_0}\right).
$$

Here $1+\pi(V_0)\ll V_0/\log V_0$, and $\log V_0\to\infty$. In particular $J_0=O(H)$, $L_{\ast}\sim N$ and $(1+J_0)e/N=o(1)$. For a tuple approximating $a\sigma$ in the ratio array, (28) and the absolute mass bound give

$$
aL_{\ast}\le (N-1)S(V_0)+O\big(N(B^{-3}+\eta)\big).
$$

On division the last term costs $O(B^{-3}+\eta)=o(1)$ at either tolerance of Theorem 1. The change on replacing $(N-1)/L_{\ast}$ by $1$ costs $O((1+J_0)e/N)=o(1)$. In (15) we have $(\log T)/B=2+\exp(-H)+10(\log B)/B\to2$. Consequently

$$
I_Z(\eta)\le cJ_0+c\log 2+o(1).
$$

This bound on the whole cube uses a single vertex and requires no sign preservation. The same upper bound holds for $I_{Z^{\mathrm{raw}}}(\eta)$ since the translation after division costs $O(N^{-1/2}+e/N)=o(1)$ by (27). The lower construction for raw values still has the fixed allowance $\Delta_{Z^{\mathrm{raw}}}$.

To compare with the other estimates, in the common range with §6.2 we have $V_1\le V_0$ eventually, hence $J_1\ge J_0\ge H$. When $\log H=o(L_N)$ both $J_1-H$ and $J_0-H$ tend to zero. When $J_0-H$ is unbounded the error terms in (5)–(7) matter. In particular, for $H=O(r\sqrt N)$ the error in (5) is bounded and $J_0-H=O(1)$. For larger $H$ the variable cutoff in §7.3 keeps the additive error bounded around $cJ_0$.

## 8. Completion of the proof and consequences

### 8.1. The relative law

For $r\ge2$ and $H\to\infty$ the radius in (4) is eventually positive, even with the raw translation cost. Choose $C\ge C_3$ in Theorem 1, increasing it as needed for §8.2. Theorem 2 directly gives $I_Q(\eta)\ge cH-O(1)$ at either tolerance. Taking the corresponding vertex for each pattern and subtracting $C_3B^{-3}$ gives $P_Q\ge cH-O(1)$. The minimum over patterns costs nothing because the constants are uniform.

For $r\to\infty$ in even rank, (5) has main logarithm $H+O(1)$ and error $o(H)$. In odd rank (30) gives the same relative upper bound since $a\to\infty$ with $r$ through odd dimensions and $\beta_r-\beta_a\to0$. We use no estimate for $H(\beta_r-\beta_a)$ on the additive scale. At bounded ranks the untrimmed bound suffices since $\log B=H+O_r(1)$. In all cases the vertex argument of §1 transfers the upper bound to $I_Q(\eta)$. If either relative error failed to tend to zero along some sequence, a subsequence bounded away from zero would have a further subsequence of constant rank or one tending to infinity in a single parity. Each possibility has been excluded, proving (2).

The additive and relative laws are compatible throughout the range. When $V_0=N/H>8$ the identity in §7.4 gives $J_0-H=O(\log(1+\log H))=o(H)$. When $V_0=8$ we have $N\le8H$ and $J_0-H=\log(L_N/\log 8)=o(H)$ as well. Neither estimate requires $J_0-H$ to be bounded.

### 8.2. Fixed rank and individual patterns

Fix $r\ge1$. Write $\mathcal B_\infty$ for the closed unit sup-norm ball and $\mathcal Z_X$ for the finite set of logarithmic ratio arrays $Z(\boldsymbol q)$. The estimates (13), (20), the single-block rounding bound and the pool argument all hold also with $N=2$. We use none of the choices involving $1-1/r$ at rank one.

First, (13) puts each ratio array within $O(B^{-3}/\sqrt N)$ of $K(0,T)$. In support, the primes up to a fixed cutoff contribute $O(R)$, absorbed by the second bound of (19). Use the upper estimate in (20) for the rest and $\log\log T=\log B+O(1)$. Conversely, for a large fixed $z_0$, (20) gives $(\log B-C')\mathcal K\subseteq K(z_0,Y)$ for a fixed $C'>0$ and large $X$. Assign earlier primes class zero. For each point of the latter sum, use a single rounding as in §5.1 and then §5.2. This costs $O_r(1)$ in the unscaled norm. Thus with sufficiently large fixed $C',C_r'>0$,

$$
\begin{aligned}
\mathcal Z_X&\subseteq(\log B+C')\mathcal K+C_r'\mathcal B_\infty,\\
(\log B-C')\mathcal K&\subseteq\mathcal Z_X+C_r'\mathcal B_\infty .
\end{aligned}
$$

As $\mathcal K$ is bounded, changing each coefficient to $\log B$ moves the corresponding points by $O_r(1)$. This gives the asserted Hausdorff bound. Translation by $\mathbf l$ adds at most $\|l\|_\infty$ to the distance, which proves the bound also for raw arrays.

The functional $u\mapsto\min_{j,b}\sigma_{jb}u_{jb}$ is $1$-Lipschitz in sup norm. On $\mathcal{K}$ express the minimum as a minimum over the probability simplex $\mathcal{P}$. The finite-dimensional minimax theorem for continuous bilinear payoffs on compact convex sets gives

$$
\begin{aligned}
\max_{u\in\mathcal{K}}\min_{j,b}\sigma_{jb}u_{jb}
&=\max_{u\in\mathcal{K}}\min_{p\in\mathcal{P}}
  \sum_{j,b}p_{jb}\sigma_{jb}u_{jb}\\
&=\min_{p\in\mathcal{P}} h_{\mathcal{K}}\big((\sigma_{jb}p_{jb})_{jb}\big).
\end{aligned}
$$

The Hausdorff bound changes the supremum of this Lipschitz functional by $O_r(1)$ uniformly in $\sigma$. Positive homogeneity now gives (9). As $\sigma$ varies, the signed probability arrays cover the $\ell^1$ unit sphere. Their least support is exactly $c/D_r$ by §4.2. Multiplying the worst unscaled margin by $D_r$ gives the claimed scaled margin at every fixed rank, including rank one.

For the stronger interpolation assertion at $r=1$ keep the fixed cutoff $z_0$ and let $U=\sqrt Y$. Equation (21) on $(z_0,U]$ gives radius $c\log B-O(1)$, including translation. On $(U,Y]$ the untranslated radius is $c\log 2-O(B^{-2})$. The first rounding error is $O(z_0^{-1/2})$, smaller than half the latter radius if $z_0$ is sufficiently large. The second rounding costs $O(Y^{-1/4})$. Section 5.2 then gives the per-target count and $O(B^{-3})$ scaled error, with constants that can be included in $C_2,C_3$. Testing a vertex against the rank-one margin gives the matching upper bound up to $O(1)$.

### 8.3. Unscaled values

Let $F>0$. For a plus sign require $L(1,\Pi_j\otimes\xi_b)\ge F$ and for a minus sign require $L(1,\Pi_j\otimes\xi_b)\le F^{-1}$. The largest common factor guaranteed for every pattern is $\exp(P_{Z^{\mathrm{raw}}}/D_r)$. For the same requirements on ratios the factor is $\exp(P_Z/D_r)$. In the range $N=O((\log B)^2)$, we have $L_N\ge\log 2$ and $L_N=O(\log\log B)$, hence $H=\log B-\log L_N\sim\log B$. Applying (2) and the estimates for $D_r$ gives the following conclusions for either factor.

* If $N=o((\log B)^2)$ then $H\sim\log B$ and $H/D_r\to\infty$. Every pattern admits a factor at least $\exp((c-o(1))H/D_r)$ tending to infinity.
* If $N/(\log B)^2\to\infty$ and $H\to\infty$, the worst factor tends to $1$, since $H\le\log B+O(1)$ and $D_r\asymp\sqrt N$.
* If $N\sim\lambda(\log B)^2$ with $0<\lambda<\infty$, then $H\sim\log B$. The limit is $\exp(c/\sqrt\lambda)$ along even ranks and $\exp(c/(\beta\sqrt\lambda))$ along odd ranks by §6.3.

These are worst-pattern conclusions. They impose no such upper bound on each individual twist. The arguments use neither probabilistic independence of the $L$-values nor simplicity of zeros. The sharp constant for bounded $H$ and a general additive formula for the signed margin in growing odd rank remain undetermined here.

## 9. Scope of the Lean verification

The three files each import only `Init` and build together with `lake build` on Lean 4.34.1. They treat separate parts of the argument. The estimates connecting them to the prime sums and the actual arrays are supplied in the text.

### Walsh bounds and deletion

[TwistExtremes.lean](TwistExtremes.lean) uses the namespace `TwistExtremes`. The statements use integer data, unnormalized sums and inequalities with denominators cleared. Finite rational observations, directions and error bounds in the linear tests can be handled by multiplying through by positive common denominators.

**Walsh inequalities.** In arbitrary rank `General.exists_winner` supplies signs maximizing `General.Dnum`, whose winning value is $ND_r$. The theorems `General.dual_bound`, `General.dual_sharp` and `General.dual_aligned` give the integer version of (16) and alignment. The bounded test functions there take values in $\{-1,0,1\}$. The half-range inequality and its sharpness are expressed by `General.oscillation`, `General.sharp_interval` and `General.sharp_mass`. The proof for all real coefficients is given in §4.1.

In rank $2m$ with $m>0$ let $K=2^m$. The declarations `orthogonal`, `inversion`, `parseval` and `bent_transform` give the transform identities on pairs of bit strings. Theorems `uniform_bound` and `bent_sharp` give $K\sum_g|J_s(g)|\le N(N-1)$ with equality for the quadratic signs. The corresponding half-range results are `oscillation`, `bent_interval` and `oscillation_sharp`.

**Even-rank deletion.** For a deleted set $E$, `weight` is $u_b=K w_b$ in (27). Theorems `response`, `weight_sum`, `weight_deviation`, `signed_mass`, `aligned`, `absolute_mass`, `weight_energy` and `weight_budget` give the response, translation, sign and mass estimates. For $0\in E$, $|E|<K$ and the model $f_b=l+\sum_i a_i(\chi_b(g_i)-1)$, `obstruction` gives

$$
(t-\delta)\big(K(N-|E|)-u_0\big)
\le N\sum_{i:g_i\notin E}|a_i|-u_0 l
$$

if $s_bz_b\ge t$ and $|z_b-f_b|\le\delta$ for $b\ne0$, with the quadratic signs $s_b$. For a scaled margin one must multiply the observations, translation, prime coefficients and residual bounds by the same scale. The integer sign convention is $+1$ at zero, which is an allowed choice for the demands. The two-sided test `approximation` uses $0\in E$ and a nonnegative combined error bound, with no size restriction on $E$. Theorems `mixed_obstruction` and `mixed_approximation` contract the list of coordinates in a prescribed direction. The theorem `small_prime_deletion` constructs the occupied set from an early list, allows repeated locations and bounds the remaining contribution by the late list when the early length plus one is less than $K$.

**Other ranks.** The declarations `General.loss_identity`, `General.loss_squared` and `General.deletion_bound` give the signed mass identity, squared loss bound and absolute mass bound in §6.2. Theorems `General.delete_response`, `General.ratio_test`, `General.approximation` and `General.mixed_approximation` treat the untranslated two-sided test in arbitrary rank. The raw translation estimate in §6.2 is a separate argument here.

For rank $a+2m$ with $a>0$, `Tensor.factor`, `Tensor.product_mass` and `Tensor.zeroed_cost` apply to the construction of §6.3. For any short sign function, `Tensor.protected_coefficients` bounds the absolute coefficients from below by $2^m$ before deletion and division by $2^{a+2m}$. The sign choice `Tensor.demand` is independent of $E$. Theorems `Tensor.perturbation`, `Tensor.signs_survive` and `Tensor.remaining_lower` control deletion, with sign survival for $|E|<2^m$. Theorems `Tensor.obstruction` and `Tensor.mixed_obstruction` give the one-sided tests with translation.

**Finite support estimates.** In even rank, for a finite sample paired with its negative, `support` sums the widths over the original sample. With nonnegative cost and the scalar bound `Moment`, `support_cube` and `support_synthesis` give the finite analogues of (19). For $m_{\mathrm{samp}}>0$ original observations, the average half-range is `support` divided by $2m_{\mathrm{samp}}$. The theorem `moment_of_orthogonal` uses distinct coordinate indices, a bounded sample and a Gram matrix equal to a scalar multiple of the identity, and `bent_support` evaluates the support in the quadratic sign direction.

### Counting prime tuples

[TwistPools.lean](TwistPools.lean) treats §5.2 for a **fixed prescription**. The namespace `TwistPools.PrimePools` uses integer cutoffs, coefficient rows and a strict positive integer threshold $h$. With $2\in S$ and $2\le Y\le T\le X$, the tested primes are odd and do not divide the selected generators. Thus the signs on the pools agree with the Legendre symbols used here. The list `good` contains each admissible ordered tuple of distinct entries passing every tail test exactly once, by `mem_good` and `good_nodup`. Equality with the threshold counts as failure.

Write $m>0$ for a common lower bound on the pool sizes and $V,W$ for upper bounds on the sum of squares and sum of absolute values of each coefficient row. In `Estimates` the ratio $E/D$ with $E\ge0$ and $D>0$ bounds the absolute value of the average in each pool of **every nonempty product** of signs at up to $2s$ distinct tail primes. The argument uses the full Cartesian product before deleting collisions. It requires no independence between signs in one pool.

In `TwistPools`, `one_failure` and `moment_union` bound the failures over all rows and all nonzero columns. The identity `same_count` counts equal entries using the intersection of two pools, and `collision_bound` sums over pairs. In fraction form, `PrimePools.prime_remaining` bounds the proportion lost by

$$
\frac{\binom r2}{m}
+ k(2^r-1)\left[
  \left(\frac{2sV}{h^2}\right)^s
  +\frac{E}{D}\left(\frac{W}{h}\right)^{2s}
\right].
$$

The Lean inequality has denominators cleared. For $2^r\le Y$ and an integer $z\ge1$, `PrimePools.section52` retains at least a fraction $(z-1)/z$ if $zr(r-1)\le m$ and the bracket above times $2zkY$ is at most one. The separate `PrimePools.measured_count` computes a lower bound from the pools, sign products and rows, returning zero for an empty pool or a nonpositive threshold.

Rational data can be scaled together. Passage to the real coefficients and the threshold $B/\sqrt Y$, estimate (23), the character bounds, the deterministic subtraction and the eventual comparisons are outside the file. In particular the asymptotic count per target and the count of distinct top fields remain written arguments.

### Exchange and interpolation

[TwistMeasures.lean](TwistMeasures.lean) works over a linearly ordered field. In `TwistMeasures` an `Integral` is linear on an algebra of test functions. A `Flow` splits $\tau\mu$ into positive functionals indexed by the labels. The hypothesis `Frame` supplies a probability functional and $k$ centered orthonormal observables bounded in absolute value by $M_A$. The intended realization uses bounded measurable functions, including the box indicators. Countable additivity, measurability and the construction of the Borel measures are outside this model.

For each prime let $q_p=1/p$. The inputs in `Ready` include the fractional assignment, $Nq_p\le\tau\mu(Q_p)$, a bound $t_p$ on the error in replacing $a_{p,j}$ by $q_p A_j(x(p))$, and an oscillation bound $w_p$ about $A_j(x(p))$ on $Q_p$. The choice in `Flow.select` uses the current masses. The step preserves positivity and the sum on every admissible test, even for overlapping boxes.

For each prefix of the same choices, `Run.prefix_control` bounds the error at label $g$ in every observable by $e_g\ge0$, where $\sum_g e_g=B'=2\sum_p(t_p+q_pw_p)$ over that prefix. The choices precede the dual direction. Given coordinate majorants summing to at most $R$ at each label, `Budget.pair` bounds the pairing by $B'R$ without a factor $N$.

For the full list, `correction` uses the frame identities to construct nonnegative densities with sum $\kappa$ and the required correcting moments when $\kappa\ge kM_A B'$. With $\tau+\kappa>0$, `exchange` also normalizes the resulting splitting, and `Exchange.project` gives exact equality after applying the factors $\chi_b(g)-1$. The reserve estimate `Shells.reserve` takes block counts and geometric decay of the local errors as hypotheses. The prime counts, box masses and local error bounds establishing these hypotheses are proved in §7.1.

For (31), `Flow.envelope` gives the upper support bound and `selector` attains it given a maximizing label function with admissible cells. Given support witnesses and strict separation, `late_inclusion` supplies the inclusion for the late block. In `Stage.Support.cover` the early coefficient $u$ may be negative. The required radius is $c(u+\tau)-\Delta\ge0$ after the translation allowance. With the exchange data, both rounding estimates and realization of prescribed choices, `Stage.interpolate` gives a witness for each target. The compactness and separation theorems, probabilistic rounding and prime realization used to supply these data remain on paper.

### Margins and limits

The structure `Values` takes the extremal quantities as least upper bounds, adjoining zero for the radius. The deduction from signed vertices does not assume the radius is attained. Given the construction with nonnegative lower radius and the fixed-demand test of §7.3, `additive_even` bounds both scaled quantities about $cJ_0$ with the stated losses and tolerance. For §7.4, `sharp_lower` uses a construction loss bounded by a constant divided by a diverging scale. The upper implication `sharp_upper` uses the two-sided vertex test with controlled mass loss and a vanishing remainder. The shift $c\log 2$ in the even-rank application is an input. The gap between the two bounds remains.

For $c>0$ and $H\to\infty$, `relative_law` proves convergence of both $P_Q/(cH)$ and $I_Q(\eta)/(cH)$ to one under `Arch`, `LowerInputs`, `UpperInputs` and `Spectrum`. These require an Archimedean bound, eventual constructions with bounded losses and tolerances, the comparison $cH\le cJ_0+O(1)$, and fixed-demand tests for bounded ranks and both growing parities. The normalized odd Walsh maxima are assumed nondecreasing and at most one. The proof derives the small difference needed in §8.1 without assuming a rate and allows oscillating ranks. The arithmetic verification of these hypotheses, the fixed-rank Hausdorff and minimax arguments and the unscaled consequences in §§8.2–8.3 remain outside Lean.
