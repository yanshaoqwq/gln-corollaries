# A quintic field in the joint Hecke spectrum of a compact tower

## Abstract

We construct a subspace of one scalar Laplace eigenspace on every connected component at all sufficiently high levels of a compact arithmetic tower. Its Hecke operators satisfy an exact joint moment law. The law holds up to a height linear in the level exponent $r$, at good degree-one places with at most one place above each rational prime. The subspace has dimension comparable to the $21/52$ power of the volume. At level $7^r$ we can prescribe any point of $[0,25]^s$ to accuracy $O(1/\log r)$ per coordinate for $s\asymp r/(\log r)^2$ commuting positive Hecke operators. We can also put all the coordinates in a two-sided window just below 25 with defect of order $(\log r)^{-2}$. In either case the selected vectors span at least $49^{252r-o(r)}$ dimensions. The proof combines a norm estimate for CM ray classes with a Fourier bound for translated boxes.

The prescribed family comes from a quintic with normal closure of group $S_5$ over the base field. We assume a forward finite-image reciprocity statement for this family. A fixed finite set of the two-sided tests recognizes the inducing field among finite-image matches on the mean-zero spectrum. Under complex-place spherical Ramanujan in rank five the Laplace eigenvalue is **the first positive eigenvalue**, equal to $25/26$ of the bottom on the symmetric space. A further converse makes the recognition result apply to all passing constituents at this minimum. On a suitably chosen common tower cyclic induction already supplies the same numerical upper bound and growth rates, with a different set of split primes.

## 1. Statements

Let $K=\mathbf Q(i)$, let $p$ be its place over 7 and put $q=Np=49$. Write

$$
\mathcal S=\mathrm{PGL}_{25}(\mathbf C)/\mathrm{PU}(25),\qquad
\lambda_0=\inf\operatorname{Spec}_{L^2}(\Delta_{\mathcal S}),\qquad
\lambda_*=\frac{25}{26}\lambda_0 .
$$

Use the nonnegative scalar Laplacian for any fixed invariant metric, with the same metric on quotients. All logarithms are natural. Use normalized parabolic induction, $|\varpi_v|_v=(Nv)^{-1}$ and $|z|_{\mathbf C}=z\bar z$. Reciprocity sends a uniformizer to geometric Frobenius. Galois representations are understood to be continuous. Matching means equality of the **full** normalized unramified Satake and Frobenius multisets at almost every finite place. All vector dimensions are over $\mathbf C$.

### Inputs and conventions

We use four separate hypotheses. Section 2 identifies their sources.

* **A** gives, for each irreducible finite-image $R_\chi$ constructed in Section 3, a unitary cuspidal representation $\pi_\chi$ of $\mathrm{GL}_5(\mathbb A_K)$ whose normalized Satake multiset agrees with the Frobenius eigenvalues of $R_\chi$ almost everywhere.
* **R∞** says that every unitary cuspidal representation of $\mathrm{GL}_5(\mathbb A_K)$ spherical at the complex place has purely imaginary normalized spherical exponents there.
* **Rf** bounds the absolute normalized Satake trace by 5 at any spherical finite place of every unitary cuspidal representation of $\mathrm{GL}_5(\mathbb A_K)$, with arbitrary infinity type.
* **C** is the additional converse that every unitary cuspidal representation of degree five over $K$ whose complex parameter is five trivial characters matches an irreducible finite-image representation almost everywhere.

Write $Y_r$ for the full adelic quotient at level $r$, including the maximal compact at infinity, and $X_r$ for any one component. Write $U(\pi,d)$ for a split discrete representation of length $d$ with unitary cuspidal base $\pi$. A split transfer below is the discrete Jacquet–Langlands transfer from the inner form to $\mathrm{GL}_{25}$. Its length refers to this classification on the split group.

### Theorem 1. Manifolds and spectrum

There exist a totally real quintic $F/\mathbf Q$ with normal closure of group $S_5$, the CM field $E=FK$, a central division algebra $D/K$ of degree 25 and a fixed product level away from $p$ with the following properties. On $\mathrm{PGL}_1(D)$ take this level and principal level $7^r$ at $p$. For $r\ge1$ the $X_r$ are compact manifolds locally isometric to $\mathcal S$. Choose the components compatibly under the covering maps $\mathrm{pr}_r\colon X_r\to X_{r-1}$ for $r\ge2$.

Under **A**, for every $r\ge2$ and on every component there is a subspace $W_r$ invariant under all the operators $A_v$ below, with

$$
W_r\subseteq \ker(\Delta_{X_r}-\lambda_*)\cap
          \big(\mathrm{pr}_r^* L^2(X_{r-1})\big)^\perp,
\qquad
\dim W_r\asymp q^{252r}\asymp\operatorname{vol}(X_r)^{21/52}.
$$

At these levels the first positive scalar eigenvalue on each component satisfies

$$
\frac{249}{260}\lambda_0<\lambda_1(X_r)\le\lambda_* .
$$

The strict lower bound is independent of **A**. Under **A** and **R∞** the right inequality is an equality. In fact **R∞** gives the lower bound $\lambda_*$ for the whole positive spectrum and forces every contributing transfer at $\lambda_*$ to have length five and base with trivial complex parameter. Adding **C** gives irreducible finite-image matches for all those bases. Neither **Rf** nor **C** enters the eigenvalue calculation.

We can choose the away level for both this construction and a cyclic example. On that common tower the upper bound already follows from cyclic induction without **A**, so **R∞** alone suffices for equality there. Section 9 explains the dependence on the tower and why the two families are distinguished by the tests.

### The operators

Exclude a fixed finite set of rational primes containing 7, the division primes and all primes ramified in the normal closure of $E/\mathbf Q$. Also exclude the rational primes below any place of bad reduction, ramification of the fixed inducing character or nonmaximal fixed level. On the common tower include the corresponding exclusions for both constructions. Call the finite places above all remaining primes good. At such a place $v$ put $Q_v=Nv$. On the union of components let $T_v$ be the right spherical Hecke operator with Satake transform $\sum_{j=1}^{25}x_j$, equivalently $Q_v^{-12}$ times the coset sum for $\operatorname{diag}(\varpi_v,1,\ldots,1)$. Put

$$
b_v=\sum_{j=-2}^2 Q_v^j,\qquad A_v=b_v^{-2} T_v^* T_v .
$$

The $A_v$ preserve each component, are positive and self-adjoint, and commute. Write $a_v$ for a joint eigenvalue coordinate. Under **Rf**, $0\le A_v\le25$ on all of $L^2_0(X_r)$, the orthogonal complement of the constants. This upper bound holds on $W_r$ already under **A**.

### Theorem 2. Exact law and simultaneous localization

Assume **A**. Take good degree-one places $v$ of $K$, at most one over each rational prime. For $w\mid v$ in $E$ let $f_w=[k_w:k_v]$ be the residue degree. The equal-dimensional summands of $W_r$, indexed by $\chi\in\mathcal C_r$ of Section 3, have coordinates $z_w$ on the unit circle. We count one label per $\chi$, with

$$
a_v=\left|\sum_{w\mid v,\ f_w=1} z_w\right|^2,\qquad
\prod_{w\mid v}z_w=\epsilon(v),
$$

where $\epsilon$ is the sign character of the action on the five embeddings of $E/K$ and $\epsilon(v)$ is its Frobenius value. Let $H_1$ be the finite quotient of Section 3 and choose

$$
0<\kappa<\frac{\log 7}{|H_1|},\qquad R=\kappa r.
$$

For all sufficiently large $r$ the uniform label average equals integration against the product over $v$ of translated Haar probability on the tori $\prod_{w\mid v}z_w=\epsilon(v)$. This holds for every Laurent polynomial in finitely many of these coordinates whose monomials $z^n$ all satisfy

$$
H(n)=\sum_w |n_w|\log Nw\le R .
$$

For polynomials in the $a_v$ whose expansions obey the height bound this gives normalized joint traces. In particular a product $\prod_v a_v^{h_v}$ is covered if $2\sum_v h_v\log Q_v\le R$, since each factor expands in degree-one ratios. Thus $\operatorname{tr}(A_v|W_r)/\dim W_r$ counts the degree-one factors over $v$ if $2\log Q_v\le R$.

For the simultaneous assertions take good rational primes split completely in the normal closure of $E/\mathbf Q$, choosing one $v$ over each. At each of $s$ such places order the five factors, write their coordinates as $z_1,\ldots,z_5$ and take arbitrary centers for the four ratios $z_i/z_5$ with $i\le4$. Measure circular distance in turns. For arbitrary half-widths $0<\delta_{vi}<1/2$ satisfying

$$
\sum_v\sum_{i=1}^4\frac{2\log Q_v}{\delta_{vi}}\le R
$$

the fraction of labels in the open box is at least

$$
\frac23\prod_{v,i}\frac{8\delta_{vi}}{\pi^2}.
$$

Choose all these rational primes up to $\beta r/\log r$ with $0<\beta<30\kappa$. Then $s\asymp r/(\log r)^2$. The following estimates hold for all sufficiently large $r$.

1. Given any $(t_v)\in[0,25]^s$, the sum of the simultaneous eigenspaces in $W_r$ with $|a_v-t_v|\le 80\pi/\log r$ at every selected place has dimension at least $q^{252r-o(r)}$, uniformly in the targets.
2. Impose at every selected place the window $c_1/(\log r)^2\le 25-a_v\le c_2/(\log r)^2$, where $c_1=64$ and $c_2=10(10\pi)^2$. The dimension in $W_r$ lies between $\dim W_r\,(c/\log r)^{4s}$ and $\dim W_r\,(C_0/\log r)^{4s}$ for fixed positive $c,C_0$. In particular it is at least $q^{252r-o(r)}$.
3. For any fixed nonempty list of $s$ such split places, there are constants $0<c'_1<c'_2$ depending on the list for which imposing $c'_1/r^2\le 25-a_v\le c'_2/r^2$ gives dimension comparable to $r^{-4s}\dim W_r$.

The first two conclusions also hold with cutoff $r/(\log r)^2$ and $s\asymp r/(\log r)^3$. These are dimensions with multiplicity. Label coordinates need not be observable separately and distinct labels can give the same joint values. All upper dimension bounds concern only $W_r$.

**Refinement for the observables.** For the same $\kappa$, joint operator moments are in fact exact if $\sum_v h_v\log Q_v\le R$. The ratio-box bound holds up to cost $2R$, so the growing-list conclusions hold for every $0<\beta<60\kappa$. The proof at the end of Section 7 uses the special exponents of the observables. The general Laurent polynomial assertion retains the cutoff $R$.

### Theorem 3. Recognition

There is a fixed nonempty finite subset of the completely split tests of Theorem 2, with a suitable choice of places over the rational primes, for which the following holds for all sufficiently large $r$. Use the windows of Theorem 2(2) at these places, or those of Theorem 2(3) for this fixed set. Take any simultaneous eigenfunction of the selected $A_v$ in $L^2_0(X_r)$ whose coordinates lie in these windows. Extend it by zero to the other components and project in the adelic automorphic decomposition.

* Every nonzero automorphic projection has split transfer $U(\pi,5)$.
* If $\pi$ matches a degree-five finite-image parameter, that parameter is irreducible and induced from a character of a $K$-conjugate of $E$. Every quintic inducing field is such a conjugate. The projective image surjects onto $S_5$.
* At $\lambda_*$, **R∞** and **C** together ensure that the finite-image conclusion applies to every such projection.

The first two implications require none of the four hypotheses. Under **A**, Theorem 2 gives passing subspaces for the prescribed field. We make no inference of finite image from the tests alone at arbitrary energy.

## 2. The conditional inputs and their normalizations

References to declarations and line numbers in this section are to `Challenge.lean` for `constantterm/gln`, revision `9924a353b78b2920c20fdf585ae0e302d6206451`. We take the indicated claims as hypotheses. We do not use or evaluate their proofs. The translations below are mathematical, with the usual interpretation of adelic functions and local representations. They are independent of the Lean component of this paper.

### The two Ramanujan inputs

Use the **second conjunct** of `Results.ramanujan_selberg` ([37630–37632][L37630-L37632]). For every number field $k$ realized as a subfield of $\overline{\mathbf Q}$ (`CharactersWithLocalConditions.Fld`, [1002–1008][L1002-L1008]) and every $n>0$ it asserts `MainClauses.ArithmeticGeometry.Eigen.OverField k n pos` ([22882–22889][L22882-L22889]). Realize $K$ in this model. We need two projections.

**The complex place.** `OverField.selberg` is `GeneralLinearForms.Main.SelbergConj k` ([4270][L4270]). For every embedding $\tau$, `RamanujanSelberg.Form` $f$ and multiset $l$, it asserts

$$
\operatorname{HasInfinitesimalCharacter}(\tau,f.\phi,l)
\ \land\ \operatorname{SphericalAt}(\tau,f)
\quad\Longrightarrow\quad
\Re z=0\quad(z\in l).
$$

A `Form` ([4038–4042][L4038-L4042]) consists of a positive rank and an `IsCuspForm` ([3947–3955][L3947-L3955]). Choose a nonzero smooth, compact-finite pure tensor in the unitary cuspidal base with spherical infinite vector. It is continuous, left rationally invariant, transforms by its unitary central character, is bounded by rapid decay of cusp forms modulo center and has zero integrals along the maximal standard unipotent radicals over additive fundamental domains. Thus the indicated conditions hold. For our nonreal embedding `SphericalAt` ([4249][L4249], [4144–4145][L4144-L4145]) asks for right $\mathrm U(n)$-invariance in the continuous complex identification extending $\tau$. This identification is unique by density. There is no real identification.

To check **R∞**, write the spherical infinitesimal parameter in normalized induction as $|z|_{\mathbf C}^{u_j}$. In `elementaryLieDerivative` ([4003–4007][L4003-L4007]) the complex derivative is $(D_X-iD_{iX})/2$. Applied in one diagonal variable to $|z|_{\mathbf C}^{u}$ it gives $u$ at 1. The Capelli column determinant in `capelli`, `InfAt` and `HasInfinitesimalCharacter` ([4009–4021][L4009-L4021]) uses the shifts $(n-1)/2-b$, with $b$ starting at zero. By the Harish-Chandra isomorphism its eigenpolynomial in the auxiliary variable $t$ is $\prod_j(t+u_j)$. Indeed the column determinant on a highest weight $\mu$ has diagonal product with entries $t+\mu_j+\rho_{n,j}$, since the rightmost moved column in any other term acts by a raising operator. The shifted weight is the normalized induction parameter. Here

$$
\rho_n=\left(\frac{n-1}2,\frac{n-3}2,\ldots,\frac{1-n}2\right).
$$

Thus $l$ is the multiset of the $u_j$, including multiplicities even at singular parameters. This proves the required translation. For comparison, in the `AutomorphicRepresentationsGL.Cusp` model `OverField.tempered` gives `Eigen.Tempered.complex` ([22860–22862][L22860-L22862]), whose spherical conclusion includes zero real parts and the bound $(n^3-n)/12$ for the negative **single** Casimir of [22830–22833][L22830-L22833]. The sum of the two complexified factors doubles that normalization on spherical vectors. We compute a metric-independent ratio in Section 5. The real-group `GeneralLinearForms.Main.Laplace` clause ([4274–4275][L4274-L4275]) does not supply this complex-place argument.

**Finite places.** `OverField.hecke` is `Eigen.Hecke` ([22867–22868][L22867-L22868]). For an `IsCuspForm` fixed by $\mathrm{GL}_n(\mathcal O_v)$ that is an eigenfunction of the unscaled $i$-th coset sum, its eigenvalue has absolute value at most $\binom ni Q_v^{i(n-i)/2}$. The cosets and the factor in `RamanujanSelberg.Sat` are given in [3961–3979][L3961-L3979]. Use the same cusp-form argument with any nonzero compact-finite archimedean vector. Take a spherical vector at $v$ and $n=5,i=1$. Dividing by $Q_v^2$ proves **Rf**. No finite-place estimate is needed to prove the lower bound for the Laplacian.

### Forward finite-image reciprocity

In the **first conjunct** of `Results.base_change_induction_strong_artin` ([37639–37641][L37639-L37641]) take the `MainClauses.ArithmeticGeometry.Model.StrongArtin ε rec F` part ([23645–23649][L23645-L23649]), with $K$ in the field slot $F$. The assertion is conditional on `LocalCorrespondence.IsLocalLanglandsData a ε rec` ([8273][L8273]). Supply such data from the `LocalCorrespondence.LLC` part of `Results.words` ([37621][L37621], [8289][L8289]). We do not use the general transfer assertions alongside it.

For a continuous complex Galois representation $\sigma$, lines [23645–23646][L23645-L23646] give a family $\psi$ with `ψ.Gal σ`. For every such family they give

$$
\psi.\mathrm{Cuspidal}(\mathrm{rec})\quad\Longleftrightarrow\quad
\sigma\text{ is irreducible}.
$$

Irreducibility is the invariant-subspace condition at [19494–19495][L19494-L19495]. For an irreducible $\sigma$ we thus obtain a cuspidal unitary $P$ with `P.Rec rec ψ` ([9161][L9161]). Here `Rep.Cuspidal` sets the lower submodule equal to zero and requires vanishing constant terms, and `Rep.Unitary` specifies a unitary **central character** ([8648–8650][L8648-L8650]).

To see the usual Hilbert space interpretation, use `SmFin` and `IsAut` ([8611–8624][L8611-L8624]). The two continuous complex identifications in `AtInf` ([8606–8607][L8606-L8607]) give the two Capelli families, whose coefficients generate the two enveloping-algebra centers. At a fixed finite level only finitely many finite adelic representatives are needed by the determinant class description and strong approximation for $\mathrm{SL}_5$. The growth bounds at those representatives suffice for cuspidal rapid decay. The vectors therefore lie in the cuspidal Hilbert space modulo center. By the cuspidal decomposition, stability and `IrrSub` with zero lower submodule ([8631–8643][L8631-L8643]) single out one irreducible automorphic module. In its restricted tensor product a nonzero intertwiner from a smooth irreducible as in `Loc` ([8654–8655][L8654-L8655]) identifies the local factor.

At finite places `Fam.Gal` ([8854–8857][L8854-L8857]) gives zero monodromy and the restriction of $\sigma$ up to conjugacy. The local embeddings exist by extension to algebraic closures, and each local Weil element preserves the subfield algebraic over $K$. The `Rep.RecFin` part of `Rep.Rec` ([8810–8813][L8810-L8813]) identifies the parameter of the local factor under the chosen `rec`.

In particular this gives **A** without having to identify a ramified correspondence by name. In [8032–8039][L8032-L8039] degree $+1$ lifts arithmetic Frobenius. By `IsArt` ([8124][L8124]) an element of degree $-1$ maps to an element of absolute value $Q_v^{-1}$. This is a uniformizer. Indeed the degree-zero image consists of units, and surjectivity makes the positive valuation of the image of any lift of degree $-1$ a generator of the valuation group. At an unramified place the finite parameter is a sum of unitary unramified lines. Take the corresponding unramified characters with those geometric Frobenius values on a uniformizer. The rank-one central character clause `cc`, the normalized induction clause `lang` and injectivity `inj` ([8244–8257][L8244-L8257]) identify their irreducible unitary principal series with the prescribed local factor. Here each line is essentially discrete of exponent zero ([8091–8092][L8091-L8092]), and the induction uses the half modulus ([8167–8175][L8167-L8175]). This is the Satake convention of **A**.

### A direct local check for the full forward clause

Denote the map of `IsArt` by $a_v^{\mathrm{loc}}$ and the usual map from the Weil group to $K_v^\times$ in geometric normalization by $a_v^0$. For $w$ of degree $-1$ both values are uniformizers. Every finite-order character of $\mathcal O_v^\times$ extends by value 1 on $a_v^0(w)$. The kernel of the extension is a local norm group by class field theory. The norm-subgroup condition at [8125–8126][L8125-L8126] therefore puts $a_v^{\mathrm{loc}}(w)$ in that kernel as well. Characters separate units, so the two values agree. Elements of degree $-1$ generate the Weil group. This determines the convention also on ramified lines.

Decompose a finite local representation into irreducibles. By `surj` and `sc` ([8246][L8246], [8253][L8253]) each irreducible Weil summand comes from a supercuspidal. Indeed `WD.Irr` tests irreducibility of the Weil action ([8073][L8073]), and `SC` expresses vanishing of the proper maximal Jacquet modules ([8152–8153][L8152-L8153]). The central character is unitary by `cc` and surjectivity in `IsArt`, hence the supercuspidal is unitary. These parameters have exponent zero and zero monodromy. Unitary induction is irreducible here, and `lang` and `inj` identify the normalized product by its direct-sum parameter (`WD.IsSum`, [8075–8077][L8075-L8077]). This identifies the split characters at $p$ and gives the two fixed supercuspidal types of Section 3. At other fixed places the induction from each $w\mid v$ varies by an unramified unitary twist. An unramified character upstairs is the restriction of one downstairs, by taking an $f_w$-th root of its uniformizer value for residue degree $f_w$. The clause `tw` ([8248–8249][L8248-L8249]) carries these twists to the supercuspidal factors.

At either embedding the complex Weil group is $\mathbf C^\times$ ([8720–8721][L8720-L8721]). Taking the identity Galois element in `Fam.Gal` ([8858–8859][L8858-L8859]) gives trivial action, since the complex scalars commute. The only weights in `IsComplexParameterOf` are then $(0,0)$. The nonzero intertwiner of `Receives` identifies the infinite factor with the irreducible normalized principal series of trivial characters. This gives a direct route to the local facts for the constructed family. Section 4 proves what is needed even with only weak matching, including for competitors.

### The additional converse

The **last clause** at [23649][L23649] says that for `Model.Isobaric rec ψ {0}`, existence of a continuous $\sigma$ with `ψ.Gal σ` is equivalent to trivial action of complex scalars in every infinite Weil parameter. To apply it, start with a unitary cuspidal base of trivial complex parameter and take its module of smooth compact-finite vectors. At every finite place use `rec` on the local factor, realizing `Loc` by fixing nonzero vectors elsewhere. At infinity take the trivial action at both embeddings. The normalized principal series of the five trivial characters is irreducible and identifies with the infinite module. This gives `Receives` and `RecAt` by [8657–8659][L8657-L8659], [8734–8739][L8734-L8739], [8747–8750][L8747-L8750], [8758–8759][L8758-L8759] and [8800–8803][L8800-L8803]. Extend the intertwining map linearly from the principal series to the ambient function space in `Receives`.

This constructs a `Rec` family. The one-block sum of exponent zero verifies `Model.Isobaric` ([23577][L23577], [8817–8834][L8817-L8834]). Indeed `InInd` ([8689–8691][L8689-L8691]) for one block is the original module, by taking $k=1$ in the compact variable in one direction and using stability under compact translates in the other. The identity gives the required quotient. Thus [23649][L23649] supplies $\sigma$. Its image is finite since a complex Lie group has a neighborhood containing no nontrivial subgroup and the preimage contains an open subgroup of the profinite source. The equivalence at [23646][L23646] gives irreducibility. The unramified calculation above gives matching. This proves the stated translation of **C**, an extra input beyond **A**.

## 3. The field, the local types and the varying characters

### Fixed data

Choose a monic quintic over $\mathbf Q$ with five distinct real roots, coefficients integral at 7, 11, 13 and 17, split with distinct roots modulo 7, irreducible modulo 13 and 17, and squarefree of factorization type $(2,1,1,1)$ modulo 11. These are nonempty open conditions at the indicated places, so coefficientwise weak approximation suffices. Let $F$ be the field generated by one root. The Galois group of its normal closure contains a 5-cycle and a transposition. The conjugates of that transposition by the cycle are edge transpositions of a connected graph on five vertices, hence generate $S_5$. The normal closure is totally real, disjoint from $K$. Thus the normal closure $L$ of $E=FK$ over $\mathbf Q$ has group $S_5\times C_2$, and $L/K$ is split at $p$. In particular $E$ is a CM field of degree ten, $\operatorname{Gal}(L/K)=S_5$ and the five completions of $E$ above $p$ are copies of $K_p$.

Put $\ell_1=13$ and $\ell_2=17$. Both split in $K$. Choose one place $v_i$ over each $\ell_i$. Each $v_i$ is unramified and inert in $E/K$. By Brauer–Hasse–Noether take the division representative $D$ of the class with invariants $1/25,-1/25$ at $v_1,v_2$ and zero elsewhere. The local denominators and the global index formula give degree 25 and full division index at both places.

For each $i$ take a prime divisor $h_i$ of $1+\ell_i+\ell_i^2+\ell_i^3+\ell_i^4$. This number is odd and prime to $\ell_i-1$, since $\gcd(5,\ell_i-1)=1$. Thus $\operatorname{ord}_{h_i}(\ell_i)=5$ and $h_i\ne5$. At the place above $v_i$ prescribe a tame character of residue order $h_i$, trivial on a base uniformizer. Prescribe trivial characters above 7. Odd-order Grunwald–Wang, allowing auxiliary ramification, gives a finite-order Hecke character $\theta$ with these localizations.

View $\epsilon$ also as a Hecke character of $K$ by class field theory. Put

$$
\alpha=\theta^5/((\theta|_{\mathbb A_K^\times})\circ N_{E/K}),\qquad
\eta=\alpha(\epsilon\circ N_{E/K}).
$$

On base ideles the norm is the fifth power, so $\alpha|_{\mathbb A_K^\times}=1$ and $\eta|_{\mathbb A_K^\times}=\epsilon$. Above 7 the character $\eta$ is trivial. At $v_i$ the prescribed character is trivial on base units by coprimality, and the unramified sign has value $+1$ on a 5-cycle. Thus on inertia the resulting character is the fifth power of the prescribed one. Its Frobenius orbit still has size five since $5$ is prime to $h_i$. The orbit itself changes. For the respective primes $h_i=30941,88741$, the five residues $1,\ell_i,\ldots,\ell_i^4$ exclude 5.

### A ray quotient and its last layer

For $r\ge1$ let $U(r)$ be the product of the finite local unit groups with the factors above 7 replaced by $1+7^r\mathcal O_{E,w}$. Define

$$
H_r=\mathbb A_E^\times/
 (E^\times E_\infty^\times\mathbb A_F^\times\mathbb A_K^\times U(r)),
\qquad B_r=\widehat H_r[7^\infty].
$$

Thus $H_r$ is a quotient of a finite ray class group and $B_r$ is the 7-primary subgroup of its character group. Inflate $B_{r-1}$ to $B_r$ for $r\ge2$. Write $c$ for CM conjugation and define on ideles

$$
J(x)=\frac{(x/c(x))^5}{N_{E/K}(x/c(x))}
$$

with the denominator embedded back in $E$. This kills $\mathbb A_F^\times$ by conjugation and $\mathbb A_K^\times$ by the fifth-power identity. It preserves $U(r)$ since the norm at $p$ is the product of the five coordinates. For $\gamma\in E^\times$ one has $cJ(\gamma)=J(\gamma)^{-1}$, so $|\sigma J(\gamma)|=1$ at every embedding.

For $r\ge2$ the kernel of $H_r\to H_{r-1}$ is the image of the last unit layer $U(r-1)/U(r)$, additively $\mathbf F_{49}^5$ via $1+7^{r-1}a$. Both $\mathbf F_7^5$ and the diagonal $\mathbf F_{49}$ map to zero by the two subfield groups. Conversely if a representative $u$ dies, write its defining relation in $H_r$ and apply $J$. At finite places $J(u)$ agrees modulo $U(r)$ with $J(\gamma)$ for some global $\gamma$. Thus $J(\gamma)$ is a global unit with all absolute values one. It is a root of unity by Kronecker, and equals 1 since at a place above 7 it lies in $1+7\mathcal O_{K,p}$, torsion free by the local logarithm. Consequently $J(u)$ vanishes in the layer.

Modulo $7^r$ the linear map on this layer is

$$
(J a)_i=5(a_i-c(a_i))-\sum_j(a_j-c(a_j)).
$$

Its kernel consists exactly of tuples whose differences belong to $\mathbf F_7$. Indeed 5 is invertible and $c$ fixes precisely $\mathbf F_7$ in the residue field. This kernel is the sum of the two subspaces already killed, of dimension $5+2-1=6$ over $\mathbf F_7$. The quotient therefore has size $7^4$. Every character of the level kernel extends to $H_r$ by finite abelian duality and one can discard the prime-to-7 part of the extension. Hence $[B_r:B_{r-1}]=7^4$.

### The labels and parameters

Order the places above $p$ once and for all. On $\mathbf F_{49}=\mathbf F_7[i]$ take the imaginary-coordinate form, and fix a nontrivial additive character $\psi_7$ of $\mathbf F_7$. Use the last-layer character

$$
a\longmapsto\psi_7\left(\sum_{j=1}^5(j-3)\operatorname{Im}(a_j)\right).
$$

The coefficients $(-2,-1,0,1,2)$ sum to zero, so the character descends, and they are pairwise distinct. Its extensions in $B_r$ form a coset $\mathcal C_r$ of $B_{r-1}$. In particular

$$
|\mathcal C_r|=|B_{r-1}|=|B_1|7^{4(r-2)} .
$$

For a number field $M'$ write $G_{M'}$ for its absolute Galois group. For $\chi\in\mathcal C_r$ form the finite-image parameter

$$
R_\chi=\operatorname{Ind}_{G_E}^{G_K}(\eta\chi)
$$

using class field theory. The determinant formula for induction gives $\det R_\chi=\epsilon\cdot(\eta\chi)|_{\mathbb A_K^\times}=1$, since transfer on the Galois side corresponds to inclusion of base ideles. At each $v_i$ the varying character is unramified and trivial on a uniformizer because there is only one place upstairs and a uniformizer comes from the base. The induced representation there has five distinct inertia characters permuted transitively by Frobenius. This proves local and hence global irreducibility. At $p$ the five local characters have pairwise distinct restrictions to the last unit layer, the same ordered restrictions for all labels. Elsewhere only unramified twists vary in the inducing characters.

The action on the five inducing lines has kernel the core of $G_E$ in $G_K$, namely $G_L$. Since scalar matrices fix the lines, even the projective image surjects onto $S_5$ and is nonsolvable.

## 4. Local matching and discrete transfer

### What follows from weak matching

Let $\pi$ be a unitary cuspidal representation of $\mathrm{GL}_5(\mathbb A_K)$ matching a finite-image degree-five parameter $\sigma$. The central character is $\det\sigma$ by unramified matching and multiplicity one for Hecke characters. We need local information uniform in the label or competitor, although the original exceptional sets can vary.

We may first make any tower of cyclic prime-degree base changes by Arthur–Clozel. Apply base change summand by summand. At each step the result is an isobaric sum of unitary cuspidals and matches the restriction of $\sigma$ almost everywhere, by powering unramified parameters. We use the compatibility of cyclic base change with restriction of Weil–Deligne parameters under the general linear local Langlands correspondence, **including at ramified places**. All the fields remain totally imaginary. Temporarily use the same symbols on the field currently under consideration.

Include any chosen finite $v$ in a finite set containing all exceptional and ramified places. Prescribe an arbitrary finite-order twist $\nu$ at $v$ and twists of sufficiently high conductor at the other places in the set. Compare with a second choice highly ramified throughout the set. Both global finite-order characters exist by Grunwald–Wang, allowing extra ramification and an increase of global order. High conductor kills the inertia invariants on either side and for the duals, since the Weil actions have finite inertia image. At newly ramified places outside the set the two twisted standard factors likewise agree. All finite-order twists are trivial at complex places.

For each twist divide the Godement–Jacquet standard functional equation by the meromorphic Artin functional equation from Brauer induction, taking products on the isobaric side. Divide the two comparisons. The archimedean factors and all unwanted finite factors cancel, leaving for some constants $a,b$

$$
\frac{L_v(s,\pi_v\otimes\nu)}{L_v(s,\sigma_v\otimes\nu)}
=e^{a+bs}
\frac{L_v(1-s,\pi_v^\vee\otimes\nu^{-1})}
     {L_v(1-s,\sigma_v^\vee\otimes\nu^{-1})}.
$$

This argument uses meromorphic identities only. Each local factor of a unitary cuspidal summand is generic and unitary. Its tempered blocks have real shifts in $(-1/2,1/2)$ by the generic unitary classification. Tempered standard factors and finite-image factors have poles only in $\Re s\le0$. As these local factors have no zeros, all divisors on the left are in $\Re s<1/2$, and those on the right in $\Re s>1/2$. There are none. The left side is rational in $Q_v^{-s}$, with no zeros or poles on $\mathbf C^\times$ and value 1 at zero in that variable. It equals 1. This gives equality of the local factors for every $\nu$ and likewise for the duals.

Over $K$ there is just one complex place. Cancelling the finite factors in the original comparison and using the same separation of divisors gives the pole divisor of $\Gamma_{\mathbf C}(s)^5$. The five characters $(z/|z|)^m|z|_{\mathbf C}^{t}$ contribute factors $\Gamma_{\mathbf C}(s+t+|m|/2)$, with $|\Re t|<1/2$. A pole of order five at zero requires a pole in each factor, hence $m=t=0$ in all five. The local representation is the spherical tempered principal series with all characters trivial.

### Consequences at finite places

Let $(V,N)$ be the Frobenius-semisimple automorphic Weil–Deligne parameter at $v$. With $I$ denoting inertia and $\Phi$ geometric Frobenius, the local reciprocal polynomial is

$$
\det\left(1-Q_v^{-s}V(\Phi)\mid(\ker N)^I\right).
$$

Its degree is $\dim(\ker N)^I$. If either parameter is unramified with zero monodromy, degree five forces the same on the other side and recovers the entire unramified multiset. This works in both directions, in particular from a spherical base to a Galois competitor at **every** good place.

Take a finite Galois extension $P/K_v$ killing $\sigma_v$. Its Galois group is solvable by the wild inertia, tame inertia and residue filtrations. A composition series reaches $P$ by cyclic prime-degree steps. Realize them successively over successive global fields at a chain of places by prime-degree Grunwald–Wang. The final global field need not be Galois. We make no assumption of a cyclic tower to an arbitrary intermediate field. Over $P$ degree five proves $N=0$ already downstairs and triviality on inertia over $P$. Frobenius over $P$ has all eigenvalues 1 and acts trivially by semisimplicity. Thus $V$ factors through $\operatorname{Gal}(P/K_v)$.

If $\sigma_v$ is a sum of characters, twist by the inverse of each distinct character. The order of the local pole at zero counts its multiplicity, since after twisting it counts Frobenius eigenvalue 1 on $(\ker N)^I$. These multiplicities exhaust dimension five. This identifies the local characters for $R_\chi$ at $p$. For the same $R_\chi$ at each $v_i$ first make the unramified local extension of degree five by a cyclic global step. There we obtain the five conjugate characters. Frobenius downstairs permutes their lines transitively. By Frobenius reciprocity the irreducible induction from one line maps nontrivially to $V$, hence is isomorphic to it. The automorphic base is supercuspidal there, with type independent of $\chi$.

At each remaining fixed bad place choose instead a **fixed finite Galois extension** splitting the quintic algebra and killing all conjugates of the fixed inducing character $\eta$. The $R_\chi$ become unramified on it, possibly nontrivial. The same degree argument gives $N=0$, a common open inertia kernel and unit-modulus Frobenius eigenvalues upstairs. Some positive power of a Frobenius lift belongs to the Weil group of the extension and acts through its unramified quotient, so the eigenvalues downstairs also have modulus one. This suffices for a uniform level.

### Discrete transfer and its image

Apply **A** to obtain $\pi_\chi$. Mœglin–Waldspurger give the discrete representation $U(\pi_\chi,5)$ of $\mathrm{GL}_{25}(\mathbb A_K)$, the Speh quotient with shifts $2,1,0,-1,-2$. Its central character is $\omega_{\pi_\chi}^5=1$. More generally the local component of $U(\pi,d)$ is the Langlands quotient for the induction of $d$ copies of the base with shifts $(d-1)/2,(d-3)/2,\ldots,(1-d)/2$. To see the ordering even for a nontempered cuspidal base, expand its generic unitary local factor in tempered blocks with real shifts in $(-1/2,1/2)$. After ordering within each copy, successive copies are in Langlands order because the spacing is one.

We use Badulescu's global Jacquet–Langlands theorem for the **discrete spectrum** in the case split at every archimedean place. The transfer from the inner form is injective, preserves central characters and agrees at all split places. Its image consists of the discrete representations compatible at every nonsplit place under extended local transfer.

At $v_i$ the local quotient based on the degree-five supercuspidal $\pi_{\chi,v_i}$ is the Aubert–Zelevinsky dual, up to sign, of the length-five generalized Steinberg representation of that supercuspidal. Their characters agree up to sign on regular elliptic elements, since the other terms in the duality formula are proper parabolic inductions. The generalized Steinberg has nonzero transfer by classical discrete-series Jacquet–Langlands. The matching regular elements for the full division group are elliptic, so the quotient has nonzero **extended** transfer there. This verifies both image conditions without applying discrete-series transfer directly to the quotient. Denote the resulting representation of $D^\times(\mathbb A_K)$ by $\Pi_\chi$. Its central character is trivial.

### Split factors and a level independent of the label

We recall the local factorization used at the split places. For a tempered base induced from unitary supercuspidals at a finite place, its length-five quotient is the normalized product of the corresponding length-five quotients of those supercuspidals. The analogous assertion holds for unitary characters at a complex place. This is the local Speh description in the unitary classification of general linear groups (Bernstein, Zelevinsky and Tadić at finite places, Vogan at complex places). Here one uses both the irreducibility of the unitary product and its Langlands data, the multiset union of the data of the factors. In particular repeated inducing characters are allowed. Merely reordering the shifted characters in a reducible standard module would not justify the factorization. For a single unitary character $\nu$ the size-five quotient is $\nu\circ\det$.

At infinity the local factor is therefore normalized induction of five trivial representations on blocks of size five. At $p$ put $\gamma_j=(\eta\chi)_j$ using the fixed ordering. The local factor is

$$
\operatorname{Ind}_{P_{(5,5,5,5,5)}}^{\mathrm{GL}_{25}(K_p)}
             \bigotimes_{j=1}^5(\gamma_j\circ\det)
$$

in normalized induction. Both products are irreducible. At $p$ one can also group the shifted characters by $j$ directly. The required interchanges cross different restrictions to units, so the ratios cannot be $|\cdot|_p^{\pm1}$ and the rank-one intertwinings are invertible. Within each group the shifts remain descending. Inducing the five quotient maps then gives the stated irreducible quotient.

At a good finite place the constructed quotient is spherical, by the same product description with unramified unitary base characters. Its Satake multiset is

$$
\{\alpha_i Q_v^j\mid 1\le i\le5,\ -2\le j\le2\},
$$

where $\{\alpha_i\}$ is the base multiset. For any spherical length-five quotient of a spherical base the same formula follows from the Hecke action on the unique spherical line in the standard induction.

At each remaining fixed split bad place the common normal inertia kernel gives only finitely many irreducible inertia types. In an irreducible Weil summand they form a Frobenius orbit. A type extends to its stabilizer by an intertwiner for the generating Frobenius power. By Clifford theory the irreducibles over that type differ by characters of the cyclic quotient by inertia. Such twists extend to unramified twists on the full Weil group by taking roots. They can be taken unitary since Frobenius is semisimple with eigenvalues of modulus one and inertia has finite image. Local Langlands with $N=0$ gives only finitely many lists of unitary supercuspidal factors up to separate unramified twists. These twists pass to the length-five blocks as determinant twists and are trivial on compact subgroups. The product description and compact model therefore give a common sufficiently deep principal subgroup with nonzero invariants.

The two division factors are fixed. Thus the necessary local types can be bounded before assuming **A**. Choose a product level away from $p$ once and for all, contained in the standard maximal compacts at split places and maximal at good places. For each $\chi$ choose one line of vectors fixed by the level at each finite place away from $p$, including the two division places, using the spherical line at every good place. Section 9 permits a common refinement before fixing the exclusions and tests.

## 5. Passage to connected manifolds and the bottom of the spectrum

### The covering on each component

Let $G=\mathrm{PGL}_1(D)$, $U_r^D$ the product level on $D^\times$ and $\bar U_r$ its projective image. Use

$$
Y_r=G(K)\backslash G(\mathbb A_K)/(\mathrm{PU}(25)\bar U_r),
\qquad U_{r,p}^D=K_p(r)=1+7^rM_{25}(\mathcal O_{K,p}).
$$

By Hilbert 90 the projective group lifts to $D^\times$ on rational and local points, with integral lifts almost everywhere. Thus scalar functions here are automorphic functions on $D^\times$ with trivial adelic central character and the indicated compact invariances. At $p$ the image is the principal projective kernel since a unit scalar modulo $7^r$ lifts to a unit. Compactness follows from anisotropy modulo center.

The reduced norm identifies the component set with

$$
\mathcal D_r=K^\times\backslash\mathbb A_K^\times/
 \big(K_\infty^\times\operatorname{Nrd}(U_r^D)(\mathbb A_K^\times)^{25}\big).
$$

Indeed local norms are onto, Hasse–Schilling–Maass imposes no positivity conditions over $K$, and strong approximation away from infinity applies to the simply connected $\mathrm{SL}_1(D)$, noncompact at infinity. Concretely, after removing a rational norm, a level norm and a central power, two finite representatives of the same class differ by a norm-one element. Strong approximation absorbs that element into a rational norm-one factor on the left and a conjugate of the open level. The complex symmetric space is connected. The group $\mathcal D_r$ is a finite ray class quotient of exponent dividing 25. It is unchanged for $r\ge1$, since raising to the 25th power is an automorphism of $\mathcal O_{K,p}^\times$ by $7\nmid25$ and $\gcd(48,25)=1$.

A torsion element of a projective component lattice acts at $p$, after conjugation, through the adjoint action of $K_p(r)$. On the matrix algebra this puts its adjoint matrix in $1+7^rM_{625}(\mathcal O_{K,p})$, torsion free by the logarithm. Faithfulness modulo center gives torsion freeness of the lattice. Each component is therefore a manifold locally isometric to $\mathcal S$.

For $r\ge2$ the successive projective level quotient at $p$ is the additive matrix layer over $\mathbf F_q$ modulo scalars, of order $q^{625-1}$. Its action preserves each component and its orbits are the fibers over the previous level. Represent an element by a member of $K_p(r-1)$ supported at $p$. A fixed point would give a rational projective element of the coarser lattice fixing the corresponding point upstairs. Its stabilizer is finite by discreteness and compactness of the point stabilizer in the real Lie group, hence trivial by torsion freeness. The representative thus lies in $K_p(r)$ modulo scalars. This proves freeness and gives

$$
\deg(\mathrm{pr}_r)=q^{624},\qquad
\operatorname{vol}(X_r)=q^{624(r-1)}\operatorname{vol}(X_1).
$$

### Local multiplicity and orthogonality to the previous level

Use **A** and Section 4. In the compact model at $p$ the inducing character on the compact parabolic is trivial on its intersection with $K_p(r)$. Normality of $K_p(r)$ in the maximal compact gives one dimension per flag coset after reduction. Write $d_1$ for the flag index over the residue field. The dimension of the level-$r$ fixed space for a label at $r\ge2$ is

$$
d_r=\left[\mathrm{GL}_{25}(\mathcal O_{K,p}/7^r)
            \mathbin{:}P_{(5,5,5,5,5)}(\mathcal O_{K,p}/7^r)\right]
     =d_1 q^{250(r-1)}.
$$

Every reduction step adds $\binom52=10$ lower off-diagonal blocks of 25 free entries. The trivial action of the center gives the same count projectively. On the other hand $K_p(r-1)$ meets the Levi in a diagonal unit on which the block character is nontrivial. For any compact argument $k$ of a right $K_p(r-1)$-fixed section, left multiplication by this unit preserves its value by normality and multiplies it by a nontrivial scalar by equivariance. The section vanishes. Only one nontrivial coordinate is needed, so the zero coefficient in Section 3 causes no loss.

### Restriction of the whole sum

For each $\chi\in\mathcal C_r$ take the entire $d_r$-dimensional local space, the chosen lines away from $p$ and the spherical line at infinity in an automorphic realization of $\Pi_\chi$. Denote the sum by $\widetilde W_r$. We prove a common inner product formula for all of it. Use inner products linear in the first argument and measures on components inherited from $Y_r$.

A component character $\xi\in\widehat{\mathcal D_r}$ is a Hecke character of order dividing 25. Nonzero pairing of the summands for $\chi$ and $\chi'$ after multiplying the first by $\xi\circ\operatorname{Nrd}$ requires equivalence of the corresponding twisted and untwisted representations. At almost all split places their Satake multisets then agree. The five entries of modulus one in Section 4 are intrinsic, since the base roots and $\xi$ have modulus one. Chebotarev and semisimplicity give

$$
R_{\chi'}\simeq R_\chi\otimes\xi .
$$

Mackey's intertwining formula compares the inducing characters on $G_E\cap gG_Eg^{-1}$ for a double coset representative $g$. For $g\notin G_E$ take a decomposition group at $p$. Since $L/K$ splits there it lies in $G_L$, hence in this intersection. The two embeddings of $E$ give different coordinates above $p$, since the decomposition group acts trivially on the embeddings. Equality on inertia would equate distinct last-layer characters. Here $\xi$ is trivial on local units at $p$ and $\eta$ is trivial above $p$.

For the identity coset the condition is $\chi'/\chi=\xi\circ N_{E/K}$. The orders divide a power of 7 and 25 respectively, so both sides are trivial. Thus $\chi'=\chi$ and $\xi$ cuts out a cyclic subextension of $E/K$. This subextension is trivial since $E/K$ is nonnormal of prime degree. In particular the summands are distinct and no nonidentity component twist contributes.

Expanding the indicator of the component of class $x\in\mathcal D_r$ now gives for $f,g\in\widetilde W_r$

$$
\begin{aligned}
\langle f|_{X_r},g|_{X_r}\rangle_{X_r}
 &=\frac1{|\mathcal D_r|}\sum_{\xi\in\widehat{\mathcal D_r}}
       \overline{\xi(x)}\langle(\xi\circ\operatorname{Nrd})f,g\rangle_{Y_r}\\
 &=\frac1{|\mathcal D_r|}\langle f,g\rangle_{Y_r}.
\end{aligned}
$$

Right averaging over $K_p(r-1)$ projects onto pullbacks from $Y_{r-1}$. It commutes with the component indicator since the norms of these units are trivial in $\mathcal D_r$. Its restriction is therefore the orthogonal projection onto **all** pullbacks from $X_{r-1}$, and it kills our sum by the local calculation. This is the sense of newness used here. Define $W_r=\widetilde W_r|_{X_r}$. Restriction preserves the dimensions and orthogonality, giving

$$
\dim W_r=d_1q^{250(r-1)}|B_1|7^{4(r-2)}
          \asymp q^{252r},
\qquad \frac{252}{624}=\frac{21}{52}.
$$

The labels supply $q^{2r}$ up to constant factors. The other $q^{250r}$ comes from local vector multiplicity.

### Casimir and exhaustive comparison

For a spherical representation with normalized exponents $t_1,\ldots,t_n$ of sum zero, the scalar Laplace eigenvalue at $n=25$ satisfies

$$
\frac{\lambda(t)}{\lambda_0}
 =1-\frac{\sum_j t_j^2}{\|\rho_{25}\|^2},
\qquad
\|\rho_n\|^2=\frac{n(n^2-1)}{12},\qquad
\|\rho_{25}\|^2=1300 .
$$

Indeed the complexified real Lie algebra has two simple factors after removing the center. On a spherical principal series both Harish-Chandra parameters have entries $t_j$, since $|z|_{\mathbf C}^{t}=z^t\bar z^t$ in local logarithms. The quadratic central element of either factor in the trace normalization acts by $\sum t_j^2-\sum\rho_{n,j}^2$. The invariant metric changes the negative sum by a positive scalar. Equivalently in real logarithmic coordinates on positive diagonal matrices the restricted roots have multiplicity two, the half sum is $2\rho_n$ and the parameter is $2t$. Spherical Plancherel on the symmetric space has imaginary trace-zero parameters with the origin in its support. It gives the indicated denominator by evaluating at zero. The trivial representation has $t=\rho_n$ and eigenvalue zero. All sums of squares here are algebraic squares. The central character on the degree-25 group is trivial, so no central direction remains. In particular $\omega_\pi^d=1$ for any transfer $U(\pi,d)$ below, whence $\omega_{\pi,\infty}=1$ by connectedness.

In $\Pi_\chi$ the five shifts occur five times each and $\sum t_j^2=5(4+1+0+1+4)=50$. Thus the whole $W_r$ has eigenvalue $\lambda_*$. To bound **every** positive eigenvalue on a component, extend an eigenfunction by zero from that open and closed component. This preserves its eigenvalue and orthogonality to all componentwise constants. The automorphic projections commute with the Casimir. Compactness modulo center gives purely discrete spectrum on the inner form. Discrete Jacquet–Langlands and Mœglin–Waldspurger exhaust the transfers by $U(\pi,d)$ with $d\mid25$, $\pi$ unitary cuspidal of degree $25/d$ and $\omega_\pi^d=1$. There is no continuous split spectrum to add.

Sphericity of the local quotient forces sphericity of the base. Taking maximal compact invariants in the induction of the shifted copies is exact by averaging, and in the compact model its invariants are the tensor product of the block invariants. This works at infinity and at every good finite place. In particular the exponents used below are the normalized spherical exponents.

**Length 25.** The split representation is a determinant character with trivial infinite component, by the central character condition. The corresponding functions are constant on each component. Conversely the reduced norm characters span the space of componentwise constants. A mean-zero function extended by zero has no projection here.

**Length 1.** The transfer is cuspidal of degree 25. Generic unitarity gives $|\Re t_j|<1/2$, hence $\Re\sum_j t_j^2<25/4$.

**Length 5.** For spherical base exponents $u_1,\ldots,u_5$ the infinitesimal character of the shifted induction, hence of its quotient, gives

$$
\sum_j t_j^2=\sum_{i=1}^5\sum_{j=-2}^{2}(u_i+j)^2
          =50+5\sum_{i=1}^5u_i^2 .
$$

Unitarity makes the multiset of the $u_i$ invariant under $u\mapsto-\bar u$. Thus $\sum_i u_i^2$ is real and at least one real part vanishes. Generic unitarity of the **cuspidal base** gives $|\Re u_i|<1/2$. Consequently

$$
\Re\sum_i u_i^2=\sum_i(\Re u_i)^2-\sum_i(\Im u_i)^2<1 .
$$

Compactness ensures that the first positive eigenvalue is attained. The last two cases give the strict lower bound $1-55/1300=249/260$ in units of $\lambda_0$. Under **R∞**, writing $u_i=\mathrm i y_i$ with $y_i$ real, the length-five formula becomes

$$
\frac{\lambda}{\lambda_0}=\frac{25}{26}+\frac{\sum_i y_i^2}{260}.
$$

At length one the ratio is strictly greater than $25/26$, since $25/4<50$. Thus under **A** and **R∞** one has $\lambda_1(X_r)=\lambda_*$ for every $r\ge2$. The lower bound uses **R∞** for all contributing spherical degree-five bases, including possible competitors. At equality all five $u_i$ vanish. The spherical base is then the irreducible normalized principal series of five trivial characters and has trivial complex Weil parameter. Here **C** may be applied. The residual length-five transfers are essential even with full cuspidal Ramanujan.

### The positive Hecke operators

At a good $v$, the determinant class of the coset defining $T_v$ is fixed. All terms translate a given component support in the same way, with inverse translation for the adjoint. Hence $A_v$ preserves functions supported on each component. It preserves the constants there as well, since coset sums preserve componentwise constants. Extension by zero intertwines $A_v$ with its action on $Y_r$. The spherical Hecke algebra is commutative and closed under adjoints. The $A_v$ are positive self-adjoint, commute with one another and with the Laplacian, and act by scalars on each of our restricted summands.

By normalized Satake, on a spherical eigenline $a_v$ is the squared absolute Satake trace divided by $b_v^2$. At length five the shifts contribute the factor $b_v$ to the trace, so

$$
a_v=\left|\sum_{i=1}^5\alpha_i\right|^2
$$

for the **base** roots. This is at most 25 under **Rf**, and for the constructed parameters follows already from Section 4. At length one the generic unitary bound gives, with $\tau_v$ the eigenvalue of $T_v$,

$$
\frac{|\tau_v|}{b_v}<\frac{25\sqrt{Q_v}}{b_v}<5.
$$

For $Q_v=2$ use $b_v=31/4>5\sqrt2$, and for $Q_v\ge3$ use $Q_v^2>5\sqrt{Q_v}$. The middle quantity stays uniformly below 5 at any one fixed place. This proves the bound on $L^2_0$ under **Rf** and excludes length one in Theorem 3 for large $r$ even without **Rf**. This completes Theorem 1 apart from the cyclic comparison in Section 9.

## 6. Exact cubature from the CM norm

### A principal relation at the averaging level

For a good place as in Theorem 2 choose a uniformizer $\varpi_v$ and put $z_w=(\eta\chi)_w(\varpi_v)$ for all $w\mid v$. These values are independent of the uniformizer choice. The cycles of the monomial Frobenius action have lengths $f_w$. Going once around such a cycle acts on its starting line by the value at the upstairs Frobenius, hence its cycle product is $z_w$. Only fixed lines contribute to the trace, and the product over all $w\mid v$ is $\epsilon(v)$ by restriction to the base. In particular a cycle of length $f_w$ contributes **one** factor $z_w$ to this product. Section 5 therefore gives the stated formula for $a_v$.

Fix the finite set of places used by a polynomial, taking just one orientation above each rational prime. Write $M=|H_1|$. For a monomial $z^n$ let $x$ be the idele with coordinate $\varpi_v^{n_w}$ at $w\mid v$ and 1 elsewhere. If $\chi_0\in\mathcal C_r$, then the uniform average is

$$
\frac1{|\mathcal C_r|}\sum_{\chi\in\mathcal C_r} z(\chi)^n
=(\eta\chi_0)(x)\frac1{|B_{r-1}|}\sum_{\chi'\in B_{r-1}}\chi'(x).
$$

The group sum vanishes unless every character of $B_{r-1}$ kills $x$. In that case the class of $x$ in $H_{r-1}$ has order prime to 7 by finite abelian duality. Its order divides $M$ since the kernel down to $H_1$ is a 7-group. Thus $x^M$ dies in the **full quotient at level $r-1$**. The preceding level occurs because we average over one coset.

Write $x^M=\gamma x_\infty x_F x_K u$ in the defining relation of $H_{r-1}$, with $\gamma\in E^\times$ and $u\in U(r-1)$. Applying $J$ kills the subfield factors. The specific generator $a=J(\gamma)$ has $|\sigma(a)|=1$ at every embedding and the same finite valuations as $J(x^M)$. Since $x$ is 1 above 7, we also have $a\equiv1\bmod 7^{r-1}$ there. For $w\mid v$ the normalized additive valuation is

$$
\operatorname{ord}_w(a)=M(5n_w-S_v),\qquad S_v=\sum_{w\mid v} f_w n_w .
$$

Indeed $v$ is unramified in $E$ and distinct from its conjugate, and we omitted the other place over the rational prime. The valuations at $cw$ are the negatives, with no overlap. All others vanish. The denominator ideal $\mathfrak b$ of $a$ in reduced form therefore satisfies

$$
N\mathfrak b=\prod_v Q_v^{M\sum_{w\mid v} f_w |5 n_w-S_v|}
 \ \le\ \left(\prod_v Q_v^{\sum_{w\mid v} f_w|n_w|}\right)^{10M}
 =\exp(10M H(n)).
$$

Indeed $|S_v|\le\sum f_w|n_w|$ and $\sum f_w=5$. The two conjugate places supply just one denominator contribution per pair.

If $a\ne1$, the nonzero integral ideal $(a-1)\mathfrak b$ is divisible by $(7)^{r-1}$ because $\mathfrak b$ is prime to 7. Its norm gives

$$
7^{10(r-1)}
 \le |N_{E/\mathbf Q}(a-1)|\,N\mathfrak b
 \le 2^{10}\exp(10M H(n)).
$$

This is impossible whenever

$$
\log 2+M H(n)<(r-1)\log 7,
$$

in particular uniformly for $H(n)\le R=\kappa r$ at all sufficiently large $r$. Hence $a=1$ for any surviving monomial in this range. The equations $5n_w=S_v$ force $n$ constant above each $v$.

### From labels to operator traces

Conversely constant exponents $n_w=n_v$ above each $v$ give base ideles. Their monomials have value $\prod_v\epsilon(v)^{n_v}$. These are exactly the characters constant on the product of the translated tori, since on each fiber one may multiply any two coordinates by inverse phases. Every other monomial integrates to zero by translation. This proves the exact law by linearity.

The one-orientation condition is essential. At a rational prime split completely in $L$, suppose we used both $v$ and $cv$ and took the rational prime as uniformizer. Then $z_w z_{cw}$ would be constant across labels. The two local uniformizers together come from $\mathbb A_F^\times$, which every $\chi$ kills. The resulting fixed phase is nonzero, whereas the integral on two independent translated tori would be zero.

For the operator trace use the same average, since all summands have dimension $d_r$. Each occurrence of $a_v$ expands as the sum of $z_w\bar z_{w'}$ over ordered pairs of degree-one factors. Distinct indices have height $2\log Q_v$ and nonconstant exponents, and equal indices contribute 1. This proves the first moment and, by subadditivity of height, the sufficient condition $2\sum_v h_v\log Q_v\le R$ for joint moments of nonnegative integer powers.

For example, write $\tau_r$ for normalized trace on $W_r$. At completely split places $u,v$ in the same oriented list with $4\max(\log Q_u,\log Q_v)\le R$ we have

$$
\tau_r(A_v)=5,\qquad
\tau_r((A_v-5I)(A_u-5I))=20\,\mathbf 1_{\{u=v\}}.
$$

For distinct places the moments factor. At one place the surviving terms in the fourth power of the absolute sum have the same two positive and two negative indices as multisets, since the exponent sum is zero. There are $5+2\cdot5\cdot4=45$ such terms.

### The gap for ratio frequencies

There is also a useful group formulation. At the completely split places, write the four ratios per place as $\exp(2\pi i y_{vi})$. The label distribution is uniform on a translate of a finite subgroup $G\subset(\mathbf R/\mathbf Z)^{4s}$, the image of $B_{r-1}$ under the ratio evaluations. This follows by taking a coset representative and noting that all fibers of a homomorphism have equal size. Its annihilator $\Lambda\subseteq\mathbf Z^{4s}$ satisfies

$$
0\ne k\in\Lambda\quad\Longrightarrow\quad
 \sum_{v,i}2\log Q_v\,|k_{vi}|>R. \tag{1}
$$

In fact the associated quintuple of exponents is $(k_{v1},\ldots,k_{v4},-\sum_i k_{vi})$. Its height is at most the displayed weighted sum. If $k\in\Lambda$, the monomial is constant and nonzero on the label translate. At height at most $R$ it must therefore have constant exponents in each fiber by the preceding argument. Constant entries together with sum zero force all entries zero. The ratios have independent uniform circle coordinates in the Haar model. Indeed for any prescribed ratios $u_1,\ldots,u_4$, solve $z_5^5=\epsilon(v)/\prod_{i=1}^4 u_i$ and put $z_i=u_i z_5$. The ratio map is thus surjective with finite fibers and pushes translated Haar probability to Haar probability.

## 7. Many simultaneous tests

The next lemma spends the height bound on a sum of weighted reciprocal widths. It avoids the extra factor of order $\log s$ that can arise when controlling the coordinates separately.

**Lemma (translated boxes).** Let $G\subset(\mathbf R/\mathbf Z)^m$ be a finite subgroup and $\Lambda$ its annihilator. Let $b_j>0$ and suppose $\sum_j b_j|k_j|>R$ for $0\ne k\in\Lambda$. Let $0<\delta_j<1/2$ and $P=\sum_j b_j/\delta_j\le R$. For uniform probability on any translate of $G$, the mass of any box of half-widths $\delta_j$ is at least $\frac23\prod_j(8\delta_j/\pi^2)$, even for the open box. If $2\delta_j<1/2$ for every $j$, the closed box has mass at most $\frac43\prod_j(16\delta_j/(\pi^2 h_0))$ with $h_0=1/\pi$.

**Proof.** The empty product case is immediate. In one coordinate use the even function

$$
g_\delta(t)=
\begin{cases}
\cos(\pi t/\delta),& |t|\le\delta/2,\\
0,&\text{otherwise},
\end{cases}
\qquad f_\delta=\frac{g_\delta*g_\delta}{\delta/2}
$$

on the circle of length one, using the representative in $[-1/2,1/2)$. Then $0\le f_\delta\le1$ by Cauchy–Schwarz, $f_\delta(0)=1$, it vanishes for circular distance at least $\delta$, and its integral is $8\delta/\pi^2$. Its Fourier coefficients are nonnegative and $O_\delta((1+|k|)^{-4})$, since those of $g_\delta$ are real and $O_\delta((1+|k|)^{-2})$ by piecewise integration by parts. Moreover

$$
-f_\delta''\le(\pi/\delta)^2 f_\delta .
$$

Indeed $g_\delta''+(\pi/\delta)^2g_\delta$ is the positive measure with atoms of mass $\pi/\delta$ at the two endpoints, by the jumps of the derivative. Convolution with $g_\delta$ proves the continuous inequality.

Let $F=\prod_j f_{\delta_j}$ in separate variables, $a_k=\widehat F(k)\ge0$, $T=\sum_{k\in\Lambda}a_k$ and $a_0=\prod_j(8\delta_j/\pi^2)$. All Fourier sums below, including second derivatives, converge absolutely for each finite $m$. Average over the **untranslated** subgroup first. With frequencies $e^{2\pi i k\cdot t}$, character orthogonality and the pointwise inequality give for each $j$

$$
4\pi^2\sum_{k\in\Lambda} k_j^2 a_k
=\frac1{|G|}\sum_{t\in G}(-\partial_j^2 F)(t)
\le \frac{\pi^2}{\delta_j^2}T .
$$

Multiply by $b_j\delta_j/\pi^2$ and sum to obtain

$$
4\sum_{k\in\Lambda}\left(\sum_j b_j\delta_j k_j^2\right)a_k
 \le P T .
$$

On $\Lambda\setminus\{0\}$ weighted Cauchy–Schwarz gives
$R^2<(\sum b_j|k_j|)^2\le P\sum b_j\delta_j k_j^2$.
It follows that

$$
4R^2(T-a_0)\le P^2 T,\qquad
T-a_0\le a_0/3 .
$$

Here we used $P\le R$. On any translate, the nonconstant sum has absolute value at most $T-a_0$. Translating by the difference of the coset offset and the box center gives an average between $2a_0/3$ and $4a_0/3$. Since $F$ is bounded by the open-box indicator, this proves the lower bound.

For the upper bound double all widths, halving the budget. For $0\le u=|t|/\delta\le1$, integrating the cosine product on the overlap gives

$$
f_\delta(t)=(1-u)\cos(\pi u)+\frac{\sin(\pi u)}{\pi}.
$$

Its derivative in $u$ is $-\pi(1-u)\sin(\pi u)\le0$. Hence $f_{2\delta}(t)\ge h_0=1/\pi$ for $|t|\le\delta$. The original closed-box indicator times $h_0^m$ is bounded above by the product with doubled widths. Applying the upper average estimate to that product proves the lemma. $\square$

This proof uses the entire annihilator through (1). The infinite Fourier series is handled by absolute convergence, while the exact polynomial law in Section 6 has a height cutoff.

### Prime ranges and arbitrary targets

Apply the lemma with $m=4s$ and $b_{vi}=2\log Q_v$. This proves the box assertion. For a common width $\delta$ the budget is $8\sum_v\log Q_v\le R\delta$. Chebotarev for the fixed Galois field $L/\mathbf Q$ gives, after the finite exclusions, a count asymptotic to $x/(240\log x)$ and a logarithmic sum asymptotic to $x/240$ by partial summation. For $x=\beta r/\log r$ and $\delta=1/\log r$ we have $P/r\to 8\beta/240=\beta/30$, so any $0<\beta<30\kappa$ works. For $x=r/(\log r)^2$ we have $P/r\to0$. These counts give $s\asymp r/(\log r)^2$ and $s\asymp r/(\log r)^3$ respectively.

The squared absolute trace depends only on the four ratios, since multiplying all five phases by the inverse of the fifth leaves it unchanged. For any one target in $[0,25]$ choose four phases with fifth phase 1 giving exactly this squared modulus. Such phases exist by a continuous path from the regular pentagon to the coincident configuration. Moving each of the four by at most $\delta$ turns changes the sum by at most $8\pi\delta$ in absolute difference, hence the squared modulus by at most $80\pi\delta$. Apply the lemma to all targets at once. The proportion obtained is at least $\exp(-O(s\log\log r))=\exp(-o(r))$. Each successful label supplies $d_r$ dimensions. Enlarging to full joint eigenspaces inside $W_r$ can only increase the lower bound.

In particular one can also count distinct joint values. Take a grid in $[0,25]$ with spacing $200\pi/\log r$ in each coordinate. The successful joint value boxes for different grid points are disjoint. This gives at least $(c_3\log r)^s$ distinct joint tuples for an absolute $c_3>0$. The dimension lower bound concerns the vectors in each box, without a multiplicity claim for any one exact tuple.

### A two-sided window below the maximum

Use centers $(3\delta,0,0,0)$ in turns at every place. Write $z_5=1$ and denote the four ratios again by $z_i$. Expanding squares gives

$$
25-\left|\sum_{i=1}^5 z_i\right|^2
 =\sum_{i<j}|z_i-z_j|^2.
$$

Let $\|t\|$ be distance to the nearest integer. We have $4\|t\|\le|e^{2\pi i t}-1|\le2\pi\|t\|$. In the box the first coordinate is at distance at least $2\delta$ from zero and every pair is within $5\delta$ turns for sufficiently small $\delta$. The pair $(z_1,z_5)$ gives a lower bound and the ten pairs together give the upper bound

$$
64\delta^2\le 25-a_v\le10(10\pi)^2\delta^2.
$$

Conversely, the upper defect bound forces each ratio into the closed box centered at zero with half-width $D_0\delta$, where $D_0=\sqrt{10}(10\pi)/4$. These larger widths satisfy the budget and $2D_0\delta<1/2$ for large $r$. Thus the fraction of successful labels lies between

$$
\frac23\left(\frac{8\delta}{\pi^2}\right)^{4s}
\quad\text{and}\quad
\frac43\left(\frac{16D_0\delta}{\pi^2h_0}\right)^{4s}.
$$

This fraction is exactly the dimension fraction in $W_r$. For the growing lists take $\delta=1/\log r$ and absorb the absolute factors into the bases of the powers. For a fixed nonempty list take $\delta=B/r$ with $B\ge 8\sum_v\log Q_v/\kappa$. The same proof gives the defect constants $64B^2$ and $10(10\pi)^2 B^2$ and dimension comparable to $r^{-4s}\dim W_r$, with constants depending on the list.

### Refinement for operator moments and ratio boxes

In every monomial of an operator moment, positive and negative indices are paired among the degree-one factors at the same $v$. Thus $S_v=\sum_{w\mid v} f_w n_w=0$ for each $v$. The same identity holds for every ratio frequency by the choice of the fifth exponent. Returning to the **equality** for the denominator in Section 6, we now have

$$
N\mathfrak b=\prod_v Q_v^{5M\sum_{w\mid v}f_w|n_w|}
            =\exp(5M H(n)).
$$

If $H(n)\le 2R$ then $5M H(n)\le 10M R$, so the same strict norm contradiction holds for all sufficiently large $r$. For $\prod_v a_v^{h_v}$ it is enough that $2\sum_v h_v\log Q_v\le2R$. For ratios the right side of (1) can be replaced by $2R$, since the height of the associated monomial is at most the weighted frequency sum. Applying the translated-box lemma with this larger gap allows $P\le2R$. The limit $P/r\to\beta/30$ now gives $0<\beta<60\kappa$ with the same windows and dimension bounds. This proves the refinement and completes Theorem 2.

## 8. Recognition from a fixed set of places

### Which constituents are tested

In both windows of Theorem 3 the defect is strictly positive and tends uniformly to zero at each fixed test. Extension by zero preserves the joint equations. Each projection onto an irreducible automorphic summand commutes with the Hecke action and preserves the compact invariances. On the mean-zero space length 25 is absent, and Section 5 excludes length one eventually using a single fixed test. Thus every nonzero projection transfers to $U(\pi,5)$.

Suppose $\pi$ matches a degree-five finite-image parameter $\sigma$. Since the level is maximal at every good place, the Speh factor and hence its base are spherical there. Section 4 gives unramified matching at **every** such place, including the test places. Thus $\sigma$ is unramified off a single finite set independent of $r$ and of the competitor, with $p$ in that set. Moreover

$$
a_v=|\operatorname{tr}\sigma(\operatorname{Frob}_v)|^2
$$

at every good place. The central character of the competitor need only satisfy $\omega_\pi^5=1$.

### Irreducibility of a finite match

It suffices to assume matching of the full multisets. To see why irreducibility follows, remove a finite set $S$ containing the exceptional and ramified places and the complex place. For real $s\downarrow1$ the unramified Rankin–Selberg product gives

$$
\log L^S(s,\pi\times\pi^\vee)
=\sum_{v\notin S}|\operatorname{tr}\sigma(\operatorname{Frob}_v)|^2 Q_v^{-s}+O(1).
$$

The logarithm is real by the expansion, and the higher prime powers contribute a bounded amount since the matched roots have modulus one. By Chebotarev and finite-group character orthogonality the ratio to $\log(1/(s-1))$ tends to $\dim\operatorname{End}_{G_K}(\sigma)$. The Rankin–Selberg simple pole theorem for a unitary cuspidal representation bounds this limit by one. Removing local factors cannot increase the pole order, since their reciprocals are holomorphic at 1. A finite-image complex representation is semisimple, so this forces irreducibility. When irreducibility is assumed, the rest of the proof needs no Rankin–Selberg argument.

### From a trace test to a line system

For a primitive irreducible image, Jordan's theorem in dimension five supplies an abelian normal subgroup of bounded index. Its weight spaces are permuted transitively by irreducibility. Primitivity forces a single weight, so the subgroup is scalar. The order of the projective image is therefore bounded by an absolute constant. All eigenvalue ratios of any element have bounded order, and the squared absolute trace is the sum of the 25 ratios. These numbers belong to a **fixed finite set**, independent of the image. An interval strictly below 25 shrinking to 25 misses this set eventually. The positive lower bound on the defect excludes the value 25 itself.

An imprimitive irreducible representation in prime degree has a transitive system of five lines. The preimage of a line stabilizer cuts out a quintic $M'/K$. The character on the line induces to $\sigma$, by the direct sum of its translates. The permutation action factors through the image and is unramified off the same fixed set. There are only finitely many possible $M'$ up to conjugacy. Indeed there are finitely many local étale algebras of degree five at each exceptional place, including $p$, by local finiteness in bounded degree. This bounds the discriminants of the fields even while inducing character conductors can grow. Apply Hermite–Minkowski.

### Choosing the witnesses

For each possible $M'$ not conjugate to $E$, let $L'$ be its normal closure over $K$. If $L'\subseteq L$, then $M'$ corresponds to an index-five subgroup of $S_5$. The only nontrivial normal subgroups are $A_5$ and $S_5$. The action on five cosets has trivial kernel, since neither the quotient of order two nor the trivial quotient can act transitively. It gives an automorphism of $S_5$, necessarily inner. All such subgroups are therefore conjugate to a point stabilizer. This would make $M'$ conjugate to $E$.

Hence $L'\nsubseteq L$. Some element of $\operatorname{Gal}(LL'/L)$ acts nontrivially on the five embeddings of $M'$. Its conjugacy class **over $K$** gives positive-density places splitting completely in $L/K$ but failing to split completely in $M'$, by Chebotarev. Places of degree greater than one over $\mathbf Q$ have density zero among places of $K$. Choose a good degree-one witness for each field, with distinct rational primes. The underlying rational primes split completely in $L/\mathbf Q$ since that extension is Galois and the residue degree in $K$ is one. Add one good split test if the list is empty. Fix these orientations before forming the two growing lists. Every witness occurs eventually in both.

At the witness for $M'$ the permutation fixes at most three lines. Each fixed line contributes a root of unity and the other lines contribute nothing to the trace, so $a_v\le9$, contradicting the tests for large $r$. Every quintic induction of $\sigma$ gives a line system of this kind. Thus **every** quintic inducing field is conjugate to $E$, and as in Section 3 the projective image surjects onto $S_5$. One threshold works for all competitors because the witness set and the primitive trace set are finite. At $\lambda_*$ the final implication of Theorem 3 now follows from **R∞** and **C** by Section 5.

The recognition argument uses individual joint values and a fixed tower-dependent set of places. It does not recover the inducing character or infer a finite match from the tests. There is a separate interpretation of the first moments if the sequence of spaces $W_r$ is given. For each good degree-one place, these moments eventually give the number of fixed points in the permutation action. Agreement with the corresponding data for another quintic at all such places outside finitely many exceptions gives equality of permutation characters by Chebotarev on the compositum of the normal closures. The kernel is the set where the character equals five. Thus the normal closures coincide and the same index-five argument gives conjugacy. Both interpretations use Hecke data beyond the scalar Laplace spectrum.

## 9. Dependencies and comparison with cyclic examples

### A common tower

We can choose a common tower on which the numerical upper bound for $\lambda_1$ and the multiplicity and localization exponents already follow by cyclic induction. By Grunwald–Wang take a character of order five over $\mathbf Q$, trivial at 7 and unramified of order five at 13 and 17. It cuts out a totally real cyclic quintic $F'$, since complex conjugation has order at most two. Then $E'=F'K$ is cyclic of degree five over $K$ with $p$ split completely and both $v_i$ unramified and inert. Repeat Section 3 with $E'$ and trivial permutation sign. The five conjugates of each inducing character are distinct already on inertia at $v_1$. Arthur–Clozel cyclic automorphic induction therefore gives unitary cuspidal bases with the required weak matching, independently of **A**. We use the same $D$ as before.

Choose the away level small enough for both families of local types **before** fixing the exclusions and witnesses. The bounds for those types in Section 4 are independent of the global existence assertion for the prescribed family. At $v_1$ use a sufficiently deep principal unit group of the maximal division order, normal in $D_{v_1}^\times$. Choose an adele $t$ supported there with reduced norm a local uniformizer. For each cyclic label choose a line in the finite-dimensional space of level invariants at $v_1$ on which right translation by $t$ acts by a scalar of modulus one. This is possible by normality and unitarity.

The restriction proof needs a change. The distinct ordered last-layer characters still exclude all nonidentity Mackey cosets. In the identity coset the labels must agree by the same coprimality argument, but $\xi$ may now be a nontrivial character of $\operatorname{Gal}(E'/K)$. In that case $\xi(\operatorname{Nrd}t)\ne1$, since the Frobenius of the inert place generates this cyclic group of order five. For vectors $f,g$ of the same label, simultaneous right translation by $t$ preserves the inner product and the two eigenline scalars cancel. Thus

$$
\langle(\xi\circ\operatorname{Nrd})f,g\rangle
=\xi(\operatorname{Nrd}t)
 \langle(\xi\circ\operatorname{Nrd})f,g\rangle=0.
$$

This restores the component inner product formula of Section 5. The argument for orthogonality to the preceding level is unchanged.

On this common tower the cyclic space has dimension $\asymp q^{252r}$ at $\lambda_*$ on every component for $r\ge2$ without **A**. Hence **R∞** alone suffices for $\lambda_1=\lambda_*$ there. This conclusion uses the chosen away level. We do not assert that the cyclic types occur at an arbitrary previously fixed level.

### Common and separating primes

Sections 6–8 apply to the cyclic example with its own quotient, height constant $\kappa'$ and witness list. The permutation sign is trivial. For recognition use $\operatorname{Gal}(E'/K)$ in place of $S_5$. Its only index-five subgroup is trivial, and the corresponding projective quotient is cyclic of order five. Since $E'/\mathbf Q$ is Galois of degree ten, its split rational primes have density $1/10$. With $x=\beta r/\log r$ and $\delta=1/\log r$ one has $P/r\to8\beta/10$, so $0<\beta<5\kappa'/4$ works with the general cutoff. The ratio refinement allows $0<\beta<5\kappa'/2$.

Since $S_5$ has no cyclic quotient of order five, $L\cap E'=K$. Thus $[LE':\mathbf Q]=240\cdot 5=1200$. The rational primes splitting completely in both fields have density $1/1200$. Even this common list gives order $r/(\log r)^2$ simultaneous tests for either construction, with $P/r\to\beta/150$ and $0<\beta<150\min(\kappa,\kappa')$ for the general cutoff, or $0<\beta<300\min(\kappa,\kappa')$ for ratios.

The full lists differ. Include $E'$ among the quintic alternatives of Section 8. A witness splitting in $L$ but failing to split completely in the cyclic extension $E'/K$ is inert there. Every cyclic label has $a_v=0$, since Frobenius fixes no line. The prescribed family has first moment 5 there for large $r$ and realizes the near-25 tests simultaneously. The cyclic construction therefore supplies the numerical exponents while **A** realizes the particular parameters with nonsolvable projective image. The cyclic base changes in Section 4 compare local factors of an existing automorphic representation. They supply no global construction of that representation from $E$.

### Classical references and scope

The conditional declarations and the precise uses of their projections are in Section 2. The other inputs are classical. We list them by the steps where they enter.

* Sections 3, 5 and 8 use local and global class field theory, Grunwald–Wang, the Brauer invariant and reduced norm theorems, strong approximation, Mackey's formula, Jordan's theorem on finite linear groups, local finiteness, Hermite–Minkowski and Chebotarev.
* In Section 4 the standard-factor comparison uses Godement and Jacquet, *Zeta Functions of Simple Algebras*, and the Artin functional equation via Brauer induction. Arthur and Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*, supply cyclic base change and cyclic automorphic induction. We use the local Langlands correspondence for general linear groups (Harris–Taylor and Henniart at finite places in characteristic zero), with its standard-factor, twist and cyclic restriction compatibilities.
* The cuspidal arguments use rapid decay, the restricted tensor product decomposition and global genericity by the Whittaker expansion. To include even matches without an initial irreducibility assumption in Section 8 we use the Rankin–Selberg pole theorem for a cuspidal representation paired with its dual, as in the work of Jacquet–Shalika. Local bounds and products use Bernstein–Zelevinsky theory, Bernstein's irreducibility theorem for unitary induction over nonarchimedean fields, Tadić's *Classification of unitary representations in irreducible representations of general linear group (non-Archimedean case)* and Vogan's *The unitary dual of GL(n) over an Archimedean field*.
* Mœglin and Waldspurger, *Le spectre résiduel de $\mathrm{GL}(n)$*, give the discrete classification on the split group. Badulescu, *Global Jacquet–Langlands correspondence, multiplicity one and classification of automorphic representations*, with appendix by Grbac, supplies the inner-form theorem in the archimedean split case. The compatibility check uses local Jacquet–Langlands and Aubert–Zelevinsky duality.
* The spectral calculations in Sections 2 and 5 use Harish-Chandra's infinitesimal character and spherical Plancherel theorems and the normalized Satake isomorphism.

The level-aspect multiplicity questions of Sarnak–Xue, limit multiplicity as in Finis–Lapid–Müller and family equidistribution as in Shin–Templier have different quantifiers. Here $\dim W_r/\operatorname{vol}(X_r)\to0$. Our exact averages and dimension estimates concern this prescribed subspace. We make no claim of optimality for the range of primes or of a description of the complementary spectrum.

## 10. Scope of the Lean component

`QuinticSpectrum.lean` is a standalone file in namespace `QuinticSpectrum`. To check it with Lean 4.34.1, run `lean -j2 QuinticSpectrum.lean`. The file imports only `Std`, contains no added axioms or admitted proofs and imports none of the conditional declarations in Section 2. It proves finite algebra and inequalities used in Sections 3, 6 and 7. Its statements use lists, integer frequencies, natural-number norms, explicit scalar laws for sums and ordered commutative ring interfaces for bounds.

### Specialization and arithmetic inputs

In `LastLayer` a residue is represented additively as a pair in `Fin 7 × Fin 7`, with conjugation negating the imaginary coordinate. The code takes differences from the first imaginary coordinate. Its section and the two kernel implications supplied by Section 3 parametrize the image by four digits. The zero-based coefficients $i-2$ agree with $(-2,-1,0,1,2)$ in Section 3. The code proves descent and distinctness for the linear forms before applying $\psi_7$.

For the remaining constructions set `d` to 5, `p` to the rational prime 7, `level` to $r-1$ and `M` to $|H_1|$. Each row records $Q_v$ and the ordered list of $(f_w,n_w)$ over $v$. Use one row per oriented place, including zero exponents in its fiber. `Valid` requires positive norms and degrees with each degree sum equal to $d$. `Diagonal` means constant exponents within each row. The integer `height` equals $\exp H(n)$ and `Short` is exactly

$$
2^{2d}\operatorname{height}(n)^{2dM}<p^{2d\,\mathrm{level}} .
$$

Fix a cyclic decomposition of $H_{r-1}$. For a cyclic factor of order $u p^e$ with $p\nmid u$, use a nonnegative coordinate of the idele class and the powers of a primitive $p^e$-th root for `wave`. The prime-to-$p$ part embeds under projection to $H_1$, hence $u\mid M$. A diagonal tuple represents a base idele with zero class. These data supply `Axis`. In this specialization the norms $Q_v$ distinguish places on the chosen list, and each fiber uses a fixed ordering, so the idele coordinate is defined by the row data. One can set it to zero on lists outside the chosen encoding. The Cartesian list `labels` enumerates the primary characters. The fixed coset representative and $\eta$ enter the coefficients. No injectivity of evaluation on the selected places is required.

`Realized` is an implication for an individual monomial. If $M$ kills its **full** cyclic coordinates, the application supplies `Principal` data. Section 6 supplies this implication via `Norms.Factors`. For $a\ne1$ the finite orders are those of $(a-1)\mathfrak b$ at the $d$ places above 7, all of residue degree two. The away factor is the remaining ideal norm and the $2d$ distances are $|\sigma(a-1)|$. For $a=1$ use away factor zero, the level as each order and zero distances. The counts, norm identity, implications of vanishing for the valuations and individual congruence and triangle bounds are inputs.

### Declaration guide

Line numbers in this table refer to `QuinticSpectrum.lean`.

| Lines | Declarations | Conclusion under their stated inputs |
| --- | --- | --- |
| 27–126 | `LastLayer.section_code`, `LastLayer.code_iff`, `LastLayer.J_iff`, `LastLayer.four_digits`, `LastLayer.descends`, `LastLayer.distinct` | Additive kernel calculation, four-digit parametrization given the two inclusions, descent and distinctness of the coordinate forms |
| 128–213 | `trace_le`, `val_le`, `denWeight_le`, `row_bound`, `denominator_bound` | Two conjugate contributions and the full multiplicative denominator bound in degree $d$ |
| 1034–1115 | `Norms.local_divides`, `Norms.product_bound`, `Norms.principalOfFactors`, `Norms.realized_of_factors` | Assembly of the divisibility and norm inequality from individual factors and passage to `Realized` |
| 214–254 | `norm_vanishes`, `principal_diagonal` | Vanishing of the difference norm under the strict cutoff and equality of the exponents in each fiber |
| 392–553 | `Axis.kill_by_M`, `invisible_iff_diagonal`, `annihilator` | Passage from primary invisibility to a full relation and both directions of the short annihilator criterion |
| 255–507, 1131–1138 | `Scalars.geometric_cancel`, `Axis.orthogonal`, `factor_total`, `character_cancellation`, `label_count` | Geometric cancellation, product orthogonality and size of the Cartesian list |
| 554–611 | `monomial_total`, `cubature` | Unnormalized sample sum equals the repeated formal constant term under `Valid`, `Short` and `Realized` for every term |
| 1139–1299 | `FirstMoment.trace_formula` | First moment for arbitrary residue-degree patterns with distinct prime identifiers, the pair cutoff, unit diagonal phases and realization for the pairs |
| 612–707 | `ratio_height_le`, `diagonal_ratios_zero`, `ratio_gap` | Multiplicative frequency gap for nonzero annihilating ratio modes with any number of split rows |
| 716–873 | `Boxes.charge_mode`, `Boxes.squares`, `Boxes.energy_gap` | Logarithmic charge and the lower energy bound for each surviving nonzero mode |
| 874–1025 | `Boxes.finite_subsum`, `Boxes.closed_bound`, `Boxes.translated_bounds`, `Boxes.box_lower`, `Boxes.box_upper` | Finite summation, bounds at the supplied limits, the translated constants and counts under pointwise kernel comparisons |
| 1308–1439 | `Edge.pair_identity`, `Edge.circle_identity`, `Edge.quintic_window` | Pair-distance identity, its unit-circle form and both directions of the quintic bounds in squared chord lengths |

The scalar sums are unnormalized. In the complex application one divides by the number of labels. `constantTerm` keeps the diagonal coefficients after extraction of the fixed phases, with the Haar interpretation proved in Section 6. For `FirstMoment.trace_formula` the off-diagonal phases may be arbitrary. The common strict cutoff uses $Q_v^2$ in place of `height`, and the proof checks the weight and diagonal condition for every ordered pair of fixed lines. For ratios, `splitRow` places the distinguished exponent $-\sum_i k_{vi}$ **first**, a reordering of the quintuple in Section 6. Use that same order in the coordinates.

### Analytic inputs to the box bounds

In `Boxes` use the real logarithm on positive integers and one channel of price $b_j/\delta_j$ for each frequency coordinate of width $\delta_j$. For a nonempty list $P=\sum_j b_j/\delta_j>0$. The hypothesis `Fits` is

$$
2d\log 2+2dM P\le2d\,\mathrm{level}\log p,
$$

which holds for $P\le\kappa r$ and large $r$. The code needs only the consequence $\sum_j b_j\delta_j k_j^2\ge P$ for each surviving nonzero mode. It derives this by combining the multiplicative gap with the sum of $(b_j/\delta_j)(\delta_j|k_j|-1)^2\ge0$, since the charge $\sum_j b_j|k_j|$ is at least $P$.

For `Boxes.Expansion` take finite truncations of the nonzero annihilator sum. The coefficients $a_k$ are nonnegative and their translated real parts lie between $-a_k$ and $a_k$. The supplied moment bound for each truncation follows from the averaged differential inequality of Section 7 and nonnegativity of the omitted terms. Absolute convergence supplies the two `Approaches` hypotheses for the unshifted mass and translated error. The identity for the sum of the translated kernel over the labels and the zero coefficient $a_0$ come from Fourier analysis. Lean derives the translated bounds with constants $2/3$ and $4/3$. The lower count uses the kernel minorizing the open-box indicator. The upper count uses doubled widths and weight $h_0^{4s}$ on the original closed box.

The last refinement in Section 7 uses the exact valuation expression when every row has zero weighted exponent sum. The supplied general bounds `Short` and `Fits` use the exponent $2dM$. We claim Lean coverage for the general range under those interfaces only. The doubled range is proved in the English argument.

The actual number fields, ray classes, Haar measures, Fourier expansion and differential inequality, trigonometric comparisons, prime asymptotics, automorphic representations and geometry are handled in the English argument. No formal verification of the full spectral theorems or the upstream hypotheses is claimed.

[L37630-L37632]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37630-L37632
[L1002-L1008]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1002-L1008
[L22882-L22889]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22882-L22889
[L4270]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L4270
[L4038-L4042]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L4038-L4042
[L3947-L3955]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L3947-L3955
[L4249]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L4249
[L4144-L4145]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L4144-L4145
[L4003-L4007]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L4003-L4007
[L4009-L4021]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L4009-L4021
[L22860-L22862]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22860-L22862
[L22830-L22833]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22830-L22833
[L4274-L4275]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L4274-L4275
[L22867-L22868]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22867-L22868
[L3961-L3979]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L3961-L3979
[L37639-L37641]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37639-L37641
[L23645-L23649]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23645-L23649
[L8273]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8273
[L37621]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37621
[L8289]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8289
[L23645-L23646]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23645-L23646
[L19494-L19495]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L19494-L19495
[L9161]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9161
[L8648-L8650]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8648-L8650
[L8611-L8624]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8611-L8624
[L8606-L8607]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8606-L8607
[L8631-L8643]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8631-L8643
[L8654-L8655]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8654-L8655
[L8854-L8857]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8854-L8857
[L8810-L8813]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8810-L8813
[L8032-L8039]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8032-L8039
[L8124]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8124
[L8244-L8257]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8244-L8257
[L8091-L8092]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8091-L8092
[L8167-L8175]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8167-L8175
[L8125-L8126]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8125-L8126
[L8246]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8246
[L8253]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8253
[L8073]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8073
[L8152-L8153]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8152-L8153
[L8075-L8077]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8075-L8077
[L8248-L8249]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8248-L8249
[L8720-L8721]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8720-L8721
[L8858-L8859]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8858-L8859
[L23649]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23649
[L8657-L8659]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8657-L8659
[L8734-L8739]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8734-L8739
[L8747-L8750]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8747-L8750
[L8758-L8759]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8758-L8759
[L8800-L8803]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8800-L8803
[L23577]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23577
[L8817-L8834]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8817-L8834
[L8689-L8691]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8689-L8691
[L23646]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23646
