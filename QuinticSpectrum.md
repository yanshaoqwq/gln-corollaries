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

Assume **A** and let $r\ge2$. Take good degree-one places $v$ of $K$, at most one over each rational prime. For $w\mid v$ in $E$ let $f_w=[k_w:k_v]$ be the residue degree. The equal-dimensional summands of $W_r$, indexed by $\chi\in\mathcal C_r$ of Section 3, have coordinates $z_w$ on the unit circle. We count one label per $\chi$, with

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

To check **R∞**, write the spherical infinitesimal parameter in normalized induction as $|z|_{\mathbf C}^{u_j}$. In `elementaryLieDerivative` ([4003–4007][L4003-L4007]) the complex derivative is $(D_X-iD_{iX})/2$. Applied in one diagonal variable to $|z|_{\mathbf C}^{u}$ it gives $u$ at 1. The Capelli column determinant in `capelli`, `InfAt` and `HasInfinitesimalCharacter` ([4009–4021][L4009-L4021]) uses the shifts $(n-1)/2-b$, with $b$ starting at zero. By the Harish-Chandra isomorphism its eigenpolynomial in the auxiliary variable $t$ is $\prod_j(t+u_j)$. Indeed the column determinant on a highest weight $\mu$ has diagonal product with entries $t+\mu_j+\rho_{n,j}$, since the rightmost moved column in any other term acts by a raising operator. To pass to upper triangular induction with right translation, evaluate at the identity. Upper root operators on the left of a product contribute zero by left equivariance. Thus the opposite Harish-Chandra projection evaluates the symmetric polynomial at the diagonal differential minus $\rho_n$. The half modulus contributes $\rho_n$ to that differential, leaving exactly $(u_j)_j$. Centrality and right translation give the identity at every point, so it passes to the spherical subquotient. Here

$$
\rho_n=\left(\frac{n-1}2,\frac{n-3}2,\ldots,\frac{1-n}2\right).
$$

Thus $l$ is the multiset of the $u_j$, including multiplicities even at singular parameters. This proves the required translation. For a normalization check, take a unitary object in the `AutomorphicRepresentationsGL.Cusp` model. Then `OverField.tempered` gives `Eigen.Tempered.complex` ([22860–22862][L22860-L22862]), whose spherical conclusion includes zero real parts and the bound $(n^3-n)/12$ for the negative **single** Casimir of [22830–22833][L22830-L22833]. The sum of the two complexified factors doubles that normalization on spherical vectors. We compute a metric-independent ratio in Section 5. The real-group `GeneralLinearForms.Main.Laplace` clause ([4274–4275][L4274-L4275]) does not supply this complex-place argument.

**Finite places.** `OverField.hecke` is `Eigen.Hecke` ([22867–22868][L22867-L22868]). For an `IsCuspForm` fixed by $\mathrm{GL}_n(\mathcal O_v)$ that is an eigenfunction of the unscaled $i$-th coset sum, its eigenvalue has absolute value at most $\binom ni Q_v^{i(n-i)/2}$. The cosets and the factor in `RamanujanSelberg.Sat` are given in [3961–3979][L3961-L3979]. Use the same cusp-form argument with any nonzero compact-finite archimedean vector. Take a spherical vector at $v$ and $n=5,i=1$. Dividing by $Q_v^2$ proves **Rf**. No finite-place estimate is needed to prove the lower bound for the Laplacian.

### Forward finite-image reciprocity

In the **first conjunct** of `Results.base_change_induction_strong_artin` ([37639–37641][L37639-L37641]) take the `MainClauses.ArithmeticGeometry.Model.StrongArtin ε rec F` part ([23645–23649][L23645-L23649]), with $K$ in the field slot $F$. The assertion is conditional on `LocalCorrespondence.IsLocalLanglandsData a ε rec` ([8273][L8273]). Supply such data from the `LocalCorrespondence.LLC` part of `Results.words` ([37621][L37621], [8289][L8289]). We do not use the general transfer assertions alongside it.

For a continuous complex Galois representation $\sigma$, lines [23645–23646][L23645-L23646] give a family $\psi$ with `ψ.Gal σ`. For every such family they give

$$
\psi.\mathrm{Cuspidal}(\mathrm{rec})\quad\Longleftrightarrow\quad
\sigma\text{ is irreducible}.
$$

Irreducibility is the invariant-subspace condition at [19494–19495][L19494-L19495]. For an irreducible $\sigma$ we thus obtain a cuspidal unitary $P$ with `P.Rec rec ψ` ([9161][L9161]). Here `Rep.Cuspidal` sets the lower submodule equal to zero and requires vanishing constant terms, and `Rep.Unitary` specifies a unitary **central character** ([8648–8650][L8648-L8650]).

To see the usual Hilbert space interpretation, use `SmFin` and `IsAut` ([8611–8624][L8611-L8624]). The two continuous complex identifications in `AtInf` ([8606–8607][L8606-L8607]) give the two Capelli families, whose coefficients generate the two enveloping-algebra centers. At a fixed finite level only finitely many finite adelic representatives are needed by the determinant class description and strong approximation for $\mathrm{SL}_5$. The growth bounds at those representatives suffice for cuspidal rapid decay. The vectors therefore lie in the cuspidal Hilbert space modulo center. Choose a nonzero projection to an irreducible summand in the cuspidal decomposition. On smooth compact-finite vectors the projection commutes with the Lie algebra, maximal compact and finite adelic actions. Its kernel on the given module vanishes by `IrrSub` with zero lower submodule ([8631–8643][L8631-L8643]), and its image is the entire irreducible module of such vectors. In its restricted tensor product a nonzero intertwiner from a smooth irreducible as in `Loc` ([8654–8655][L8654-L8655]) identifies the local factor.

At finite places `Fam.Gal` ([8854–8857][L8854-L8857]) gives zero monodromy and the restriction of $\sigma$ up to conjugacy. The local embeddings exist by extension to algebraic closures, and each local Weil element preserves the subfield algebraic over $K$. The `Rep.RecFin` part of `Rep.Rec` ([8810–8813][L8810-L8813]) identifies the parameter of the local factor under the chosen `rec`.

In particular this gives **A** without having to identify a ramified correspondence by name. In [8032–8039][L8032-L8039] degree $+1$ lifts arithmetic Frobenius. For $m\ge1$ the roots of $X^{Q_v^m}=X$ in the local algebraic closure are the Teichmüller lifts of the finite residue extensions, including zero. Thus the displayed generators are all arithmetic lifts paired with degree one, and their quotients give inertia in degree zero. By `IsArt` ([8124][L8124]) an element of degree $-1$ maps to an element of absolute value $Q_v^{-1}$. This is a uniformizer. Indeed the degree-zero image consists of units, and surjectivity makes the positive valuation of the image of any lift of degree $-1$ a generator of the valuation group. At an unramified place the finite parameter is a sum of unitary unramified lines. Take the corresponding unramified characters with those geometric Frobenius values on a uniformizer. The rank-one central character clause `cc`, the normalized induction clause `lang` and injectivity `inj` ([8244–8257][L8244-L8257]) identify their irreducible unitary principal series with the prescribed local factor. For `lang` take the inducing characters themselves as rank-one representations, all real exponents and all additional shifts zero. In `WD.IsSum` the spanning condition and equality of total dimensions give an actual direct sum. Here each line is essentially discrete of exponent zero ([8091–8092][L8091-L8092]), and the induction uses the half modulus ([8167–8175][L8167-L8175]). This is the Satake convention of **A**.

### A direct local check for the full forward clause

Denote the map of `IsArt` by $a_v^{\mathrm{loc}}$ and the usual map from the Weil group to $K_v^\times$ in geometric normalization by $a_v^0$. For $w$ of degree $-1$ both values are uniformizers. Every finite-order character of $\mathcal O_v^\times$ extends by value 1 on $a_v^0(w)$. The kernel of the extension is a local norm group by class field theory. The norm-subgroup condition at [8125–8126][L8125-L8126] therefore puts $a_v^{\mathrm{loc}}(w)$ in that kernel as well. Characters separate units, so the two values agree. Elements of degree $-1$ generate the Weil group. This determines the convention also on ramified lines.

Decompose a finite local representation into irreducibles. By `surj` and `sc` ([8246][L8246], [8253][L8253]) each irreducible Weil summand comes from a supercuspidal. Indeed `WD.Irr` tests irreducibility of the Weil action ([8073][L8073]), and `SC` expresses vanishing of the proper maximal Jacquet modules ([8152–8153][L8152-L8153]). The smooth irreducibles are admissible by the admissibility theorem for general linear groups over local fields, so there is a central character. It is unitary by `cc` and surjectivity in `IsArt`, hence the supercuspidal is unitary. These parameters have exponent zero and zero monodromy. Unitary induction is irreducible here, and `lang` and `inj` identify the normalized product by its direct-sum parameter (`WD.IsSum`, [8075–8077][L8075-L8077]). This identifies the split characters at $p$ and gives, under this choice of `rec`, the two fixed supercuspidal types of Section 3. At other fixed places the induction from each $w\mid v$ varies by an unramified unitary twist. An unramified character upstairs is the restriction of one downstairs, by taking an $f_w$-th root of its uniformizer value for residue degree $f_w$. The clause `tw` ([8248–8249][L8248-L8249]) carries these twists to the supercuspidal factors.

At either embedding the complex Weil group is $\mathbf C^\times$ ([8720–8721][L8720-L8721]). Indeed centralizing the image of $i$ in the quaternions cuts the normalizer down to $\mathbf C^\times$. Extend the embedding of $K$ to its algebraic closure. Taking the identity Galois element in `Fam.Gal` ([8858–8859][L8858-L8859]) gives trivial action, since the complex scalars commute. The only weights in `IsComplexParameterOf` are then $(0,0)$. The nonzero intertwiner of `Receives` identifies the infinite factor with the irreducible normalized principal series of trivial characters. This gives a direct route to the local facts for the constructed family. This direct argument uses more of the forward clause than **A**. Section 4 proves what is needed even with only weak matching, including for competitors.

### The additional converse

The **last clause** at [23649][L23649] says that for `Model.Isobaric rec ψ {0}`, existence of a continuous $\sigma$ with `ψ.Gal σ` is equivalent to trivial action of complex scalars in every infinite Weil parameter. To apply it, start with a unitary cuspidal base of trivial complex parameter and take its module of smooth compact-finite vectors. At every finite place use `rec` on the local factor, realizing `Loc` by fixing nonzero vectors elsewhere. At infinity take the trivial action at both embeddings. The normalized principal series of the five trivial characters is irreducible and identifies with the infinite module. This gives `Receives` and `RecAt` by [8657–8659][L8657-L8659], [8734–8739][L8734-L8739], [8747–8750][L8747-L8750], [8758–8759][L8758-L8759] and [8800–8803][L8800-L8803]. Extend the intertwining map linearly from the principal series to the ambient function space in `Receives`.

This constructs a `Rec` family. The one-block sum of exponent zero verifies `Model.Isobaric` ([23577][L23577], [8817–8834][L8817-L8834]). Indeed `InInd` ([8689–8691][L8689-L8691]) for one block is the original module, by taking $k=1$ in the compact variable in one direction and using stability under compact translates in the other. Here the sole block has modulus exponent zero, the map in `WD.IsSum` at each finite place is the identity and the direct sum at each embedding has one summand. The identity gives the required quotient. Thus [23649][L23649] supplies $\sigma$. Its image is finite since a complex Lie group has a neighborhood containing no nontrivial subgroup and the preimage contains an open subgroup of the profinite source. The equivalence at [23646][L23646] gives irreducibility. The unramified calculation above gives matching. This proves the stated translation of **C**, an extra input beyond **A**.

## 3. The field, the local types and the varying characters

### Fixed data

Choose a monic quintic over $\mathbf Q$ with five distinct real roots, coefficients integral at 7, 11, 13 and 17, split with distinct roots modulo 7, irreducible modulo 13 and 17, and squarefree of factorization type $(2,1,1,1)$ modulo 11. These are nonempty open conditions at the indicated places, so coefficientwise weak approximation suffices. Let $F$ be the field generated by one root. The Galois group of its normal closure contains a 5-cycle and a transposition. The conjugates of that transposition by the cycle are edge transpositions of a connected graph on five vertices, hence generate $S_5$. The normal closure is totally real, disjoint from $K$. The prime 7 is inert in $K$ since $-1$ is a nonsquare modulo 7. Thus $K_p/\mathbf Q_7$ is unramified quadratic, with uniformizer 7 and residue field $\mathbf F_{49}$. Thus the normal closure $L$ of $E=FK$ over $\mathbf Q$ has group $S_5\times C_2$, and $L/K$ is split at $p$. In particular $E$ is a CM field of degree ten, $\operatorname{Gal}(L/K)=S_5$ and the five completions of $E$ above $p$ are copies of $K_p$.

Put $\ell_1=13$ and $\ell_2=17$. Both split in $K$. Choose one place $v_i$ over each $\ell_i$. Here $K_{v_i}=\mathbf Q_{\ell_i}$ and $v_i$ is unramified and inert in $E/K$ by the irreducible reduction. Thus at the unique $w_i\mid v_i$ the extension is unramified of degree five, with common uniformizer $\ell_i$ and $Nv_i=\ell_i$, $Nw_i=\ell_i^5$. By Brauer–Hasse–Noether take the division representative $D$ of the class with invariants $1/25,-1/25$ at $v_1,v_2$ and zero elsewhere. The local denominators and the global index formula give degree 25 and full division index at both places.

For each $i$ put $h_i=1+\ell_i+\ell_i^2+\ell_i^3+\ell_i^4$. These are the primes $30941$ and $88741$ respectively, as one can check by trial division through 175 and 297 respectively. Each is odd and prime to $\ell_i-1$, since $\gcd(5,\ell_i-1)=1$. Thus $\operatorname{ord}_{h_i}(\ell_i)=5$ and $h_i\ne5$. At $w_i$ take a character of $k_{w_i}^\times$ of order $h_i$, inflate it to units and extend it by value 1 on the base uniformizer $\ell_i$. Prescribe trivial characters at all five places above 7. In the character form of Grunwald–Wang over $E$, take exponent $h_1h_2$. The local orders divide it and it is odd, so there is no exceptional case. This gives a finite-order Hecke character $\theta$ with these localizations, allowing auxiliary ramification.

View $\epsilon$ also as a Hecke character of $K$ by class field theory. Put

$$
\alpha=\theta^5/((\theta|_{\mathbb A_K^\times})\circ N_{E/K}),\qquad
\eta=\alpha(\epsilon\circ N_{E/K}).
$$

On base ideles the norm is the fifth power, so $\alpha|_{\mathbb A_K^\times}=1$ and $\eta|_{\mathbb A_K^\times}=\epsilon$. Above 7 the character $\eta$ is trivial since $p$ splits in $L/K$. At $v_i$ the restriction of $\theta_{w_i}$ to $K_{v_i}^\times$ is trivial by coprimality on residue units and the uniformizer prescription. There is just one factor above $v_i$ and the unramified sign has value $+1$ on a 5-cycle. Thus $\eta_{w_i}=\theta_{w_i}^5$, including on a uniformizer. Its inertia orbit has size five, since the two Frobenius conventions give inverse permutations of the powers by $\ell_i$ and $5$ is prime to $h_i$. The fifth power matters for the actual orbit, as none of $1,\ell_i,\ldots,\ell_i^4$ is 5 modulo $h_i$.

### A ray quotient and its last layer

For $r\ge1$ let $U(r)$ be the product of the finite local unit groups with the factors above 7 replaced by $1+7^r\mathcal O_{E,w}$. Define

$$
H_r=\mathbb A_E^\times/
 (E^\times E_\infty^\times\mathbb A_F^\times\mathbb A_K^\times U(r)),
\qquad B_r=\widehat H_r[7^\infty].
$$

More explicitly, let $\mathrm{Cl}_r(T)$ denote the ordinary ray class group of $T$ for the finite modulus $7^r\mathcal O_T$, without sign conditions. Then

$$
H_r=\mathrm{Cl}_r(E)/
 \big(j_F\mathrm{Cl}_r(F)\,j_K\mathrm{Cl}_r(K)\big),
$$

where $j_F$ and $j_K$ extend ideals to $E$. On ideles these maps are induced by inclusion. The maps descend since the indicated congruences persist in $E$. Thus $H_r$ is finite and $B_r$ is the 7-primary subgroup of its character group. Inflate $B_{r-1}$ to $B_r$ for $r\ge2$. Embed $U(r)$ by 1 at infinity. Write $c$ for CM conjugation and define on ideles

$$
J(x)=\frac{(x/c(x))^5}{N_{E/K}(x/c(x))}
$$

with the denominator embedded back in $E$. Here $c$ acts componentwise over $F$, permuting places when necessary, and it commutes with $N_{E/K}$ by functoriality of the norm. Thus $J$ is a homomorphism preserving principal ideles and the infinite subgroup. It kills $\mathbb A_F^\times$ by conjugation and $\mathbb A_K^\times$ by the fifth-power identity. Local norms take units to units. At $p$ the norm is the product of the five coordinates and $c$ acts on each by the nontrivial automorphism of $K_p/\mathbf Q_7$. Hence $J(U(r))\subseteq U(r)$. For $\gamma\in E^\times$ one has $cJ(\gamma)=J(\gamma)^{-1}$, so $|\sigma J(\gamma)|=1$ at every embedding.

The full groups can be described without a splitting assumption. Write $H_0$ for the analogous quotient of ordinary ideal class groups and put

$$
T_r=(\mathcal O_{K,p}/7^r)^\times/(\mathbf Z/7^r\mathbf Z)^\times .
$$

There is an exact sequence

$$
1\longrightarrow T_r^5/\operatorname{diag}T_r
 \longrightarrow H_r\longrightarrow H_0\longrightarrow1 .
$$

Indeed the kernel is generated by units above 7, and the five unit factors from $F$ and the diagonal from $K$ give the indicated relations. If such a unit tuple $u$ dies in $H_r$, write $u=\gamma x_\infty x_F x_K u_r$ as in the defining quotient. On finite ideles $J(u)=J(\gamma)J(u_r)$, so $J(\gamma)$ is a global unit, hence a root of unity by Kronecker. All roots of unity of $E$ lie in $K$. Indeed, if there were any further roots of unity, then together with $i$ they would give a primitive eighth root or a primitive $4\ell$-th root for some odd prime $\ell$. Both possibilities give a cyclotomic degree divisible by four, impossible in degree ten. But $N_{E/K}J(\gamma)=1$, so this fourth root of unity has fifth power 1 and is 1.

Consequently $J(u)\equiv1\bmod 7^r$ above 7. The ratios $u_i/c(u_i)$ have equal fifth powers there and are therefore equal modulo $7^r$, since $5\nmid48\cdot7^{2(r-1)}$. Each $u_i/u_1$ is fixed by $c$ modulo $7^r$, hence is a rational unit modulo $7^r$ by writing it in the basis $1,i$. This proves injectivity on the left. Teichmüller representatives give a cyclic residue quotient of order $48/6=8$. The logarithm identifies the principal part of $T_r$ with $7\mathcal O_{K,p}/(7\mathbf Z_7+7^r\mathcal O_{K,p})$, cyclic of order $7^{r-1}$.

In fact, writing $h(T)$ for the ordinary class number, we have

$$
|H_r|=(8\cdot7^{r-1})^4\,\frac{h(E)}{h(F)}.
$$

Indeed $K$ has class number one, and extension of ordinary ideal classes from $F$ is injective here. If a fractional ideal $\mathfrak a$ of $F$ satisfies $\mathfrak a\mathcal O_E=(\gamma)$, then $\gamma/c(\gamma)$ is a unit of absolute value one at every embedding, hence in $\{1,-1,i,-i\}$. In the first two cases $\gamma$ is in $F^\times$ or $iF^\times$, so $\mathfrak a$ is principal. In the other two cases $\gamma=(1\pm i)b$ with $b\in F^\times$. Taking ideal norms to $F$ gives $(\mathfrak a/(b))^2=(2)$, impossible since $2^5$ is not a rational square. The order formula makes no assumption about the 7-part of this class number ratio.

For $r\ge2$ there is an exact sequence

$$
U(r-1)/U(r)\xrightarrow{\iota_r} H_r\longrightarrow H_{r-1}\longrightarrow 1.
$$

The source is additively $\mathbf F_{49}^5$ via $1+7^{r-1}a$ since $2(r-1)\ge r$. Use representatives equal to 1 away from $p$. The five completions of $F$ over 7 are $\mathbf Q_7$, so their unit layers give $\mathbf F_7^5$ in $\ker\iota_r$. The base $K$ gives the diagonal $\mathbf F_{49}$.

Conversely the preceding unit calculation shows that if a layer representative $u$ dies in $H_r$, then $J(u)\in U(r)$ at the finite places.

Modulo $7^r$ the linear map on this layer is

$$
(J a)_i=5(a_i-c(a_i))-\sum_j(a_j-c(a_j)).
$$

Its kernel consists exactly of tuples whose differences belong to $\mathbf F_7$. Indeed 5 is invertible and $c$ fixes precisely $\mathbf F_7$ in the residue field. This kernel is the sum of the two subspaces already killed by the map to $H_r$, of dimension $5+2-1=6$ over $\mathbf F_7$. This proves equality of the two kernels. In particular $|\ker(H_r\to H_{r-1})|=7^4$. Every character of the level kernel extends to $H_r$ by finite abelian duality and one can discard the prime-to-7 part of the extension. Hence $[B_r:B_{r-1}]=7^4$.

### The labels and parameters

Order the places above $p$ once and for all. On $\mathbf F_{49}=\mathbf F_7[i]$ take the imaginary-coordinate form, and fix a nontrivial additive character $\psi_7$ of $\mathbf F_7$. Use the last-layer character

$$
a\longmapsto\psi_7\left(\sum_{j=1}^5(j-3)\operatorname{Im}(a_j)\right).
$$

The coefficients $(-2,-1,0,1,2)$ sum to zero, so the character kills the diagonal, and the imaginary part kills $\mathbf F_7^5$. It therefore descends to $\ker(H_r\to H_{r-1})$. Since $\psi_7$ has trivial kernel, the five restrictions along the separate coordinates are pairwise distinct, even though the middle one is trivial. The extensions of the layer character in $B_r$ form a coset $\mathcal C_r$ of $B_{r-1}$. In particular

$$
|\mathcal C_r|=|B_{r-1}|=|B_1|7^{4(r-2)} .
$$

For a number field $M'$ write $G_{M'}$ for its absolute Galois group. For $\chi\in\mathcal C_r$ form the finite-image parameter

$$
R_\chi=\operatorname{Ind}_{G_E}^{G_K}(\eta\chi)
$$

using class field theory. The determinant formula for induction gives $\det R_\chi=\epsilon\cdot(\eta\chi)|_{\mathbb A_K^\times}=1$, since transfer on the Galois side corresponds to inclusion of base ideles.

At a finite $v$, Mackey restriction gives the direct sum over $w\mid v$ of local inductions from $W_{E_w}$ to $W_{K_v}$, using geometric reciprocity. Here $W_{K_v}$ denotes the local Weil group and similarly upstairs. At each $v_i$ the varying character is unramified and trivial on a uniformizer because there is only one place upstairs and a uniformizer comes from the base. Thus the local representation is exactly $\operatorname{Ind}_{W_{E_{w_i}}}^{W_{K_{v_i}}}\theta_{w_i}^5$, with zero monodromy. It has five distinct inertia characters permuted transitively by Frobenius. This proves local and hence global irreducibility.

At $p$ the five local characters have pairwise distinct restrictions to the last unit layer, the same ordered restrictions for all labels. For every pair of distinct coordinates the ratio has conductor exponent exactly $r$, since each character kills $1+7^r\mathcal O_{K,p}$. Thus the four nonzero coefficients give conductor exponent $r$ individually, whereas the middle character has conductor exponent at most $r-1$. Away from $p$ only unramified twists vary in the inducing characters. On each summand an unramified twist upstairs extends to one downstairs by taking an $f_w$-th root of its Frobenius value, since residue degrees multiply Weil degrees. Thus away from $p$ the restriction to inertia is independent of the label, also at places ramified in $E/K$.

The action on the five inducing lines has kernel the core of $G_E$ in $G_K$, namely $G_L$. Since scalar matrices fix the lines, even the projective image surjects onto $S_5$ and is nonsolvable.

## 4. Local matching and discrete transfer

### What follows from weak matching

Let $\pi$ be a unitary cuspidal representation of $\mathrm{GL}_5(\mathbb A_K)$ matching a finite-image degree-five parameter $\sigma$. No ramified or infinite match is assumed. The central character is $\det\sigma$ by unramified matching and multiplicity one for Hecke characters. We need local information uniform in the label or competitor, although the original exceptional sets can vary. Throughout this section use the classical local Langlands correspondence, with normalized induction and geometric Frobenius. We need no identification of its ramified part with a choice of `rec` in Section 2.

We first compare standard factors. The comparison also works for an isobaric sum of unitary cuspidals of total degree five over a totally imaginary field, taking products on the automorphic side. This version will allow a cyclic base change. At a finite place write $I$ for inertia, $\Phi$ for geometric Frobenius, $Q=Q_v$ and $T=Q^{-s}$. For a Frobenius-semisimple Weil–Deligne representation $(V,N)$ take

$$
L_v(s,(V,N))^{-1}=\det(1-T V(\Phi)\mid(\ker N)^I),
\qquad V(\Phi)N V(\Phi)^{-1}=Q^{-1}N .
$$

On the finite-image side use $N=0$, taking invariants **after** any twist. If Artin factors are defined using arithmetic Frobenius, use that convention on the contragredient. Indeed dualizing and inverting Frobenius give the same characteristic polynomial as here, since taking invariants of finite inertia commutes with duality.

The meromorphic Artin functional equation uses these factors even at ramified places. In fact for an extension of local fields of residue degree $f$, the inertia invariants of a Weil induction from a representation $\tau$ consist of $f$ copies of the upstairs inertia invariants, by the inertia orbits on cosets. Frobenius cycles them and its return map is upstairs geometric Frobenius $\Phi'$ on one copy. One may adjust $\Phi^f$ by inertia to obtain $\Phi'$. The determinant is $\det(1-T^f\tau(\Phi')\mid\tau^{I'})$ with $I'$ upstairs inertia. This is induction invariance since the upstairs norm is $Q^f$. Together with local decomposition of global induction and the complex factors, Brauer induction thus reduces the completed equation to those of Hecke characters. Only meromorphy is required.

Include any chosen finite $v$ in a finite set containing all finite exceptional and ramified places. Prescribe an arbitrary finite-order character $\nu$ at $v$ and twists of sufficiently high conductor at the other places in the set. Compare with a second choice highly ramified throughout the set. Use Grunwald–Wang for characters, allowing extra ramification and an increase of global order. All fields used here contain $i$. The local characters act on Weil groups by geometric reciprocity. For high enough conductor the twisting character is nontrivial on a common open inertia kernel of the two Weil actions. Hence the twisted invariants vanish, also for the duals. Outside the set even new ramification causes no discrepancy, since the original unramified parameters agree. Both global twists are trivial at the complex places.

For each twist divide the completed Godement–Jacquet standard functional equation by the completed Artin equation, including the corresponding dual factors. The epsilon and conductor terms in these global equations are nonzero constants times exponentials in $s$. Cancel the common Euler products first in a right half-plane and use meromorphic continuation. Divide the two resulting comparisons. The archimedean factors, identical between the two twists on each respective side, and all unwanted finite factors cancel. Thus for some constants $a,b$

$$
\frac{L_v(s,\pi_v\otimes\nu)}{L_v(s,\sigma_v\otimes\nu)}
=e^{a+bs}
\frac{L_v(1-s,\pi_v^\vee\otimes\nu^{-1})}
     {L_v(1-s,\sigma_v^\vee\otimes\nu^{-1})}.
$$

Each local factor of a unitary cuspidal summand is generic and unitary. Its tempered blocks have real shifts in $(-1/2,1/2)$ by the generic unitary classification. In a tempered block of size $l$ the bounded Weil part is tensored with the special representation with shifts $-(l-1)/2,\ldots,(l-1)/2$. The relation with $\Phi$ raises the shift by one under $N$, so $\ker N$ has the extra shift $+(l-1)/2$. Thus tempered standard factors have poles only in $\Re s\le0$, and finite-image poles lie on $\Re s=0$. These factors have no zeros. All divisors on the left are therefore in $\Re s<1/2$ and those on the right in $\Re s>1/2$. There are none. Since $Q^{-s}$ covers $\mathbf C^\times$, the left side is rational in $T$ with no zeros or poles on $\mathbf C^\times$ and value 1 at $T=0$. It equals 1. This proves equality of the local factors for every $\nu$ and likewise for the duals.

Over $K$ there is just one complex place. Cancelling the finite factors in the untwisted comparison and using the same separation of divisors gives the pole divisor of $\Gamma_{\mathbf C}(s)^5$. We use $\Gamma_{\mathbf C}(s)=2(2\pi)^{-s}\Gamma(s)$. Here and below $|z|$ without a subscript is the ordinary complex modulus. The five characters $(z/|z|)^m|z|_{\mathbf C}^{t}$ contribute factors $\Gamma_{\mathbf C}(s+t+|m|/2)$, with $|\Re t|<1/2$. A pole of order five at zero requires a pole in each factor, so $t+|m|/2$ must be a nonpositive integer in every factor. The strict bound forces $m=t=0$ in all five. The local representation is the spherical tempered principal series with all characters trivial.

### Consequences at finite places

The degree of the reciprocal polynomial is $\dim(\ker N)^I$, because Frobenius is invertible there. If either parameter is unramified with zero monodromy, degree five forces the same on the other side and recovers the entire unramified multiset. This works in both directions, in particular from a spherical base to a Galois competitor at **every** good place.

If $\sigma_v$ is a sum of characters, twist by the inverse of each distinct character $\mu$. The pole order at zero is its multiplicity. Indeed the eigenvalue 1 on the twisted $(\ker N)^I$ has geometric multiplicity equal to its algebraic multiplicity by Frobenius semisimplicity. In the twisted representation this eigenspace is fixed by the entire Weil group, generated by inertia and a Frobenius lift. The resulting $\mu$-spaces in $\ker N$ are independent and their dimensions sum to five. Hence $N=0$ and we have the specified characters, in particular at $p$ for $R_\chi$.

### The two division places

At $v_i$ put $k=K_{v_i}$, $k'=E_{w_i}$ and $\mu=\theta_{w_i}^5$ in Weil notation. For $\sigma=R_\chi$ the parameter is $\operatorname{Ind}_{W_{k'}}^{W_k}\mu$. All its local standard factors after twisting by characters of $k^\times$ are 1. A character extending to $W_k$ has Frobenius-invariant inertia restriction, whereas the five inertia characters form an orbit of length five. Standard factors downstairs alone therefore do not identify this induction.

For the precise parameter use cyclic base change for a single step. Choose a cyclic extension of $K$ of degree five with completion $k'/k$ by prescribing an unramified character of order five at $v_i$ by Grunwald–Wang. One may do this at both $v_i$ at once. The auxiliary field need only have the prescribed completions. Arthur–Clozel cyclic base change of a unitary cuspidal is an isobaric sum of unitary cuspidals, allowing the noncuspidal case. At almost all places raising the Satake roots to the local residue degree gives weak matching with the restricted Galois representation. For this identification we also use **strong local compatibility**. At the indicated place the local lift of the possibly ramified $\pi_{v_i}$ has Weil–Deligne parameter $(V|_{W_{k'}},N)$ if $(V,N)$ is its parameter downstairs. This step uses both the local component assertion of prime cyclic base change and compatibility of classical local Langlands with local base change for an unramified extension. The Satake calculation alone would leave the ramified place open.

Upstairs the restricted finite-image representation is the sum of the five conjugates of $\mu$. Apply the character calculation there, with norm $\ell_i^5$ and with twists allowed on $k'^\times$. It gives $N=0$ and these exact five lines on restriction, including their Frobenius values. In particular the power of $\Phi$ used upstairs has degree $-5$ downstairs, and the monodromy scaling there is $\ell_i^{-5}$. Frobenius reciprocity now gives a nonzero map from $\operatorname{Ind}_{W_{k'}}^{W_k}\mu$ to $V$. The source is irreducible by Section 3 and both dimensions are five. Thus the local base is the fixed unitary supercuspidal $\rho_i$ corresponding to this induction, with no undetermined unramified twist.

### A check by pairs and uniformity at the other finite places

Here is a second argument for all the local information needed for transfer and level choice. It dispenses with local base change, including for the bounds at the remaining bad places. For any two weak matches $(\pi,\sigma)$ and $(\pi',\sigma')$ over $K$, possibly equal, make the same comparison using the completed Rankin–Selberg equation for $\pi\times(\pi')^\vee$ and the Artin equation for $\sigma\otimes(\sigma')^\vee$. Twist the first member of the pair and its Galois match as above, with $\nu=1$ at $v$ in the first comparison. Use preservation of local pair factors by classical local Langlands for the generic local representations. The parameter for the pair factor is the tensor product with the dual, with the induced monodromy. Weak matching suffices outside the finite set, and high twists kill invariants for the tensor products at the other exceptional places.

All finite local automorphic pair poles have $\Re s<1$, since a tensor of tempered parameters is tempered and the two real shifts add to a number in $(-1,1)$. This holds also for the dual pair. Thus the right side of the divided equation is regular and nonvanishing for $\Re s\le0$. In that closed half-plane the two factors on the left must have the same poles with the same orders. We make no separation at $1/2$ for pairs.

First take the self-pair. If $N\ne0$, then $N$ itself is a nonzero inertia-fixed vector in $\operatorname{End}(V)$ killed by the monodromy $[N,\cdot]$, with Frobenius eigenvalue $Q^{-1}$. This gives a pole at $-1$, impossible for the Artin factor. Thus $N=0$. In the semisimple Weil decomposition write each irreducible as a unitary irreducible times a real power of the norm. The list is invariant under reversing the real shifts with the unitary parts unchanged, by invariance of the unitary local representation under Hermitian duality and uniqueness of Langlands data. A pair of shifts $t,-t$ with $t>0$ on the same unitary part would contribute $|\cdot|^{2t}$ to the endomorphisms, giving a pole at $-2t$. Hence every shift is zero.

Now for any such pair put $V,V'$ for the two local Weil representations. All four representations in the following comparison have bounded image. The factors have all poles on $\Re s=0$ and hence agree by the polynomial normalization. Comparing degrees and pole orders at zero gives respectively

$$
\begin{aligned}
\dim\operatorname{Hom}_I(V',V)&=\dim\operatorname{Hom}_I(\sigma'_v,\sigma_v),\\
\dim\operatorname{Hom}_{W_{K_v}}(V',V)&=\dim\operatorname{Hom}_{W_{K_v}}(\sigma'_v,\sigma_v).
\end{aligned}
$$

For $R_\chi$ at $v_i$, the second identity for the self-pair gives endomorphism dimension one, hence irreducibility and supercuspidality. For two labels the same identity gives a nonzero intertwiner, hence the same local base. This proves the properties used below even without the precise parameter identification by cyclic lifting.

At any fixed $v\ne p$ the inertia representations of the $R_\chi$ are identical up to isomorphism by Section 3. By the first identity their automorphic counterparts also have identical inertia restrictions. Indeed the two self inner products and the mixed inner product of their inertia characters are equal on a common finite quotient of inertia, so the squared norm of their difference is zero. Consequently there is a common open inertia kernel, normal in the Weil group. These comparisons apply to the set of all realized matches, without assuming that every label is realized. If that set is empty there is no level constraint from it.

### Discrete transfer and its image

Apply **A** to $R_\chi$ to obtain $\pi_\chi$. Mœglin–Waldspurger (as recalled in Badulescu, §4.5, p. 25) give the discrete representation $U(\pi_\chi,5)$ of $\mathrm{GL}_{25}(\mathbb A_K)$, the Speh quotient with shifts $2,1,0,-1,-2$. Here and below we take the discrete spectrum modulo center with a unitary central character. The five shifts sum to zero and $\omega_{\pi_\chi}=\det R_\chi$ by weak matching. Thus the central character of the quotient is $\omega_{\pi_\chi}^5=1$. More generally the local component of $U(\pi,d)$ is the Langlands quotient for the induction of $d$ copies of the base with shifts $(d-1)/2,(d-3)/2,\ldots,(1-d)/2$. To see the ordering even for a nontempered cuspidal base, expand its generic unitary local factor in tempered blocks with real shifts in $(-1/2,1/2)$. After ordering within each copy, successive copies are in Langlands order because the spacing is one. The global residual construction uses the irreducible **quotient** at every place in this descending order.

We use Badulescu's global Jacquet–Langlands theorem for the **discrete spectrum** (Theorem 5.1(a), p. 27, with the conventions on p. 23). All references to Badulescu follow arXiv:0704.2920v1. For a central division algebra of degree $d_D$ over a number field, split at all archimedean places, the map from the discrete spectrum of $\mathrm{GL}_m(D)$ to that of $\mathrm{GL}_{m d_D}$ is injective. It agrees at every split place and its image consists of the discrete representations compatible at every nonsplit place with the local division index. There the inner factor is the unsigned nonzero extended local transfer $|\mathrm{LJ}|_v$ of the split factor (Proposition 3.8(c), pp. 20–21). Agreement at almost all places implies equality of central characters by multiplicity one for Hecke characters. We use both the image assertion and the direction from inner to split. Here $m=1$, $d_D=25$, the only infinite completion is complex and the only nonsplit places are $v_1,v_2$, each of local index 25 and inner matrix size one. The length in $U(\pi,5)$ concerns the split discrete classification.

Fix either $v_i$. Write $\nu=|\det|_{v_i}$ and consider the normalized induction

$$
\nu^2\rho_i\times\nu\rho_i\times\rho_i\times\nu^{-1}\rho_i\times\nu^{-2}\rho_i
\quad\text{on }\mathrm{GL}_{25}(K_{v_i}).
$$

Its irreducible quotient $Q_i=U(\rho_i,5)$ is the local Speh factor. Its irreducible subrepresentation $\Delta_i=\mathrm{St}(\rho_i,5)$ is the generalized Steinberg, square integrable modulo the center. Here $\rho_i$ is a **supercuspidal of degree five**, so this is one segment of length five. In Badulescu's notation (§§2.2 and 2.8), $Q_i=u(\rho_i,5)$ uses the descending shifts above, whereas $\Delta_i=Z^u(\rho_i,5)$ is also the quotient in the opposite order.

Write $p_0$ for the degree of a unitary supercuspidal $\rho$, $\ell$ for its segment length, $k$ for the Speh length and $d$ for the local division index. Subject to $d\mid p_0\ell k$, Proposition 3.6(a)–(c) (§3.2, pp. 18–19) gives the exact criterion

$$
\mathrm{LJ}\big(u(Z^u(\rho,\ell),k)\big)\ne0
\quad\Longleftrightarrow\quad
d\mid p_0\ell\ \text{ or }\ d\mid p_0 k .
$$

In part (b) the transposed segment $\tau$ is $Z^u(\rho,k)$, of degree $kp_0$. The repeated $\ell$ in the definition of $\tau$ on p. 18 is a misprint, as follows from Proposition 2.9 and the proof of (b) on p. 19. Here $(p_0,\ell,k,d)=(5,1,5,25)$, so only (b) applies. The least $s>0$ with $25\mid5s$ is 5, also the local length divisor of §3.5. It is odd, so the sign in (b) is $+1$. With $C$ the classical local discrete-series correspondence and $\Delta_i'=C(\Delta_i)$ we get

$$
\mathrm{LJ}(Q_i)=\big|i'\big(\bar u(\Delta_i',1)\big)\big|=\Delta_i'.
$$

Indeed $\bar u(\Delta_i',1)=\Delta_i'$ and the unsigned Aubert involution on $D_{v_i}^{\times}$ is the identity since there are no proper parabolics.

This also checks compatibility by characters. In §2.7 the test is that the character is **not identically zero** on the matching regular semisimple set. Matching means equality of characteristic polynomials with a regular element on the inner side, using the reduced polynomial there. Every irreducible factor must have degree divisible by 25, so here the polynomial is irreducible of degree 25. Conversely every degree-25 field extension splits the local algebra by multiplication of its invariant by 25, hence embeds. This works for both signs of the invariant. By Theorems 2.2 and 2.7(a) the matching character sign is $(-1)^{25-1}=1$ for both $\Delta_i$ and $Q_i$ against $\Delta_i'$. The character of $\Delta_i'$ is nonzero on some regular elements. The representation is finite dimensional by smoothness and compactness modulo center, so its character is its dimension in a neighborhood of 1, and regular elements are dense.

As a check independent of the misprint, Proposition 2.9 interchanges $Q_i$ and $\Delta_i$ under unsigned duality. By Theorem 2.7(d) their transfers thus agree up to sign, giving the same unsigned factor. One can also read this off modulo proper inductions. The Aubert sum reduces to its identity term there up to sign, and the extended transfer kills every proper induction since no proper Levi has all block sizes divisible by 25. This applies classical discrete-series transfer only to $\Delta_i$. The split quotient $Q_i$ need not be square integrable for the extended transfer.

Both local image conditions now hold for $U(\pi_\chi,5)$. Equivalently, the least common multiple in Proposition 5.5(a) is $\operatorname{lcm}(5,5)=5$, which divides the global length. Theorem 5.1(a) gives a unique preimage $\Pi_\chi$ of $U(\pi_\chi,5)$ on $D^\times(\mathbb A_K)$. It has trivial central character, fixed local factors $\Delta_i'$ at the division places and the full prescribed split factors elsewhere.

### Split factors and a level independent of the label

We recall the local factorization used at the split places. For a tempered base induced from unitary supercuspidals at a finite place, its length-five quotient is the normalized product of the corresponding length-five quotients of those supercuspidals (Badulescu, §3.5, p. 22, with zero real shifts in the base and all segments of length one). The analogous assertion holds for unitary characters at a complex place. This is the local Speh description in the unitary classification of general linear groups (Bernstein, Zelevinsky and Tadić at finite places, Vogan at complex places). Here one uses both the irreducibility of the unitary product and its Langlands data, the multiset union of the data of the factors. In particular repeated inducing characters are allowed. Merely reordering the shifted characters in a reducible standard module would not justify the factorization. For a single unitary character $\nu$ the size-five quotient is $\nu\circ\det$.

At infinity the local factor is therefore normalized induction of five trivial representations on blocks of size five. One can also see sphericity directly. The base at the complex place has five trivial characters, so the full normalized Borel induction has real exponents $2,1,0,-1,-2$, each repeated five times in decreasing blocks. Its Langlands quotient is the spherical quotient for this dominant parameter, with a one-dimensional $\mathrm U(25)$-fixed space. At $p$ put $\gamma_j=(\eta\chi)_j$ using the fixed ordering. The local factor is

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

At each remaining fixed split bad place the common normal inertia kernel gives only finitely many irreducible inertia types. In an irreducible Weil summand they form a Frobenius orbit. A type extends to its stabilizer by an intertwiner for the generating Frobenius power. By Clifford theory the irreducibles over that type differ by characters of the cyclic quotient by inertia. Indeed the multiplicity space after removing the extension is an irreducible representation of the infinite cyclic group, hence a line. Such twists extend to unramified twists on the full Weil group by taking roots. They can be taken unitary since Frobenius is semisimple with eigenvalues of modulus one and inertia has finite image. Local Langlands with $N=0$ gives only finitely many lists of unitary supercuspidal factors up to separate unramified twists. These twists pass to the length-five blocks as determinant twists and are trivial on compact subgroups. For a fixed list the compact model restricted to the maximal compact is consequently unchanged, by Iwasawa decomposition. Smoothness gives a nonzero vector fixed by some principal subgroup for each list. Taking the largest of finitely many depths gives a common level.

The two division factors are fixed and admit nonzero invariants under sufficiently deep principal units of the respective maximal orders. Thus the necessary local types can be bounded before assuming **A**. Choose a product level away from $p$ once and for all, contained in the standard maximal compacts at split places and maximal outside the fixed finite set of bad places. No exceptions to weak matching need to be added. For each $\chi$ choose one line of vectors fixed by the level at each finite place away from $p$, including the two division places, using the spherical line at every good place. Section 9 permits a common refinement before fixing the exclusions and tests.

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

Use **A** and Section 4. In the compact model at $p$ the inducing character on the compact parabolic is trivial on its intersection with $K_p(r)$ since each block determinant there lies in $1+7^r\mathcal O_{K,p}$. Normality of $K_p(r)$ in the maximal compact gives one dimension per flag coset after reduction. Write $d_1$ for the flag index over the residue field. The dimension of the level-$r$ fixed space for a label at $r\ge2$ is

$$
d_r=\left[\mathrm{GL}_{25}(\mathcal O_{K,p}/7^r)
            \mathbin{:}P_{(5,5,5,5,5)}(\mathcal O_{K,p}/7^r)\right]
     =d_1 q^{250(r-1)}.
$$

Every reduction step adds $\binom52=10$ lower off-diagonal blocks of 25 free entries. The trivial action of the center gives the same count projectively. On the other hand $K_p(r-1)$ meets the Levi in a diagonal matrix with a single entry $1+7^{r-1}u$ in a block with nonzero last-layer coefficient, all other entries 1. Choose the residue of $u$ with nonzero imaginary part, so its block character is nontrivial. For any compact argument $k$ of a right $K_p(r-1)$-fixed section, left multiplication by this unit preserves its value by normality and multiplies it by a nontrivial scalar by equivariance. The section vanishes. Only one nontrivial coordinate is needed, so the zero coefficient in Section 3 causes no loss.

### Restriction of the whole sum

For each $\chi\in\mathcal C_r$ take the entire $d_r$-dimensional local space, the chosen lines away from $p$ and the spherical line at infinity in an automorphic realization of $\Pi_\chi$. Denote the sum by $\widetilde W_r$. We prove a common inner product formula for all of it. Use inner products linear in the first argument and measures on components inherited from $Y_r$.

A component character $\xi\in\widehat{\mathcal D_r}$ is a Hecke character of order dividing 25. Nonzero pairing of the summands for $\chi$ and $\chi'$ after multiplying the first by $\xi\circ\operatorname{Nrd}$ requires equivalence of the corresponding twisted and untwisted representations. At almost all split places their Satake multisets then agree. The five entries of modulus one in Section 4 are intrinsic, since the base roots and $\xi$ have modulus one. Chebotarev and semisimplicity give

$$
R_{\chi'}\simeq R_\chi\otimes\xi .
$$

Mackey's intertwining formula compares the inducing characters on $G_E\cap gG_Eg^{-1}$ for a double coset representative $g$. For $g\notin G_E$ take a decomposition group at $p$. Since $L/K$ splits there it lies in $G_L$, hence in this intersection. The two cosets give different embeddings of $E$ and hence different coordinates above $p$, since the decomposition group acts trivially on the embeddings. The identifications of these completions with $K_p$ are over $K_p$, so there is no extra conjugation of their residue fields. Equality on inertia would equate distinct last-layer characters. Here $\xi$ is trivial on local units at $p$ and $\eta$ is trivial above $p$.

For the identity coset the condition is $\chi'/\chi=\xi\circ N_{E/K}$. The orders divide a power of 7 and 25 respectively, so both sides are trivial. Thus $\chi'=\chi$ and $\xi$ cuts out a cyclic subextension of $E/K$. This subextension is trivial since $E/K$ is nonnormal of prime degree. No nonidentity component twist contributes. The fixed ordering at $p$ yields one summand per extension of the chosen layer character. The permutation action on the five lines of an induction does not identify different labels.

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

Indeed the complexified real Lie algebra has two simple factors after removing the center. On a spherical principal series both Harish-Chandra parameters have entries $t_j$, since $|z|_{\mathbf C}^{t}=z^t\bar z^t$ in local logarithms. The quadratic central element of either factor in the trace normalization acts by $\sum t_j^2-\sum\rho_{n,j}^2$. Thus the negative sum on spherical vectors is $2(\|\rho_n\|^2-\sum_j t_j^2)$, twice the single-factor normalization of Section 2. The invariant metric changes this by a positive scalar. Equivalently in real logarithmic coordinates on positive diagonal matrices the restricted roots have multiplicity two, the half sum is $2\rho_n$ and the parameter is $2t$. Spherical Plancherel on the symmetric space has imaginary trace-zero parameters with the origin in its support. It gives the indicated denominator by evaluating at zero. The trivial representation has $t=\rho_n$ and eigenvalue zero. All sums of squares here are algebraic squares. The central character on the degree-25 group is trivial, so no central direction remains. In particular $\omega_\pi^d=1$ for any transfer $U(\pi,d)$ below, whence $\omega_{\pi,\infty}=1$ by connectedness.

In $\Pi_\chi$ the five shifts occur five times each and $\sum t_j^2=5(4+1+0+1+4)=50$. Thus the whole $W_r$ has eigenvalue $\lambda_*$. To bound **every** positive eigenvalue on a component, extend an eigenfunction by zero from that open and closed component. This preserves its eigenvalue and orthogonality to all componentwise constants. The automorphic projections commute with the Casimir. Compactness modulo center gives purely discrete spectrum on the inner form. Discrete Jacquet–Langlands and Mœglin–Waldspurger exhaust the transfers by $U(\pi,d)$ with $d\mid25$, $\pi$ unitary cuspidal of degree $25/d$ and $\omega_\pi^d=1$. Only split discrete representations in the transfer image enter this comparison.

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

At a good $v$, the determinant class of the coset defining $T_v$ is fixed. All terms translate a given component support in the same way, with inverse translation for the adjoint. Hence $A_v$ preserves functions supported on each component. It preserves the constants there as well, since coset sums preserve componentwise constants. Extension by zero intertwines $A_v$ with its action on $Y_r$. With maximal compact of Haar volume 1, the adjoint of the coset sum is the sum over the inverse double coset, since the group is unimodular. The spherical Hecke algebra is commutative and closed under adjoints. The $A_v$ are positive self-adjoint, commute with one another and with the Laplacian, and act by scalars on each of our restricted summands.

By normalized Satake, on a spherical eigenline $a_v$ is the squared absolute Satake trace divided by $b_v^2$. In the right action the first minuscule coset sum has eigenvalue $Q_v^{(25-1)/2}$ times that trace. A shift by $j$ multiplies each base root by $Q_v^{-j}$, and the shifts form a symmetric list. At length five the shifts contribute the factor $b_v$ to the trace, so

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

At a good degree-one place $v$ of Theorem 2 choose a uniformizer $\varpi_v$. It remains a uniformizer at every $w\mid v$ since $e_w=1$. Put $z_w=(\eta\chi)_w(\varpi_v)$, independent of the choice by unramifiedness. The cycles of geometric Frobenius on the inducing lines have lengths $f_w$. Its $f_w$-th power on a line in the cycle is upstairs geometric Frobenius, with value $z_w$. Thus that cycle contributes $1-z_w T^{f_w}$ to $\det(1-T R_\chi(\operatorname{Frob}_v))$. Only fixed lines contribute to the trace. On the other hand inclusion of a base idele supported at $v$ gives $\prod_{w\mid v}z_w=\epsilon(v)$ by Section 3, with **one** factor per cycle. Equivalently the determinant is the product of these values times the permutation sign. Sections 4 and 5 give the asserted formula for $a_v$.

Fix the finite set of places used by a polynomial, taking just one orientation above each rational prime. Each such rational prime splits in $K$, so $v\ne cv$. Include all $w\mid v$ with exponent zero where necessary. Write $M=|H_1|$. For a monomial $z^n$ let $x$ be the idele with coordinate $\varpi_v^{n_w}$ at $w\mid v$ and 1 elsewhere. If $\chi_0\in\mathcal C_r$, then the uniform average is

$$
\frac1{|\mathcal C_r|}\sum_{\chi\in\mathcal C_r} z(\chi)^n
=(\eta\chi_0)(x)\frac1{|B_{r-1}|}\sum_{\chi'\in B_{r-1}}\chi'(x).
$$

By character orthogonality the group average is 1 if every character of $B_{r-1}$ kills $x$, and 0 otherwise. In the former case the class of $x$ in $H_{r-1}$ has order prime to 7. Indeed the full dual of the Sylow 7-subgroup separates its elements and extends trivially on the prime-to-7 part. The cyclic subgroup generated by this class therefore injects into $H_1$, since the successive kernels down to $H_1$ are 7-groups. Its order divides $M$ even if $7\mid M$. Thus $x^M$ dies in the **full quotient at level $r-1$**. We have used the implication from survival to this relation. The reverse implication would in general lose information when $7\mid M$.

Write $x^M=\gamma x_\infty x_F x_K u$ in the defining relation of $H_{r-1}$, with $\gamma\in E^\times$ and $u\in U(r-1)$. Applying $J$ kills the subfield factors. The resulting finite idele identity is $J(x^M)=J(\gamma)J(u)$ with $J(u)\in U(r-1)$. The specific generator $a=J(\gamma)$ has $|\sigma(a)|=1$ at every embedding and the same finite valuations as $J(x^M)$. Since $x$ is 1 above 7, we also have $a\equiv1\bmod 7^{r-1}$ there. In fact $J(x^M)$ is 1 in each of the five coordinates, since the norm at $p$ depends only on those coordinates. For $w\mid v$ use additive valuations taking value 1 on a uniformizer. The norm to $K_v$ weights these valuations by $f_w$, since the ideal norm of $w$ is $v^{f_w}$. Embedding back multiplies the resulting valuation by $e_w=1$. Hence

$$
\operatorname{ord}_w(a)=M(5n_w-S_v),\qquad S_v=\sum_{w\mid v} f_w n_w .
$$

Here $c(x)$ is 1 throughout the chosen fiber, since we omitted the other place over the rational prime. The valuations at $cw$ are the negatives, with no overlap. All others vanish. The denominator ideal $\mathfrak b$ of $a$ in reduced form therefore satisfies

$$
N\mathfrak b=\prod_v Q_v^{M\sum_{w\mid v} f_w |5 n_w-S_v|}
 \ \le\ \left(\prod_v Q_v^{\sum_{w\mid v} f_w|n_w|}\right)^{10M}
 =\exp(10M H(n)).
$$

Indeed $Nw=N(cw)=Q_v^{f_w}$, and the two negative parts for opposite valuations sum to one absolute value. For the inequality use $|S_v|\le\sum f_w|n_w|$ and $\sum f_w=5$. The weighted sum in the norm and the unweighted exponent in the torus product come from different maps.

If $a\ne1$, the ideal $(a-1)\mathfrak b$ is nonzero and integral since $\operatorname{ord}_w(a-1)\ge\min(0,\operatorname{ord}_w(a))$ everywhere finite. At each of the five primes over 7 its valuation is at least $r-1$ and the residue degree over $\mathbf Q$ is two. Thus $(7)^{r-1}$ divides the ideal. Taking norms and using $|\sigma(a)-1|\le2$ at all ten embeddings gives

$$
7^{10(r-1)}
 \le |N_{E/\mathbf Q}(a-1)|\,N\mathfrak b
 \le 2^{10}\exp(10M H(n)).
$$

This is impossible whenever

$$
\log 2+M H(n)<(r-1)\log 7,
$$

in particular for every $H(n)\le R=\kappa r$ once $r(\log 7-M\kappa)>\log 14$. This threshold is independent of the number of places and the exponents. Hence $a=1$ for any surviving monomial in this range. The equations $5n_w=S_v$ force $n$ constant above each $v$.

### From labels to operator traces

Conversely constant exponents $n_w=n_v$ above each $v$ give base ideles. Their monomials have value $\prod_v\epsilon(v)^{n_v}$. This also covers a fiber with just one place, where the torus is a point. These are exactly the characters constant on the product of the translated tori, since on each fiber one may multiply any two coordinates by inverse phases. Every other monomial integrates to zero by translation. This proves the exact law by linearity.

The one-orientation condition is essential. At a rational prime split completely in $L$, suppose we used both $v$ and $cv$ and took the rational prime as uniformizer. Then $z_w z_{cw}$ would be constant across labels. The two local uniformizers together come from $\mathbb A_F^\times$, which every $\chi$ kills. The resulting fixed phase is nonzero, whereas the integral on two independent translated tori would be zero. This obstruction can affect the operators themselves. Choose the prime split completely also in the normal closure over $\mathbf Q$ of the class field cut out by $\eta$. Then $z_{cw}=z_w^{-1}$ and $a_{cv}=a_v$. At this fixed prime the second moment below gives 45 for their product at large $r$, while independence would give 25.

The degree-one condition also has content. Take a good rational prime inert in $K$ and split completely in the normal closure of $F/\mathbf Q$, possible by Chebotarev in $S_5\times C_2$. The single $v$ of $K$ has degree two and splits into five places in $E$. At each, the rational uniformizer alone comes from the corresponding local factor of $\mathbb A_F^\times$. Each $z_w$ is therefore constant on labels, whereas it has zero mean on the translated torus.

For the operator trace use the same average, since Section 5 gives orthogonal summands of the same dimension $d_r$ on each component. We count labels with multiplicity even when their joint eigenvalues coincide. Each occurrence of $a_v$ expands as the sum of $z_w\bar z_{w'}$ over ordered pairs of degree-one factors. Distinct indices have height $2\log Q_v$ and nonconstant exponents, and equal indices contribute 1. This proves the first moment and, by subadditivity of height, the sufficient condition $2\sum_v h_v\log Q_v\le R$ for joint moments of nonnegative integer powers.

For example, write $\tau_r$ for normalized trace on $W_r$. At completely split places $u,v$ in the same oriented list with $4\max(\log Q_u,\log Q_v)\le R$ we have

$$
\tau_r(A_v)=5,\qquad
\tau_r((A_v-5I)(A_u-5I))=20\,\mathbf 1_{\{u=v\}}.
$$

For distinct places the moments factor. At one place the surviving terms in the fourth power of the absolute sum have the same two positive and two negative indices as multisets, since the exponent sum is zero. There are $5+2\cdot5\cdot4=45$ such terms.

### The gap for ratio frequencies

There is also a useful group formulation. At the completely split places, write the four ratios per place as $\exp(2\pi i y_{vi})$. The label distribution is uniform on a translate of a finite subgroup $G\subset(\mathbf R/\mathbf Z)^{4s}$, the image of $B_{r-1}$ under the ratio evaluations. After choosing $\chi_0$, each point of this translate is sampled exactly $|B_{r-1}|/|G|$ times, the size of the kernel of the evaluation homomorphism. The fixed phase $\eta\chi_0$ affects the translate alone. Its underlying subgroup has annihilator $\Lambda\subseteq\mathbf Z^{4s}$ satisfying

$$
0\ne k\in\Lambda\quad\Longrightarrow\quad
 \sum_{v,i}2\log Q_v\,|k_{vi}|>R. \tag{1}
$$

In fact the associated quintuple of exponents is $(k_{v1},\ldots,k_{v4},-\sum_i k_{vi})$. Its height is at most the displayed weighted sum. If $k\in\Lambda$, the monomial is constant and nonzero on the label translate, equivalently its varying part is 1 for **every** $\chi'\in B_{r-1}$. At height at most $R$ it must therefore have constant exponents in each fiber by the preceding argument. Constant entries together with sum zero force all entries zero. The ratios have independent uniform circle coordinates in the Haar model. Indeed for any prescribed ratios $u_1,\ldots,u_4$, solve $z_5^5=\epsilon(v)/\prod_{i=1}^4 u_i$ and put $z_i=u_i z_5$. The ratio map is thus surjective with finite fibers and pushes translated Haar probability to Haar probability.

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

Let $F=\prod_j f_{\delta_j}$ in separate variables, $a_k=\widehat F(k)\ge0$, $T=\sum_{k\in\Lambda}a_k$ and $a_0=\prod_j(8\delta_j/\pi^2)$. All Fourier sums below, including second derivatives, converge absolutely for each finite $m$, by the fourth-power decay in every coordinate. No convergence estimate uniform in $m$ will be needed. Average over the **untranslated** subgroup first. With frequencies $e^{2\pi i k\cdot t}$, character orthogonality and the pointwise inequality give for each $j$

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

The estimate on $T$ uses positivity on $G$ before translation. Only then do we insert phases, each of modulus one. This proof uses the entire annihilator through (1). The infinite Fourier series is handled by absolute convergence, while the exact polynomial law in Section 6 has a height cutoff.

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

In every monomial of an operator moment, positive and negative indices are paired among the degree-one factors at the same $v$. Thus $S_v=\sum_{w\mid v} f_w n_w=0$ for each $v$. The same identity holds for every ratio frequency by the choice of the fifth exponent at completely split places. In both cases the argument starts with a surviving monomial, so the full relation at $r-1$ is available regardless of height. Returning to the **equality** for the denominator in Section 6, we now have

$$
N\mathfrak b=\prod_v Q_v^{5M\sum_{w\mid v}f_w|n_w|}
            =\exp(5M H(n)).
$$

If $H(n)\le 2R$ then $5M H(n)\le 10M R$, so the same strict norm contradiction holds for all sufficiently large $r$. For $\prod_v a_v^{h_v}$ it is enough that $2\sum_v h_v\log Q_v\le2R$. For ratios the right side of (1) can be replaced by $2R$, since the height of the associated monomial is at most the weighted frequency sum. Applying the translated-box lemma with gap parameter $2R$ and the same weights $2\log Q_v$ allows $P\le2R$. The limit $P/r\to\beta/30$ now gives $0<\beta<60\kappa$ with the same windows and dimension bounds. This proves the refinement and completes Theorem 2.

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

The logarithm is real by the expansion, and the higher prime powers contribute a bounded amount since the matched roots have modulus one. By Chebotarev and finite-group character orthogonality the ratio to $\log(1/(s-1))$ tends to $\dim\operatorname{End}_{G_K}(\sigma)$. The Rankin–Selberg simple pole theorem for a unitary cuspidal representation bounds this limit by one. Removing local factors cannot increase the pole order, since their reciprocals are holomorphic at 1. A finite-image complex representation is semisimple, so this forces irreducibility. When irreducibility is assumed, the recognition argument may omit this pole calculation.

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

The restriction proof needs a change. The distinct ordered last-layer characters still exclude all nonidentity Mackey cosets. Indeed each nonidentity cyclic permutation moves the ordered tuple, so at most one inducing character in a Galois orbit belongs to the prescribed sample. In the identity coset the labels must agree by the same coprimality argument, but $\xi$ may now be a nontrivial character of $\operatorname{Gal}(E'/K)$. In that case $\xi(\operatorname{Nrd}t)\ne1$, since the Frobenius of the inert place generates this cyclic group of order five. For vectors $f,g$ of the same label, simultaneous right translation by $t$ preserves the inner product and the two eigenline scalars cancel. Thus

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

The full lists differ. Include $E'$ among the quintic alternatives of Section 8. A witness splitting in $L$ but failing to split completely in the cyclic extension $E'/K$ is inert there. Every cyclic label has $a_v=0$, since Frobenius fixes no line. The prescribed family has first moment 5 there for large $r$ and realizes the near-25 tests simultaneously. The cyclic construction therefore supplies the numerical exponents while **A** realizes the particular parameters with nonsolvable projective image. The cyclic base change in Section 4 identifies local factors of an existing automorphic representation. It supplies no global construction of that representation from $E$.

### Classical references and scope

The conditional declarations and the precise uses of their projections are in Section 2. The other inputs are classical. We list them by the steps where they enter.

* Sections 3, 5 and 8 use local and global class field theory, Grunwald–Wang, the Brauer invariant and reduced norm theorems, strong approximation, Mackey's formula, Jordan's theorem on finite linear groups, local finiteness, Hermite–Minkowski and Chebotarev.
* In Section 4 the standard-factor comparison uses Godement and Jacquet, *Zeta Functions of Simple Algebras*, and the Artin functional equation via Brauer induction. Arthur and Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*, Chapter III, supply prime cyclic base change in Section 4 and cyclic automorphic induction in Section 9. We use the local Langlands correspondence for general linear groups (Harris–Taylor and Henniart at finite places in characteristic zero), with its standard-factor, pair-factor, twist and cyclic restriction compatibilities. The comparison by pairs uses the completed Rankin–Selberg functional equation for two cuspidal representations (Jacquet, Piatetski-Shapiro and Shalika), including for the self-pair.
* The cuspidal arguments use rapid decay, the restricted tensor product decomposition and global genericity by the Whittaker expansion. To include even matches without an initial irreducibility assumption in Section 8 we use the Rankin–Selberg pole theorem for a cuspidal representation paired with its dual, as in the work of Jacquet–Shalika. Local bounds and products use Bernstein–Zelevinsky theory, Bernstein's irreducibility theorem for unitary induction over nonarchimedean fields, Tadić's *Classification of unitary representations in irreducible representations of general linear group (non-Archimedean case)* and Vogan's *The unitary dual of GL(n) over an Archimedean field*.
* Mœglin and Waldspurger, *Le spectre résiduel de $\mathrm{GL}(n)$*, give the discrete classification on the split group. Badulescu, *Global Jacquet–Langlands correspondence, multiplicity one and classification of automorphic representations*, with appendix by Grbac, supplies the inner-form theorem in the archimedean split case. We use [arXiv:0704.2920v1](https://arxiv.org/abs/0704.2920v1), §§2.3 and 2.6–2.9, Proposition 3.6, Proposition 3.8(c), §§3.5 and 4.5, Theorem 5.1(a) and Proposition 5.5(a).
* The spectral calculations in Sections 2 and 5 use Harish-Chandra's infinitesimal character and spherical Plancherel theorems and the normalized Satake isomorphism.

The level-aspect multiplicity questions of Sarnak–Xue, limit multiplicity as in Finis–Lapid–Müller and family equidistribution as in Shin–Templier have different quantifiers. Here $\dim W_r/\operatorname{vol}(X_r)\to0$. Our exact averages and dimension estimates concern this prescribed subspace. We make no claim of optimality for the range of primes or of a description of the complementary spectrum.

## 10. Scope of the Lean component

[QuinticSpectrum.lean](QuinticSpectrum.lean) imports only `Std`. It proves finite algebra and inequalities used in Sections 3, 6 and 7. Its statements use lists, integer frequencies, natural-number norms, explicit scalar laws for sums and ordered commutative ring interfaces for bounds. [QuinticRay.lean](QuinticRay.lean) imports `QuinticSpectrum` and extends it in the namespace `QuinticSpectrum.Ray`. Run `lake build QuinticRay` to check both files with Lean 4.34.1. Neither imports the conditional declarations of Section 2.

### Specialization and arithmetic inputs

In `LastLayer` a residue is represented additively as a pair in `Fin 7 × Fin 7`, with conjugation negating the imaginary coordinate. The code takes differences from the first imaginary coordinate. Its section and the two kernel implications supplied by Section 3 parametrize the image by four digits. The zero-based coefficients $i-2$ agree with $(-2,-1,0,1,2)$ in Section 3. The code proves descent and distinctness for the linear forms before applying $\psi_7$.

For the remaining constructions set `d` to 5, `p` to the rational prime 7, `level` to $r-1$ and `M` to $|H_1|$. Each row records $Q_v$ and the ordered list of $(f_w,n_w)$ over $v$. Use one row per oriented place, including zero exponents in its fiber. `Valid` requires positive norms and degrees with each degree sum equal to $d$. `Diagonal` means constant exponents within each row. The integer `height` equals $\exp H(n)$ and `Short` is exactly

$$
2^{2d}\operatorname{height}(n)^{2dM}<p^{2d\,\mathrm{level}} .
$$

Fix a cyclic decomposition of $H_{r-1}$. For a cyclic factor of order $u p^e$ with $p\nmid u$, use the least nonnegative representative of the coordinate of the class of $x$ and the powers of a primitive $p^e$-th root for `wave`. The prime-to-$p$ part embeds under projection to $H_1$, hence $u\mid M$. A diagonal tuple represents a base idele with zero class. These data supply `Axis`. In this specialization the norms $Q_v$ distinguish places on the chosen list, and each fiber uses a fixed ordering, so the idele coordinate is defined by the row data. One can set it to zero on lists outside the chosen encoding. For each axis the index $j$ runs from 0 to $p^e-1$, with value $\mathrm{wave}(j\,\mathrm{coord}(x))$, including the single index 0 if $e=0$. The Cartesian list `labels` enumerates the primary characters. The fixed coset representative and $\eta$ enter the coefficients. No injectivity of evaluation on the selected places is required.

`Realized` is an implication for an individual monomial. If $M$ kills its **full** cyclic coordinates, the application supplies `Principal` data. It concerns **all** encoded exponents in the chosen list, including large frequencies when applying `Boxes.Survives`. Section 6 supplies this implication via `Norms.Factors`. For $a\ne1$ the finite orders are those of $(a-1)\mathfrak b$ at the $d$ places above 7, all of residue degree two. The away factor is the remaining ideal norm and the $2d$ distances are $|\sigma(a-1)|$. Their product times `denominator` equals the absolute norm of the integral ideal, because the two embeddings over a complex place both appear. For $a=1$ use away factor zero, the level as each order and zero distances. The counts, norm identity, implications of vanishing for the valuations and individual congruence and triangle bounds are inputs.

### Finite ray models and transfer arithmetic

The following names are relative to `QuinticSpectrum.Ray`. Two elementary models illustrate different parts of the argument.

* In `RayDigits` each of $n$ coordinates belongs to $\mathbf F_7$. The lemma `survivesLayer_iff_zero` says that vanishing of every coordinate forces the zero vector. With an additional cyclic coordinate of order $M>0$, `rayPower_killed` then gives zero after multiplication by $M$. This is a product model. The argument for $H_{r-1}$ in Section 6 uses injection of a prime-to-7 subgroup into $H_1$ and assumes no splitting of the ray sequence.
* For $r\ge2$ and $|B_1|=7^b$, `allowed_coset_size` gives $|B_1|7^{4(r-2)}$ labels **if** there are $b+4(r-2)$ axes and each has primary exponent one. The actual cyclic factors can have larger exponents. The general product count is `label_count`, and Section 3 proves the order of the arithmetic sample by successive kernels and extension of characters.

The lemmas `cycle5_bijective` and `cycle5_orbit` check an explicit permutation of five indices. The lemma `rayRestrictions_pairwise` uses `LastLayer.distinct` for the five linear forms. Their interpretation on the inducing lines is given in Section 3. For Section 4, `speh_block_lt25` and `speh_proper_levi_has_non25_block` show that in a partition of $25$ into at least two positive blocks, each block is smaller than $25$ and some block has size not divisible by $25$. The lemma `speh_transfer_sign` evaluates $(-1)^{24}$. The local compatibility criterion, its application to the Speh quotient and the global transfer are written arguments.

For Section 6, `ray_factors_force_diagonal` uses `Valid`, `Short` and a supplied `Norms.Factors` witness in degree five at $7$. For a polynomial, `ray_cubature` requires validity and the strict cutoff term by term. For each term on which multiplication by $M$ kills all full cyclic coordinates, it also requires existence of the factor data described above. It deduces equality of the unnormalized sample sum and the sum of the formal constant term over the same labels. The construction of $J$, the principal relation and the number-field norm identity supplying these data remain in Section 6.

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

The scalar sums are unnormalized. In the complex application one divides by the number of labels. `constantTerm` keeps the diagonal coefficients after extraction of the fixed phases, with the Haar interpretation proved in Section 6. For `FirstMoment.trace_formula` the off-diagonal phases may be arbitrary. In this application the phase at $(w,w')$ is the ratio of the two fixed values for $\eta\chi_0$, so the diagonal phase is 1. The common strict cutoff uses $Q_v^2$ in place of `height`, and the proof checks the weight and diagonal condition for every ordered pair of fixed lines. For ratios, `splitRow` places the distinguished exponent $-\sum_i k_{vi}$ **first**, a reordering of the quintuple in Section 6. Use that same order in the coordinates.

### Analytic inputs to the box bounds

In `Boxes` use the real logarithm on positive integers and one channel of price $b_j/\delta_j$ for each frequency coordinate of width $\delta_j$. For a nonempty list $P=\sum_j b_j/\delta_j>0$. The hypothesis `Fits` is

$$
2d\log 2+2dM P\le2d\,\mathrm{level}\log p,
$$

which holds for $P\le\kappa r$ and large $r$. The code needs only the consequence $\sum_j b_j\delta_j k_j^2\ge P$ for each surviving nonzero mode. It derives this by combining the multiplicative gap with the sum of $(b_j/\delta_j)(\delta_j|k_j|-1)^2\ge0$, since the charge $\sum_j b_j|k_j|$ is at least $P$.

For `Boxes.Expansion` take finite truncations of the nonzero annihilator sum. For such a frequency `Survives.trivial` holds on the unshifted labels by the definition of the annihilator. The translation, including the box center, enters only the shifted sum. The coefficients $a_k$ are nonnegative and their translated real parts lie between $-a_k$ and $a_k$. The supplied moment bound for each truncation follows from the averaged differential inequality of Section 7 and nonnegativity of the omitted terms. Absolute convergence supplies the two `Approaches` hypotheses for the unshifted mass and translated error. The identity for the sum of the translated kernel over the labels and the zero coefficient $a_0$ come from Fourier analysis. Lean derives the translated bounds with constants $2/3$ and $4/3$. The lower count uses the kernel minorizing the open-box indicator. The upper count uses doubled widths and weight $h_0^{4s}$ on the original closed box.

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
