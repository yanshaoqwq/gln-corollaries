# Trace disagreement on $\mathrm{GL}_3$ and components of joint parameter groups

**Abstract.** Nahid Walji predicts that the Satake traces of two inequivalent unitary cuspidal representations of $\mathrm{GL}_3$ over a number field differ on a set of lower Dirichlet density at least $2/7$ if neither is induced from a character. We prove this under a common unitary parameter correspondence with specified compatibilities and a prime sum hypothesis. The exclusion covers **all** cubic extensions. We obtain a natural density, including for arbitrary unitary norm twists. In fact a real analytic class equation on a joint compact image holds, up to a set of primes of density zero, precisely on the components where it holds identically. We prove this by describing the possible limits of prime averages when norm characters cause oscillation. In rank three we identify the pairs giving $2/7$ and the next value $1/3$. All other pairs in the theorem give at least $10/27$. With only cyclic cubic induction excluded we give a conditional example with density $5/18$.

## 1. The question and the answer

Let $F$ be a number field. For a unitary cuspidal representation $\pi$ of $\mathrm{GL}_n(\mathbb A_F)$ and an unramified finite place $v$, write $q_v=Nv$ and use the multiset $\alpha_v(\pi)$ specified by

$$
 P_v(\pi,X)=\prod_{\alpha\in\alpha_v(\pi)}(1-\alpha X),
 \qquad L_v(s,\pi)=P_v(\pi,q_v^{-s})^{-1},
 \qquad a_v(\pi)=\sum_{\alpha\in\alpha_v(\pi)}\alpha .
$$

This uses normalized parabolic induction and $|\varpi_v|_v=q_v^{-1}$ for a uniformizer. We count prime ideals individually, even at equal norms. Let $X_0$ consist of the infinite places and the finite places ramified for either of two representations. Put

$$
 S=S(\pi_1,\pi_2)=\{v\notin X_0\mid a_v(\pi_1)\ne a_v(\pi_2)\}.
$$

Write $\Pi_F(x)=\#\{v\text{ finite}\mid q_v\le x\}$. For sets of finite places use the densities

$$
 d(S)=\lim_{x\to\infty}\frac{\#\{v\in S\mid q_v\le x\}}{\Pi_F(x)},
 \qquad
 \delta(S)=\lim_{s\downarrow1}
 \frac{\sum_{v\in S}q_v^{-s}}{\log(1/(s-1))}
$$

when they exist. Replacing the second limit by a lower limit defines $\underline\delta$.

**Cubic induction convention.** We say that $\pi$ is induced from a character over a cubic extension $K/F$ if a Hecke character $\chi$ of $K$ gives, outside a finite set of $v$,

$$
 P_v(\pi,X)=\prod_{w\mid v}(1-\chi_w(\varpi_w)X^{f(w/v)}),
 \qquad f(w/v)=[\kappa(w):\kappa(v)] .
 \tag{1}
$$

Here $\kappa$ denotes the residue field. This is equality of local polynomials place by place. A single equality after collecting Dirichlet coefficients by absolute norm would lose information. We allow nonnormal extensions and characters of infinite order. It suffices to test unitary characters, as proved in §4. For the comparison with induction at all places, §8.4 specifies the additional input for the project parameters and the conventions for interpreting them classically.

**Theorem 1.** Assume the hypotheses in [§2](#2-hypotheses), with their classical and conditional interpretations detailed in §§7–8. Let $\pi_1,\pi_2$ be inequivalent unitary cuspidal representations of $\mathrm{GL}_3(\mathbb A_F)$. Suppose neither satisfies (1) for any cubic field over $F$. Twist-equivalent pairs are allowed. For their parameters $\rho_1,\rho_2$ let $H$ be the closure of their joint image in $U(3)^2$, let $V_i$ denote its coordinates and put $\Delta=\operatorname{tr}V_1-\operatorname{tr}V_2$. With Haar probability $\mu_H$,

$$
 d(S)=\delta(S)=\mu_H\{\Delta\ne0\}
 =\frac{\#\{C\in H/H^\circ\mid \Delta|_C\not\equiv0\}}{[H:H^\circ]}
 \ \ge\ \frac27 .
 \tag{2}
$$

The same limit of counting fractions holds if we count $|a_v(\pi_1)-a_v(\pi_2)|>\epsilon(x)$ up to $x$ for any $\epsilon(x)\ge0$ tending to zero. Up to a set of natural density zero, $S$ is a union of Frobenius classes in a finite Galois extension of $F$.

The following alternatives refine (2). The projective images are those of $H$ in $PU(3)$ under the two coordinates modulo scalars. A projective kernel is the subgroup on which that coordinate acts by scalars.

1. Density $2/7$ occurs exactly when the projective kernels in $H$ agree, the common quotient is $\mathrm{PSL}_2(\mathbb F_7)$ and the two scalar actions on that kernel agree. After one common unitary Hecke twist the parameters then come from inequivalent representations of this same finite Galois quotient.
2. Density $1/3$ occurs exactly for a nontrivial quadratic Hecke twist of a representation with projective image $A_5$ or $\mathrm{PSL}_2(\mathbb F_7)$.
3. Otherwise the density is at least $10/27$. If either projective image is infinite, the density is at least $1/2$. If the ratio of the central characters has infinite order, the density is at least $2/3$.

Assuming the hypotheses over the fields used in §6, the first two values and the endpoint $10/27$ occur with the base field allowed to vary. If only cyclic cubic induction is excluded, the bound $2/7$ fails under the same hypotheses. See §6.

### The precise literature comparison

Nahid Walji asks about $S$ in [Question 1.1, p. 1](https://arxiv.org/pdf/1812.11232v3#page=1). The prediction for $\mathrm{GL}_3$ runs across [pp. 1–2](https://arxiv.org/pdf/1812.11232v3#page=2), with the words “a bound of 2/7 should hold [16]”. It concerns $\underline\delta$ and has no separate conjecture number. [Page 4, §2 and §2.1](https://arxiv.org/pdf/1812.11232v3#page=4) gives the density and Euler product conventions and explicitly uses character induction over a non-Galois cubic extension in a different criterion. This supports our reading of the unqualified induction exclusion. The distinction affects the answer.

[Walji's Theorems 1.2 and 1.4, p. 2](https://arxiv.org/pdf/1812.11232v3#page=2) use cuspidality of lifts. In particular the $2/5$ bound requires distinct adjoint lifts and automorphy and cuspidality of both adjoints and both products $\pi_1\boxtimes\pi_2$ and $\pi_1\boxtimes\widetilde\pi_2$. Twisting preserves the adjoint. For the distinct pair of Question 1.1, [Theorem 1.6(a), p. 3](https://arxiv.org/pdf/1812.11232v3#page=3) lists $1/28$ under weak automorphy of both adjoints, defined there by equality of incomplete $L$-functions with those of isobaric representations. The printed theorem omits the distinctness assumption from the introduction. Equal representations would give density zero.

Walji's [reference 16, p. 14](https://arxiv.org/pdf/1812.11232v3#page=14) is the paper of Kimball Martin and Nahid Walji. Their [definition of the disagreement fraction, p. 1](https://arxiv.org/pdf/1607.07586v2#page=1) and [Theorem 1.3, p. 2](https://arxiv.org/pdf/1607.07586v2#page=2) already give the sharp finite group bound $d_3^\natural=2/7$. It applies to arbitrary inequivalent irreducible primitive pairs on one finite group. It also gives $\delta_3^\natural(G)=2/7$ exactly when $G$ has a quotient isomorphic to $\mathrm{PSL}_2(\mathbb F_7)$. Their [§2.1, p. 5](https://arxiv.org/pdf/1607.07586v2#page=5) defines primitivity by systems of summands and [§3.2, p. 8](https://arxiv.org/pdf/1607.07586v2#page=8) factors out the intersection of the two kernels.

Their [Corollary 1.6(2), p. 4](https://arxiv.org/pdf/1607.07586v2#page=4) gives the primitive Artin implication from trace agreement on density greater than $5/7$. The subsequent automorphic suggestion concerns agreement of **whole local factors**. Trace equality alone is weaker even for unitary triples, as $\{1,1,-1\}$ and $\{1,i,-i\}$ show. In particular (2) rules out full local agreement on a set of density greater than $5/7$ for the inequivalent pairs of Theorem 1.

Our problem is to pass to general cuspidal representations with potentially infinite image, control exact equality in the presence of norm characters, and identify the small densities for an individual pair. Knowing the minimum on a given finite group leaves open which pairs attain it. We give the compact argument and the finite calculations needed for the refinement, using the classical list of primitive projective images recorded in their §5.1. The arithmetic assertions about general automorphic representations are conditional.

### Outline

The two parameters must be evaluated on a common element at each prime. For the resulting compact image, (3) below controls the character averages. Some of those averages can oscillate. Section 3 isolates the oscillation in a torus and shows that the mass of an analytic zero set is independent of the limiting phase. This gives the density before we impose any restriction on cubic induction.

Section 4 turns a permuted system of lines into a cubic field and a Hecke character. Section 5 then estimates the fraction of components on which the two primitive characters differ. The sharp finite bound enters only when both coordinates act by scalars on the identity component. Section 6 constructs examples. Sections 7–8 specify how to obtain the hypotheses from the classical conventions and conditional statements.

## 2. Hypotheses

We work with the usual unitary cuspidal spectrum and the classical realization and spherical conventions of §7. A Hecke character is a continuous character of $F^\times\backslash\mathbb A_F^\times$. Use the product absolute value, with the complex absolute value squared at a complex place. Write $G_F=\operatorname{Gal}(\overline{\mathbb Q}/F)$ after choosing an embedding of $F$ in $\overline{\mathbb Q}$. All fields, groups, places and representations are transported along this identification. The same choice realizes finite extensions inside $\overline{\mathbb Q}$.

**(A) Common group and correspondence.** There is one topological group $L_F$ with a continuous surjective homomorphism $p_F:L_F\to G_F$. For each finite extension $K/F$ use $L_K=p_F^{-1}(G_K)$ and the restriction of $p_F$. All representations of parameter groups here are finite dimensional over $\mathbb C$. Every continuous unitary representation of $L_F$ of finite image factors through $p_F$ and a finite continuous quotient of $G_F$. Over each such field including $F$, in every positive degree, assume a bijection of unitary cuspidal classes with equivalence classes of continuous irreducible unitary representations of the corresponding group $L_K$, called parameters.

For rank one this identifies the unitary Hecke characters multiplicatively with the continuous circle characters of the group. Twisting by such a character corresponds to tensoring parameters, and central character corresponds to determinant. Write $\nu_u$ for the character corresponding to $|\cdot|^{-iu}$, $u\in\mathbb R$. Then $\nu_{u+u'}=\nu_u\nu_{u'}$ and $\nu_u=1$ only for $u=0$, since the idèle norm maps onto $\mathbb R_{>0}$.

**(B) Common local elements.** For each finite $v$ choose a prime $\mathfrak P$ above it in $\overline{\mathbb Q}$ and $z_v\in L_F$ mapping to a geometric Frobenius $\sigma_v$ there. Its action on residues is inverse to $x\mapsto x^{q_v}$. We require the following compatibilities.

- For each cuspidal parameter $\rho$, the eigenvalue multiset of $\rho(z_v)$ is $\alpha_v(\pi)$ outside a finite set that may depend on $\rho$. In particular $\nu_u(z_v)=q_v^{iu}$ there.
- For $K/F$ and $y\in L_F$ put $s=p_F(y)$ and let $w$ be the prime below $s^{-1}\mathfrak P$ in $K$. At places unramified in the normal closure, if $f=f(w/v)$, then $y^{-1}z_v^f y\in L_K$. A rank one parameter of $K$ corresponding to $\chi$ takes the value $\chi_w(\varpi_w)$ there when $\chi_w$ is unramified.

We only need one coherent choice. The second clause involves the same local lift as the first and follows from the conjugation and reciprocity formulas in §8.2.

**(P) Prime sums.** For every unitary cusp $\pi$ over $F$ in every positive degree, assume

$$
 \sum_{\substack{q_v\le x\\ \pi_v\ \text{unramified}}}
       a_v(\pi)\log q_v
 =
 \begin{cases}
 x^{1+iu}/(1+iu)+o_\pi(x) & \pi=|\cdot|^{-iu}\text{ in degree one},\\
 o_\pi(x) & \text{otherwise}.
 \end{cases}
 \tag{3}
$$

Only fixed representations are tested. We allow omissions at finitely many places. The density calculation in §3 and the induction criterion in §4 use (A), (B) and (P). The refinement in §§5–6 uses the projective classification in §5.3. Section 5.2 also gives a separate reduction to the finite bound of Martin and Walji. Sections 7–8 show how the named conditional statements in `Challenge.lean` supply (A), (B) and (P) with the stated classical realization. The additional local interpretation in §7.4 is unnecessary for (1) and (2). In particular the assumed dictionary already contains a strong prime sum assertion. We draw no inference from weak functoriality or a zero location statement alone.

## 3. Analytic equations and ordinary prime counts

Write $\varphi:L_F\to\prod_{j=1}^m U(n_j)$ for the joint map of any finite family of continuous unitary representations, $H=\overline{\varphi(L_F)}$, $h_v=\varphi(z_v)$. The group $H$ is a compact Lie group by the closed subgroup theorem. Its components are the cosets of $T=H^\circ$, open and closed and finite in number. A class function is invariant under conjugation in $H$.

**Theorem 2.** Under (A), (B) and (P), let $f:H\to\mathbb C$ be a real analytic class function. Let $E$ be the union of components on which $f$ vanishes identically. Then, for every $\epsilon(x)\ge0$ tending to zero,

$$
 \begin{gathered}
 \frac{\#\{v\mid q_v\le x,\ h_v\notin E,\ |f(h_v)|\le\epsilon(x)\}}
      {\Pi_F(x)}\longrightarrow 0,\\
 d\{v\mid h_v\in E\}=\mu_H(E)=\mu_H\{f=0\}.
 \end{gathered}
 \tag{4}
$$

The component condition is a finite Galois condition. This applies to finitely many simultaneous analytic class equations by summing absolute squares.

### 3.1. The norm characters

Write $\chi_r=\operatorname{tr}r$ for a continuous irreducible unitary representation $r$ of $H$. Its pullback by $\varphi$ is irreducible by density. In (3) take the cusp corresponding to this pullback. At good places its trace is $\chi_r(h_v)$. In particular the trivial representation gives $\sum_{q_v\le x}\log q_v\sim x$. By partial summation $\Pi_F(x)\sim x/\log x$ and

$$
 \frac{1}{\Pi_F(x)}\sum_{q_v\le x}\chi_r(h_v)
 =
 \begin{cases}
 x^{iu}/(1+iu)+o(1) & r\circ\varphi=\nu_u,\\
 o(1) & \text{otherwise}.
 \end{cases}
 \tag{5}
$$

Indeed if $B(x)$ denotes the sum weighted by $\log q_v$, the unweighted sum is $B(x)/\log x+\int_2^x B(t)/(t\log^2 t)\,dt$. The integral is $O_r(x/\log^2 x)$ by splitting at $\sqrt x$. The first case of (5) requires degree one. Nonzero $u$ prevents convergence in that case.

Let $\Lambda$ be the group of continuous circle characters $\lambda$ of $H$ with $\lambda\circ\varphi=\nu_{u(\lambda)}$. The map $u:\Lambda\to\mathbb R$ is an injective homomorphism by (A) and density. We explain why $\Lambda$ has a finite integral basis. The abelian quotient of $H$ by the closure of its commutator subgroup is a compact abelian Lie group. Its identity component is a torus, since the exponential map of a connected abelian Lie group is onto and in the compact case has a discrete kernel of full rank. Characters on a torus are integer monomials, by lifting along the exponential. Restriction to that component has finite kernel on the character group, since the other quotient is finite. Consequently the character group is finitely generated, and its torsion-free subgroup $\Lambda$ is free of finite rank.

Choose a basis $\lambda_1,\ldots,\lambda_b$. Write $\mathbb T=\{z\in\mathbb C\mid |z|=1\}$ and set

$$
 p:H\to\mathbb T^b,\qquad p(h)=(\lambda_j(h))_j,
 \qquad a(t)=(e^{iu(\lambda_j)t})_j,\qquad N=\ker p.
$$

Both $p(H)$ and $\overline{a(\mathbb R)}$ are the full torus. Indeed no nonconstant monomial is trivial on the first by independence of the basis, or on the second by injectivity of $u$. Integrating monomials over either closed subgroup therefore gives the same integrals as Haar on the torus, which suffices by uniform approximation. Also $p(T)=\mathbb T^b$ since it is closed of finite index in a connected group. Hence $N$ meets every component of $H$. These statements include $b=0$, when the torus is trivial. In that case (5) and the approximation below give ordinary equidistribution for class functions.

### 3.2. All subsequential laws for class functions

For $\eta\in\mathbb T^b$ write $m_\eta$ for the translate of Haar probability on $N$ to $p^{-1}(\eta)$. This is well defined, conjugation invariant, and depends weakly continuously on $\eta$. In fact $h\mapsto\int_N g(hn)\,dn$ is continuous and constant on the fibers for continuous $g$. For $\zeta\in\mathbb T^b$ define a probability $\nu^\ast_\zeta$ by

$$
 \int_H g\,d\nu^\ast_\zeta
 =\int_0^1\int_H g\,dm_{\zeta a(\log y)}\,dy .
 \tag{6}
$$

Each fiber measure gives equal mass to all components, since $N$ maps onto $H/T$. Every $\zeta$ occurs as a limit of $a(\log x)$ as $x\to\infty$. Indeed the averages of each nonconstant monomial on $a(t)$ over $0\le t\le R$ tend to zero as $R\to\infty$ by integration of a nonzero frequency. Uniform approximation then gives positive limiting average for a nonnegative continuous bump of positive integral in any prescribed neighborhood. Along any $x\to\infty$ with $a(\log x)\to\zeta$, ordinary prime averages of **every continuous class function** tend to (6).

To see this, $\int_N r(n)\,dn$ is the projection onto the $N$-fixed vectors. Normality and irreducibility make this zero unless $r$ descends to the torus, in which case $r$ is a monomial with integer exponent vector $k$. Its integral in (6) is

$$
 \zeta^k\int_0^1 y^{i\sum_j k_j u(\lambda_j)}\,dy
 =\frac{\zeta^k}{1+i\sum_j k_j u(\lambda_j)} .
$$

These are exactly the limits in (5). For completeness, the matrix entries of the defining coordinates and their conjugates generate a self-adjoint algebra separating points and containing constants. Stone–Weierstrass gives uniform density. Products of entries are coefficients of tensor products, which split into irreducibles by taking orthogonal complements. On an irreducible of dimension $d$, averaging $r(ghg^{-1})$ in $g$ gives $\chi_r(h)I/d$ by Schur's lemma and trace. Thus averaging the approximants over conjugacy gives uniform approximation of class functions by linear combinations of irreducible characters. The measures have mass one, proving the assertion. This argument requires no independent sampling of the different coordinates.

Equivalently, replace each point mass at $h_v$ by the law of $g h_v g^{-1}$ for Haar random $g\in H$. The resulting prime measures converge weakly along the indicated subsequence, since conjugacy averaging takes any continuous test to a continuous class function. Their limiting projection by $p$ is the law of $\zeta a(\log y)$ for uniform $0<y\le1$, and (6) integrates the Haar probabilities on the fibers against this law. This makes no assertion about counting primes conditioned on an exact value of $p(h_v)$.

### 3.3. Why the varying law gives a fixed density

On a connected real analytic manifold a nonzero real analytic function has a null zero set for any smooth volume. Indeed, if all derivatives vanished at a point, the function would vanish locally and hence throughout by continuation. At a zero of finite order $j$, some derivative of order $j-1$ vanishes with nonzero gradient. In countably many charts the zero set is covered by the regular parts of zero sets of countably many such derivatives. These are locally hypersurfaces by the implicit function theorem. The assertion includes dimension zero and applies to complex functions via absolute squares. Haar measure on a Lie group has smooth positive density by translation of a volume at the identity. This proves $\mu_H\{f=0\}=\mu_H(E)$.

We need the analogous null assertion for (6), whose support can be explored along a single real parameter even when $b>1$. Lift $a(t)$ to a one-parameter subgroup $c(t)$ of $T$. Indeed $p|_T$ is a surjective Lie group homomorphism, so its differential is onto by the Lie group quotient theorem. Exponentiate any lift of the velocity. Fix $h_\zeta\in p^{-1}(\zeta)$. In (6) we may integrate $g(h_\zeta c(t)n)$ over $n\in N$ and $-\infty<t\le0$ with weight $e^t\,dt$.

For each component $n_0 N^\circ$ of $N$, the image of

$$
 (t,n)\longmapsto h_\zeta c(t)n_0 n,\qquad
 (t,n)\in\mathbb R\times N^\circ
$$

is dense in $h_\zeta n_0T$. In fact $N^\circ$ is normal in $H$ and $B=\overline{c(\mathbb R)N^\circ}\subset T$ is a subgroup projecting onto the torus. Thus $T=B(N\cap T)$, and $[T:B]$ is finite since $N^\circ\subset B$ and $N$ has finitely many components. Connectedness gives $B=T$. Since $n_0$ normalizes $N^\circ$, the image has closure $h_\zeta B n_0=h_\zeta n_0T$. The displayed map is real analytic. If the target component is outside $E$, the composite with $f$ cannot vanish identically, so its zeros are null on the connected domain, hence also for its restriction to $t\le0$ with weight $e^t$. This works even when the projected law in (6) is singular with respect to torus Haar measure. It follows for every $\zeta$ that

$$
 \nu^\ast_\zeta\{h\notin E\mid f(h)=0\}=0 .
$$

Conjugation permutes components and preserves $f$, so the indicator of $E$ is a continuous class function. For any sequence $x\to\infty$ pass to a subsequence with convergent phase. On it the limit for $E$ is its component fraction. For the first assertion of (4) majorize the indicator, eventually, by $\mathbf 1_{H\setminus E}\max(0,\min(1,2-|f|/\delta))$ for fixed $\delta>0$. Its limit integral tends to zero as $\delta\downarrow0$ by dominated convergence. Every sequence admits this extraction, proving (4). This proves a natural density for exact coincidences even in cases where (5) rules out natural equidistribution.

### 3.4. The finite condition and Dirichlet density

The map $L_F\to H/T$ is onto by density. Compose with the faithful regular permutation representation and use finite image descent in (A). The result is a surjection $G_F\to H/T$ through a finite Galois extension. By (B), outside its ramification the component is the image of geometric Frobenius. Using arithmetic Frobenius would invert the selected classes. Since $E$ is conjugation invariant, membership is well defined.

For any prime set of natural density $d$, its counting function $A(x)$ is $(d+o(1))x/\log x$. For $s>1$ its Dirichlet sum is $s\int_2^\infty A(t)t^{-1-s}\,dt$. The main integral without the factor $sd$ is

$$
 \int_2^\infty\frac{t^{-s}}{\log t}\,dt
 =\int_{(s-1)\log 2}^\infty e^{-u}\frac{du}{u}
 =\log(1/(s-1))+O(1).
$$

Split off a fixed initial interval and bound the remaining error by an arbitrarily small multiple of this integral. Thus $\delta=d$. Taking $f=\Delta$, discard the finitely many exceptions to (B) for the two coordinates and the places in $X_0$. By (4), the count with $|\Delta(h_v)|>\epsilon(x)$ differs from the count in $H\setminus E$ by $o(\Pi_F(x))$. At threshold zero this gives the finite Galois description up to a set of natural density zero and all density identities in (2), before any induction exclusion.

## 4. Primitivity and induction over a cubic field

An irreducible complex representation is imprimitive if it permutes the summands of some direct sum decomposition into at least two nonzero subspaces. The permutation is necessarily transitive, since the sum over an orbit is invariant. In dimension three the decomposition must be into three lines. An irreducible representation admitting no such decomposition is primitive.

**Proposition 3.** Under the hypotheses of §2, a three-dimensional cuspidal parameter is imprimitive exactly when (1) holds. More precisely, for each fixed $K$ and unitary $\chi$, (1) holds exactly when the parameter is equivalent to (7) for the corresponding character of $L_K$. One can prescribe that the inducing field be cyclic by requiring a system with cyclic permutation image of order three.

**Proof.** First, any Hecke quasi-character in (1) is unitary. Its modulus is $|\cdot|^b$ for a real $b$. Indeed the norm-one idèle class group is compact, so the modulus factors through the norm. Recall the compactness argument. Ideal class finiteness reduces the finite parts modulo principal idèles to finitely many fixed finite idèles times the compact product of local unit groups. On each such piece the logarithms of the archimedean absolute values have fixed sum. By the unit theorem one can reduce them to a bounded closed parallelepiped in that hyperplane, and the signs and arguments range over compact sets. This gives a compact set of representatives.

The restriction to the compact product of finite local unit groups takes values in the circle. An arc about $1$ containing no nontrivial subgroup has preimage containing the full unit groups outside a finite set, so only finitely many local characters ramify. Now the absolute value of the leading coefficient on the right of (1) is $q_v^{-3b}$ away from the exceptional places and ramification, since $q_w=q_v^{f(w/v)}$ and $\sum_{w\mid v}f(w/v)=3$ there, whereas on the left it is one by (A)–(B). Thus $b=0$.

Suppose first that a system of lines exists. Its stabilizer as an unordered system is closed in the matrix group, and the permutation action is continuous since the three points in projective space form a discrete subspace. Consequently the same systems and permutation images occur for a coordinate of $H$ and its pullback to $L_F$. Only the permutation representation needs to descend to $G_F$. Apply (A) to its permutation matrices. Transitivity and the Galois correspondence give an open index three stabilizer $G_K\subset G_F$ of a line. The stabilizer upstairs is exactly $L_K$. The two possible transitive images are $C_3$ and $S_3$. The first has a normal point stabilizer and the second does not.

Let $e$ be a unit vector on this line, $\rho$ the parameter and $\rho(u)e=\tau(u)e$ for $u\in L_K$. The character $\tau$ is unitary and continuous by the matrix coefficient formula, and (A) gives its Hecke character $\chi$. Choose representatives $y_a$ of the **left** cosets in $L_F/L_K=G_F/G_K$. In the basis with columns $\rho(y_a)e$ the matrix at $z\in L_F$ is

$$
 M(z)_{ab}=\widetilde\tau(y_a^{-1}zy_b),
 \qquad
 \widetilde\tau(u)=
 \begin{cases}
 \tau(u) & u\in L_K,\\
 0 & u\notin L_K .
 \end{cases}
 \tag{7}
$$

Indeed the unique nonzero row of column $b$ satisfies $zy_bL_K=y_aL_K$. This proves the induction formula without requiring a normal subgroup or an orthogonal choice of the three lines. Conversely (7) constructs a continuous unitary representation from any unitary $\tau$. The subgroup is open and closed and each action is a permutation with unit multipliers. The representation law follows by multiplying the two successive multipliers at the unique intermediate row.

We check its Euler polynomial. Work away from ramification of the normal closure and the characters. The cycles of $\sigma_v$ on $G_F/G_K$ correspond to the places $w\mid v$ and have lengths $f(w/v)$. Indeed in the normal closure, embeddings of $K$ are represented by cosets, and $s$ induces the prime below $s^{-1}\mathfrak P$. Two embeddings give the same prime exactly when they are in one decomposition group orbit, by transitivity on primes above that prime over $K$. The decomposition group is cyclic generated by geometric Frobenius. Its size is the residue degree upstairs over $v$ and the stabilizer size is the residue degree upstairs over $w$, giving the stated length.

On the cycle of $y=y_a$ of length $f$, the product of the multipliers is $\tau(y^{-1}z_v^f y)$ by (7). By (B) this is $\chi_w(\varpi_w)$. The cyclic block contributes $1-\chi_w(\varpi_w)X^f$ to $\det(I-XM(z_v))$, by determinant expansion. This proves (1).

Conversely, if (1) holds, construct (7) from the corresponding rank one parameter. The two traces agree at $z_v$ almost everywhere by the same calculation. Apply Theorem 2 to the compact closure of the joint image of $\rho$ and $M$, allowing reducibility of $M$. Every component must have identically equal traces. Equal characters of unitary representations of a compact group imply equivalence. Indeed integration of the action on $\operatorname{Hom}(U,V)$ projects onto the intertwiners and taking traces gives the character inner product, so the multiplicities of every irreducible agree. The three coordinate lines of (7) thus give the required system with precisely the coset action of $G_F$ on $G_F/G_K$. The line of the identity coset has stabilizer $L_K$ and character $\tau$ if the representative is $1$. Changing representatives just permutes and rescales the basis. Thus the argument recovers the given inducing pair. This proves the proposition.

For Theorem 1 both $V_i$ are therefore primitive. They are irreducible and inequivalent, since an invariant subspace or intertwiner on $H$ pulls back along $\varphi$ and the correspondence uses one bijection.

## 5. The compact group calculation

**Theorem 4.** Let $H\subset U(3)^2$ be a closed subgroup whose coordinates $V_1,V_2$ are primitive, irreducible and inequivalent. Write $\chi_i=\operatorname{tr}V_i$, $T=H^\circ$ and $D=\mu_H\{\chi_1\ne\chi_2\}$. Then $D$ is $2/7$, $1/3$ or at least $10/27$. The first two alternatives have precisely the projective and quadratic character descriptions of Theorem 1, with twists taken on $H$ and the common projective quotient of $H$ serving as the finite quotient in the first alternative. Infinite projective image in either coordinate gives $D\ge1/2$, and infinite image of the determinant ratio gives $D\ge2/3$.

Sections 5.1–5.7 prove the compact group theorem. Section 5.8 returns to the arithmetic hypotheses.

### 5.1. The identity component

For **any** closed normal subgroup $N$ of $H$, the restriction $V_i|_N$ is isotypic. The isotypic summands are permuted by $H$, and more than one would give imprimitivity. Since three is prime, the restriction is irreducible or scalar, meaning three copies of one character.

Suppose $V_1|_T$ is irreducible, interchanging indices if necessary. On each $hT$ we have

$$
 \int_T|\chi_1(ht)|^2\,dt=\frac{\operatorname{tr}(V_1(h)^* V_1(h))}{3}=1 .
 \tag{8}
$$

Indeed averaging $U(t)A U(t)^*$ for an irreducible $U$ gives $(\operatorname{tr}A)I/\dim U$. Inserting the matrix unit $E_{jl}$ and taking entry $(i,k)$ gives

$$
 \int_T U_{ij}(t)\overline{U_{kl}(t)}\,dt
 =\frac{\delta_{ik}\delta_{jl}}{\dim U}.
$$

Expanding $\operatorname{tr}(V_1(h)V_1(t))$ yields (8). The same averaging between inequivalent irreducibles gives zero because the average is an intertwiner. Thus if $V_2|_T$ has no constituent equivalent to $V_1|_T$, the two coset trace functions are orthogonal and cannot be identically equal on any coset. By the analytic zero set argument $D=1$.

Otherwise the restrictions are equivalent by dimension. Make them identical by a change of basis. For each $h$ both matrices implement the same conjugation of $T$, so $V_1(h)^{-1}V_2(h)$ is scalar by Schur's lemma. Its scalar defines a nontrivial character $\lambda$ of $H/T$. Equation (8) now gives

$$
 D=1-1/|\operatorname{im}\lambda|\ \ge\ 1/2 .
$$

In particular this handles every infinite projective image, since scalar action on $T$ gives finite projective image.

We record a useful further consequence. If the determinant ratio has infinite image then it is nontrivial on $T$. In the irreducible case above this forces $D=1$. If both restrictions are scalar then their scalar characters on $T$ differ. On any component where the first trace is nonzero it cannot agree identically with the second, since their multipliers on $T$ differ. In fact off the simultaneous zeros the equality set is null. Thus $D$ is at least the nonzero proportion of the first trace, which we show below is at least $2/3$.

### 5.2. Scalar action and the finite theorem

Assume henceforth that $T$ acts by scalars in both coordinates. It is a central torus, possibly trivial. Here is a direct reduction of the lower bound to [Martin–Walji, Theorem 1.3](https://arxiv.org/pdf/1607.07586v2#page=2). In any component $hT$, take $q>0$ with $h^q\in T$ and $t\in T$ with $t^q=h^{-q}$. Then $ht$ is torsion, and multiplying by the dense torsion of $T$ gives dense torsion in that component. Choose one torsion element from each component and one further torsion element where the traces differ. The latter exists since $\int_H|\Delta|^2=2$ and the disagreement set is open.

These elements generate a **finite** subgroup $J$. Its joint projective image is finite since it factors through $H/T$, and its joint determinant image is generated by finitely many pairs of roots of unity. The kernel of these two maps together has at most nine elements, since both coordinates must be scalar cube roots of unity. This proves finiteness. We have $JT=H$, so $J$ preserves no extra subspaces or systems of summands. The extra element ensures inequivalence even after restriction. Every component contains $|J\cap T|$ elements of $J$. Hence

$$
 D=\frac{\#\{C\in H/T\mid\Delta|_C\not\equiv0\}}{[H:T]}
 \ \ge\ \frac{\#\{j\in J\mid\Delta(j)\ne0\}}{|J|}
 \ \ge\ \frac27 .
$$

The first inequality may lose information because $\Delta$ can vanish at some points of a component without vanishing identically there. To classify individual pairs we next work on $H$ itself. The calculation also gives a proof of the lower bound from the projective list alone.

### 5.3. A single finite projective image

Put $K_i=\ker(H\to PU(3))$ in coordinate $i$, $P_i=H/K_i$, and $V_i(k)=a_i(k)I$ on $K_i$. Each $K_i$ is open. Omit the index for one representation. We use the classical finite primitive subgroup classification in exactly the form recorded by [Martin–Walji, §5.1, pp. 10–11, cases (E)–(J)](https://arxiv.org/pdf/1607.07586v2#page=10). The projective group $P$ is one of

$$
 A_5,\quad A_6,\quad \mathrm{PSL}_2(\mathbb F_7),
 \qquad\text{or a group of order }36,\ 72,\ 216 .
$$

It applies by taking the full preimage in $SU(3)$ of the finite projective group. This is finite with kernel $\mu_3$, and adding or removing scalars changes neither invariant subspaces nor systems of summands. The first three groups are nonabelian simple. The others are solvable. Indeed for any group of order dividing $216$ the number of Sylow $3$-subgroups is one or four. In the former case the quotient by the normal Sylow subgroup is a $2$-group. In the latter the nontrivial action on four objects has solvable image and smaller kernel, so induction applies.

For the simple cases the following table counts **elements** of each projective order.

| $P$ | Orders $1,2,3$ | Orders $4,5,7$ | Nonzero trace fraction |
|---|---|---|---|
| $A_5$ | $1,15,20$ | $0,24,0$ | $2/3$ |
| $A_6$ | $1,45,80$ | $90,144,0$ | $7/9$ |
| $\mathrm{PSL}_2(\mathbb F_7)$ | $1,21,56$ | $42,0,48$ | $2/3$ |

For alternating groups count double transpositions, single and paired $3$-cycles, a $4$-cycle times a transposition and $5$-cycles. For example in degree six these counts are $3\binom64$, $2\binom63+2^2\binom63/2$, $6\binom64$ and $24\binom65$.

In the last row the group has order $168$ and acts on the projective line of eight points. A nonidentity element has either a repeated eigenline, two rational eigenlines, or two conjugate eigenlines over $\mathbb F_{49}$. There are six nonidentity unipotents per rational fixed point in the first case. Each unordered pair of rational points has cyclic pointwise stabilizer of order three by diagonalization modulo $\{\pm I\}$. Each of the $21=(50-8)/2$ conjugate pairs has cyclic pointwise stabilizer of order four, given by the norm-one elements of $\mathbb F_{49}^\times$ modulo $\{\pm1\}$. The nonidentity elements of these stabilizers determine their pairs. This gives the row.

Elements of orders three and four are conjugate to their inverses. For alternating groups reverse the cycles, correcting parity by a commuting transposition if needed, or reversing both $3$-cycles. In the last row swap the eigenlines, using the field involution in the nonsplit case. Correct the determinant by a commuting diagonal matrix or by field multiplication, whose determinant is the surjective norm.

Thus a lift of projective order three or four cannot have an eigenvalue of multiplicity two. Otherwise the ratio of the simple to the double eigenvalue would equal its inverse. It follows that order three gives trace zero and order four gives trace of modulus one. Order two also gives modulus one. Three unit complex numbers sum to zero only if they form an equilateral triple, since the sum of each pair then has modulus one and the angle between them is $2\pi/3$. Thus there are no further zeros.

At projective order $p=5$ or $7$ the modulus is different from one. After a scalar adjustment the eigenvalues are $p$-th roots, and squared modulus one would give a vanishing integer polynomial at a primitive $p$-th root with coefficient sum $9-1=8$. This contradicts $\Phi_p(1)=p$, where $\Phi_p$ is the cyclotomic polynomial. Modulus three requires a scalar. In particular every atom of the modulus distribution in a simple case has mass at most $2/5$, by grouping orders two and four together.

### 5.4. Solvable projective image

Take a nontrivial abelian normal subgroup $A$ of the solvable $P$, for example the last nontrivial derived subgroup, and its preimage $N$ in $H$. By §5.1 the restriction to $N$ is irreducible since it is nonscalar. Commutators of matrix lifts in $V(N)$ define an alternating pairing $A\times A\to\mu_3$. They are scalar and have determinant one. Centrality of the commutators gives multiplicativity in both arguments and independence of lifts. A lift in the radical centralizes $V(N)$, hence is scalar. Thus the pairing is nondegenerate. For $a\ne1$ a lift is conjugate to a nontrivial scalar multiple of itself and has trace zero. Character orthogonality on $N$ gives $1=9/|A|$. Nondegeneracy also gives exponent three, so $A$ is a two-dimensional vector space over $\mathbb F_3$.

The centralizer of $A$ in $P$ is $A$. Indeed a lift centralizing projectively defines by commutators a character of $A$ into $\mu_3$. Every such character comes from the pairing by nondegeneracy and counting. Removing the corresponding lift from $N$ leaves a matrix centralizing $V(N)$, hence a scalar. Thus $Q=P/A$ acts faithfully preserving the pairing. In a basis, after identifying $\mu_3$ with the additive group of $\mathbb F_3$, the alternating form is a nonzero multiple of the two-column determinant. Thus $Q$ embeds in $\mathrm{SL}_2(\mathbb F_3)$. It acts irreducibly. Otherwise the preimage of an invariant line would be normal with commuting matrix image by alternation. Its simultaneous eigenspaces would force scalar action by primitivity, a contradiction.

Choose one matrix lift for each $a\in A$, with $I$ for the identity. These nine matrices form an orthogonal basis of $\operatorname{End}(\mathbb C^3)$ for the Hilbert–Schmidt product by the zero trace just proved. Conjugation by $V(h)$ permutes their lines according to the image $q\in Q$. Its trace is $|\chi(h)|^2$. If $q-I$ is invertible the only fixed basis index is the identity and $|\chi(h)|^2=1$.

If $q\ne I$ has a nonzero fixed vector then its determinant forces both eigenvalues to be one. Thus $q$ is nonidentity unipotent and its fixed space is a line. On that line the multipliers form a character, because products of the chosen lifts differ from the chosen lift of the product by scalars. Thus the squared modulus is either zero or three. Its average over $hN$ is one by (8) with $N$ in place of $T$. Hence exactly two thirds of such a coset has zero trace.

If $3\nmid |Q|$, then $|Q|\ge4$ by irreducibility, since the only matrix of order two is $-I$. The zero fraction is $8/(9|Q|)\le2/9$. Otherwise an order three element and a conjugate with another fixed line exist by irreducibility. In a basis on the two lines their powers supply the upper and lower elementary matrices, generating $\mathrm{SL}_2(\mathbb F_3)$ by row reduction. Its order is $24$ and there are eight nonidentity unipotents, two for each of four lines. The zero fraction is

$$
 \frac{8/9+8(2/3)}{24}=\frac7{27}.
$$

Thus every solvable case has nonzero fraction at least $20/27$, and in all cases the nonzero fraction is at least $2/3$.

### 5.5. Comparing the two projective kernels

Put $K=K_1\cap K_2$, $r=a_2/a_1$ on $K$, and $s_i=\mu_H\{\chi_i\ne0\}$. On a coset $hK$ with first trace nonzero, agreement requires one prescribed value of $r$. If $r$ has image of size $m$, counting an infinite image as $m=\infty$, this has probability at most $1/m$. Indeed Haar pushes forward to Haar on the image. The same holds with the indices reversed, so

$$
 D\ \ge\ (1-1/m)\max(s_1,s_2).
 \tag{9}
$$

Here $m$ is the image order of the **ratio**. For comparison, let $B\subset\mathrm{GL}_n(\mathbb C)$ be finite and $A$ finite abelian containing $Z(B)$. [Martin–Walji, Lemma 3.5, p. 9](https://arxiv.org/pdf/1607.07586v2#page=9) gives $\delta_n^\natural(B\times_{Z(B)}A)\ge\min\{\alpha_n(B)/2,\delta_n^\natural(B)\}$, where $\alpha_n(B)$ is the least proportion of nonzero traces among faithful degree $n$ representations of $B$ by [§3.2, p. 8](https://arxiv.org/pdf/1607.07586v2#page=8). In (9) a nontrivial ratio gives a factor of at least $1/2$ since $m\ge2$. We use (9) directly.

Even faithfulness of both scalar characters does not permit replacing $m$ by $|K|$. Take $P=\mathrm{PSL}_2(\mathbb F_7)$, a degree three representation $R$ from §6.3 and a faithful character $\xi$ of $C_4$. Compare $R\otimes\xi$ and $R\otimes\xi^{-1}$ on $P\times C_4$. The projective kernel of $R$ is trivial, so both representations are faithful and their common projective kernel is $C_4$. The ratio $\xi^{-2}$ has order two. By §§5.3 and 6.3 the nonzero trace fraction for $R$ is $2/3$. The traces therefore differ on a fraction $(1/2)(2/3)=1/3$ of the group, whereas $m=4$ would give the false lower bound $1/2$.

If $m\ge3$, (9) gives $D\ge(2/3)(2/3)=4/9$, including the case of infinite image. If $m=2$ and either projective group is solvable or is $A_6$, §§5.3–5.4 give $D\ge(1/2)(20/27)=10/27$. Thus for $r\ne1$ the only case still capable of $D<10/27$ has $m=2$ and both groups of type $A_5$ or $\mathrm{PSL}_2(\mathbb F_7)$.

Suppose $K_1\ne K_2$, exchanging indices to have $K_1\not\subseteq K_2$. We claim that in the cases still under consideration $P_2$ is simple. This is already known for $r\ne1$. If $r=1$, consider the image of

$$
 K_1\longrightarrow U(3),\qquad k\longmapsto a_1(k)^{-1}V_2(k).
$$

It is normalized by $V_2(H)$, since $a_1$ is invariant under conjugation. It intersects the scalars trivially, since a scalar value requires $k\in K$ and $r=1$. It therefore projects isomorphically to a nontrivial normal subgroup of $P_2$. Were $P_2$ solvable, the last nontrivial derived subgroup of this image would be abelian and normalized by $V_2(H)$. The simultaneous eigenspaces would be permuted by $H$, forcing scalar action, a contradiction. This proves the claim.

The projection of $K_1$ to $P_2$ is consequently onto. On $hK_1$ the first modulus is constant and the second has its full distribution on $P_2$. The atom bound of §5.3 gives $D\ge3/5$. Hence for $D<10/27$ the two projective kernels coincide.

### 5.6. Common kernel and common scalar action

Let $K_1=K_2=K$, $P=H/K$, and first $r=1$. If $P$ is solvable, take the same $A,N,Q$ as in §5.4 for both representations. Their irreducible restrictions to $N$ agree in character, being equal on $K$ and zero elsewhere on $N$. As in §5.1 one is the twist of the other by a nontrivial character of $Q$. If $3\nmid|Q|$, all cosets with nontrivial twist have nonzero trace everywhere, so $D\ge1/2$. Otherwise $Q=\mathrm{SL}_2(\mathbb F_3)$ is generated by elements of order three, so the character has order three. Allowing for the loss on the eight unipotent cosets gives

$$
 D\ge\frac23-\frac8{24}\frac23=\frac49 .
$$

Suppose $P$ is simple. The determinant ratio descends to the perfect group $P$ and is trivial. Above projective order $d=2,4$ the spectra have respective forms $c\{1,1,-1\}$ and $c\{1,i,-i\}$ by §5.3. For the two lifts of the same argument $h$, the ratio of the two $c$'s has $d$-th power one by the common scalar on $h^d$, and cube one by the determinant. Thus the traces agree. At order three they both vanish. They can differ only at order $p=5$ or $7$, with just one of these primes occurring in each group. Above the identity the scalar actions coincide.

If they differ above one such element, divide both spectra by the same $p$-th root of the scalar on $h^p$. The resulting traces are unequal sums of $p$-th roots of unity. Cyclotomic automorphisms show inequality for every power $h^j$, $1\le j<p$. Changing a lift multiplies both traces by the same scalar. Since these order $p$ groups are Sylow subgroups and are conjugate, the traces differ at every lift of every element of order $p$. Inequivalence guarantees a difference somewhere. Hence $D=2/5$ for $A_5,A_6$ and $D=2/7$ for $\mathrm{PSL}_2(\mathbb F_7)$.

### 5.7. The quadratic alternative and removal of a common twist

The remaining case below $10/27$ has $K_1=K_2=K$, $m=2$, and $P=A_5$ or $\mathrm{PSL}_2(\mathbb F_7)$. The determinant ratio $\eta=\det V_2/\det V_1$ restricts to $r^3=r$ on $K$. Its square descends to $P$ and is trivial. Replace $V_2$ temporarily by $\eta^{-1}V_2$, which has the common scalar action. If equivalent to $V_1$, the original comparison is a quadratic twist and disagrees on exactly half of the nonzero trace set, giving $1/3$.

Otherwise §5.6 gives unequal traces for the adjusted comparison over every element of order $p$. They cannot be opposite there either. After dividing by a common scalar as above that would give a vanishing sum of six $p$-th roots and $p\mid 6$. Thus the original traces always differ over order $p$, and over each other projective element of nonzero trace they differ half the time. This gives $D=1/3+\frac12\#\{g\in P\mid \operatorname{ord}g=p\}/|P|$, namely $8/15$ for $A_5$ and $10/21$ for $\mathrm{PSL}_2(\mathbb F_7)$. Both exceed $10/27$.

Conversely a nontrivial quadratic twist in these two projective types has nontrivial restriction to the projective kernel since $P$ is perfect. It therefore gives exactly $1/3$. A twist specified on $L_F$ in this argument is visible on $H$ by the determinant ratio, as its cube is itself. This completes the alternatives.

We can remove a common scalar character in the $2/7$ case. For each projective embedding of $P=\mathrm{PSL}_2(\mathbb F_7)$ pull back $SU(3)\to PU(3)$ to a central extension $\widetilde P$ by $\mu_3$. A Sylow $3$-subgroup of $P$ is cyclic of order three and a generator is conjugate to its inverse. A lift $g$ is therefore conjugate to $zg^{-1}$ with $z\in\mu_3$. Cubing shows that the central element $g^3$ equals its inverse, so $g^3=1$. On the subgroup $\mu_3\times\langle g\rangle$ take the character equal to the identity on $\mu_3$ and trivial on $g$. Let $\theta$ be the determinant of its induction to $\widetilde P$. On $\mu_3$ it is the $56$-th power by the index. Thus $\theta^3$ is trivial on $\mu_3$ and factors through the perfect group $P$, so $\theta^3=1$. Now $\theta^2$ takes values in $\mu_3$ and restricts to the identity there since $112\equiv1\bmod 3$. Its kernel maps isomorphically onto $P$, giving a section.

Consequently $V_i(h)=b_i(h)R_i(hK)$ for continuous scalar characters $b_i$ and linear representations $R_i$ of $P$. The ratio $b_2/b_1$ is trivial on $K$ and hence trivial by perfectness. The $R_i$ remain inequivalent. This completes the compact group proof.

### 5.8. Return to the automorphic pair

By (A) the common scalar character pulls back to a unitary parameter of degree one and corresponds to a Hecke character. Twisting both cusps by its inverse removes the scalar. The surjection $L_F\to P$ descends to a finite Galois quotient by (A) applied to the regular representation. In the $1/3$ case the quadratic character likewise pulls back to a nontrivial quadratic parameter by density and hence to a quadratic Hecke twist. Conversely for such a Hecke twist the determinant ratio on $H$ restricts along $\varphi$ to its quadratic parameter, and the intertwining identity on $L_F$ extends by continuity to $H$.

By (A), an infinite order ratio of central characters gives an infinite determinant ratio, so the last assertion of §5.1 applies. In particular let $t_i$ be the unique real number for which $\pi_i\otimes|\det|^{it_i}$ has trivial central action on idèles equal to $e^t$ at every infinite place and $1$ elsewhere. Existence and uniqueness follow from the continuous unitary character of $\mathbb R$ on this subgroup and the twisting factor $e^{3i[F:\mathbb Q]t_i t}$. If $t_1\ne t_2$, the central ratio has infinite order. Writing $b_{i,v}=q_v^{-it_i}a_v(\pi_i)$, the actual agreement equation is

$$
 b_{1,v}=q_v^{i(t_2-t_1)} b_{2,v}.
$$

By §§3 and 5.1, except on a set of density zero this equality then occurs only at simultaneous zeros. Indeed on each component of identical traces either both are identically zero or the reasoning of §5.1 forces finite determinant ratio. Simultaneous zeros always suffice. For equal $t_i$ the common phase cancels. This explains why separate normalizations followed by an unmodified comparison would not answer the question.

## 6. Sharpness and the cyclic interpretation

### 6.1. Realizing the finite examples

In these examples the ground field may vary. As used by [Walji, p. 7](https://arxiv.org/pdf/1812.11232v3#page=7), any finite group $J$ occurs as a Galois group over some number field. Here are details. Embed $J$ by permutations in $S_n$ for an odd prime $n$ large enough, adding fixed letters if necessary. Choose a monic integral polynomial of degree $n$ Eisenstein at $2$ and reducing at an odd prime $\ell\ge n$ to a product of one irreducible quadratic and $n-2$ distinct linear factors. These conditions can be imposed on the coefficients by the Chinese remainder theorem.

Irreducibility gives a transitive Galois group. At the odd prime the discriminant is a unit, so reduction identifies the roots with the distinct residue roots. Inertia acts trivially on them and Frobenius acts as a transposition. The graph whose edges are the conjugates of this transposition is connected. Indeed its components have equal sizes by transitivity, dividing the prime $n$, and there is an edge. Edge transpositions on a connected graph generate $S_n$, as conjugation along paths gives every transposition. The splitting field over the fixed field of $J$ now has group $J$.

Pull a pair back along $L_F\to G_F\to J$. Both maps are onto and the resulting parameters are continuous. Irreducibility, inequivalence and systems of lines are unchanged. Under (A) these give classical unitary cusps using §7, and by §3 the fraction of elements with different traces is the natural and Dirichlet density. Indeed the finite joint image is a quotient with fibers of equal size. Proposition 3 checks the induction exclusions. These are conditional automorphic examples.

### 6.2. A pair missed by every cyclic cubic test

Let $\omega$ be a primitive cube root of unity and set

$$
 B=\{\operatorname{diag}(\omega^a,\omega^b,\omega^c)\mid
 a,b,c\in\mathbb F_3,\ a+b+c=0\},\qquad
 J=(B\rtimes S_3)\times C_2 ,
$$

with $S_3$ permuting coordinates. The group has order $108$. Let $V$ be the monomial matrix representation ignoring the last factor and $W=V\otimes\varepsilon$, where $\varepsilon$ is the nontrivial character of that factor. In formulas $V(d,\sigma,e)=dP_\sigma$ with $P_\sigma e_j=e_{\sigma(j)}$. The three distinct weights of $B$ force invariant subspaces to be sums of coordinate lines. Transitivity gives irreducibility and the last factor distinguishes the pair. The stabilizer of a coordinate line has index three and is nonnormal. Both are character inductions from it by (7).

For explicit fields take the splitting field $M$ over $\mathbb Q$ of

$$
 12(X^2+1)\prod_{j=0}^8(X-j)-11(X^{11}+2).
$$

The polynomial is monic of degree eleven, with all lower coefficients even and constant term $-22$. Modulo $11$ it is the indicated product with $X^2+1$ irreducible since $11\equiv3\bmod4$. Thus §6.1 gives $\operatorname{Gal}(M/\mathbb Q)=S_{11}$.

Label nine letters by $(i,t)$ for $1\le i\le3$, $t\in\mathbb F_3$. Embed $B$ by translation of $t$ in the three blocks by $a,b,c$ respectively, $S_3$ by permuting the blocks and $C_2$ by swapping the remaining two letters. Put $F=M^J$, $K=M^{J_1}$ with $J_1$ the stabilizer of the first block. Then $K/F$ is non-Galois cubic. On $J_1$ the two line characters at a diagonal times a permutation times the last factor are $\omega^a$ and $\varepsilon\omega^a$. Pull them back along $L_K\to G_K\to J_1$ and apply (A) in rank one for the inducing Hecke characters. In particular both inductions are from this same $K$.

There is no alternative system giving cyclic induction. In additive coordinates $[S_3,B]=B$, since subtracting a transposed vector gives coordinate differences and every multiple occurs by choosing the third coordinate to make the sum zero. These differences span $B$. Thus $J^{\rm ab}=C_2\times C_2$. The permutation action on any proposed system factors through the corresponding matrix image because the identity matrix fixes each line. Neither image, being a quotient of $J$, can have a quotient of order three. This argument also applies after pullback to $L_F$, so Proposition 3 excludes all cyclic cubic fields even with arbitrary unitary inducing characters.

| Permutation | Elements in $B\rtimes S_3$ | Nonzero traces of $V$ | Reason |
|---|---|---|---|
| Identity | 9 | 3 | All entries equal, or all distinct and summing to zero |
| Transposition | 27 | 27 | One fixed coordinate |
| Three-cycle | 18 | 0 | No fixed coordinate |

The traces differ just for $\varepsilon=-1$ and a nonzero first trace. Thus

$$
 d(S)=\frac{30}{108}=\frac5{18}=\frac27-\frac1{126}.
$$

This refutes precisely the version excluding only cyclic cubic inductions. The inducing field exhibited here is non-Galois. The same example has no nontrivial cubic self-twist of either member. Indeed a self-twisting character on $L_F$ would be trivial on the matrix kernel by evaluating the equivalence there, and a character of order three would then give the impossible quotient.

### 6.3. The three endpoints

For $P=\mathrm{PSL}_2(\mathbb F_7)$ existence at $2/7$ is included in [Martin–Walji, Theorem 1.3, p. 2](https://arxiv.org/pdf/1607.07586v2#page=2) and [§5.1(J), p. 12](https://arxiv.org/pdf/1607.07586v2#page=12). We give a check that avoids any reliance on central extension tables. There are six conjugacy classes. In the description of §5.3 the split elements of order three form one class and the nonsplit ones of each of orders two and four form one class. Indeed all eigenline pairs of a given type are conjugate under determinant-one matrices by the same determinant correction, and inversion interchanges the two generators of each torus. For the nonsplit pairs, affine transformations over $\mathbb F_7$ are already transitive on $\mathbb F_{49}\setminus\mathbb F_7$, since $1,\alpha$ form a basis for any such point $\alpha$. Correct the determinant as in §5.3.

The translations $x\mapsto x+c$ fixing infinity with $c\ne0$ have two orbits under the point stabilizer, which scales $c$ by squares. Every element of order seven fixes a unique rational point and all points are conjugate. This gives two more classes besides the identity and the three already found.

The action on eight points is doubly transitive since $x\mapsto-1/x$ interchanges infinity and zero and the stabilizer of infinity contains all translations. Its permutation character has squared norm two by counting the orbits on ordered pairs. Removing the constant line gives a degree seven irreducible. Every nontrivial irreducible is faithful by simplicity and has trivial determinant by perfectness. It cannot have degree two, since a nonidentity involution would have to act by the central scalar $-I$. By the class number and degree sum formulas for finite group characters, the four remaining degrees are at least three with squares summing to $168-1-49=118$. They are $3,3,6,8$, as seen by trying largest degree from $6$ through $9$.

The two three-dimensional representations are primitive since a transitive permutation of three lines would give a nontrivial homomorphism $P\to S_3$. Their projective kernels are trivial by simplicity, giving $2/7$ by §5.6. Take one member and its twist by an independent $C_2$ on $P\times C_2$ to get $1/3$.

For clarity we construct an example at $10/27$. Index an orthonormal basis by $j\in\mathbb F_3$ and define

$$
 \begin{aligned}
 X e_j&=e_{j+1}, & Z e_j&=\omega^j e_j,\\
 U e_j&=3^{-1/2}\sum_{k\in\mathbb F_3}\omega^{jk}e_k,
 & R e_j&=\omega^{j(j-1)/2}e_j .
 \end{aligned}
$$

The exponents in $R$ use division in $\mathbb F_3$. The columns of $U$ are orthonormal since $\frac13\sum_{k\in\mathbb F_3}\omega^{(j'-j)k}$ equals one for $j=j'$ and zero otherwise. Projectively $X,Z$ generate $A\simeq\mathbb F_3^2$ since $ZX=\omega XZ$. The matrices $U,R$ normalize this projective group, taking $(X,Z)$ to $(Z,X^{-1})$ and $(XZ,Z)$ respectively. Their actions generate $\mathrm{SL}_2(\mathbb F_3)$, since the shear and its conjugate supply elementary matrices. The projective centralizer of $A$ is $A$ by the pairing argument of §5.4, since $X,Z$ act irreducibly by the three distinct weights and cyclic shift. Thus the projective group generated has order $9\cdot24=216$.

The linear group generated is finite since the determinants are roots of unity ($U^2 e_j=e_{-j}$). It is primitive. On a system of three lines $A$ would have image trivial or of order three. The former is impossible since preserving every line would make $X,Z$ commute, and in the latter case the kernel in $A$ would have order three. This kernel would be invariant under the full projective group, giving an invariant line in the natural action of $\mathrm{SL}_2(\mathbb F_3)$ on $A$. By §5.4 the nonzero fraction is $20/27$. Taking the independent quadratic twist on the product with $C_2$ yields $10/27$, as claimed. This completes the proof of Theorem 1 subject to the stated inputs.

## 7. The classical spectrum and the two models of cusp forms

We spell out how to use the conditional inputs for the classical theorem. Write **C** for [`constantterm/gln`, `Challenge.lean` at `9924a353b78b2920c20fdf585ae0e302d6206451`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean). Line references use the supplied text of that revision. We use statements as hypotheses only. There is no assertion here of a formal proof of the arithmetic inputs or of this article.

For readability write `AG` for `MainClauses.ArithmeticGeometry` and `MS` for `GeneralLinearForms.MainStatements₂`. The main source of conditional statements in §§7–8 is `Results.cusp_forms_equiv_irreducible_representations` ([C 37650–37656](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37650-L37656)). In §7 we use its `MS.Foundations` conjunct for each field and its `AG.LanglandsGroupDefinitionsAgree` conjunct, specifically `AG.Words` and `AG.AutomorphicFormDictionary` ([C 23516](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23516), [C 22177](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22177)). The latter quantifies over **every** embedded number field and gives `AG.Dict.OverField` ([C 22162–22175](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22162-L22175)). The names of the larger statements specify where to find the hypotheses. We only require the projections indicated below, with the same objects throughout. We also use the auxiliary conventions and statements linked below, including the existence of a prime above a given prime, the local norm convention and the character line construction.

| Purpose | Conditional input used in this route |
|---|---|
| Classical and model cusps | §7.1, `MS.Foundations`, `AG.Dict.OverField` and `AG.Words.Components` |
| Common unitary parameters and finite image descent | `AG.GlobalCorrespondence` with `AG.Param.OverField` as in §8.1 |
| Simultaneous geometric Frobenius and conjugate places | `Param.LocalMaps`, `Param.Bijection.characters`, `Param.Characters` and `AG.Words.LocalFields` as in §8.2 |
| Prime sums including nonzero frequencies | `AG.Dict.Primes` and `AG.NormPowers` as in §8.3 |
| All-place comparison in the project model | `AG.Param.Extensions` for unitary inputs, with `Words.Components.parameters` and `AG.NormPowers` for the reduction in §8.4 |

The separate joint distribution statements in §8.3 and the general transfer equivalence at the end of §8.4 are included to distinguish the available hypotheses. Neither is needed for (2) with definition (1). The optional comparison with a classical local correspondence at ramified and infinite places is separated out in §§7.4 and 8.4.

### 7.1. Classical input and local normalization

We make explicit the classical background assumed in passing from ordinary representations to functions and back.

- Use the unitary Hilbert realization by right translations with fixed unitary central character on the quotient modulo rational points and center. We use the usual description of the cuspidal subspace by vanishing unipotent constant terms. In particular a continuous bounded automorphic function with this central character and zero constant terms along the proper maximal standard parabolics belongs to the cuspidal Hilbert space. Maximal parabolics suffice by successive integration, and rational conjugation covers their conjugates.
- Use the usual cuspidal vector realization. Each unitary cusp has a nonzero smooth decomposable cusp form of finite level, finite under the archimedean maximal compact group, spherical at almost all places. We use rapid decay on reduction domains modulo center, hence boundedness by unitarity of the central character. Use the unitary restricted tensor product realization, with irreducible smooth local factors at finite places and the usual local spherical description. The spherical line at an unramified place has the character of the spherical vector in a normalized unramified principal series with the given Satake parameters.

These classical realization facts are explicit background inputs to the interpretation of §2. We do not infer smoothness or rapid decay just from a definition of a function space. The following calculation specifies the spherical Hecke eigenvalues required of the vectors.

Write $\mathcal O=\mathcal O_v$, $\varpi=\varpi_v$, $q=q_v$, $U=\mathrm{GL}_n(\mathcal O)$ and $d_j=\operatorname{diag}(\varpi I_j,I_{n-j})$. The Hecke action on $U$-fixed vectors is the sum of right translations by representatives of $Ud_jU/U$, equivalently convolution with the double coset for $\operatorname{vol}(U)=1$. For normalized induction from the upper triangular group write $\alpha_i=\xi_i(\varpi)$ for the inducing unramified characters. With $e_j$ the elementary symmetric polynomial of degree $j$ and $0\le j\le n$, the eigenvalue is

$$
 q^{j(n-j)/2}e_j(\alpha_1,\ldots,\alpha_n).
 \tag{10}
$$

Indeed the cosets correspond by column span over $\mathcal O$ to submodules between $\varpi\mathcal O^n$ and $\mathcal O^n$ of codimension $j$ modulo $\varpi$. Two bases differ by right multiplication by $U$, and every such subspace is in the orbit of the coordinate subspace since $U$ maps onto $\mathrm{GL}_n(\kappa(v))$. Take reduced column echelon form modulo $\varpi$, with the last nonzero entry as pivot in each column. Let $I$ be the $j$ missing pivot rows. Representatives are upper triangular with diagonal $\varpi$ in $I$ and $1$ elsewhere. Free entries, taken modulo $\varpi$, are exactly $(i,k)$ with $i\in I$, $k\notin I$, $i<k$. There are $\sum_{i\in I}(n-i)-j(j-1)/2$ such entries. The normalized spherical vector of value one at the identity takes on each representative the value

$$
 q^{-\sum_{i\in I}(n+1-2i)/2}\prod_{i\in I}\alpha_i .
$$

Adding the two exponents gives $j(n-j)/2$, proving (10). In particular in degree three the unnormalized first eigenvalue must be **divided by $q_v$** to obtain $a_v$. All elementary symmetric functions, including the determinant, are determined. Twisting by $\chi\circ\det$ at good places multiplies the $j$-th eigenvalue by $\chi_v(\varpi_v)^j$. The parameter multiset is therefore multiplied by $\chi_v(\varpi_v)$.

The same conventions occur in `RamanujanSelberg.blockScalarDiagonal` ([C 3928–3931](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L3928-L3931)), `Unif`, `finitePlaceEmbedding`, `KO`, `hecke` and `Sat` ([C 3961–3979](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L3961-L3979)). The orbit in `hecke` consists of exactly the above cosets. The finite places are the height-one primes of the ring of integers and the sizes are their absolute norms ([C 32–36](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L32-L36), [C 182](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L182), [C 3937–3941](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L3937-L3941), [C 3961](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L3961), [C 5997](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L5997)). In particular the finite norm convention agrees with `GaussianFoundations.Ideles.norm_uniformiser` ([C 13831–13837](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L13831-L13837)) for an element of valuation one. Other uniformizers differ by a unit of norm one. The totally real section variable at [C 32–36](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L32-L36) is unused by `Pl` and `Fv`. The field quantifiers in the correspondence and dictionary have no such restriction.

### 7.2. From a vector to an isobaric singleton

Take the classical vector $\phi$ above. It satisfies `RamanujanSelberg.IsCuspForm` ([C 3947–3955](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L3947-L3955)) and gives a `Form` ([C 4037–4042](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L4037-L4042)). The integration coordinates are the upper right block for a maximal parabolic ([C 3918–3926](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L3918-L3926)). These coordinates identify the rational subgroup with the product of the principal additive subgroups. The continuous integrand descends to a compact quotient and integration on any Haar fundamental domain gives the quotient integral up to a positive constant. Thus every integral required there vanishes. The other conditions are continuity, rational invariance, a central eigencharacter, boundedness and nonvanishing. Right $U$-invariance makes the choice of representative in each coset irrelevant, and changing the uniformizer leaves each double coset unchanged. Thus (10) gives `MS.IsEigen`, a cofinite condition. An open stabilizer at the finite adèles gives `MS.FiniteLevel`, which tests near the identity with infinite component fixed.

In [C 19708–19726](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L19708-L19726), `MS.generated` uses approximation by the span of right translates in squared integral with the same central character. By `MS.Foundations.eigenforms` ([C 19842–19850](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L19842-L19850)), $\phi$ belongs to this set and each member generates the same set. Taking the degree of $\phi$ and $\mathrm{generated}(\phi)$ for the vector set therefore gives a `MS.CuspidalRep`, say $P$, with $\phi\in P.\mathrm{forms}$. The fields `Foundations.invariants` and `CuspidalRep.Invariants.satake` ([C 19801–19812](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L19801-L19812)) give $P.\mathrm{roots}(v)=\alpha_v(\pi)$ at almost all $v$. For the multiset $\{P\}$, `MS.Isobaric.roots` and `MS.Satake` use exactly these roots at conductor zero ([C 19819–19839](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L19819-L19839)).

The second model uses `AutomorphicRepresentationsGL.Cusp`. This is a space of functions restricting on the determinant norm-one group to a `SymplecticTransfer.CuspRep` with a closedness and irreducibility requirement among continuous square integrable cuspidal spaces ([C 143–155](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L143-L155), [C 657–689](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L657-L689)). In particular the algebraic span of a single vector cannot simply be substituted for it.

The two adèle descriptions are compared by `RamanujanSelberg.IsAdelicModelComparison`, using the real and complex completions and projection to the same finite adèles ([C 6212–6224](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L6212-L6224)). Throughout, identify the infinite completions by the indicated real embedding and one chosen complex embedding per conjugate pair, as in `AutomorphicRepresentationsGL.reE` and `coE` ([C 547–551](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L547-L551), [C 568–578](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L568-L578)). This componentwise ring identification respects the diagonal field and the single finite-place embeddings. Applied entrywise it respects determinants and scalar matrices. In particular the choice is consistent across ranks and with the idèle model of the center. The objects `AutomorphicTensorProduct.CF`, `cf`, `Isob`, `rank` and `Unit` record positive degree, multiplicities and constituentwise unitarity ([C 6018–6030](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L6018-L6030)).

Use `AG.Dict.Same` ([C 22110](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22110)) and `Dict.OverField.bijection`, `members`, `cuspidal` and `isobaric` ([C 22162–22167](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22162-L22167)). These give a unique unitary multiset $A$ corresponding to $\{P\}$. The multiset relation in `members` pairs the entries one by one, so $A$ is a singleton $\{\mathrm{cf}(\sigma)\}$ of the same degree. The relation `Same` says precisely unitarity and cofinite equality of `satI` with the roots. The fields `Dict.OneRepresentation.vectors` and `component` and `Dict.SameLocalInvariants.unramified` ([C 22112–22124](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22112-L22124)) also give the adelic comparison on nonzero compact-finite vectors, local isomorphisms and equality of the unramified data at spherical places. In particular

$$
 \sum_{\alpha\in\mathrm{satI}(A,v)}\alpha=a_v(\pi)
 \quad\text{at almost every }v.
 \tag{11}
$$

To check the choices in (11), `Cusp.loc` ([C 691–696](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L691-L696)) and `AutomorphicTensorProduct.sat` ([C 6036–6040](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L6036-L6040)) are choice functions. Use `AG.Words` and `Words.Components.finite`, `unramified` and `satake` ([C 22784–22786](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22784-L22786), [C 22764–22773](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22764-L22773)), including `AutomorphicRepresentationsGL.T.LocalComponentsAdmissible` ([C 2464–2466](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L2464-L2466)). They ensure existence and uniqueness up to isomorphism for the chosen local component and give the same multiset for every spherical witness of `AutomorphicRepresentationsGL.HeckeM` ([C 4339–4343](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L4339-L4343)).

The witness is a spherical subquotient with $\alpha_i=q^{-z_i}$, using `AutomorphicComparison.IsSubquotientRep` and `ParabolicInducedSpace` ([C 496–501](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L496-L501), [C 519–523](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L519-L523)) and `AutomorphicRepresentationsGL.triv` and `borel` ([C 983–985](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L983-L985)). The half modulus is already in `SymplecticTransfer.Blocks.rho` and `Ind` ([C 211–221](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L211-L221)), with exponents $(1,0,-1)$ in rank three. Thus no further power enters $\alpha_i$. For a singleton, `satI` returns that multiset with its multiplicities.

### 7.3. Reverse passage, distinctness and twists

Conversely the same bijection and `members` take any unitary singleton to a singleton $\{P\}$. Choose $\phi\in P.\mathrm{forms}$ by `Foundations.invariants` and `Invariants.newform`. It is a nonzero bounded continuous cusp form since $\mathrm{generated}(\phi)=P.\mathrm{vectors}$ contains $\phi$. Evaluation at a point of nonvanishing gives unique continuous central scalars. The action law makes them multiplicative and rational invariance makes them trivial on $F^\times$. Positive and negative powers and boundedness force modulus one. For each maximal standard parabolic we can take a product of additive fundamental domains for $F\backslash\mathbb A_F$ in `IsCuspForm.cusp`. This gives vanishing of the usual quotient integral. The function therefore lies in the classical cuspidal Hilbert space of §7.1.

For irreducibility use `MS.Foundations.measure` and `hilbert` ([C 19842–19849](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L19842-L19849)). Write $G=\mathrm{GL}_n(\mathbb A_F)$, $Z$ for its center and $\Gamma=\mathrm{GL}_n(F)Z$. The group `RamanujanSelberg.RationalTimesCentre` is $\Gamma$ ([C 4024–4027](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L4024-L4027)). Inversion transports the invariant probability $\mu$ of `MS.IsInvariant` on $G/\Gamma$ ([C 19706](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L19706)) to right invariant probability on $\Gamma\backslash G$. Products of the two vector values below are independent of representative by unitarity. A vector $\xi$ in a continuous irreducible unitary representation $U$ satisfies

$$
 \langle\xi,U(g)\xi\rangle
    =\int_{G/\Gamma}\phi(y^{-1}g)\overline{\phi(y^{-1})}\,d\mu(y\Gamma)
    =\langle\phi,R(g)\phi\rangle ,
$$

where $R$ denotes right translation and inner products are linear in the second entry. At the identity the integral is positive by continuity, full support and nonvanishing. Full support follows from transitivity and invariance, since countably many translates of any nonempty open set cover this second countable space. All Gram matrices of translates agree by applying the formula to $g^{-1}h$. Thus the map between finite spans of translates is well defined and isometric and extends onto the irreducible space by cyclicity of $\xi$. This proves that the closed cyclic subspace of $\phi$ is a classical unitary cusp. At each place where `IsEigen` gives `Sat`, the vector $\phi$ is $U$-fixed. In the Hilbert tensor product the average over $U$ is the local fixed-space projection tensored with the identity. Thus the local factor is spherical and every double coset in (10) acts on $\phi$ by its scalar on the spherical line. The elementary symmetric functions determine the multiset. This argument does not require the chosen newform to be decomposable.

For $\psi\in P.\mathrm{vectors}$, membership in $\mathrm{generated}(\phi)$ gives the same central character and approximation by finite sums of right translates of $\phi$. The squared differences are bounded continuous functions on the quotient after inversion, so the integrals in [C 19710–19712](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L19710-L19712) are genuine squared Hilbert distances. Interchanging $\phi$ and $\psi$ proves equality of the closed cyclic subspaces. This also applies to a vector used in the forward passage. Hence inequivalent classical cusps cannot give the same $P$. Conversely two realizations of the same classical representation have the same spherical eigenvalues almost everywhere. `Foundations.unique` ([C 19850](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L19850)) gives equality of their singleton multisets from equality of the cofinite roots, and the dictionary gives equality of $A$. Thus both directions respect isomorphism classes.

For rank one, `AutomorphicRepresentationsGL.Hecke`, `chV` and `Hecke.cusp` give the line spanned by $\chi\circ\det$ ([C 580–583](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L580-L583), [C 1634–1641](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1634-L1641), [C 1649–1651](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1649-L1651), with `instFactCharCusp` at [C 4514](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L4514)). The unitary condition `BaseChangeAndInduction.UH` is modulus one everywhere ([C 6081](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L6081)). The local value is the restriction to the single idèle embedding by `Words.Components.character` ([C 613–621](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L613-L621), [C 22769](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22769)). For unramified $\chi_v$ the line has parameter $\chi_v(\varpi_v)$ by (10) in rank one.

More generally `Words.Components.twist` ([C 22768](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22768)) identifies the space in `Cusp.tw` ([C 700–709](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L700-L709)) with its actual multiplication by $\chi\circ\det$. Thus the fallback in that definition does not change the twist. For unitary $\chi$ this preserves unitarity on the split center. Write $M_\chi\phi(g)=\chi(\det g)\phi(g)$. Then

$$
 R(h)M_\chi=\chi(\det h)M_\chi R(h).
$$

Thus $M_\chi$ preserves finiteness of the span under the standard maximal compact ([C 769–770](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L769-L770)) and is isometric for the respective Hilbert norms. Take one nonzero compact-finite vector in the original model and its product in the twisted model. Both go to vectors in the respective `forms` by `Dict.OneRepresentation.vectors` ([C 22112–22115](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22112-L22115), [C 855–859](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L855-L859)), using the same adelic comparison. The first vector exists by the existential clause there. Its product is nonzero since a Hecke character never vanishes. The displayed identity on their closed cyclic spans proves compatibility with the classical twist. In rank one the same vector comparison on the character line identifies the actual idèle character in the classical model.

Finally the model has a unitary central character in the sense of `Cusp.IsCC` ([C 698](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L698)) by the determinant clause of §8.1 applied to the unique rank one parameter for the determinant. Evaluating on the nonzero compact-finite vector identifies its central character in the classical cyclic space, since the adelic comparison respects scalar matrices. This step uses only the abstract bijections and pairing in §8.1, which are already defined on the model objects before interpreting twists classically.

The condition `Cusp.Unitary` means `Cen` with some purely imaginary exponent. For $a(t)$ equal to $e^t$ at every infinite place and $1$ at finite places, the norm is $e^{[F:\mathbb Q]t}$ by `abI` ([C 574–587](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L574-L587), [C 625–643](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L625-L643), [C 675–689](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L675-L689)). Thus `Cen` at exponent zero is a separate condition. `AG.normTwist`, `normPower` and `NormPowers` ([C 21805–21820](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L21805-L21820), [C 22785–22786](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22785-L22786)) give the stated multiplication by $|\det|^z$ and the rank one line $|\cdot|^z$, including the sign convention $z=-iu$ of (3).

### 7.4. What is needed at the remaining places

The trace theorem needs only cofinite agreement of the classical and model Satake multisets as in §7.2, together with the global identifications of §7.3. We record separately how to interpret the local data of §8.4. Denote the classical representation by $\pi$, its `MS.CuspidalRep` by $P$ and the corresponding unitary `Cusp` by $\sigma$.

At **every finite place**, take a $P.\mathrm{Component}$ as in [C 19777–19785](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L19777-L19785), whose existence and smoothness follow from [C 19801–19805](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L19801-L19805). Its map $i$ is equivariant for right translation and takes nonzero vectors into $P.\mathrm{forms}$, hence to nonzero Hilbert vectors in the classical space of §7.3. In the decomposition $\mathcal H_\pi=\mathcal H_{\pi_v}\widehat{\otimes}\mathcal H^v$, contract the second factor against a bounded linear functional making the composite nonzero. Such functionals separate the coefficients in this tensor product. The image consists of smooth vectors of $\pi_v$ by equivariance and the open stabilizers in the source. Irreducibility of both smooth representations gives an isomorphism. By `Dict.OneRepresentation.component` ([C 22115](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22115)) this identifies $\sigma.\mathrm{loc}(v)$ with the classical local representation even at ramified places. The two local embeddings agree since both insert the given matrix at $v$ and the identity elsewhere ([C 3911–3912](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L3911-L3912), [C 3965–3969](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L3965-L3969), [C 600–601](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L600-L601), [C 645](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L645)).

The finite parameter used in the project is `rec'` of that representation by `Cusp.par` and `finiteParameter` ([C 1597–1604](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1597-L1604), [C 9917](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9917)). We use the `IsRecs rec'` clause of `AG.Words`, in particular isomorphism invariance and the rank one reciprocity convention in `IsRec` ([C 1558–1566](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1558-L1566), [C 1590–1597](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1590-L1597), [C 22785](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22785)). Here the character of the Weil group in degree one is obtained by composition with `weilReciprocityMap` ([C 1339](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1339), [C 1475–1477](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1475-L1477)).

To use a separately specified classical local Langlands correspondence, one needs agreement on the finite local factors in question in this Weil group convention. One sufficient local hypothesis is that, at each point $x$ used, the chosen correspondence in all ranks satisfies `IsRec` ([C 1558–1585](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1558-L1585)). In that case `ReciprocityAllWeights.CorrespondenceIsUnique` ([C 7982–7984](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L7982-L7984)), a conjunct of `AG.Words`, identifies it with `rec'` on every `Good` representation at $x$. This applies to $\sigma.\mathrm{loc}(v)$ by [C 691–692](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L691-L692) and [C 2464–2465](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L2464-L2465). We make no deduction about the ramified correspondence from spherical eigenvalues alone.

At infinity the project uses the normalized standard modules and maps in [C 772–786](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L772-L786) and [C 794–823](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L794-L823). For the classical all-place interpretation use the following classical input. In the cuspidal realization the smooth compact-finite vectors of finite level have continuous bounded cuspidal representatives. For each archimedean parameter use the standard module surjection onto the local Harish-Chandra module in these conventions, with the blocks and nonincreasing real exponents of `HasRealParameter` or `HasComplexParameter`. Tensoring with fixed nonzero smooth compact-finite vectors at the other places realizes the map on automorphic functions, with Lie algebra action by right differentiation. These are additional local realization conventions for this comparison only.

We check that such a map lands in the required function space. Let $G^1$ be the determinant norm-one subgroup and $Z^1=Z\cap G^1$. We have $G=Z G^1$ using the split center $a(t)$ of §7.3. For vectors with the fixed unitary central character, the squared norm after restriction to $\mathrm{GL}_n(F)\backslash G^1$ is a fixed positive multiple of the squared norm on $\Gamma\backslash G$. Indeed the fibers are copies of $F^\times\backslash Z^1$, compact by §4, and integration over them gives this identity by the quotient integration formula. The squared absolute value is constant on each fiber. We use this comparison on continuous representatives throughout.

Choose a nonzero vector in $\sigma.\mathrm{fin}$ and transport it by §7.2. Its translates span a dense subspace of $\mathcal H_\pi$. On $G^1$ their restrictions lie in the restricted space of $\sigma$ by right invariance and the split central action ([C 127–130](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L127-L130), [C 675–680](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L675-L680)). Each classical vector in the preceding standard module construction restricts to a continuous square integrable cusp function in `SymplecticTransfer.C2`. The radicals are the upper right blocks by [C 90–91](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L90-L91) and [C 663–669](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L663-L669), and the integrals in [C 140–147](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L140-L147) are quotient constant terms. By the norm identity, the approximating finite sums of translates converge on the norm-one quotient in $L^2$. By relative closedness in `ClosedInv` ([C 149–155](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L149-L155)), its restriction belongs to the restricted space of $\sigma$. The matching split central character determines the extension uniquely. Thus the original vector belongs to $\sigma$.

The classical standard module maps therefore witness `Maps`. They intertwine the compact action and the indicated derivatives, and a linear map on the standard module can be extended linearly to the ambient function space as required in [C 772–778](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L772-L778). By `Words.Components.infinite` and `AutomorphicRepresentationsGL.T.LocInf` ([C 22766](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22766), [C 2473–2482](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L2473-L2482)), the parameter of any such witness equals the chosen `parR` or `parC` of $\sigma$ ([C 838–841](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L838-L841)). This gives the archimedean identification under the stated input.

## 8. Extraction of the conditional arithmetic inputs

### 8.1. One datum for all the constructions

In `Results.cusp_forms_equiv_irreducible_representations` ([C 37650–37656](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37650-L37656)) take `AG.WeilDeligneParameters` ([C 23218](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23218)) and its `AG.GlobalCorrespondence` conjunct ([C 23132–23133](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23132-L23133)). The quantifiers matter. `LocalLanglandsTheory.LanglandsGroup` gives **one** datum $D$ satisfying `Datum.IsLanglands` for all number fields and embeddings ([C 9890–9894](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9890-L9894)). For every such $D$ and every embedded number field $k$, the next clause gives `AG.Param.OverField D k` ([C 23120–23128](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23120-L23128)). Fix $D$ once. The underlying `Datum.Laws` ([C 9876–9888](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9876-L9888)) themselves contain strong correspondence and analytic conditions. We do not replace the hypotheses by mere existence of an abstract group.

Realize $F$ by its image $k$ in `CharactersWithLocalConditions.Fld`. Here `Gal k` is its pointwise fixing subgroup ([C 1002–1010](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1002-L1010)). Transport of primes by the field isomorphism preserves residue sizes and local completions, and transporting idèles preserves norms and the character in (1). Extensions are transported by extending the chosen embedding. With `LocalLanglandsTheory.inc` ([C 9954](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9954)), `Datum.H` ([C 9844](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9844)) and `AG.Transfer.Grp` ([C 22986–22988](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22986-L22988)) we have literally

$$
 L_k=\mathrm{Grp}(D,k)=(D.\mathrm{gal})^{-1}(G_k)\subset D.Z,
 \qquad p_k=D.\mathrm{gal}|_{L_k}.
$$

The fields `gal`, `onto`, `isOpen` of `LocalLanglandsTheory.Datum` ([C 9793–9811](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9793-L9811)) give surjectivity onto $G_k$ and continuity for the Krull topology since pointwise stabilizers of finite sets form an open basis at the identity. The same preimage formula defines $L_K$ for $k\subset K$. No compactness of $L_k$ is needed.

Use `AG.Param.Rep`, `Classes`, `mat` and `IsParameter` ([C 23053–23074](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23053-L23074)) throughout. The target `AG.Lift.U` is the complex unitary matrix group ([C 21914](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L21914)). The representation is a continuous homomorphism on $L_k$. The function `mat` on $D.Z$ extends the matrix by zero.

Fix the equivalence in `Param.Bijection.cuspidal` for each positive rank ([C 23082–23089](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23082-L23089)). Its target consists of classes for which **every** representative satisfies `WeilDeligneTheory.Irred` ([C 1149–1150](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1149-L1150)), the invariant complex subspace condition. The pairing with a cusp $\sigma$ is precisely `IsParameter` for the singleton $\{\mathrm{cf}(\sigma)\}$ of §7. The field `classes` identifies equality of classes both with unitary conjugacy and with `Param.Iso` ([C 23045–23046](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23045-L23046)), an invertible complex intertwiner on all of $D.Z$. Any intertwiner on $L_k$ works on the extension by zero. Thus distinct classical classes give inequivalent irreducibles, and each irreducible class gives a cusp. The field `Bijection.cuspidal` is essential for this irreducibility assertion. In the reverse direction an irreducible representative gives a class of irreducibles because all representatives are conjugate by `classes`.

The multiplicative equivalence of `Param.Characters` ([C 23109–23113](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23109-L23113)) supplies the rank one parameters on every field for this $D$. In degree one conjugation is trivial, so its singleton pairing and the class bijection make it consistent with the cuspidal equivalence on actual characters. For two unitary Hecke characters take their pointwise product as the third character in [C 23110](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23110). This gives multiplicativity, and idempotence gives the identity character.

Its last two clauses identify `twI` with tensoring by the scalar parameter and `Cusp.IsCC` with equality of determinant characters. Here `twI` maps the entries of a multiset by the twist of §7 ([C 6030–6034](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L6030-L6034)). More explicitly, for $A$ unitary and $\chi$ unitary, $Y=\mathrm{twI}(\chi,A)$ is unitary by §7.3 and has the same rank. Take parameters of both multisets by `Bijection.sums`. The equivalence at [C 23112](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23112) now applies, and restricting the matrix identity to $L_k$ gives the scalar twist. In particular for any $\rho$ the determinant is a continuous circle character and has a preimage by `Param.Characters`. These are the character compatibilities used in (A).

For the finite image assertion take **any** finite-dimensional continuous unitary $\rho$ of finite image, including a reducible permutation representation. Surjectivity in `Bijection.sums` gives a unitary isobaric multiset $B$ with `IsParameter` for this $\rho$. Apply two equivalences of `Param.Galois` ([C 23104–23107](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23104-L23107)) to this same pair. Finite image gives `AG.Artin.IsArtinType B` ([C 22680](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22680)), which gives $r$ satisfying `LocalLanglandsTheory.IsArtin` and

$$
 \rho(z)=r(p_k(z))\qquad(z\in L_k).
$$

This equality is pointwise. The condition at [C 9989](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9989) puts $G_k\cap G_M$ in the kernel of $r$ for a field $M$ finite over $\mathbb Q$. The normal closure of $kM/k$ gives a finite Galois quotient. Surjectivity of $p_k$ preserves the image with its actual permutation action. This is the descent used in §3.4 and §4. In particular the full three-dimensional parameter in §4 need not have finite image.

### 8.2. Geometric Frobenius and local compatibility

We give a construction directly from the correspondence package. By `WeilDeligneTheory.exists_over` and `ptV` ([C 1513–1518](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1513-L1518)) choose $\mathfrak P$ over $v$. By `Param.LocalMaps` ([C 23078–23080](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23078-L23080)) write it as $D.\mathrm{prime}(p,x)$ and use the homomorphism from the local Weil group times $SU(2)$ into $L_k$ specified there. The local point has the indicated field, prime and residue norm by `WeilDeligneTheory.Pt` and `ptP` ([C 1284–1304](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1284-L1304), [C 1520–1524](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1520-L1524)) and `GaloisComparison.qq` ([C 1103](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1103)).

Use the `AG.Words.LocalFields` conjunct of `AG.Words` ([C 22741–22743](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22741-L22743), [C 22784–22786](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22784-L22786)). In particular `WeilDeligneTheory.T.Weil.mem`, `uniq`, `mul` and `phi` ([C 2349–2355](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L2349-L2355)) and `AG.LocalConstantsAreDeligne` ([C 19589–19593](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L19589-L19593)) identify the powers and degrees of $\sigma=\mathrm{Phi}(k,\mathfrak P)$. In `CharactersWithLocalConditions.IsFrob` ([C 1018–1019](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1018-L1019)) the residue action is $x\mapsto x^{q_v}$. In `WeilDeligneTheory.Phi` ([C 1123–1133](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1123-L1133)) the inverse is taken. Thus $\sigma$ has degree $-1$ in `WW`, and for $j\ge1$ the degree of $\sigma^j$ is $-j$. Comparing `IsDeg` with `LocalLanglandsTheory.Deg` and `Datum.Weil` ([C 9801–9802](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9801-L9802), [C 9844–9851](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9844-L9851)), the same $\sigma^j$ satisfies $D.\mathrm{Weil}$ at degree $-j$ for $v$. Choose

$$
 z_v=D.\mathrm{loc}(p,x,\sigma,1).
$$

The homomorphism in `LocalMaps` gives $p_k(z_v)=\sigma$ and $z_v^j=D.\mathrm{loc}(p,x,\sigma^j,1)$. This choice precedes all tests of representations.

For each pair $A,\rho$ satisfying `IsParameter`, use `Param.Bijection.characters` ([C 23089](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23089)), specifically the equivalence with `LocalLanglandsTheory.IsAttachedParameter` ([C 9956](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9956)). The clause `Datum.Unr` ([C 9863](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9863)) gives on a cofinite set, for **all** $j\ge1$,

$$
 \operatorname{tr}(\rho(z_v)^j)=\sum_{\alpha\in\mathrm{satI}(A,v)}\alpha^j .
$$

The multiset size equals the rank there by `Bijection.rank` ([C 23086](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23086)), `Words.Components.unramified` and `satake` ([C 22770–22772](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22770-L22772)) and the multiset definitions of §7. There is also a direct size check. In `Datum.Unr` take $m=0$, the identity Weil element and $c=1$. The local homomorphism gives trace $n$ and the sum of the zeroth powers is the cardinality. Newton's identities applied to $j=1,\ldots,n$ now give equality of multisets. Intersecting two cofinite sets now gives the two traces at the same $z_v$. This also applies separately to each fixed auxiliary irreducible of §3.1. Only finitely many tests at a time are used for uniform approximation, so no common exceptional set over infinitely many tests is required.

For the second clause of (B) take $s=D.\mathrm{gal}(y)$ and $f=f(w/v)$ as in §4. The definitions `Datum.prime` and `Datum.loc` ([C 9846–9848](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9846-L9848)) give

$$
 D.\mathrm{prime}(p,xy)=s^{-1}\mathfrak P,\qquad
 y^{-1}z_v^f y=D.\mathrm{loc}(p,xy,s^{-1}\sigma^f s,1).
$$

Here $xy$ denotes multiplication in $D.Z$. Indeed $D.\mathrm{gal}(xy)=D.\mathrm{gal}(x)s$, so the comap defining the prime acquires the further inverse image by $s$. In `loc` the two inner occurrences of $s$ cancel against those in $s^{-1}\sigma^f s$, leaving the outer conjugation by $y$. By the coset cycle computation $s^{-1}\sigma^f s$ fixes $K$. On residues it is inverse to raising to $q_v^f=q_w$, hence has degree $-1$ for $K$ at the indicated prime. Explicitly, for `IsDeg` over $K$ take $a=0,b=1$ at the new prime. The `T.Weil` clauses above place it in the corresponding Weil group. Apply `Param.LocalMaps` there for $K$ and the same $(p,xy)$, so the value of `loc` lies in $L_K$. By `Param.Characters` ([C 23111](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23111)) the determinant of the rank one parameter, equal to its sole entry, is $\chi_w$ applied to `weilReciprocityMap` of this element. The field `WeilDeligneTheory.T.Rec.val` ([C 2380–2385](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L2380-L2385)) gives valuation `WithZero.exp (-1)` in the convention of `Unif` ([C 1321](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1321), [C 3963](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L3963)). The reciprocity image is therefore a uniformizer, and every choice gives $\chi_w(\varpi_w)$ for unramified $\chi_w$. This proves (B) with the claimed direction of Frobenius. In particular for $|\cdot|^{-iu}$ the value is $q_v^{iu}$.

### 8.3. Prime sums and the distinct joint distribution statements

The analytic input (P) is already contained in the assumed dictionary. Take `AG.AutomorphicFormDictionary` ([C 22177](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22177)) through `Dict.OverField.primes` ([C 22173](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22173)) to `AG.Dict.Primes` ([C 22159–22160](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22159-L22160)). Set $A$ equal to a unitary singleton and take the finite-place function in (11), assigning zero at ramified places. Alternatively use $\chi_r(h_v)$ directly by §8.2. The cofinite equality required in `Primes` suffices for either choice. By `MS.PrimeSum` ([C 19933–19934](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L19933-L19934)) and `MS.expImaginaryMul₂` ([C 19688](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L19688)) we get

$$
 \sum_{q_v\le x} a_v\log q_v
 =\sum_{u\in\mathrm{poles}(A)}\frac{x^{1+iu}}{1+iu}
   +O_A(\sqrt x\log^2 x)
$$

for the fixed choice of coefficients, with the implied constant allowed to depend on that choice. Bounded norm gives a finite set of primes, so the finite-support summation is the ordinary sum. In `AG.poles` and `NormPowers` ([C 21810–21820](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L21810-L21820)) the multiplicity of $u$ is the count of `normPower k (-(u * I))`. For a singleton of degree greater than one this count vanishes by rank. In degree one the line of a character determines that character by normalization at the identity. Thus the sole possible contribution is from $|\cdot|^{-iu}$ itself, with $u$ unique by surjectivity of the idèle norm. Its value at a uniformizer is $q_v^{iu}$, and the summand uses $x\exp(iu\log x)$. Since $\sqrt x\log^2 x=o(x)$, this gives exactly (3). In particular the trivial character has exactly the zero frequency and gives the prime ideal asymptotic used in §3. No uniformity over irreducibles is asserted.

For comparison, a separate route to joint statements uses `Results.grandRiemann` ([C 37736](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37736)), specifically the type of `Results.riemann_hypothesis_automorphic_and_sato_tate` ([C 37664–37670](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37664-L37670)). Its field clause gives `AG.Joint.Twists k` and for **every** $D$ with `D.IsLanglands` gives `AG.Name.OverField D k`. In this last definition `AG.Joint.Sums D k` is a separate conjunct preceding the geometric conditions ([C 25491–25496](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L25491-L25496), [C 25540–25544](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L25540-L25544)). The namespaces at [C 25385–25398](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L25385-L25398) use precisely `AG.Param`, `Transfer.Grp` and `Lift.U` as above. There is no comparison between two independently chosen groups or two different Frobenius conventions.

In detail, `Joint.IsFrobenius` uses degree $-1$, and `family`, `image` and `toImage` form the common representation and its image closure ([C 25400–25413](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L25400-L25413)). The fields `Joint.Sums.frobenius` and `satake` ([C 25450–25452](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L25450-L25452)) allow one choice for all coordinates and identify `MS.unitaryMatrixEigenvalues`, the roots of the characteristic polynomial ([C 19674–19678](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L19674-L19678)), with `satI` at spherical places. The choice in §8.2 satisfies `IsFrobenius` with $c=1$. The field `joint` ([C 25454–25455](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L25454-L25455)) gives `Joint.Chebotarev` for every finite family. This in turn gives `Joint.Distribution` for every such simultaneous choice ([C 25415–25425](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L25415-L25425)). Its `logarithmic` field tests continuous class functions with weights $(\log q_v)/q_v$ divided by $\log x$ by `Joint.HasLogarithmicMean` ([C 25347–25348](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L25347-L25348)). There is no `Untwisted` condition on this field.

The field `Distribution.natural` relates `MS.Equidistributed` ([C 19936–19939](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L19936-L19939)) to `Joint.Untwisted`, excluding nonzero norm frequencies from the image characters. In [C 25415](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L25415) the exponent is $it$, which corresponds to $u=-t$ here. The predicate `MS.Equidistributed` includes both ordinary convergence on continuous class functions **and** a `PrimeSum` estimate with main term $x$ times the dimension of the fixed subspace ([C 19700](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L19700)) for every continuous finite-dimensional complex representation. The ordinary convergence proved in §3 for $b=0$ uses only (3) and makes no such error estimate. The last clause of `Sums.joint` supplies this exclusion under `Joint.IsNormalised` in each coordinate ([C 25402](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L25402), [C 25454–25455](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L25454-L25455)). `Joint.Twists` and `MS.Sato2.twist` ([C 25430–25431](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L25430-L25431), [C 20729](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L20729)) give the multiplier $q_v^{-it}$ at almost all places for each fixed twist by $|\det|^{it}$. Unitarity alone does not impose this normalization. Section 3 works directly with (3), so the proof requires neither this second package nor natural equidistribution of an unnormalized family.

### 8.4. Strong and weak induction

For a unitary cusp over $k$ and a Hecke character over $K$, the cofinite polynomial version (1) is `AutomorphicTensorProduct.IsWeakAutomorphicInduction` ([C 6050–6053](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L6050-L6053)) for the two singletons. In `below`, `und` and `fd` ([C 6003–6008](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L6003-L6008)) the contraction is confirmed by `Words.Components.below` ([C 22773](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22773)). Since $q_w=q_v^{f(w/v)}$, the integer logarithm gives $f(w/v)$ and `Polynomial.expand` substitutes $X^{f(w/v)}$. The product is finite. A cofinite exception over $K$ removes only finitely many places below it.

Here the character may be a quasi-character. Its line `chV` has central character $\chi$ in degree one. By `Words.Components.character`, `LocalComponentsAdmissible` and `IsLocalCentralCharacter` ([C 22769](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22769), [C 2464–2468](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L2464-L2468), [C 903–904](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L903-L904)), its local action on scalars is $\chi_w$. Every local element in degree one is scalar. At spherical places `HeckeM` presents the representation as a subquotient of the degree one principal series, where the whole group is the Borel and the half modulus is trivial. Thus the unique Satake value is $\chi_w(\varpi_w)$ even without unitarity. Together with (11) and the **multiset** equality preceding it this proves the weak comparison. The modulus argument of §4 then forces unitarity whenever (1) holds.

For the all-place reading, first take $\chi$ unitary. Use `Param.OverField.extensions` ([C 23120–23128](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23120-L23128)) and `AG.Param.Extensions` ([C 23095–23098](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23095-L23098)). For $h:k\subseteq K$, `LocalLanglandsTheory.Emb k K` ([C 9974](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9974)) is the left coset space of $G_K$ in $G_k$ because $G_K\subseteq G_k$. It need not be a quotient group. Use the representatives $y_a$ lifting the chosen coset representatives $a.\mathrm{out}$ as required there. They are in $L_k$ and give the cosets of $L_K$. For a singleton $A$ over $k$ with parameter $\rho$ and the singleton $B$ of $\chi$ over $K$ with parameter $\tau$, the induction equivalence is

$$
 \begin{aligned}
 &\mathrm{Transfer.IsInduction}(h,B,A)\\
 &\quad\Longleftrightarrow\quad
 \mathrm{Param.Iso}\bigl(\mathrm{mat}(\rho),
 z\mapsto(\mathrm{mat}(\tau)(y_a^{-1}zy_b))_{a,b}\bigr),
 \end{aligned}
$$

where we suppress the single rank one row and column index. The functions in `Iso` are on **all** of $D.Z$. In §4 the matrix $X$ with columns $\rho(y_a)e$ is invertible since the lines form a direct sum. Take $Y=X^{-1}$. Equation (7) gives $\mathrm{mat}(\rho)(z)X=XM(z)$ on $L_k$. For $z\notin L_k$, no $y_a^{-1}zy_b$ lies in $L_K$ and both sides are zero by `Param.mat` ([C 23063](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23063)). This proves precisely the required `Iso`. Conversely restricting an `Iso` gives (7) up to equivalence. In the reverse direction of Proposition 3 the constant intertwining matrix obtained by character comparison still intertwines the two matrix functions extended by zero. Thus for this very $K$ and $\chi$ the weak and all-place predicates agree. The existence of some system of lines alone would not specify the inducing pair.

Here is the scope of that all-place predicate. The fields `fin`, `real` and `complex` of `AG.Transfer.IsInduction` ([C 22927–22930](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22927-L22930)) are equalities of the project's local parameters.

- At a finite place $v$, `indFin` sums over **all** $w\mid v$ ([C 2571–2580](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L2571-L2580)). For $x=\mathrm{ptV}(k,v)$ and $y=\mathrm{ptV}(K,w)$, the choice $s=\mathrm{mv}(x,y)$ satisfies `Ov` by contraction and `T.Weil.mv` ([C 1490](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1490), [C 4655–4658](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L4655-L4658), [C 2365](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L2365)). At the common prime $y.P$, the Weil group for $K$ has finite index in that for $k$ by `T.Weil.sub`, applied with the point of $k$ at $y.P$. Conjugation transports back to $x.P$ by `T.Weil.conj` ([C 2357–2361](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L2357-L2361)). The zero extension of a character and the left coset sum in [C 1141–1144](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1141-L1144) and [C 1184–1187](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1184-L1187) give the induced character. In `induceIndecomposable` ([C 1487–1488](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1487-L1488)), `Words.Parameters.induction` and `bounded` ([C 22745–22752](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22745-L22752), [C 22785](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22785)) ensure that the chosen constituents sum to this transported character and are determined by it. The second index of the indecomposable and the real exponent are retained. This is the local induction operation in the parameter convention of §7.4.
- At a real place the sum takes the real contributions over it and induces the complex ones. On a complex character with angular weight $m$ and exponent $z$, `weilInductionComplexReal` uses $|m|$, $\operatorname{Im}z$ and the real shift $\operatorname{Re}z$. Weight zero gives both signs by `RI.D` ([C 385–386](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L385-L386), [C 2584–2585](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L2584-L2585)). The `complex` clause runs over **every** embedding $\tau:k\to\mathbb C$ and sums over its extensions. For real $\tau$ it uses restriction of the real parameter to the complex Weil group. For a conjugate complex embedding the angular weights change sign ([C 825–828](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L825-L828), [C 1768–1771](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1768-L1771), [C 6087](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L6087), [C 9926–9928](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9926-L9928)).

Even if the **all-place** predicate is imposed first with an arbitrary quasi-character, it forces unitarity in this problem. Write $\chi=\chi_0|\cdot|^b$ with $\chi_0$ unitary and $b$ real. For every unitary singleton the real exponents at every finite place are zero. Indeed `LocalMaps` realizes the prime of `ptV` as $D.\mathrm{prime}(p,x)$, and `IsParameter.finite` ([C 23067–23069](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23067-L23069)) gives precisely that multiset at the resulting `ptP`, which is the same point. In particular this applies to the target cusp and to $\chi_0$. The line of $\chi$ is the `twAbs` twist of the line of $\chi_0$ by `NormPowers` ([C 21816–21819](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L21816-L21819)). By `Words.Components.parameters`, `T.ParOps` and `Loc.shift` ([C 22767](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22767), [C 2535–2539](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L2535-L2539), [C 337–339](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L337-L339)), its finite parameters have real exponent $b$. Each summand in `indP` retains that exponent. The target multiset is nonempty since its parameter dimension is three by `ParOps`. Equality therefore forces $b=0$. The only global parameter over $K$ used in this reduction is that of $\chi_0$.

Consequently the two project predicates and (1) agree here for every cubic extension and every inducing character. For the classical all-place interpretation use §7.4, with geometric Frobenius corresponding to a uniformizer. In the direction from classical local induction to (1) one can see the implication already at good places. For the unramified extension $K_w/F_v$, Frobenius acts on the local Weil cosets by one cycle of length $f(w/v)$ and inertia acts trivially in the induced representation of the unramified character. The cycle determinant from §4 gives the factor in (1). Thus unitarity follows before using the reverse comparison, which only needs §7.4 for unitary inputs.

For arbitrary isobaric inputs one may additionally assume the `AG.Transfers` conjunct of `Results.base_change_induction_strong_artin` ([C 37639–37641](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37639-L37641), [C 23021–23022](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23021-L23022)). Its `AG.Transfer.Induction` via `ForAll` ([C 22936](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22936), [C 22944–22945](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22944-L22945)) identifies `Transfer.IsInduction` with `IsWeakAutomorphicInduction` for every extension, without a unitarity restriction. For the theorem formulated by (1) this extra assumption is unnecessary.

## Lean companion

[WaljiDensity.lean](WaljiDensity.lean) treats the finite example in §6.2. It assumes a field with decidable equality, $2,3\ne0$ and an element $\omega$ satisfying $1+\omega+\omega^2=0$. The theorem `WaljiDensity.cyclic_only_counterexample` checks the pair of inequivalent irreducible imprimitive actions, their nonnormal induction model and the obstruction to cyclic induction even after pullback along a surjection. Exactly 30 of 108 group elements distinguish their traces. Both actions are induced from a subgroup of index three, so this example concerns only the cyclic interpretation.

The scalar specialization to the complex numbers, field realization, automorphic transfer, compact group argument and prime density law are outside this formalization.

## References and scope

Page and theorem references above use these preprint versions. Journal details identify the publications.

- **Kimball Martin and Nahid Walji**, [*Distinguishing finite group characters and refined local-global phenomena*](https://arxiv.org/abs/1607.07586v2), arXiv:1607.07586v2, 1 January 2017. [*Acta Arithmetica* **179** (2017), no. 3, 277–300](https://doi.org/10.4064/aa170120-1-5). The projective classification used here is the list in [§5.1, pp. 10–11](https://arxiv.org/pdf/1607.07586v2#page=11), where the authors cite Blichfeldt and Miller–Blichfeldt–Dickson. Their [Proposition 5.1 and the end of §5.2, p. 13](https://arxiv.org/pdf/1607.07586v2#page=13) already give equality restrictions in the simple case and the lower bound $10/27$ when both projective groups are among the three solvable types.
- **Nahid Walji**, [*A conjectural refinement of strong multiplicity one for GL(n)*](https://arxiv.org/abs/1812.11232v3), arXiv:1812.11232v3, 21 November 2020. [*International Journal of Number Theory* **17** (2021), no. 7, 1583–1598](https://doi.org/10.1142/S1793042121500494).
- **`constantterm/gln`**, [`Challenge.lean` at revision `9924a353b78b2920c20fdf585ae0e302d6206451`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean). The line links in §§7–8 identify the conditional statements and conventions. The argument is a mathematical implication under those inputs and the stated classical background. It makes no claim about priority or the strongest unconditional results.
