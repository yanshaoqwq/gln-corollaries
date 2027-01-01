# Prescribed Frobenius angles, excess Picard rank and interval discrepancy

**yanshao**  ·  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

> All contributions to these manuscripts and their accompanying original code were made by GPT-6.3 Astra. No human has reviewed the work. yanshao is listed as author in name only.
>
> 声明：均由gpt6.3astra贡献，未经人工审核，作者仅挂名。

[Index](../README.md) · [Original file](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/K3SparsePicard/SparsePicard.md) · [PDF](../papers/01-SparsePicard.pdf)

Research draft, 31 December 2026. The arithmetic theorems below are conditional on the stated analytic input. The compact-group estimates are independent of that input.

## 1. Questions and results

Costa and Tschinkel [CT, §1 and §3, Examples 1 and 2, Fig. 1] give numerical evidence for a Lang–Trotter prediction. For each of two specified smooth quartic K3 surfaces over $\mathbb Q$, the fraction $\gamma(X,B)$ of primes up to $B$ of good reduction with **geometric** Picard number greater than two should be asymptotic to $c_X B^{-1/2}$, with $c_X>0$. Both surfaces have geometric Picard number one in characteristic zero. The passage from one to two is forced.

Pham [P, §8(4)] asks for effective interval discrepancy for general $X/K$ beyond the cases of [P, Thm 1.6]. His §8(5) asks for lower bounds on excess jumps. These are separate questions. We give a conditional interval theorem and a power-saving upper bound for excess jumps. We do not prove the predicted asymptotic, a lower bound on the number of jumping primes, or priority.

Write $q_v=Nv$, $\pi_K(B)=\#\{v:q_v\le B\}$, and
$$
  L(B)=\frac{\log(2B)}{\sqrt B}.
$$
We work with $B\ge 3$. All prime counts omit a fixed finite set including bad places. Normalizing by all primes or by the remaining primes changes the proportions by $O(1/\pi_K(B))$. Constants can depend on the fixed variety, ground field, realization and auxiliary prime. The input **(H)** is specified in §2.

**Theorem A.** Let $X/K$ be a K3 surface over a number field, with geometric Picard number $\rho$, $\dim T=22-\rho=2r+1$, $r\ge1$, and connected algebraic monodromy group $\mathrm{SO}(T)$ on the transcendental part $T$ of $H^2_{\rm et}(X_{\bar K},\mathbb Q_\ell)(1)$. Here we impose **(H)** for $U=T$ and a good auxiliary prime as in §2. The group condition refers to the identity component of the Zariski closure. The full group may be disconnected. Under **(H)**, for $1\le k\le r$,
$$
 \frac{\#\{v:q_v\le B,\ \rho(X_{\overline{\kappa(v)}})\ge\rho+1+2k\}}{\pi_K(B)}
 \ll_X L(B)^{1/(2r+1-k)}.                                      \tag{1}
$$
In particular for the two quartics
$$
 \gamma(X,B)\ll_X B^{-1/40}(\log(2B))^{1/20}.
$$
For comparison, [P, Thm 1.4(b), (1.6)] states a count $\ll B^{210/211}(\log B)^{-207/211}$ in dimension 210, giving a proportion $\ll B^{-1/211}(\log B)^{4/211}$. That preprint uses a different package of hypotheses. The comparison is of exponents.

There is a refinement for specified multiplicities. Normalize to $V=T\otimes\det T$. Apart from the compulsory eigenvalue $1$, write the eigenvalues as $e^{\pm i\theta_j}$ for $1\le j\le r$. Prescribe $k$ angles $s=(s_1,\ldots,s_k)$ up to permutations and independent signs, allowing repetitions. Put
$$
 b(s)=\#\{i:s_i=0\}+
       \#\{i<j:s_i=s_j\}+\#\{i<j:s_i=-s_j\}
$$
with equalities modulo $2\pi$, and $d_k=k(2r-k)$. The proportion of matches is
$$
 \ll_{X,s} L(B)^{(k+2b)/(d_k+k+b)}.                              \tag{2}
$$
The same bound holds for matches within $L(B)^{1/(d_k+k+b)}$ radians of the prescribed angles. For exact matches one may optimize over all nonempty subtuples. For approximate matches one may use a subtuple at the same radius only if that radius is no larger than the subtuple's own stated radius. For $r=10$ one additional pair at $+1$, giving multiplicity at least three including the compulsory eigenvalue, has bound $L(B)^{1/7}$. At $-1$ there is no short root vanishing in type $B$, and the single-pair bound is $L(B)^{1/20}$.

More generally the upper bound for a match within any given $0\le R\le 1$ is
$$
 \ll_X \min_{\varnothing\ne s'\subseteq s}
       \max\{R,L(B)^{1/(d_{k'}+k'+b')}\}^{k'+2b'},
$$
with the fixed arithmetic data also allowed in the implied constant. The minimum runs over index subtuples with $k'=|s'|$, $b'=b(s')$.

**Theorem A′ (local counts, including collisions).** Keep the assumptions of Theorem A. Let $A_{s,R}$ denote the event of a match within $R$ in each assigned coordinate, using distinct indices. Let $\mu$ be Haar probability on $\mathrm{SO}(2r+1)$. Write $\Phi_k^+$ for $e_i$ and $e_i\pm e_j$ on the first $k$ coordinates ($i<j$ for pairs), and put
$$
 Q_R(s)=\prod_{\alpha\in\Phi_k^+}
           (R+|2\sin(\alpha(s)/2)|).
$$
For $R\to0$, uniformly in moving $s$,
$$
 \begin{split}
 \mu(A_{s,R})&\asymp_r R^k Q_R(s)^2,\\
 \frac{\#\{v:q_v\le B,\ g_v\in A_{s,R}\}}{\pi_K(B)}
   &\sim \mu(A_{s,R})
     \quad\text{if}\quad L(B)=o\big(R^{d_k+k}Q_R(s)\big).
 \end{split}                                                     \tag{2a}
$$
Here $g_v$ is the normalized class for $V$. The notation counts places, including different places of the same norm. For $x\le a<b\le 2x$ the corresponding proportion among places with $a<q_v\le b$ has the same asymptotic under $L(x)=o(h R^{d_k+k} Q_R(s))$, where $h=(b-a)/x$.

One may in addition require that **every** angle, including each assigned angle, avoid a fixed finite set $F$ exactly. More precisely one may exclude a $2R$-neighborhood of $F$ on free coordinates and an $o(R)$-neighborhood on assigned coordinates, for at least one witnessing assignment. The **centers** $s_i$ can still belong to $F$. Taking $F=S_r$ from §3 gives the same main term with no additional torsion pair. Thus among matches the proportion with geometric Picard number $\rho_v=\rho+1$ tends to one, by specialization and Tate as in §3. This distinction matters even for $k=r$, when there are no free coordinates.

For fixed $s$ one has $\mu(A_{s,R})\sim c_{r,s}R^{k+2b}$ with $c_{r,s}>0$ given in §4.1. The full-interval condition simplifies to $L(B)=o(R^{d_k+k+b})$. For a single nonzero angle in the quartic examples this gives an asymptotic at radius $B^{-1/40+\sigma}$, $0<\sigma<1/40$. At zero the corresponding threshold is $1/42$ and the main term is cubic in the radius.

**Theorem B (sharpness for separate character estimates).** Let $G=\mathrm{SO}(2r+1)$ be compact. For a probability measure $\nu$ on its conjugacy classes impose
$$
   \left|\int \chi_\lambda\,d\nu\right|\le \varepsilon\dim V_\lambda
       \quad(\lambda\ne0).                                        \tag{3}
$$
For any fixed regular tuple $s$ ($b(s)=0$), the largest possible mass of the exact match event is
$\asymp_{r,s}\varepsilon^{1/(2r+1-k)}$ as $\varepsilon\downarrow0$.
The same order holds for the union with at least $k$ angles in the finite torsion list of §3.

For **one angle** the following estimate is uniform in $s$, including $s$ approaching zero. Write $\gamma=|2\sin(s/2)|$ and take the unique $u>0$ satisfying $u^{2r}(\gamma+u)=\varepsilon$. For $0\le R\le1$,
$$
   \sup_{\nu\ {\rm satisfying}\ (3)}\nu(A_{s,R})
        \asymp_r (R+u)(\gamma+R+u)^2.                            \tag{3a}
$$
In particular at $s=0$ the largest possible atom of the angle event has order $\varepsilon^{3/(2r+1)}$. For a single moving angle and also for every fixed regular tuple the transition scale in (2a) is optimal up to constants in model (3) with $\varepsilon$ in place of $L(B)$. The lower bounds concern probability measures. They impose no integrality or compatibility between Frobenius classes at different primes.

**Theorem C (intervals including atoms).** Let $U$ be a fixed semisimple geometric realization of weight zero over a number field as in §2, with compact group $G$ of real dimension $d$. Write $\mu$ for Haar probability. Let $A\subseteq G$ range over conjugacy-invariant semialgebraic sets of fixed bounded format in matrix coordinates, allowing real coefficients to vary. For $x\le a<b\le 2x$, put $h=(b-a)/x$ and $E=L(x)$, $x$ sufficiently large. Under **(H)**, if $d>1$ then
$$
 \left|\sum_{a<q_v\le b}\left({\bf1}_A(g_v)-\mu(A)\right)\right|
 \ll \frac{x}{\log x}\,h^{(d-1)/(d+1)}E^{2/(d+1)}
                 \quad (h\ge E).                               \tag{4}
$$
Consequently, for the sharp cutoff $q_v\le B$, the discrepancy in probability is
$$
 \ll
 \begin{cases}
  L(B)^{2/(d+1)} & d>1,\\
  B^{-1/2}\log^3(2B) & d=1,\\
  B^{-1/2}\log^2(2B) & d=0.
 \end{cases}                                                   \tag{5}
$$
The same statements hold for any conjugacy-invariant Borel family with the uniform boundary estimate in §6. In particular they apply to all real intervals in the trace of the transcendental representation of a K3 surface over any number field, with no connectedness or endomorphism-field restriction. In dimension 210 the first line is $O_X((\log^2(2B)/B)^{1/211})$. The short-interval scale in (4) is relative to $x/\log x$. When $h/E\to\infty$ it also gives discrepancy $o(1)$ relative to the number of primes in the interval, using the trivial-character version of the prime estimate below.

More generally, if the right side in (12) is $O(t^\alpha)$ for a fixed $0<\alpha<d$, the right side of (4) can be replaced by
$$
  \frac{x}{\log x} h^{(d-\alpha)/(d+\alpha)}
                E^{2\alpha/(d+\alpha)}.                         \tag{5a}
$$
A bounded-format family of closed subsets of codimension at least $\alpha$ satisfies this hypothesis when $\alpha$ is an integer in this range. Conjugation invariance is retained.

The proofs use the following observations. A restriction on $k$ eigenangles only requires $k$ large coordinates in the Weyl dimension product. At a singular tuple the alternating denominator saves additional powers. For the converse a sublevel count for the dimension product controls all low-cost Fourier modes, including modes close to chamber walls. For general sets one can vary the angular degree with the width of a smooth prime interval, then sum the boundary intervals geometrically.

## 2. Arithmetic input and uniformity

Fix an embedding $\iota:\overline{\mathbb Q}_\ell\simeq\mathbb C$. Work with a semisimple continuous representation $U$ of $G_K$ over $\overline{\mathbb Q}_\ell$, defined over a finite extension of $\mathbb Q_\ell$, unramified off a fixed finite set, crystalline above $\ell$, pure of weight zero at good places for $\iota$. We use geometric Frobenius and take its semisimple part in forming $g_v$, whether or not Frobenius itself is semisimple. For a smooth projective variety one can choose $\ell$ so all places above it have good reduction and use semisimplified $H^{2i}(i)$ or a summand. Restriction to the transcendental piece in degree two uses the divisor subspace and the intersection pairing. Semisimplifying does not change characteristic polynomials. The category of crystalline representations is stable under subquotients.

Let $\mathcal G$ be the Zariski closure on $U$, transported to $\mathbb C$ via $\iota$. Its identity component is reductive by semisimplicity and faithfulness. Let $G$ be a maximal compact subgroup, in unitary coordinates. We use the algebraic monodromy definition at this fixed $\ell$. Every semisimple good Frobenius class gives a unique conjugacy class $g_v$ in $G$. Indeed its powers have relatively compact closure by purity, compact subgroups conjugate into a maximal compact, and complex conjugacy of unitary elements restricts to compact conjugacy by polar decomposition. These facts hold for complex reductive groups with finitely many components. One may also use polar decomposition in a faithful self-adjoint realization. A component meets the maximal compact and the positive factor is in the identity component. Haar law here always means the law for this actual group, with all its components. No choice of a connected cover or averaging over a larger orthogonal group is implicit.

**(H).** For every irreducible nontrivial constituent $W$ of the mixed tensors of $U$ and $U^\vee$, use the usual local Weil–Deligne Euler factors and Artin conductor and the usual Hodge gamma factors with conjugate symmetry for weight zero (19554–58 and 19572–78 of the fixed statement file). Assume the completed standard function is entire of order at most one, satisfies the unitary functional equation and RH, with weight-monodromy purity at the finite places. Include the corresponding pole-cleared RH statement for the trivial representation when estimating prime totals. It suffices to have these assertions separately for each constituent. We assume no character-sum estimate uniform in the weight.

**Source and interpretation.** We use the classical meaning of the pinned [GL] [constantterm/gln](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451) package as project input. In its [Challenge.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37661-L37662) the most direct route is Results.galois_to_automorphic, specifically Field.PureRepresentations (24284–85) with $w=0$ and the local data in Results.words (37621 ff.). The relevant definitions are as follows.

* Geometric (23677–81) requires continuity, finite ramification and de Rham at $\ell$. IsPure (24164–67) uses inverse arithmetic Frobenius. Each tensor constituent is geometric and pure by the preceding assumptions. Compact irreducibles in these tensor spaces correspond to algebraic constituents by Zariski density of the maximal compact, and irreducibility survives restriction to the Galois image by its Zariski density. Changing scalars through $\iota$ preserves these algebraic decompositions.
* IsLFunction and IsGaloisSide (24241–64) identify the isobaric representation, cuspidality for irreducibles, Serre factors and Tate multiplicity. IsTateMultiplicity (24169) at weight zero counts trivial constituents. It is zero for the characters we estimate, including nontrivial one-dimensional characters. IsCompatible (24249–56) includes purity and conductor in the number-field chart. See also IsSerreFactors (19564–78), HasArtinConductor (19619–23), and Place.IsCompatible (31992–32002) for local parameters and Hodge–Tate weights.
* IsCompleted (24158–62), Completes (9833–36) and IsAnalytic (24175–77) give the completion, functional equation, critical line and order bound. The standard automorphic RH route also appears in Results.riemann_hypothesis_standard_and_pairs (37634–37), GrandRiemannIsobaric and GrandRiemannCuspidal in Results/Clauses/LFunctions/GrandRiemannHypothesis/Statement.lean. The pure-geometric clause already packages the zero statement needed here. We do not require a separate quantitative Sato–Tate theorem.

These line references index statements. The challenge with placeholders supplies no proof. The solution entry is Results/All.lean with comparator.json. This paper neither reconstructs the upstream proof nor certifies the translation to classical conventions.

**Uniform local bounds.** Suppose $W$ occurs in tensor degree at most $D$, with $n=\dim W$. Its gamma factors in real notation have $[K:\mathbb Q]n$ shifts, nonnegative integers $O_U(1+D)$. Indeed the Hodge–Tate weights add, dualize by negation and pass to subquotients. Weight zero pairs the two indices as $p,-p$, giving real shifts $|p|, |p|+1$ for a complex gamma factor and $0$ or $1$ on real middle lines. At a bad $v\nmid\ell$ wild inertia acts through a fixed finite quotient on $U$ (it is pro-$p$ with $p\ne\ell$, while a stable lattice has an open pro-$\ell$ congruence subgroup), so above a fixed upper break it acts trivially on every mixed tensor and subquotient. The Swan exponent is bounded by that break times $n$, and the tame term including the monodromy correction is at most $n$ (the codimension of $(\ker N)^I$). At $v\mid\ell$ crystallinity gives unramified Weil–Deligne data. Thus $\log C_W\ll_U n$ including the discriminant factor. The inverse roots on $(\ker N)^I$ have absolute value at most one, by weight zero and local purity. At good places this also follows directly from compactness.

**Smooth prime lemma.** Compare the sharp-cutoff character estimate for abelian varieties in [BFK, Proposition 2.5]. We keep track of the prime smoothing width explicitly. Suppose $0<\delta\le1$ and $w$ is supported on an interval of length $O(\delta)$ in $[1/2,3]$, with $|w^{(j)}|\le C_j\delta^{-j}$ for $0\le j\le4$. For every such nontrivial character,
$$
 \left|\sum_v w(q_v/x)\log q_v\,\chi_W(g_v)\right|
       \ll_{U,C_j} n\sqrt x\log(3+D+\delta^{-1}).                 \tag{6}
$$
For the trivial character subtract $x\int w(t)\,dt$ inside the absolute value. The fixed exceptions to the prime sum are as above.

Here are details of the uniform estimate. For the pole-cleared completion centered at $1/2$, the real part of its logarithmic derivative at $2+it$ is the sum over zeros of $(3/2)/((3/2)^2+(t-\gamma)^2)$. To see cancellation of the real Hadamard constant, take the genus-one product centered at $1/2$, first dividing out any central zeros. All nonzero shifted zeros are imaginary, and the functional equation makes the logarithmic derivative at the center purely imaginary after this division. Restoring central zeros gives the stated identity. The Euler product at 2, the conductor bound and Stirling therefore give $O_U(n\log(3+D+|t|))$ zeros per unit interval, with multiplicities.

The Mellin transform satisfies $|\widetilde w(\sigma+it)|\ll \delta(1+\delta|t|)^{-4}$ for $-1/2\le\sigma\le2$ by integration by parts. Shift the integral of $-L'/L(s)\,x^s\widetilde w(s)$ from 2 to $-1/2$. For clarity, for each fixed representation choose horizontal lines with heights in successive unit intervals avoiding the neighboring ordinates by $\gg 1/(1+n\log(3+D+|t|))$. Subtract the completed logarithmic derivative at $2+it$ in the Hadamard expansion. Zeros within distance two in ordinate contribute $O((1+n\log(3+D+|t|))^2)$ and the rest sum with inverse-square tails. This makes the horizontal integrals tend to zero. The RH residues cost the right side of (6) since the weighted unit counts sum against $\delta(1+\delta|t|)^{-4}$. The only possible trivial-zero contribution crossed is at zero, of size $O_K(n)$, and the pole at 1 gives the stated main term. On the new line the functional equation, absolute convergence at $3/2$ and Stirling give $O_U(n\log(3+D+|t|))$ for the logarithmic derivative. The half-integer line stays away from gamma poles. Finally
$\sum_{q_v^j\le3x,\ j\ge2}\log q_v\ll_K\sqrt x$
by the rational Chebyshev bound, summing $j=2$ separately. The fixed omitted primes cost $O_U(n\log(2x))$. This proves (6).

For **unweighted** smooth sums one may absorb $\log x/\log(xt)$ in $w(t)$ and divide by $\log x$ for $x$ large. The same support and derivative estimates hold with fixed constants.

## 3. From Picard jumps to a finite list of angles

For a K3 surface the geometric divisor subspace in $H^2(1)$ is nondegenerate with finite Galois image. At a good place of residue characteristic different from $\ell$, smooth proper base change, specialization and the injective divisor cycle map give
$$
 \rho(X_{\overline{\kappa(v)}})-\rho
 \ \le\ \#\{\text{root-of-unity eigenvalues on }T\}
$$
with algebraic multiplicities. Indeed each divisor class over the algebraic closure of a finite field descends to some finite extension. No converse to the cycle map is needed for this inequality.

For the **lower** inequality $\rho_v\ge\rho+1$ in odd transcendental dimension, omit residue characteristic two. Some power of Frobenius has a nonzero fixed vector on the orthogonal complement of the divisor subspace, since the original orthogonal matrix has an eigenvalue $1$ or $-1$. One may further enlarge the finite residue field to fix the original divisor classes. The Tate theorem over this finite extension [MP, Thm 1, see also KMP, Thm 2 with the published erratum] supplies the additional divisor. This needs only an eigenvector, without any Frobenius semisimplicity assumption. In particular absence of extra torsion pairs forces equality.

Under the hypothesis of Theorem A put $\eta=\det T$. Since $2r+1$ is odd, $g\mapsto(\det g)g$ takes $\mathrm O(2r+1)$ onto $\mathrm{SO}(2r+1)$ and fixes the special orthogonal group. Since $\eta=\bigwedge^{2r+1}T$, tensor degree $D$ in $V$ costs at most $(2r+2)D$ in $T$. The Zariski closure for $V$ is thus exactly $\mathrm{SO}(2r+1)$. Multiplying by $\pm1$ preserves torsion. The normalized characteristic polynomial is rational by the good reduction zeta polynomial and division by the rational characteristic polynomial on the geometric Néron–Severi group. The twist also preserves rationality. Every torsion eigenvalue therefore has order $m$ with $\varphi(m)\le2r+1$. This gives a fixed finite list $S_r$ of angles. For example $\varphi(m)^2/m\ge1/2$ follows prime power by prime power, so it suffices to test $m\le2(2r+1)^2$. The compulsory $1$ and inverse pairs now give the necessary torsion condition for (1). For the quartics $\rho_v>2$ forces at least two torsion eigenvalues on $T$. Their number is odd, hence at least three, so the $k=1$ angle bound applies without invoking Tate for this implication. When the torsion spectrum has exactly one extra pair, rationality of the whole torsion part restricts that pair to orders $1,2,3,4,6$. We use the full list for “at least” conditions.

For [CT, Examples 1 and 2] we rely on the computed values in the paper, without redoing point counts. The two pairs of auxiliary primes are $(4409,24659)$ and $(18869,30047)$. In each pair the reported reduction ranks are two with distinct Néron–Severi discriminant square classes. The paper deduces $\rho=1$ and records $E_X=\operatorname{End}_{\rm Hdg}(T_\mathbb Q)=\mathbb Q$ on p. 8. Alternatively, the endomorphism field has odd degree dividing 21 and is totally real by Zarhin. Charles [Ch, Thm 1(2)] gives $2\ge1+[E_X:\mathbb Q]$ at a rank-two prime **assuming Tate there**, available for these K3 reductions of odd characteristic. Zarhin's description and the K3 Mumford–Tate theorem [Ch, Thms 12–13, Cor. 14 and Lemma 16] give the required identity component after the Tate twist removes the similitude. For these quartics the normalized point-count statistic
$$
 u_p=\frac{\#X(\mathbb F_p)-1-p^2}{p}-1
$$
is the trace on $T$, since the hyperplane spans the algebraic part. Its law is the $\mathrm{SO}(21)$ trace law when $\eta=1$, and otherwise the equal mixture of that law and its reflection. In the latter case the full closure is $\mathrm O(21)$, so the assertion follows by Haar measure on the two components. This use of Theorem C does not assume independence of an auxiliary sign.

## 4. A majorant with small character cost

All angles are on $\mathbb R/2\pi\mathbb Z$ with normalized Lebesgue measure. Let $W_r$ be the signed permutations, $a=(r-\tfrac12,r-\tfrac32,\ldots,\tfrac12)$ and
$$
 A_\xi(t)=\sum_{w\in W_r}\det(w)e^{i\langle w\xi,t\rangle},\qquad
 \Delta=A_a.
$$
The half-integral alternants are taken on the $4\pi$-cover. Their quotients and products with conjugate alternants descend to the torus. The Weyl density on the torus is $|\Delta|^2/|W_r|$. Up to a unit the absolute value of $\Delta$ is the product of $|2\sin(\alpha(t)/2)|$ for the positive roots $e_i,e_i\pm e_j$ ($i<j$ for the latter). For integral dominant $\lambda_1\ge\cdots\ge\lambda_r\ge0$, the character is $A_{\lambda+a}/\Delta$. These are exactly the highest weights for the special orthogonal group here. We use the usual Weyl character and dimension formulas throughout.

For a real class polynomial $f=\sum c_\lambda\chi_\lambda$ write
$\mathcal C(f)=\sum_{\lambda\ne0}|c_\lambda|\dim V_\lambda$.
We construct a nonnegative majorant of the match event within $1/D$ for any integer $D\ge2$ such that
$$
 \int f\,d\mu\ll D^{-k-2b},\qquad
 \mathcal C(f)\ll D^{d_k-b},\qquad
 c_\lambda\ne0\ \Longrightarrow\ \lambda_1\ll D.                \tag{7}
$$
Here and below constants in compact-group estimates can depend on $r$. In fact the upper bounds in (7) are uniform in the locations of the centers with the specified vanishing roots.

Put $F_D(t)=|D^{-1}\sum_{j=0}^{D-1}e^{ijt}|^2$ and $K_D=F_D^M$, with e.g. $M=4r^2+4$. The sine quotient gives $K_D(t)\ll(1+D\|t\|)^{-2M}$ where $\|t\|$ is distance to zero on the circle. It is bounded below by a fixed positive constant for $\|t\|\le1/D$. Let $f$ be a fixed sufficiently large positive multiple of the sum over $W_r$ of the translates by this action of
$\prod_{i\le k}K_D(t_i-s_i)$. Each of the $b$ vanishing factors of $\Delta$ is $O(\sum_{i\le k}\|t_i-s_i\|)$ near the specified coordinates, with the same bound globally by periodicity of its modulus. Thus integration with the squared denominator gives the first estimate of (7) by scaling the active variables.

For the character cost multiply $f$ by $\Delta$. We give the cancellation detail since discarding all signs here would lose $D^b$. Use Fourier polynomials with half-integral frequencies and the sum of absolute coefficients, denoted $\|\cdot\|_{\rm F}$. Put $P_D=D^{-1}\sum_{j=0}^{D-1}e^{ijt}$. Both $P_D$ and its conjugate have Fourier norm one and
$\|(1-e^{\pm it})P_D(t)\|_{\rm F}=2/D$
by telescoping. For each vanishing root, the denominator factor, up to a monomial and a scalar of absolute value one, is $1-e^{i\alpha(t-s)}$, supported on the first $k$ variables. For two coordinates use $1-uv=(1-u)+u(1-v)$. In every term assign each resulting single-coordinate difference to a fresh copy of $P_D(t_i-s_i)$ in $K_D$ for that coordinate. There are enough copies since $M\ge b$. All other factors have bounded Fourier norm. Submultiplicativity gives
$$
                    \|f\Delta\|_{\rm F}\ll D^{-b}.               \tag{8}
$$
This applies to every signed permutation by alternation of $\Delta$.

The coefficient at $\lambda+a$ in $f\Delta$ is $c_\lambda$. Also $\lambda+a$ must be a sum of a frequency supported on at most $k$ coordinates of size $O(D)$ and a signed permutation of $a$. Hence after ordering, at least $r-k$ trailing coordinates are bounded. The Weyl dimension formula
$$
 \dim V_\lambda=\prod_{\alpha>0}
   \frac{\langle\lambda+a,\alpha\rangle}{\langle a,\alpha\rangle}
$$
has $(r-k)^2$ bounded factors and at most $r^2-(r-k)^2=d_k$ factors of order $D$. This proves (7). For comparison, the general support calculation in [EK, Lemma 3.9] allows the full $r^2$ exponent. The use of the untouched subsystem and (8) yields the savings needed here.

Each occurring character is realized in tensor degree at most $\sum\lambda_j\ll_r D$ for the standard representation. Indeed columns of height $j\le r$ give highest weight vectors in $\bigwedge^j V$ with weights $e_1+\cdots+e_j$. Tensor their highest vectors. Apply (6) with a nonnegative fixed smooth majorant of $[1,2]$ supported in $[1/2,3]$. The log-weighted number of matches in $x<q_v\le 2x$ is
$$
 \ll xD^{-k-2b}+\sqrt{x}\log(3+D)D^{d_k-b}.
$$
Choosing $D$ comparable to $L(x)^{-1/(d_k+k+b)}$, rounding down so that the prescribed neighborhood is still covered, gives (2) on this block. For the full interval take the requested radius at $B$ on every block, using monotonicity for large $x$ and enlarging constants for small $x$. Removing the logarithm costs a factor $O(1/\log x)$ per block. The dyadic sum is geometric up to logarithms since $(k+2b)/(d_k+k+b)\le1$. Use the prime ideal theorem. For an arbitrary radius $R$ on a block, cap $D$ also by $R^{-1}$ when $R>0$, using probability one if the resulting degree is below two. The Haar term is then bounded by a constant times $R^{k+2b}+L(x)^{(k+2b)/(d_k+k+b)}$, and the error term does not increase. Sum as before, then take the minimum over subtuples. Taking the finite union over $S_r^k$ proves (1), since the exponent in (2) is increasing in $b$.

For (3), integrate the same polynomial against $\nu$ and use $\int f\,d\mu+\varepsilon\mathcal C(f)$. With $D\asymp\varepsilon^{-1/(d_k+k+b)}$ this proves the claimed upper bounds in Theorem B.

### 4.1. A local law uniform through collisions

We prove Theorem A′. For any assignment of $k$ signed centers to $k$ indices, the Weyl density throughout the resulting box is $O_r(Q_R(s)^2)$. Each active root factor is bounded by a constant times its corresponding factor of $Q_R(s)$ and the other factors are bounded. Signed permutations preserve $Q_R$. Summing over finitely many assignments proves the upper bound for Haar mass.

For the lower bound use just the first assignment $t=s+Ru$, $u\in[-1,1]^k$, leaving $y\in\mathbb T^{r-k}$ free. For a root with $|2\sin(\alpha(s)/2)|\ge 4R$, perturbation changes that absolute value by at most $2R$. For each other active root discard the set $|2\sin(\alpha(t)/2)|<cR$, of relative volume $O(c)$ by integration in an index of coefficient one in absolute value. For each root involving $y$, discard the set on which its factor is below $c$, also of relative volume $O(c)$. Taking $c=c(r)>0$ small leaves at least half the box and density $\gg Q_R(s)^2$ there. This proves the first line of (2a).

**Smooth upper and lower bounds.** Fix $0<\tau<1/8$ and a finite forbidden list $F$ closed under signs, possibly empty. We work for sufficiently small $R$. Fix a set $I$ of $k$ indices. For each signed assignment to $I$ use a product of even smooth functions of $(t_i-s'_i)/R$ with the assigned centers $s'_i$, periodized. The upper profile is one on $[-1,1]$ and zero outside $(-1-\tau,1+\tau)$. The lower profile is one on $[-1+\tau,1-\tau]$ and zero outside $(-1,1)$. Choose common profiles with values in $[0,1]$. For the lower product multiply on **each assigned coordinate** by cutoffs zero within $\tau R$ of $F$ and one beyond $2\tau R$, using a smooth even transition. These cutoffs exclude actual angle values, with no restriction on the centers. In the rescaled coordinates they have uniformly bounded derivatives of each fixed order for fixed $\tau$. If an excluded radius $o(R)$ is prescribed it is below $\tau R$ for all sufficiently small $R$ at fixed $\tau$.

For this same $I$, combine the resulting products $p_j$ by $1-\prod_j(1-p_j)$, separately for the upper and lower profiles. This treats the union even when several signed assignments overlap. In the lower function for $I$, further multiply on each **free** index by smooth cutoffs vanishing within $2R$ of all signed centers and of $F$, equal to one beyond $2R+\tau$. All cutoffs can be obtained from a fixed smooth step with values in $[0,1]$ by translation, reflection and scaling. Sum over $I$ to obtain Weyl invariant tests $f^\pm$. The lower summands for different $I$ have disjoint positive sets, since an active index in one that is free in another would be within $R$ of a forbidden free center. For the version with neighborhoods the lower test is also supported on that more restrictive event. We have pointwise
$$
  0\le f^-\le {\bf1}_{A_{s,R}\,\cap\,\{\forall j,\ t_j\notin F\}}
        \le {\bf1}_{A_{s,R}}\le f^+ .
$$
Moreover
$$
         \mu(f^+-f^-)\ll_{r,F}(\tau+R)R^k Q_R(s)^2 .
$$
Indeed for each $I$ the upper and lower unions differ only in the coordinate end strips, the active forbidden strips, and the removed free-coordinate strips inside enlarged boxes. Their ordinary volumes per assignment are $O_{r,F}((\tau+R)R^k)$, and the density bound persists there. This argument requires no minimum separation between centers.

**Character cost.** For each fixed $\tau$ we claim
$$
 \sum_{\lambda}|c^\pm_\lambda|\dim V_\lambda\log(3+\lambda_1)
       \ll_{r,F,\tau} R^{-d_k} Q_R(s)\log(2/R).                  \tag{8a}
$$
The version without the logarithmic weight holds with no logarithm on the right. Expand each smooth union by inclusion-exclusion. Each nonempty term lives in one of the enlarged boxes. Use its centers for $t=s'+Ru$, taking the active indices first. The smooth factors have bounded derivatives of all fixed orders in $u,y$ uniformly in $s,R$ for fixed $\tau$. This holds even for other assignments in the product, by the same scaling. Each active factor in $\Delta$ divided by its factor of $Q_R(s')$ also has this property, since its zeroth-order size is bounded after division and every positive-order derivative in $u$ brings at least one $R$. The remaining factors are smooth with bounded derivatives. Thus the Fourier coefficient of this term times $\Delta$ at a half-integral frequency $(m,n)$ is
$$
 O_{N,r,F,\tau}\big(R^kQ_R(s)(1+R|m|)^{-N}(1+|n|)^{-N}\big)
$$
for every $N$ by integration by parts in both sets of variables. Use lifts on the active arcs. On the free circles the exponential cancels the antiperiodicity of the alternant.

At a dominant frequency permuted back to $(m,n)$ the dimension is at most
$O_r((1+|m|+|n|)^{d_k}(1+|n|)^{(r-k)^2})$
by the absolute root product. Sum first with large $N$ in the free indices and then over the active lattice at scale $R^{-1}$. This gives (8a) by extracting the coefficients at $\lambda+a$ after summation of the tests. The character expansion converges absolutely and uniformly by $|\chi_\lambda|\le\dim V_\lambda$. It agrees with the test on the regular set by the denominator formula and hence everywhere.

**Prime sums.** Write $V_R=R^k Q_R(s)^2$. For $a,b,x,h$ as in the theorem take nonnegative smooth weights bracketing $\mathbf1_{(a/x,b/x]}$, with transitions of width $\tau h$ and integrals $h(1+O(\tau))$. They are supported in $[1/2,3]$ and meet (6) for $\delta=h$ with constants depending only on $\tau$. Combining these weights with $f^\pm$ and using the unweighted form of (6) and (8a) gives upper and lower bounds with main terms
$$
      (\mu(A_{s,R})+O_{r,F}((\tau+R)V_R))
                    \int_a^b\frac{dt}{\log t}
$$
and absolute error
$$
  O_{X,F,\tau}\!\left(\frac{\sqrt x}{\log x}R^{-d_k}Q_R(s)
                              \log\frac{3}{Rh}\right).
$$
Here the tensor-degree bound of §4 and the log-free counterpart of (8a) treat the factor $\log(3+D+h^{-1})$. In the asserted range $h$ and $R$ are bounded below by fixed powers of $x^{-1}$, since $Q_R(s)\ll_r1$. The relative error for fixed $\tau$ is therefore $o(1)$ by the scale condition, as its controlling ratio is
$L(x)/(h R^{d_k+k}Q_R(s))$. The same bracketing with the trivial character gives the prime total asymptotic as $h/L(x)\to\infty$, by first taking $x\to\infty$ and then $\tau\downarrow0$. This proves the short-interval statement in that order of limits.

For the full cutoff use the same $s,R,\tau$ on each dyadic block $(x,2x]$ with $x=B/2^j\ge\sqrt B$, $j\ge1$. Their errors with $h=1$ sum to $O_{X,F,\tau}(\sqrt B R^{-d_k}Q_R(s))$, negligible by (2a). The uncovered segment contains $O_K(\sqrt B)$ primes. This is negligible as well since $Q_R(s)\ge R^{k^2}\ge R^{d_k}$, whence $V_R\ge R^{d_k+k}Q_R(s)$. Summing the main integrals and letting $\tau\downarrow0$ proves (2a) by the prime ideal theorem. The compact probability analogue follows directly from the log-free bound and (3) if $\varepsilon=o(R^{d_k+k}Q_R(s))$.

**Fixed-center constant.** For fixed $s$, two distinct coordinate planes from the signed assignments either yield disjoint boxes for small $R$ or give an intersection of volume $O(R^{k+1})$, with density $O_s(R^{2b})$. In the notation below $R^{-2b}|\Delta(s+Ru,y)|^2\to H_s(u,y)$ uniformly for bounded $u$. Integration therefore gives the stated asymptotic.

Let $\mathcal P_s$ be the **distinct** coordinate planes in the signed-permutation orbit of $t_1=s_1,\ldots,t_k=s_k$ on the torus. Each box requires the assigned coordinates to be within $R$ of their centers. Let $\mathcal R_s$ be the $b$ positive roots supported on these first $k$ coordinates and vanishing at $s$ modulo $2\pi$. For $u\in\mathbb R^k$, $y\in\mathbb T^{r-k}$, put
$$
 H_s(u,y)=\prod_{\alpha\in\mathcal R_s}|\alpha(u)|^2
            \prod_{\alpha>0,\ \alpha\notin\mathcal R_s}
                     |2\sin(\alpha(s,y)/2)|^2 .
$$
Extend $u$ by zeros in the first product. The leading constant is
$$
 c_{r,s}=\frac{\#\mathcal P_s}{|W_r|(2\pi)^k}
          \int_{[-1,1]^k}\int_{\mathbb T^{r-k}}H_s(u,y)\,dy\,du>0,
$$
where $du$ is ordinary Lebesgue measure and $dy$ is normalized. The integrand is positive off a finite union of proper hyperplanes in the two sets of variables. This counts each plane once even when angles repeat or equal their negatives.

For $r=k=1$ this gives $1/(6\pi)$ at zero, $2/\pi$ at $\pi$, and $4\sin^2(s/2)/\pi$ elsewhere.

For a single active angle the fixed-center constant is explicit. Represent $s$ in $[0,2\pi)$ and put
$D_r(s)=\sum_{j=1}^r\sin^2((j-\tfrac12)s)$. For $s\notin\{0,\pi\}$ this is $r/2-\sin(2rs)/(4\sin s)$. Then
$$
c_{r,s}=\begin{cases}
\dfrac{r(4r^2-1)}{18\pi},&s=0,\\
\dfrac{2r}{\pi},&s=\pi,\\
\dfrac{4}{\pi}D_r(s),&s\notin\{0,\pi\}.
\end{cases}
$$
Indeed, writing the type-$B_r$ denominator as the determinant of the half-integral functions $e^{i(j-1/2)t}-e^{-i(j-1/2)t}$ and integrating the remaining $r-1$ coordinates by orthogonality gives
$\int_{\mathbb T^{r-1}}|\Delta(s,y)|^2dy=(r-1)!2^{r+1}D_r(s)$. The signed-permutation orbit has $2r$ planes away from $0,\pi$ and $r$ planes at $\pi$; at zero the expansion $D_r(Ru)=r(4r^2-1)R^2u^2/12+O(R^4)$ gives the first line.

### 4.2. A determinant for every multiplicity and a collision profile

Fold the torus onto $[0,\pi]$, so matching up to sign becomes matching by ordinary distance. Write
$$
 F_r(x)=\big(2\sin((j-\tfrac12)x)\big)_{j=1}^r,\qquad
 K_r(x,y)=F_r(x)F_r(y)^{\mathsf T}.
$$
The folded angles have joint density $\det(K_r(x_i,x_j))/(r!(2\pi)^r)$ on the cube with respect to Lebesgue measure. Indeed the absolute square of the Weyl determinant is $\det(K_r(x_i,x_j))$, the $2^r$ from folding cancels the signs in $|W_r|$, and the components of $F_r$ are orthonormal for $dx/(2\pi)$ on this interval. Expanding the determinant in minors and integrating one variable at a time gives the factorial density of $k$ distinct ordered indices as $\det(K_r(x_i,x_j))_{i,j\le k}/(2\pi)^k$. At each integration a determinant of size $l$ reduces to $r-l+1$ times the determinant of size $l-1$ by orthogonality.

**Uniform reduction to $k$ variables.** Sort the folded targets as $s_1\le\cdots\le s_k$. Put $V_R=R^kQ_R(s)^2$. Uniformly through overlaps,
$$
 \mu(A_{s,R})=
 \frac{1}{(2\pi)^k}\int_{\substack{0\le x_1<\cdots<x_k\le\pi\\ |x_i-s_i|\le R}}
      \det(K_r(x_i,x_j))\,dx + O_r(R^3 V_R).                      \tag{8b}
$$
In fact the integral counts the mean number of witnessing **subsets**. Any crossed assignment can be uncrossed, since both ends of the admissible intervals are nondecreasing. Sorting therefore counts each subset once, including when centers coincide. Two distinct subsets require an additional free angle in some target interval. In the box for the first witness this costs $O_r(R)$ in volume and $O_r(R^2)$ in density, because the extra angle differs by at most $2R$ from an assigned angle and their difference is a root outside the active subsystem. Sum over boundedly many choices of witnesses and the extra index. This bounds the excess of the mean over the probability. For $k=r$ the formula is exact.

**Fixed centers.** Group equal folded centers $c$ into blocks of sizes $m_c$. For $a=0,\ldots,m_c-1$ use the following derivative orders, intervals and signs.
$$
\begin{array}{c|ccc}
 & l_{c,a} & I_c & \sigma_c\\ \hline
 0<c<\pi & a &[-1,1]&1\\
 c=0 & 2a+1 &[0,1]&1\\
 c=\pi & 2a &[0,1]&-1
\end{array}
$$
Let $J$ have the $k$ rows $\sigma_c^l F_r^{(l)}(c)/l!$ in this order, where $l=l_{c,a}$, and let $M_c$ have entries $\int_{I_c}u^{l_{c,a}+l_{c,b}}\,du$. Then
$$
 \boxed{\displaystyle c_{r,s}=\frac{\det(JJ^{\mathsf T})}{(2\pi)^k}
                                     \prod_c\det M_c.}          \tag{8c}
$$
To prove this, set $x=c+\sigma_c Ru$ in each block of (8b). At zero the even derivatives vanish and at $\pi$ the odd ones vanish. In the exterior product of the $k$ rows $F_r(x_i)$ the lowest possible total power is $\sum_{c,a}l_{c,a}=b(s)$, since repeating an order inside a block kills the product. The coefficient is the exterior product of the rows of $J$ times $\prod_c\det(u_i^{l_{c,a}})_{i,a}$ over the blocks. The remainder is $O_{r,s}(R^{b+1})$ uniformly on bounded $u$. Taking squared norms gives the Gram determinant. Within a block the integral of the squared monomial determinant over ordered $u$ is $\det M_c$, by expanding both determinants on the cube and dividing by $m_c!$. Reversing the order at $\pi$ has no effect. This proves (8c), including positivity by §4.1.

For distinct folded centers strictly between the endpoints, (8c) is $\det(K_r(s_i,s_j))/\pi^k$. If one of these distinct centers is moved to $\pi$ with the others interior, the factor for that interval is halved. Although $\pi$ alone is on no root wall, it is fixed by inversion. For $r=10$ the degree-two cyclotomic possibilities for a single extra pair have
$$
\begin{array}{c|ccccc}
 s&0&\pi/3&\pi/2&2\pi/3&\pi\\ \hline
 \pi c_{10,s}&665/3&19&20&21&20\\
 k+2b&3&1&1&1&1
\end{array}
$$
In particular $\sin(20s)/\sin s$ has opposite signs at $\pi/3$ and $2\pi/3$.

**Offsets on the scale of the radius.** Keep the distinct base centers fixed. In each block take targets $c+\sigma_c R z_i$ with bounded, sorted offsets $z_i$, nonnegative at the endpoints. Replace $\det M_c$ in (8c) by
$$
 \int_{\substack{u_1<\cdots<u_{m_c},\ |u_i-z_i|\le1\\
           u_i\ge0\ \mathrm{if}\ c=0\ \mathrm{or}\ \pi}}
      \det(u_i^{l_{c,a}})_{i,a}^{\,2}\,du .                    \tag{8d}
$$
The resulting expression times $R^{k+2b(s)}$ gives the mass up to $O(R^{k+2b(s)+1})$, where $s$ is the base tuple. This follows by the same uniform Taylor estimate in (8b), since $Q_R$ at the moving tuple is comparable to $R^{b(s)}$. The constants here can depend on the fixed base centers and offset bound. Each integral is piecewise polynomial in the offsets, by partitioning the line at the interval ends and at zero for a wall, then integrating on ordered simplices. No separation of offsets is needed. Under (H) this also gives the leading term in (2a) for $L(B)=o(R^{d_k+k+b(s)})$, with relative error $o(1)$ for primes. The Taylor error alone is a Haar estimate.

For example, for two targets near the same interior center with offsets $0,z$ and $z\ge0$, the block factor is
$$
 4z^2+\frac83-\frac{(2-z)_+^4}{12}.
$$
Indeed the unrestricted rectangle contributes $4z^2+8/3$, and the reversed triangle in the overlap subtracts the integral of the squared difference on a triangle of side $(2-z)_+$. Counting assignments independently would miss that correction.

For $r=k=2$ at the base center $\pi/2$, write $P(z)$ for this factor. One more term is explicit:
$$
 \mu(A_{(\pi/2,\,\pi/2+zR),R})=
 \frac{4R^4}{\pi^2}P(z)\big(1+zR+O(R^2)\big).
$$
Indeed with $x=\pi/2+Ru$ and $y=\pi/2+Rv$, the four squared Weyl factors multiply to $16R^2(u-v)^2(1+R(u+v)+O(R^2))$. The ordered integration region is invariant under $(u,v)\mapsto(z-v,z-u)$, so the weighted mean of $u+v$ is $z$. The error is uniform for bounded $z\ge0$.

## 5. The converse for individual character control

This section concerns only the compact group. Write $p=2r-k$, $d_k=kp$. We first prove a counting lemma for a sparse part of the Weyl product.

**Lemma.** For $m\in\mathbb Z^k$ sort the absolute coordinates increasingly as $0\le z_1\le\cdots\le z_k$. Set
$$
 P(m)=\prod_{i=1}^k(1+z_i)^{2(r-k)+1}
       \prod_{i<j}(1+z_j-z_i)(1+z_j+z_i).
$$
For $T\ge1$,
$$
                   \#\{m:P(m)\le T\}\ll_r T^{1/p}.               \tag{9}
$$

*Proof.* Write $z_0=0$ and $h_i=1+z_i-z_{i-1}$. Each one-body factor $1+z_i$ dominates $h_i$. For $i<j$ the two other factors dominate $h_j$ and $h_i$ respectively. This accounts for $p$ powers of every gap. Additionally,
$$
      P(m)\ \ge\ \left(\prod_i h_i\right)^p
                         \frac{\max h_i}{\min h_i}.              \tag{10}
$$
If the minimum occurs before the maximum, replace $h_i$ by $h_j$ in their sum factor. In the reverse order use one copy of the one-body factor at the minimum, which dominates the earlier maximum. Equal gaps require no replacement.

Write $2^{u+t_i}\le h_i<2^{u+t_i+1}$ with $\min t_i=0$, $\max t_i=w$ and all exponents nonnegative integers. Put $X=T^{1/p}$ and $q=1-1/(2kp)$. By (10),
$$
  \left(\prod_i h_i\right)^p 2^w\le 2X^p,\qquad
  \prod_i h_i\le 2X\prod_i q^{t_i}.
$$
For the second inequality use $2q^{kp}\ge1$ by Bernoulli's inequality, so $2^w(\prod_i q^{t_i})^p\ge1$. For each nonempty profile $t$ choose one vector $v$ of gaps at the largest occurring $u$. This exists since the product is bounded. Every gap vector in this profile has $h_i<2v_i$ simultaneously. The entire profile therefore contains at most $2^k\prod_i v_i$ vectors. Summing over all $t\in\mathbb N^k$ gives at most
$$
                  2^{k+1}(2kp)^k T^{1/p}
$$
gap vectors. Each determines the sorted coordinates, and at most $2^k k!$ signs and permutations give the original frequencies. This proves (9) with no logarithmic factor. $\square$

Let $A_s$ be the closed event of an exact match. Suppose a finite real character polynomial $f=\sum c_\lambda\chi_\lambda$ satisfies $f\ge {\bf1}_{A_s}$ pointwise. Put $M=\int f\,d\mu=c_0$ and $C=\mathcal C(f)$. Consider the marginal
$$
 B(t)=|W_r|^{-1}\int f(t,y)|\Delta(t,y)|^2\,dy ,
       \qquad t\in\mathbb T^k,\ y\in\mathbb T^{r-k}.
$$
It is a nonnegative trigonometric polynomial and $|\widehat B(m)|\le M$. Write $B_\lambda$ for the same marginal with $f=\chi_\lambda$. The product $A_{\lambda+a}\overline\Delta$ shows that each $B_\lambda$ has Fourier absolute sum $\ll_r1$. Its frequencies satisfy
$$
       (m,0)=w(\lambda+a)-w'a
             \quad (w,w'\in W_r).                              \tag{11}
$$
For every such frequency $\dim V_\lambda\asymp_r P(m)$. Indeed, sorting absolute values is a contraction for the maximum norm, so the ascending entries of $\lambda+a$ after reordering differ by $O_r(1)$ from the sorted entries of $(|m|,0)$. The entries are at least $1/2$ and the gaps at least one. Thus the short, difference and sum factors are comparable to one plus the corresponding nonnegative expressions in the sorted entries. Each of the $r-k$ small entries supplies two cross factors for each active coordinate. This gives exactly $P(m)$.

When $b(s)=0$ we have $B(s)\gg_{r,s}1$ because the remaining coordinates can be chosen off the finitely many root walls, including when there are no remaining coordinates. Split the absolute Fourier sum at $P(m)=T$. By (9) the low part is $O_r(M T^{1/p})$. For the high part, take $T$ above a fixed constant so the trivial term is absent. By (11) each contributing dimension is $\gg_r T$, and each character contributes bounded Fourier absolute sum. Therefore
$$
       1\ll_{r,s} M T^{1/p}+C/T.
$$
Taking $T=\varepsilon^{-p/(p+1)}$ gives
$M+\varepsilon C\gg_{r,s}\varepsilon^{1/(p+1)}$.

**A single angle with uniform constants.** We prove (3a), first for exact matches. In the notation of that assertion take $D=1/u$, large uniformly as $\varepsilon\to0$. The following marginal bounds are uniform in $s$:
$$
 B(s)\gg_r\gamma^2,\qquad
 |B_\lambda(s)|\ll_r\min\{\gamma,\ (1+\lambda_1)\gamma^2\}.
$$
For the first, $f(s,y)\ge1$ and the integral of the squared denominator after removal of the first short factor is continuous and strictly positive for every $s$. On this compact circle it has positive minimum. For the second, write the product of alternants defining $B_\lambda$. Both vanish at the first coordinate zero. The fixed factor is $O_r(\gamma)$ and the other is $O_r(\min(1,(1+\lambda_1)\gamma))$ by differentiation. In particular $B_\lambda(0)=0$. The even functions $B,B_\lambda$ have only cosine modes. At $s=0$ interpret
$$
       \mathcal L_s(B)=\frac{B(s)-B(0)}{\gamma^2}
$$
by continuity as $B''(0)/2$. We have $\mathcal L_s(B)\gg_r1$ also there, by differentiation of $f(t,y)|\Delta(t,y)|^2$ at zero and $f(0,y)\ge1$ in this case. For every $s$, $|\mathcal L_s(B_\lambda)|\ll_r1+\lambda_1$ and $|\mathcal L_s(\cos mt)|\le m^2/2$ by the sine multiple inequality.

Split the Fourier series of the **full** marginal using an even Lipschitz multiplier $\beta(m/D)$ for the high frequencies, with $0\le\beta\le1$, zero on $[-1,1]$ and one off $[-2,2]$. The low part costs $O_r(MD)$ at evaluation and $O_r(MD^3)$ under $\mathcal L_s$, by positivity before splitting. For each character contributing to the high part, (11) gives $||m|-\lambda_1|\le O_r(1)$ on its support, $\lambda_1\gg D$ and $\dim V_\lambda\gg_r(1+\lambda_1)^{2r-1}$. Replacing the multiplier by $\beta(\lambda_1/D)$ on that character changes evaluation by $O_r(D^{-1})$, using the bounded Fourier absolute sum. It changes $\mathcal L_s$ by $O_r((1+\lambda_1)^2/D)$ only when $\lambda_1\asymp D$ and by zero elsewhere. Thus the high part of each such character costs $O_r(\gamma+D^{-1})$ at evaluation and $O_r(1+\lambda_1)$ under $\mathcal L_s$.

If $\gamma\ge u$, evaluation now gives
$$
      \gamma^2\ll_r MD+C\gamma D^{-(2r-1)}.
$$
If $\gamma<u$, applying $\mathcal L_s$ gives
$$
      1\ll_r MD^3+C D^{-(2r-2)}.
$$
Dividing by $D$ or by $D^3$ respectively, and using $u^{2r}(\gamma+u)=\varepsilon$, proves $M+\varepsilon C\gg_r u(\gamma+u)^2$ throughout. This includes $r=1$.

For the upper bound at any $0\le R\le1$ put $t=\max(R,u)$. For small $t$ use the smooth upper test of §4.1 at radius $t$ with fixed $\tau$ and empty forbidden list. By (8a) without the logarithm and (3),
$$
  \nu(A_{s,R})\ll_r t(\gamma+t)^2
          +\varepsilon t^{-(2r-1)}(\gamma+t)\ll_r t(\gamma+t)^2 .
$$
For $t$ bounded away from zero the probability bound one suffices. On the lower side Haar gives $\gg_r R(\gamma+R)^2$ by §4.1 and monotonicity for larger $R$. The exact-event lower bound from duality below supplies the remaining case $R<u$. In particular for $R=c u$ with $c>0$ sufficiently small in terms of $r$, the possible mass of the exact event alone is at least twice the Haar mass of the window. This gives the claimed obstruction to a uniform relative law at that scale.

**Duality.** To pass from these lower bounds on polynomial cost to probability measures, first impose (3) for a finite list of nontrivial characters. These characters are real. Form the compact convex hull of
$$
 \left\{((\chi_\lambda(g))_\lambda,t):g\in G,\quad
                             0\le t\le{\bf1}_{A_s}(g)\right\}.
$$
Compactness follows from closedness of $A_s$ and finite-dimensional convexity. If no feasible probability has mass at least $u>0$, the hull is strictly separated from the box $|x_\lambda|\le\varepsilon\dim V_\lambda,\ t\ge u$. Give the hull the smaller side. The coefficient of $t$ is nonnegative by unboundedness and strictly positive because the projections meet at zero by Haar averaging. Scale that coefficient to one. With separating vector $(a,1)$ let $c$ be the maximum on the hull. Then $c-\sum a_\lambda\chi_\lambda\ge{\bf1}_{A_s}$ and $c+\varepsilon\sum|a_\lambda|\dim V_\lambda<u$. This contradicts the lower bounds for $u$ a sufficiently small constant times the claimed order. The finite intersection property on the weakly compact space of probabilities gives the simultaneous assertion for all characters, since mass at least $u$ on a closed set is a closed condition.

For a fixed regular tuple a window of radius $c\varepsilon^{1/(d_k+k)}$ has Haar mass $\asymp_{r,s}c^k\varepsilon^{1/(p+1)}$. For sufficiently small fixed $c>0$ this is less than half the available exact-event mass. Together with the compact analogue in §4.1 this proves the regular transition assertion.

Finally choose the $k$ inverse pairs of nonidentity $(2k+1)$-st roots of unity. These give a regular tuple in the list $S_r^k$ and hence the lower bound for its union. This completes the proof of Theorem B.

## 6. A uniform class approximation on the full group

Use the bi-invariant chordal distance $r(g,h)=\|g-h\|_{\rm HS}$ in the fixed unitary realization $G\subseteq U(N)$, and dimension $d>0$. It suffices that the relative boundary $Z=\partial_G A$ satisfies, uniformly for $0<t\le1$,
$$
                \mu\{g:r(g,Z)\le t\}\ll t.                     \tag{12}
$$
This includes the empty boundary. For the bounded-format assertion take format to bound the number and degree of polynomial tests in real and imaginary matrix entries, combined by Boolean operations. The fixed compact group is real algebraic in a unitary realization as the intersection of its complex Zariski closure with the unitary group. Each of its finitely many components is a fixed semialgebraic analytic manifold. On each component substitute the actual truth values of all identically zero tests. The remaining zero sets have dimension at most $d-1$ by analyticity. Their union contains the relative boundary there. The uniform covering estimate for bounded semialgebraic sets [ZK, Thm 2.6 and Lemma 2.18], as used in [C, Lemma 4.2], gives $O(t^{1-d})$ balls of radius $t$. Here each component has a fixed description, and decomposition into basic sign conditions gives a bounded number of pieces with fixed degree bounds as in [ZK, Lemma 2.18 and its footnote]. Dimension zero just uses a bounded number of points. Compact smooth charts give Haar volume $O(t^d)$ per doubled ball. This proves (12) uniformly, even if an endpoint is an atom from a constant component.

We need conjugation-invariant real polynomials $P_D^-\le{\bf1}_A\le P_D^+$ of degree $O_G(D)$ in the entries and their conjugates, bounded by a fixed constant in absolute value and satisfying
$$
   \|P_D^\pm-{\bf1}_A\|_1\ll D^{-1},\qquad
   \|P_D^\pm-{\bf1}_A\|_2\ll D^{-1/2}.                         \tag{13}
$$
For an explicit kernel put $\cos\theta(g)=\operatorname{Re}\operatorname{tr}(g)/N$, $0\le\theta\le\pi$. Then $\theta(g)\asymp_N r(g,1)$. For a fixed integer $M>d+3$ normalize $F_D(\theta(g))^M$ to have integral one, calling it $J_D$. This is a nonnegative central polynomial of degree $O_G(D)$ because $F_D$ is an even trigonometric polynomial. The unnormalized integral is $\asymp D^{-d}$ by the estimates of §4 and volume growth in a small ball. Thus $J_D$ has mass bounded below on $r(g,1)\le c/D$ for a suitable fixed $c>0$, and mass $O((1+Dt)^{-3})$ outside a ball of radius $t$ by summing dyadic annuli.

Put $b_D(g)=(1+D r(g,Z))^{-2}+D^{-2}$, interpreting the first term as zero for empty $Z$. By (12) its integral is $O(D^{-1})$. We have
$$
 |{\bf1}_A*J_D-{\bf1}_A|\ll b_D,\qquad b_D*J_D\gg b_D.
$$
Indeed nearby points can be joined by a path of length at most a fixed multiple of their chordal distance, with a uniform positive threshold for nearness. If membership changes, the path meets the boundary. For points beyond the threshold use the global $O(D^{-3})$ kernel tail, which also handles distinct components. The second estimate follows by integration over $r(g,1)\le c/D$ and the Lipschitz property of distance. Hence $P_D^\pm=({\bf1}_A\pm C b_D)*J_D$ with a sufficiently large constant work pointwise. Convolution preserves the polynomial degree by translation, all functions are central, and the $L^2$ estimate follows from the $L^1$ and supremum bounds. This construction uses no bounded trace density.

**Dimension budget.** Denote by $\mathcal P_D$ the restrictions of polynomials of degree $\le D$ in the matrix coordinates and their conjugates. Then
$$
  \sum_{\lambda:\,\chi_\lambda\in\mathcal P_D}(\dim V_\lambda)^2
            \ \le\ \dim\mathcal P_D\ \ll_G(1+D)^d.              \tag{14}
$$
The first inequality follows from left-right translation invariance and matrix coefficient orthogonality. Equivalently, $\mathcal P_D$ is spanned by coefficient spaces of mixed tensors of total degree at most $D$. For the second, on unitary matrices the conjugate entries are transposed inverse entries. View both as coordinates on the complex affine group embedded by $g\mapsto(g,g^{-1})$. The group has complex dimension $d$ and the degree filtration has growth $O((1+D)^d)$ by the Hilbert polynomial of its projective closure (homogenize with one extra coordinate). Restriction cannot increase the dimension. This avoids dependence on a comparison between highest-weight length and tensor degree in a disconnected group.

Take $D$ dyadic and telescope $P_D^\pm$ over degrees $2,4,\ldots,D$. Each successive difference at scale $j$ is in $\mathcal P_{O(j)}$, with $L^2$ norm $O(j^{-1/2})$ by (13), also for the first term with adjusted constant. Parseval, (14) and Cauchy–Schwarz show that its dimension-weighted sum of absolute character coefficients is $O(j^{(d-1)/2})$. Summing gives
$$
          \mathcal C(P_D^\pm)\ll
           \begin{cases}
             D^{(d-1)/2} & d>1,\\
             \log(2D) & d=1 .
           \end{cases}                                         \tag{15}
$$
Here characters and their coefficients may be complex. For $d=0$ there are finitely many classes and a fixed character budget suffices for exact indicators.

## 7. A variable degree at the endpoints of the prime interval

For nonnegative $w$ as in (6), assume $\delta\ge E=L(x)$ and $D\ll x$ dyadic. Applying (13) and (15) to the upper and lower weighted counts gives
$$
 \left|\sum_v w(q_v/x)({\bf1}_A(g_v)-\mu(A))\right|
 \ll \frac{x}{\log x}
 \left(\frac{\delta}{D} + E
        \begin{cases}
          D^{(d-1)/2}& d>1,\\
          \log(2D)& d=1
        \end{cases}\right).                                    \tag{16}
$$
In fact the constant coefficient after centering is $O(1/D)$ and the actual weighted prime total is $O((x/\log x)(\delta+E))$ by (6) for the trivial character. For $d=0$ the right side can be replaced by $O(xE/\log x)$. In (16) take $D\asymp(\delta/E)^{2/(d+1)}$ rounded to a dyadic integer at least 2. For $d>1$ the bound in parentheses is $O(\delta^{(d-1)/(d+1)}E^{2/(d+1)})$.

Here is an explicit positive decomposition to remove the smooth weight. Write $u=a/x$, $v=b/x$, $h=v-u$. Fix a smooth nondecreasing $\psi$ with values in $[0,1]$, zero on $(-\infty,0]$, one on $[1,\infty)$. Put
$$
 W_\delta(t)=\psi((t-u)/\delta)\psi((v-t)/\delta).
$$
Start at $\delta_0=h/4$ and halve down to a last scale in $[E,2E)$. If $\delta_0<E$ simply use one smooth upper bound on the entire interval at scale $O(E)$ and the trivial-character total. Otherwise the initial weight and the increments $W_{\delta/2}-W_\delta$ are nonnegative. Each increment splits into two disjoint smooth weights supported within $\delta$ of the respective endpoints, each with the derivative bounds in (6). The residual error for any endpoint convention is supported on two intervals of length $O(E)$ and costs $O(xE/\log x)$ using smooth upper bounds. The estimates also hold for the trivial-character count centered at $x\int w(t)/\log(xt)\,dt$ by (6), with error $O(xE/\log x)$ per piece.

For $d>1$ the sum of the powers $\delta^{(d-1)/(d+1)}$ is geometric, proving (4). For prime totals this decomposition has $O(1+\log(h/E))$ pieces, giving relative error $O((1+\log(h/E))E/h)=o(1)$ if $h/E\to\infty$. For $d=1$ each piece in (16) costs at most $O(xE\log x/\log x)$ and for $d=0$ at most $O(xE/\log x)$. Summing over the $O(\log x)$ scales and then over the dyadic blocks below $B$ gives (5) in all cases. The power of $x$ in each block's unnormalized error is positive, so these last block sums are dominated by the largest scales. This proves Theorem C for (4) and (5).

**Boundary exponents.** To see (5a), use kernel tails $O((1+Dt)^{-d-2})$, valid with the same $M$ by the annulus sum, and replace both powers $2$ in $b_D$ by $d+1$. Integrating against the boundary bound on dyadic annuli gives $\int b_D\ll D^{-\alpha}$. For a closed semialgebraic set of dimension at most $d-\alpha$ the covering argument applies directly to the set, using the fixed format and ambient dimension. Thus (13) has errors $O(D^{-\alpha})$ and $O(D^{-\alpha/2})$ respectively. The telescope gives $O(D^{(d-\alpha)/2})$ character cost. Balancing $\delta D^{-\alpha}$ with $E D^{(d-\alpha)/2}$ takes $D\asymp(\delta/E)^{2/(d+\alpha)}$, within $O(x)$. The sum over endpoint scales converges geometrically for $\alpha<d$. This proves (5a).

For comparison take the exact-angle locus of a fixed tuple in $\mathrm{SO}(2r+1)$. A torus element with $b_0$ vanishing positive roots has centralizer of dimension $r+2b_0$ by the root decomposition. A generic remaining tuple has $b_0=b(s)$, and the torus slice has $r-k$ free parameters with finite Weyl identifications. On the other strata the centralizer dimension can only rise and the parameter dimension can only fall. Thus the locus has codimension $\alpha=k+2b$. It is semialgebraic, for example by divisibility of the characteristic polynomial including the compulsory factor. For $\alpha<d$, the full dimension method of (5a) gives the exponent $2\alpha/(d+\alpha)$ of $L(B)$. The exponent in (2) is larger for $k<r$, since
$$
       d+\alpha-2(d_k+k+b)=(r-k)(2(r-k)+1).
$$
This explains why using the active coordinates matters even after taking account of the geometric codimension.

## 8. Relation to previous results and verification

**Picard ranks.** The numerical prediction is that of [CT, pp. 3, 7–8] for the two rank-one examples. [Ch, Thm 1(2)] gives a lower bound at reductions satisfying Tate and density one for equality after a finite extension in the odd totally real case. [H, Thm 1.1(2)] states the density-one result over the original number field in that case. Neither density statement supplies (1). [O, Thm A] gives a quantitative lower bound for ordinary rank jumps in even geometric rank $2\le\rho\le16$ with potentially good reduction everywhere. Its Proposition 1.1 includes the forced odd-rank jump. These assertions address different events from the excess jump at the quartics. [P, Thm 1.4(b)] is the direct quantitative point-locus comparison. We compare its stated (1.6) at $d=210$ with (1) above under the respective inputs, without asserting a uniform improvement over all $X$ or all specialized bounds in that paper.

**Effective distribution.** Effective trace distribution for special K3 families already occurs in [CS, Thms 1.1–1.2], and [P, Thm 1.6] treats several potentially automorphic cases. For connected Sato–Tate groups of abelian varieties, [A, Thm 4.1, (4.1)] already has the power $\kappa=2(d-q)/(2d-q)$ for boundary dimension $q$ under its analytic hypotheses. At $q=d-\alpha$ this is exactly the exponent of $E$ in (5a). With the conductor fixed its stated error after division by the prime count is $O((B^{-1/2}\log^2 B)^\kappa)$. Thus the dimension power has a direct precedent. Our argument uses the mixed tensor filtration on all components, deals with short intervals and gives $O((B^{-1/2}\log(2B))^\kappa)$ for a full cutoff in the range $0<\alpha<d$. These are comparisons of rates under the stated hypotheses, with no assertion about uniformity in the variety or conductor.

[C, Thm 1.2(iii) and Lemma 4.2] treats bounded-complexity sets in joint abelian spectra, with varying endpoints and finite labels. Its full-length probability error has order $(B^{-1/2}\log^2(2B))^{1/(d+7/2)}$ in that notation. We use the same type of semialgebraic boundary argument. [EK, Lemma 3.9] contains the bounded Weyl support and full-root dimension estimate, and [EK, Remark 4.6(1)] discusses the additional analytic issues for motives. The sparse dimension count, simultaneous treatment of vanishing roots, and relative law through collisions in §4 use more than a general support bound. [G, Thm 1] proves sharp box discrepancy for products of $\mathrm{SU}(2)$ under normalized moment bounds. Theorem B concerns exact incidence and moving targets in one orthogonal group, with the mixed roots affecting the cost. We make no claim of priority from these comparisons.

**Verification scope.** The proofs above are written mathematics. The companion [SparseWeyl.lean](SparseWeyl.lean) checks the finite inequalities in the following table. It uses real numbers for the signed coefficient sums. In §5 the Fourier coefficients of the marginal are real by the double alternant formula. In a complex application one can first take absolute-value bounds.

| Lean declarations | Scope |
|---|---|
| `rootBudget`, `sparseProduct`, `transfer` | Deleting the inactive square of the root product, and weighted transfer through a finite matrix with column bounds. |
| `oneFactor`, `gapRatio` | The replacement of one factor in a product and inequality (10) in both orders. |
| `gapSublevel`, `factorSublevel` | The count of gap vectors under (10), and the bound $2^{k+1}(2kp)^k X$ from the product sublevel $P\le X^p$. The inputs give the ordered coordinates and the inequalities satisfied by the gaps. Recovering sorted integer coordinates and multiplying by the sign and permutation bound are in the text. |
| `splitCost`, `majorantCost` | The low/high frequency inequality before division by the threshold, and the scalar cost comparison. |

The file does not formalize compact group theory, prime sums, the geometric applications, the separation theorem, or the entire Theorems A–C. [finite-checks.cjs](finite-checks.cjs) supplies independent finite examples and normalization checks. See [VERIFICATION.md](VERIFICATION.md) for commands, runs and search limitations.

## References

The version labels below specify the texts used here. In particular the December preprints and repositories are records of public claims. Their inclusion does not certify the proofs.

* [A] Mohammed Amin Amri, [Effective Chebotarev-Sato-Tate distribution for abelian varieties with applications](https://arxiv.org/abs/2610.36464v2), (4.1), Theorem 4.1, p. 16.
* [BFK] Alina Bucur, Francesc Fité and Kiran S. Kedlaya, [Effective Sato–Tate conjecture for abelian varieties and applications](https://arxiv.org/abs/2002.08807v2), Proposition 2.5.
* [C] Wenxuan Chen, [Quantitative Sato–Tate for joint Frobenius spectra of abelian varieties](https://hexagonmath.org/pdf/2612.09214v1), Theorem 1.2 and Lemma 4.2.
* [Ch] François Charles, [On the Picard number of K3 surfaces over number fields](https://arxiv.org/abs/1111.4117v1), Theorems 1, 12, 13, Corollary 14 and Lemma 16.
* [CS] Quanlin Chen and Eric Shen, [Effective Sato–Tate distributions for surfaces arising from products of elliptic curves](https://arxiv.org/abs/2309.08848v1), Theorems 1.1–1.2.
* [CT] Edgar Costa and Yuri Tschinkel, [Variation of Néron-Severi ranks of reductions of K3 surfaces](https://arxiv.org/abs/1405.2265v1), §1, (3), §3, Examples 1–2 and Figure 1.
* [EK] Yassine El Kaouni, [Beurling–Selberg Approximation on Riemannian Manifolds and Effective Sato–Tate Equidistribution for Moving Families](https://arxiv.org/abs/2610.42022v3), Lemma 3.9 and Remark 4.6.
* [G] Mack Grenfell, [Sharp box discrepancy from joint Sato–Tate moments](https://hexagonmath.org/pdf/2612.11455v1), Theorem 1.
* [GL] constantterm/gln, [fixed revision 9924a353b78b2920c20fdf585ae0e302d6206451](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451). [Pure representations](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L24284-L24285), [solution entry](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/All.lean) and [comparator](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/comparator.json). See §2 for the classical hypotheses used.
* [H] Robin Huang, [Densities of Picard rank jumps for K3 surfaces over global fields](https://arxiv.org/abs/2610.06888v1), Theorem 1.1(2).
* [KMP] Wansu Kim and Keerthi Madapusi Pera, [2-adic integral canonical models](https://arxiv.org/abs/1512.02540v1), Theorem 2. See the [published paper](https://doi.org/10.1017/fms.2016.23) and Madapusi Pera's [erratum to the appendix](https://doi.org/10.1017/fms.2020.2). Only the odd characteristic statement of [MP] is used here.
* [MP] Keerthi Madapusi Pera, [The Tate conjecture for K3 surfaces in odd characteristic](https://arxiv.org/abs/1301.6326v3), Theorem 1.
* [O] omoriray, [Quantitative Picard Rank Jumps for K3 Surfaces over Number Fields](https://doi.org/10.5281/zenodo.25796165), v3.0.0, 30 December 2026, Theorem A and Proposition 1.1. See also the [GitHub text at cdea0bb](https://github.com/OmoriRay/Quantitative-K3-Picard-Rank-Jumps/blob/cdea0bb7618152d45d121323b5472ca66068c0f5/paper/main.tex).
* [P] Minh Khoa Pham, [Unconditional Generalized Sato-Tate, Full Q-Monodromy Descent, Exact Ordinary Density, and Power-Saving Bounds for Non-Ordinary Primes on Ordinary Components and Excess Picard-Rank Jumps of K3 Surfaces, Cubic Fourfolds, and Hyperkähler Varieties](https://hexagonmath.org/pdf/2612.09323v2), pp. 5, 7–8 and 30, Theorems 1.4(b), 1.6 and §8(4)–(5). See also the [GitHub text at 2ba6264](https://github.com/robertkohahimn/k3-hyperkahler-sato-tate/blob/2ba62644b9184c1ace64e03a19dc832146c77c6e/main.tex).
* [ZK] Yifan Zhang and Joe Kileel, [Covering Number of Real Algebraic Varieties and Beyond: Improved Bounds and Applications](https://arxiv.org/abs/2311.05116v4), Theorem 2.6 and Lemma 2.18.
