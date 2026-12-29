# Frobenius traces and joint Sato–Tate estimates

## How many strict sign patterns can primes realize?

Take $d$ non-CM elliptic curves over the rationals, pairwise non-isogenous over the algebraic closure. Under the [specified lift, Grand Riemann and equidistribution hypotheses](JointSatoTate.md#2-arithmetic-hypotheses), all $2^d$ strict signs of their Frobenius traces occur among the primes in $(X,2X]$ for sufficiently large $X$ if

$$
d\le\left(\frac{1}{2\log B}-\epsilon\right)\log X,\qquad
B=4+\frac{256}{15\pi},\qquad
1+\log N=X^{o(1)},
$$

where $\epsilon>0$ is fixed and $N$ is the product of the distinct primes of bad reduction. The coefficient of $\log X$ before subtracting $\epsilon$ is about **0.2228**. The constant $B^d$ is the exact minimum norm for a supported test of integral one. The true prime threshold remains open in this argument.

[Joint Sato–Tate in logarithmic dimension](JointSatoTate.md) also gives a uniform relative estimate for products of intervals, a finite Galois condition, and a criterion for compatible signs of quadratic twists. [The Lean module](JointSatoTate.lean) proves the finite approximation argument, the sign test’s dual inequality and norm remainder, and the passage from parity bounds to realized and missing words. The analytic estimates for smooth tests are inputs.

## When equal Frobenius traces miss different Euler factors

Under finite-image Artin reciprocity, there are infinitely many imaginary quadratic fields with two cuspidal representations of $\mathrm{GL}_{14}$ whose full local Euler polynomials agree at a set of finite places of density **$7/9$**. Both have conductor one, trivial central character and the same complex parameter. They are inequivalent even up to twisting. Their local polynomials agree modulo $3$ at **every** finite place.

The construction can force agreement above any specified finite set of rational primes. Taking products gives $2^r$ cuspidal representations of rank $14^r$ over a CM field. The exact matching density of two of them depends only on the Hamming distance between their labels. One trace, taken at the **140th power** of Frobenius, detects equality of the full polynomial throughout this family.

## Two ways to hide a local difference

**Keep the field fixed and increase the rank.** Given a finite set $S$ of rational primes and $b\ge\max(64,6+4\#S)$, one imaginary quadratic field works for every $n=2^a$, $a\ge1$. At rank $14n$ there are at least $2^{(b-1)n}$ pairs, all inequivalent up to twist. Every pair has the **same** Euler matching set of density $7/9$, including every place over $S$. Yet the ordinary traces of the entire family agree on a set of density at least $1-13/(28n)$. On one density-one set of places they even vanish eventually as the rank grows. The argument combines a tower with prescribed splitting, ray class constraints and induction. See [the proof over a fixed field](ClassTower.md) and [the Lean file](ClassTower.lean).

**Keep the rank fixed and increase the discriminant.** For each fixed $0<\delta<1/6$ and $0<\beta<3/(16\log 2)$, every sufficiently large $X$ gives at least $X^\delta$ distinct imaginary quadratic fields of absolute discriminant at most $X$. Each supports a rank-14 pair with matching density $7/9$ and full agreement at every place above every rational prime

$$
p\le\beta\log X\,\log\log\log X.
$$

The proof counts all the allowed residue patterns, then bounds collisions of quadratic fields. It gives a relative asymptotic for the fields in this construction. See [the proof of the lower bound for the first mismatch](DelayedMismatch.md) and [the Lean file](DelayedMismatch.lean).

Both constructions give finite-image Galois representations unconditionally. Their cuspidal interpretations use the Artin hypothesis below. The papers specify which parts of each proof have been formalized.

## Further results and complete proofs

| Result | Written proof | Lean verification |
|---|---|---|
| Restriction from A₇ to A₆ gives a common rank-nine summand. The remaining rank-five pair still matches at density **7/9**. | [Point stabilizer](PointStabilizer.md) | [PointStabilizer.lean](PointStabilizer.lean) |
| Two icosahedral rank-three forms over infinitely many real quadratic fields match at density **3/5**. Their polynomials agree modulo √5 at every finite place. | [Icosahedral pair](Icosahedral.md) | [Icosahedral.lean](Icosahedral.lean) |
| For complementary words as the length grows, ordinary trace matching tends to **1** and full polynomial matching tends to **0**. The argument also gives examples over a fixed number field if finite ramification is allowed. | [Trace gap](TraceGap.md) | [TraceGap.lean](TraceGap.lean) |

## Artin input and conventions

We take as a hypothesis the finite-image correspondence in [the Artin clauses of constantterm/gln](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/GaloisRepresentations/Artin/Statement.lean#L33-L51), at [the pinned theorem entry point](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/GaloisRepresentations/Artin/Main.lean#L11). In particular, irreducible complex Artin representations give cuspidal representations over the number fields used here, with matching local parameters. We use the usual compatibility of the local correspondence with determinants, characters and unramifiedness. The upstream proof is outside the scope of this project.

At an unramified finite place $v$, we compare $P_v(T)=\det(1-T\rho(\mathrm{Frob}_v))$, the reciprocal polynomial of the standard local factor in the Artin normalization. Densities are natural densities among prime ideals of the base field, equivalently Dirichlet densities here by Chebotarev. All finite group computations below are unconditional.

## A pair in rank 14

For $m>0$ with $m\equiv1\bmod 6$, let $L$ be the splitting field over $\mathbf Q$ of $f_m(x)=x^7-x-m$. Put $D=\operatorname{disc}(f_m)$ and $K=\mathbf Q(\sqrt D)$. For example $m=1$ gives $D=-776887$.

### 1. Galois group and inertia

The discriminant is $D=6^6-7^7m^6<0$, coprime to $42m$.

- **Modulo $2$**, $x^7+x+1$ has no roots in $\mathbf F_2,\mathbf F_4,\mathbf F_8$, hence is irreducible. This gives a $7$-cycle.
- **Modulo $3$**, there are no linear factors. For a nonzero root in $\mathbf F_9$, the equation becomes $x^2+x-1=0$, an irreducible quadratic over $\mathbf F_3$. Thus the factorization type is $(2,5)$, whose fifth power gives a transposition.

A $7$-cycle and any transposition generate $S_7$. Consequently $\operatorname{Gal}(L/K)=A_7$.

At any $p\mid D$, a multiple root necessarily equals $-7m/6$, and $f''$ is nonzero there. Thus reduction has exactly one double root and otherwise simple roots. Inertia can only interchange the two roots reducing to that double root. Its intersection with $A_7$ is trivial, so **$L/K$ is everywhere finite-unramified**, without any squarefreeness assumption on $D$.

### 2. The representations and exact density

Write $P_j$ for the permutation character on $j$-element subsets and $\chi_j=P_j-P_{j-1}$. On $A_7$,

$$
\langle P_i,P_j\rangle=\min(i,j)+1\qquad(1\le i,j\le3),
$$

by counting intersection sizes. The $S_7$-orbits remain single $A_7$-orbits because each pair stabilizer contains an odd permutation.

Each difference is a virtual character of norm one and positive degree, hence an irreducible character. Thus $\chi_2,\chi_3$ are orthogonal irreducible characters of dimension $14$. Both determinants are trivial since $A_7$ is perfect.

Counting fixed subsets gives the following table, suppressing fixed points and combining the two $7$-cycle classes.

| Cycle type | Count | $\chi_2$ | $\chi_3$ |
|---|---:|---:|---:|
| $1$ | 1 | 14 | 14 |
| $2^2$ | 105 | 2 | 2 |
| $4\,2$ | 630 | 0 | 0 |
| $5$ | 504 | −1 | −1 |
| $7$ | 720 | 0 | 0 |
| $3$ | 70 | 2 | −1 |
| $3\,2^2$ | 210 | 2 | −1 |
| $3^2$ | 280 | −1 | 2 |

The matching elements are precisely those of order prime to $3$. Every power of such an element also has matching traces, proving equality of **full characteristic polynomials**. Chebotarev therefore gives exact matching density

$$
1-\frac{70+210+280}{2520}=\boxed{\frac79}.
$$

### 3. Stronger conclusion at every mismatch

At every mismatch place, the absolute traces are $2$ and $1$. Thus the representations are **not even locally twist-equivalent there**. An unramified scalar twist preserving determinants must have scalar of modulus one, and a ramified twist destroys unramifiedness.

In particular, no global twist can improve the matching density.

More precisely, the two eigenvalue multisets share exactly twelve eigenvalues with multiplicity. The remaining pairs are

$$
\{1,1\}\quad\text{and}\quad\{\zeta_3,\zeta_3^{-1}\}.
$$

Indeed the indicated pairs have exactly the required difference of power sums. Newton’s identities after adjoining the opposite pair on each side give equality of the enlarged multisets. Here the trace difference on all powers is $\pm3$ when $3\nmid r$ and zero otherwise. Consequently all Euler polynomials are congruent modulo $3$, and every mismatch disappears upon cubing Frobenius.

### 4. Infinitely many fields

Schur’s elementary theorem gives infinitely many prime divisors of $D(1+6t)$. Outside $2,3,7$, every such root is simple since $D'(m)=-6\cdot7^7m^5$. Choose a lift with $v_p(D)=1$. Inductively choosing a prime unramified in all previously obtained fields produces a new quadratic field each time.

One can even **postpone the first mismatch arbitrarily far**. Impose $m\equiv0\pmod p$ for every prescribed prime $p>3$. Then reduction is $x(x^6-1)$, whose Frobenius has order at most two. The primes $2,3$ already match over $K$. The same Schur argument works on this refined progression.

Finally, reciprocity supplies the cuspidal representations with trivial central characters. Their complex parameters are both fourteen copies of the trivial character.

### The same pair over the rationals

The subset characters already give irreducibles over $S_7$, since their restrictions to $A_7$ are irreducible. For a cycle partition $p$, the number of fixed $j$-subsets is the coefficient of $u^j$ in $\prod_{d\in p}(1+u^d)$. The subset must be a union of cycles. For multiplicities $m_d$ the class size is $7!/\prod_d d^{m_d}m_d!$.

Applying this rule to the fifteen partitions of seven gives precisely the five matching rows in the table above and no odd matching permutation. This exhaustive computation is recorded in [SubsetPairs.lean](SubsetPairs.lean). Their total size is $1+105+630+504+720=1960$. Thus the full polynomial matching density over $\mathbf Q$ is $1960/5040=7/18$. Restriction to $A_7$ leaves the numerator unchanged and halves the denominator. We exclude ramified primes when comparing the pair over $\mathbf Q$.

## From one pair to a family

Fix a finite set $S$ of rational primes and $r\ge1$. Repeat the construction $r$ times, imposing the same congruences for $S$ at every step. Use subscripts $i$ for the resulting $D_i,L_i,K_i$, and write $L$ for the compositum of the $L_i$ and $F$ for the compositum of the $K_i$.

### 1. Field construction and independence

Schur applied to $D(m)=6^6-7^7m^6$ on the prescribed arithmetic progression supplies a new prime $q>7$ outside all previously ramified primes and $S$. The root modulo $q$ is simple, so lifting gives $v_q(D(m))=1$.

Modulo $2$, $x^7+x+1$ has no roots in $\mathbf F_2,\mathbf F_4,\mathbf F_8$, hence is irreducible. Every prime dividing $D_i$ avoids $2,3,7$. At such a prime the unique possible multiple root is $-7m_i/6$, and it is exactly double. Thus inertia is contained in a transposition subgroup. At the selected $q$, inertia is nontrivial by the odd discriminant valuation.

Transitivity of prime degree and a transposition give $S_7$. The discriminant character cuts out $K_i$, so $L_i/K_i$ is everywhere unramified.

Let $M$ be the previous compositum. The Galois intersection $L_i\cap M$ is unramified at $q$, so its defining normal subgroup contains a transposition and therefore equals $S_7$. Consequently

$$
\operatorname{Gal}(L/\mathbf Q)=S_7^r,\qquad
\operatorname{Gal}(L/F)=A_7^r.
$$

Here $L=\prod_i L_i$, and $L/F$ remains unramified by base change and compositum.

All $D_i<0$. Hence $F$ is multiquadratic of degree $2^r$, with complex conjugation the diagonal involution and totally real fixed field. It is CM.

For a word $w\in\{2,3\}^r$, let $\rho_w$ be the external tensor product on $A_7^r$ with character $\chi_{w_i}$ in coordinate $i$. Apply reciprocity over $F$ to this finite-image representation.

### 2. Automorphic and local assertions

External tensor products are irreducible and pairwise distinct. Perfectness gives trivial determinant. Reciprocity therefore supplies the claimed $2^r$ cuspidal representations of degree $14^r$, trivial central character, conductor one, and identical complex parameters $1^{\oplus14^r}$.

The following rational Frobenius types show agreement above $S$.

- At $2$, the type is $7$.
- At $3$, the type is $2\,5$. There are no linear roots, and the unique quadratic factor is $x^2+x-1$, as follows from $x^7=x^{-1}$ on $\mathbf F_9^\times$.
- At $p>3$ in $S$, the reduction is $x(x^6-1)$, with Frobenius order dividing two.

All remain of order prime to $3$ after passage to $F$.

For every finite place, write $P_w(g,T)=\det(1-T\rho_w(g))$. The polynomials are integral since the power traces are integers, so the coefficients are rational by Newton’s identities and are algebraic integers by finite order. All words have identical characteristic polynomials at $g^3$, since all its power traces agree. Consequently

$$
P_w(g,T)^3\equiv P_w(g^3,T^3)\pmod3.
$$

Injectivity of Frobenius proves the asserted polynomial congruence, including places above $3$ and rational discriminant primes.

### 3. Exact polynomial matching and twists

For two words at Hamming distance $d$, let $B(g)$ count differing coordinates with ordered values $(2,-1)$ minus those with $(-1,2)$, ordered according to the two words.

For $3\nmid k$,

$$
\operatorname{tr}\rho_w(g^k)
=(-2)^{B(g)}\operatorname{tr}\rho_{w'}(g^k).
$$

This identity remains valid when both traces vanish. For $3\mid k$ the traces always agree.

Since $140=\operatorname{lcm}(4,5,7)$, raising to $140$ kills every prime-to-$3$ component and leaves both tensor traces nonzero. Thus

$$
P_w(g,T)=P_{w'}(g,T)
\iff \operatorname{tr}\rho_w(g^{140})
=\operatorname{tr}\rho_{w'}(g^{140})
\iff B(g)=0.
$$

The reverse direction uses equality of all power traces in characteristic zero.

Even **local twist equivalence** forces this same condition. Any twisting character must be unramified and of finite order by inertia and determinant. Absolute values of the $140$-power traces must consequently coincide, forcing $B(g)=0$. Local self-twists can nevertheless exist.

Chebotarev supplies places with $B(g)\ne0$ for every distinct pair, ruling out global twists. Independence gives the exact polynomial matching density

$$
\boxed{\displaystyle
\frac{\operatorname{CT}(7+X+X^{-1})^d}{9^d}.}
$$

The constant term $\operatorname{CT}$ means the coefficient of $X^0$. At each of the $d$ differing coordinates, the three possible contributions to the balance have probabilities $1/9,7/9,1/9$ for $-1,0,1$, respectively. For $d=1$ the density is $7/9$. For $d=2$ the density is $(49+2)/81=17/27$, since opposite discrepancies can cancel.

### 4. Ordinary trace matching density

The common nonzero probability per coordinate is

$$
a=\frac{1170}{2520}=\frac{13}{28}.
$$

If any coordinate vanishes, both tensor traces vanish. Conditional on all coordinates being nonzero, each differing coordinate contributes $+1,-1,0$ to $B$ with probabilities

$$
\frac{28}{117},\quad\frac{28}{117},\quad\frac{61}{117}.
$$

Hence the exact ordinary trace matching density is

$$
\boxed{\displaystyle
1-\left(\frac{13}{28}\right)^r+
\left(\frac{13}{28}\right)^r
\operatorname{CT}\!\left[
\left(1+\frac{28}{117}(X+X^{-1}-2)\right)^d
\right].}
$$

For $d=1$ this simplifies to $1-\frac29(13/28)^{r-1}$, a useful check.

## Reproduce the Lean proofs

With Lean 4.34.1 on the path, run the following from a checkout.

```sh
lake build
```

There are no external Lean dependencies.

| Source | What Lean proves |
|---|---|
| [SubsetPairs.lean](SubsetPairs.lean) | Coverage of the sorted partitions, the character tables and inner products, class weights, power checks and exact counts for both densities |
| [TensorMatching.lean](TensorMatching.lean) | Trace factorization for all powers, the power-140 criterion and the weighted coefficient recurrence for arbitrary finite words |
| [JointSatoTate.lean](JointSatoTate.lean) | Multiscale bounds, finite dual certificate, explicit norm remainder, Walsh inversion, missing words and parity conditions |
| [ClassTower.lean](ClassTower.lean) | Finite quotient argument, discriminant lifts, dimension and packing bounds, twist obstruction, coefficient congruences and power traces |
| [DelayedMismatch.lean](DelayedMismatch.lean) | Square-class arithmetic, spacing and collision bounds, progressions and an explicit primorial bound |

The other three modules have scope descriptions in the linked proofs above. The field constructions, Chebotarev, the analytic estimates for the longer cutoff and the automorphic consequences are written arguments. None of these eight modules imports the upstream correspondence. The Sato–Tate estimates also require analytic hypotheses and arguments described in the paper.

For background, see [Walji on matching densities](https://doi.org/10.1090/proc/12996) and [Martin and Walji on distinguishing characters](https://doi.org/10.4064/aa170120-1-5). We make no claim of priority.

## Independent checks and references

Run `node verify.mjs` with Node.js 22 or newer. The [verification script](verify.mjs) enumerates actual permutations, obtains Euler polynomials by Newton's identities and checks them against the orbits on subsets. It also compares all six pairs of words on the 81 ordered conjugacy-class pairs of $A_7^2$ and checks the reductions of the two defining polynomials at 2 and 3.

Run `node verify-tower.mjs` to reproduce the [explicit field](ClassTower.md#a-reproducible-instance). The [script](verify-tower.mjs) certifies the 256 auxiliary primes and checks all 321 specified discriminant valuations with exact integers. This calculation may take several minutes.

See [Related work and search scope](RELATED.md) for references and limitations.
