# Cubic fields, radicals, Frobenius traces, automorphic spectra and values of $L$-functions

**[Find a manuscript by topic · 中英文选题检索](https://yanshaoqwq.github.io/gln-corollaries/)** · [All 57 questions](TOPICS.md) · [Problem sources](https://yanshaoqwq.github.io/gln-corollaries/problems/) · [14 selected papers in one PDF](https://github.com/yanshaoqwq/gln-corollaries/releases/download/selected-v1.0.0/Selected-Manuscripts.pdf)

[14-paper collection on Zenodo](https://zenodo.org/records/25875492) · [DOI 10.5281/zenodo.25875492](https://doi.org/10.5281/zenodo.25875492) · [Collection BibTeX](https://yanshaoqwq.github.io/gln-corollaries/collection.bib)

> **yanshao** · All contributions to these manuscripts and their accompanying original code were made by GPT-6.3 Astra. No human has reviewed the work. yanshao is listed as author in name only.
>
> 声明：均由gpt6.3astra贡献，未经人工审核，作者仅挂名。

<details>
<summary>Selected papers by research question · 14 篇精选稿</summary>

Each title links to a standalone article with its abstract, full text, PDF and verification notes. The [release](https://github.com/yanshaoqwq/gln-corollaries/releases/tag/selected-v1.0.0) contains all fourteen papers. The Frobenius applications in the first two papers assume the analytic hypothesis (H) of the first paper.

| Paper | Subject | Full text |
| --- | --- | --- |
| 01 | K3 surfaces, Picard rank jumps, Lang–Trotter problem | [Prescribed Frobenius angles, excess Picard rank and interval discrepancy](https://yanshaoqwq.github.io/gln-corollaries/papers/k3-picard-rank-jumps/) |
| 02 | Frobenius angles, Poisson approximation, Diophantine approximation | [Poisson approximation for near relations among Frobenius angles](https://yanshaoqwq.github.io/gln-corollaries/papers/frobenius-angle-poisson/) |
| 03 | Tate classes, abelian varieties over finite fields, powers of abelian varieties | [How late can exceptional Tate classes first appear on a self-power?](https://yanshaoqwq.github.io/gln-corollaries/papers/exceptional-tate-self-powers/) |
| 04 | exceptional Tate classes, prime-power dimension, ordinary simple abelian varieties | [The first exceptional self-power in every prime-power dimension](https://yanshaoqwq.github.io/gln-corollaries/papers/prime-power-tate-classes/) |
| 05 | exceptional Tate classes, dimension 27, Wei Xie | [Five exceptional Tate polynomials in dimension 27](https://yanshaoqwq.github.io/gln-corollaries/papers/tate-polynomials-dimension-27/) |
| 06 | Dedekind zeta function, first zero height, lowest zero | [The three largest first zero heights of Dedekind zeta functions](https://yanshaoqwq.github.io/gln-corollaries/papers/largest-dedekind-first-zeros/) |
| 07 | Dirichlet L-functions, least conductor cutoff, Zhao | [Sharp conductor cutoffs for the lowest Dirichlet zero from height two onwards](https://yanshaoqwq.github.io/gln-corollaries/papers/dirichlet-zero-conductor-cutoffs/) |
| 08 | Yudin problem, spherical polynomials, positive area | [Local minima of positive area on a sphere](https://yanshaoqwq.github.io/gln-corollaries/papers/yudin-spherical-caps/) |
| 09 | Gegenbauer weights, ultraspherical weight, Jacobi polynomials | [The smallest positive set for ultraspherical weights](https://yanshaoqwq.github.io/gln-corollaries/papers/ultraspherical-positive-sets/) |
| 10 | bandlimited functions, Bessel zeros, exponential type | [The length of a positive set for power weights](https://yanshaoqwq.github.io/gln-corollaries/papers/bandlimited-positive-set-length/) |
| 11 | fifth moment problem, gamma sums, moment space | [Fifth moments of gamma sums can have a gap](https://yanshaoqwq.github.io/gln-corollaries/papers/gamma-fifth-moment-gaps/) |
| 12 | gamma sum approximation, Gaussian quadratic forms, generalized chi-square | [Compressing gamma sums with exponentially small total variation error](https://yanshaoqwq.github.io/gln-corollaries/papers/gamma-sum-compression/) |
| 13 | noisy moments, total variation distance, Gaussian quadratic polynomials | [How much do finitely many moments tell us about a Gaussian quadratic polynomial?](https://yanshaoqwq.github.io/gln-corollaries/papers/noisy-moments-gaussian-quadratics/) |
| 14 | Gaussian quadratic polynomials, noncentral gamma sums, moment matching | [Matching 2N+1 moments with N noncentral gamma terms](https://yanshaoqwq.github.io/gln-corollaries/papers/noncentral-gamma-moment-matching/) |

</details>

Each paper states its arithmetic hypotheses. Where a paper invokes [constantterm/gln at revision 9924a35](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean), the cited statements are assumptions. See [what Lean proves](#reproduce-the-lean-proofs) for the scope of the accompanying modules.

The [cubic field count without a cutoff](MonogenicCubics.md#results) and the [radical limits](RadicalLimits.md#the-arithmetic-hypothesis) assume [ordinary $abc$](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ABC/Main.lean#L46-L48). The computable thresholds in the second paper use [additional effective statements](RadicalLimits.md#the-arithmetic-hypothesis). We take the cited statements of `openai/math` as hypotheses.

## How often does the Chebyshev error change sign?

Let $W_\psi(T)$ count strict sign changes of $\psi(x)-x$ up to $T$. Assume [the finite assertion (B)](PsiChanges.md#1-the-question-and-the-finite-input) from Best and Trudgian, which excludes nonzero integer relations among the first $100$ positive zeta ordinates with every coefficient of absolute value at most $80$. Under this assumption [Theorem A](https://yanshaoqwq.github.io/gln-corollaries/papers/chebyshev-psi-sign-changes/) gives

$$
 \liminf_{T\to\infty}\frac{W_\psi(T)}{\log T}>9.30>\frac{2\gamma_1}{\pi},
$$

where $\gamma_1$ is the first positive ordinate. This gives the bound in [Martin’s #17, Problem 1(b)](https://arxiv.org/pdf/2407.03530v1#page=7). Under RH the proof compares two samples of a Gaussian average. If RH fails, Kaczorowski’s theorem gives the conclusion without the finite assertion.

The [numerical certificate](PsiCertificate/README.md) checks zero brackets, Bessel estimates and quadrature sums. [Lean](PsiChanges.lean) proves [finite implications](PsiChanges.md#10-lean-companion). The exclusion of integer relations remains an external input.

## How often do nearby values of the Chebyshev error have opposite signs?

Assume RH for the Riemann zeta function. Fix a single deletion of positive zero ordinates removing $O(\sqrt{t\log t})$ copies through height $t$. Assume the remaining list admits no nonzero finitely supported integer relation with all coefficients of absolute value at most two. Under these hypotheses [Small increments and sign changes of the Chebyshev error](https://yanshaoqwq.github.io/gln-corollaries/papers/chebyshev-error-short-increments/) gives the logarithmic density $d(h)$ of opposite signs of $\psi(x)-x$ at $x$ and $xe^h$ for each fixed $h>0$. As $h\downarrow0$,

$$
 d(h)\sim p(0)\sqrt{\frac{2}{\pi}h\log(1/h)},
$$

where $p$ is the limiting density of $(\psi(x)-x)/\sqrt x$ in logarithmic time and $p(0)>0$. Consequently the number of strict sign changes up to $T$ divided by $\log T$ tends to infinity.

[Lean](PsiIncrements.lean) checks finite frequency collisions, a diagonal sum and an increment bound for natural heights. The [integer verifier](verify-increments.cjs) checks the numerical bounds for the resonance integral. The limiting arguments are [written proofs](PsiIncrements.md#7-crossings-near-zero).

## How much of a derivative moment can simple zeros on the critical line supply?

Write $L=\log T$. For each fixed real $k$, [Real moments of the derivative of the Riemann zeta function](https://yanshaoqwq.github.io/gln-corollaries/papers/simple-zeta-zero-derivative-moments/) gives the unconditional bound

$$
\sum_{\rho\in\mathcal S}|\zeta(2\rho)|^{2v}|\zeta'(\rho)|^{-2k}
\gg_{k,v} T L^{(1-k)^2}
$$

for every fixed real $v$. The set $\mathcal S$ consists of simple zeros $\rho=1/2+i\gamma$ with $T<\gamma<2T$ satisfying (1). Each is at complex distance at least $d/L$ from every other zero, $D^{-1}\le|\zeta(2\rho)|\le D$, and $\log|\zeta'(\rho)|$ lies within $D\sqrt{\log L}$ of $(1-k)\log L$. The constants $0<d<1<D$ can depend on $k$.

Taking $v=k>0$ gives the quotient moment with the [corrected exponent in Ng's Problem 2](https://arxiv.org/abs/2606.12376v2). At $k=1$ the bound has an unspecified positive coefficient. Theorem 2 gives two-sided order with the additional polynomial test (4). Both theorems have written proofs.

We can also define the family by zero locations alone. Keep simplicity, the critical line and separation. For every $1\le R\le L^2$ require all subintervals within ordinate distance $R/L$ to have zero counts within $C(2+R)^\theta$ of the integrated density, and every zero there within horizontal distance $C(2+R)^\theta/L$ of the critical line. For any fixed $0<\theta<1$ and suitable $C,d$, [Theorem 9](SimpleZeroMoments.md#10-two-sided-order-under-tests-on-the-zeros-alone) gives two-sided order $T L^{(1-k)^2}$ for this family, with no derivative or numerator test. [Theorem 8](SimpleZeroMoments.md#9-local-zero-counts-around-the-selected-zeros) supplies the lower bound even with logarithmic errors. The [Lean file](SimpleZeroMoments.lean) verifies finite parts of the argument under the [specified hypotheses](SimpleZeroMoments.md#scope-of-the-lean-verification).

## One starting point for the generalized Sun inequality

For $W_a(x)=\sum_{m\le x}(-a)^{\Omega(m)}$, the [pointwise bound](https://yanshaoqwq.github.io/gln-corollaries/papers/generalized-sun-inequality/)
holds for every real $a\ge2$ and $x\ge3078$.

$$
 \frac{|W_a(x)|}{x^{\log_2a}}\le
 1-\frac2a+\frac7{a^2}-\frac{9458}{1565a^3}<1.
$$

Equality in the first inequality occurs only at $(2,3130)$.
The threshold is least possible. This gives
[Johnston–Leong–Tudzi, Conjecture 1.4](https://arxiv.org/abs/2408.04143v3)
with a common threshold. The proof uses the external estimates and reported
computations specified in [§1](SunPoint.md#1-result), including estimates
from [Chen's preprint](https://doi.org/10.5281/zenodo.23575284).
Run `node SunPointChecks.cjs` for the accompanying integer checks
with Node.js 22 and a 64-bit GNU C++17 compiler supporting `__int128`.
The [Lean proofs](SunPoint.lean) cover the components listed in
[§9](SunPoint.md#9-scope-of-the-lean-verification).

## Where does the limiting Sun profile attain its maximum?

For real $a\ge7$ and $W_a(x)=\sum_{m\le x}(-a)^{\Omega(m)}$, [the limiting profile](https://yanshaoqwq.github.io/gln-corollaries/papers/sun-profile-maximizer/) has a unique maximizing phase at the powers of two. In fact

$$
 \limsup_{x\to\infty}\frac{|W_a(x)|}{x^{\log_2 a}}
 =\frac{1}{1+1/a}\sum_{m\ {\rm odd}}
       (-1/a)^{\lceil\log_2m\rceil-\Omega(m)} .
$$

The sum converges absolutely. A dyadic estimate for every interval of phases starting at zero gives a strict gap away from zero. Run `node PhasePeakChecks.cjs` for the integer inequalities. The [Lean module](PhasePeak.lean) covers selected finite steps.

## How many cubic fields have a power integral basis?

Let $M_\pm(X)$ count cubic fields up to isomorphism with $0<\pm D_K<X$ and $\mathcal O_K=\mathbf Z[\theta]$ for some $\theta$. Assuming [ordinary abc](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ABC/Main.lean#L46-L48), [Monogenic cubic fields ordered by discriminant](https://yanshaoqwq.github.io/gln-corollaries/papers/monogenic-cubic-fields/) gives the cubic case of [Bhargava, Shankar and Wang I, Remark 5.6, (42)](https://arxiv.org/pdf/1611.09806v3#page=26). For each sign and every $\varepsilon>0$,

$$
 M_\pm(X)=\frac{3C_\pm}{2\zeta(2)}X^{5/6}+O_\varepsilon(X^{2/3+\varepsilon}),
 \qquad C_+=\frac{2^{1/3}\mathrm B(1/6,1/2)}{15\sqrt3},
 \qquad C_-=\sqrt3\,C_+ .
$$

Under the same hypothesis, the error term also bounds the total number of generator classes in fields with at least two classes. We identify generators up to sign and integral translation before taking any field automorphisms into account. [Theorem 2](MonogenicCubics.md#results) gives unconditional estimates with a cutoff on the centered conjugates. [Lean](MonogenicCubics.lean) checks the signed equation and finite counts for small denominators in [Section 7](MonogenicCubics.md#7-how-often-do-two-generators-occur). The [finite tests](verify-cubics.cjs#L54-L89) include congruences in the maximality sieve.

[Swaminathan, Theorem 1.8](https://hexagonmath.org/abs/2612.05546) and [Le, Theorem B](https://hexagonmath.org/abs/2612.06259) already give the field asymptotic. Le obtains the same explicit error exponent. See [related work on monogenic fields](RELATED.md#monogenic-cubic-fields).

## When can binary cubics represent the same primes?

[Exceptional primes and rigidity for binary cubic forms](https://yanshaoqwq.github.io/gln-corollaries/papers/binary-cubic-forms-prime-values/) considers primitive irreducible integral binary cubics and positive primes, with no height cutoff on the representing vectors. For two forms with the same cyclic cubic root field $K$, the number of primes up to $X$ admitting representations unrelated by a rational change of variables is

$$
O\left(\left(1+\frac{\log X}{\log(2d_K)}\right)^2\right).
$$

Here $d_K$ is the absolute field discriminant and the constant is absolute. For three forms with the same cyclic cubic root field only an absolutely bounded number of primes admit three pairwise unrelated representations, over the entire range. [Theorem 1](CubicPrimes.md#1-representations-and-results) gives explicit bounds even for ordered tuples and allows repeated forms. At equal discriminants every change of variables relating prime representations is integral unimodular.

For arbitrary cubic root fields, assume also that neither form has a fixed prime divisor. A [finite test](CubicPrimes.md#6-a-finite-criterion-for-agreement) decides whether all but finitely many primes of one form occur for the other. The possible finite symmetric differences are exactly the subsets of $\{2,3,5\}$ missing at least one of $2,5$. At most seven integral classes can have pairwise finite symmetric differences, or four for noncyclic fields. [Examples](CubicPrimes.md#8-exact-examples) attain both bounds with identical prime sets. The results are unconditional. [Lean](CubicPrimes.lean) verifies the finite bounds under stated inputs and the prime sets in the two lists of examples.

## How often can three radicals have prescribed sizes?

Let $a,b$ be coprime positive integers with $a+b=c$, and let $\operatorname{rad} n$ be the product of the distinct prime divisors of $n$. Fix a nonempty open interval $I\subseteq(0,1)$. For every fixed $6/17\le r\le1$ and every sufficiently large real $X$, at least a constant times $X^{3r-1}$ ordered triples satisfy

$$
 X<c<2X,\qquad a/c\in I,\qquad
 \operatorname{rad} a\asymp\operatorname{rad} b\asymp\operatorname{rad} c\asymp X^r .
$$

The constants may depend on $r,I$. [Prescribing the three radicals of a primitive sum](https://yanshaoqwq.github.io/gln-corollaries/papers/prescribed-radicals-abc/) also treats unequal exponents. The bounds are unconditional. [Lean](RadicalCounts.lean) checks the construction of two independent signed solutions and [finite estimates for a supplied list of primitive pairs](RadicalCounts.md#9-lean-companion). The paper proves the asymptotic lower bounds.

## Which triples of radicals occur in a primitive sum?

Let $r(n)$ be the product of the distinct prime divisors of $n$. For coprime positive integers $a,b$ with $a+b=c$, [Simultaneous radical limits at primitive integral points](https://yanshaoqwq.github.io/gln-corollaries/papers/martin-simpson-radical-limits/) answers the [Martin–Simpson question](https://personal.math.ubc.ca/~gerg/index.shtml?abstract=TDSLPRAC) under the [ordinary $abc$ hypothesis](RadicalLimits.md#the-arithmetic-hypothesis). As $c\to\infty$, the limit set of

$$
 \frac{(\log r(a),\log r(b),\log r(c))}{\log c}
$$

is the part of the unit cube where the coordinates sum to at least one. The same set occurs with any prescribed limit of $a/c$ in $[0,1]$ and any fixed class $(a_*,b_*)$ modulo $M\ge1$ with $\gcd(a_*,b_*,M)=1$. The paper gives a lower bound for the number of realizations in short intervals and proves a [theorem for binary forms](RadicalLimits.md#theorem-2-a-uniform-estimate-for-binary-forms).

Under the same hypothesis, the minimum of the three prime factor counts with multiplicity has limsup $2/\log30$ after division by $\log c$. The same limsup holds for the largest $k$ such that each entry is divisible by a $k$th power with base at least two, allowing a different base for each entry. The [counting theorem](RadicalLimits.md#theorem-6-the-extremum-and-the-counts) imposes no extra residue class. The effective $abc$ inputs give computable thresholds for rational data.

[Lean](RadicalLimits.lean) checks finite interpolation, congruence, counting and inequality steps under the [stated hypotheses](RadicalLimits.md#lean-companion). The construction of the maps, the arithmetic estimates and the asymptotics are written proofs.

## How freely can higher roots prescribe a prime ideal race?

Fix $L\ge2$, a prime $q\nmid L$ and an integer $X\ge1$. In one finite metabelian group of exponent $qL$, choose one element $x_s$ for each assignment of integers $s(d)\in[-X,X]$ to the divisors $d>1$ of $L$. With $s(1)=0$, the construction gives

$$
 \#\{y:y^k=x_s\}=B(n)+Cs(n),\qquad n=\gcd(k,L),\quad q\nmid k,
$$

with the same positive integer $C$ for all entries. There are no roots when $q\mid k$. The elements commute, have order $q$ and have conjugacy classes of equal size. For fixed $L,q$ the group has order polynomial in $X$.

[Simultaneous higher-root counts and prime ideal races](https://yanshaoqwq.github.io/gln-corollaries/papers/prime-ideal-races-higher-roots/) also prescribes equality patterns of induced functions. In a regular embedding it determines all relations with coefficients summing to zero among the counts above individual rational primes at each residue degree. For a suitable choice of extension these counts agree above every ramified rational prime. The arithmetic argument uses ordinary Chebotarev. See the [Lean proofs](RootTables.lean) of the finite counting identities and the [enumeration checks](RootTablesChecks.mjs).

## How small can the Galois group be when higher-root counts first differ?

For an odd prime $p$, compare two elements of the same order in a finite group. Suppose their numbers of $j$-th roots agree for every squarefree $j<2p$ and differ at $2p$. The minimum group order equals Hayani's minimum relative degree $n_p$ with $\gamma=2\iota=2p$. In particular,

$$
 n_7=896,\qquad n_{11}=2816,\qquad n_{13}=3328,\qquad n_{31}=15872.
$$

For $p\ge7$, the only possible order below $16p(p+1)$ is $16p(p-1)$, attained exactly when $p-1$ is a power of two. The upper endpoint is attained exactly when $p+1$ is a power of two. For the same primes any order below $24p^2$ must be $2pn$ for the unique power of two $6p<n<12p$. Equality at $24p^2$ is impossible.

[A gap in the orders of finite groups with unequal higher-root counts](https://yanshaoqwq.github.io/gln-corollaries/papers/minimum-group-order-higher-roots/) proves the bounds, gives explicit groups and specifies number fields by polynomials and fixed subgroups. These are unconditional written proofs. The interpretation as a bias in prime ideal races uses Hayani's analytic hypotheses. The [Lean file](HigherRootMinima.lean) verifies the two general constructions and derives the lower bounds from specified local data. The [enumeration checks](HigherRootMinimaChecks.mjs) include the examples at $11$ and $13$.

## How small a group can realize a progression of root counts?

Fix distinct primes $p,q$ and let $f$ be the multiplicative order of $q$ modulo $p$. In a metabelian group of exponent $pq$, take $N\ge2$ elements of order $q$ with equal conjugacy class sizes and distinct numbers of $p$-th roots. The least possible $\log |G|$ has order $f\log q\log N$ with absolute constants. This remains true if the counts must form an arithmetic progression.

[The size of a metabelian group with prescribed prime-root counts](https://yanshaoqwq.github.io/gln-corollaries/papers/metabelian-prime-root-counts/) proves the lower bound assuming only equality of the $p$-parts of the class sizes. The upper bound uses a chain of linear tests and gives commuting elements with pairwise nonconjugate cyclic subgroups. See the [Lean proofs](PrimeTables.lean) of the odd-prime counting identities and the conditional lower bound, and the [finite checks](PrimeTablesChecks.mjs) for both constructions.

## When do completely split primes first take the lead?

For a finite Galois extension $F/K$, write $n=[F:\mathbb Q]$ and $L=3+\log|\operatorname{disc}F|/n$. Write $\pi_1$ and $\pi_C$ for the counts by norm of unramified prime ideals with identity Frobenius and Frobenius in $C$, respectively. Under the Artin holomorphy and Riemann hypotheses in [Theorem A](ChebotarevLeads.md#1-the-question-and-the-bounds) for all nontrivial irreducibles, every nonidentity conjugacy class $C$ satisfies

$$
 \log\log\min\{x\ge2:|C|\pi_1(x)>\pi_C(x)\}
 \ll nL^{1+4/|C|}(\log L)^2.
$$

In the [dihedral family](ChebotarevLeads.md#6-reflections-against-complete-splitting) of order $2\ell$ constructed in §6, the bound is $O(\ell\log\ell\,(\log\log\ell)^2)$ against all reflections as one class. This waiting time allows common zeros. The high bias estimate (4) adds a uniform bound on the combined nonreal orders of the nontrivial factors through absolute height $\ell\log\ell$. [Lean](ChebotarevLeads.lean) checks finite phase returns and the passage from assumed local bounds to witnesses and mass estimates.

## How finely can primes sample a division field and a Sato–Tate angle?

Fix a non-CM elliptic curve over $\mathbb Q$ and a prime $\ell$. For $M=\ell^m$ with $m\ge1$, record the Frobenius class on $M$-torsion and the angle at each good prime away from $\ell$. Use any of the [three prime weights](FrobeniusHeat.md#1-how-fast-may-the-level-grow-and-the-heat-time-decrease). Apply heat only to the angle for time $0<t\le1$. Under the [specified cuspidal transfers](FrobeniusHeat.md#2-the-arithmetic-hypotheses-and-their-cost) for every finite irreducible through angular degree $2J+8$, the joint law converges to the product of class mass and Sato–Tate measure in relative entropy without a Riemann hypothesis if

$$
 M/\sqrt t\le(\log X)^{1/2-\epsilon},\qquad
 s=(t\log X/M^2)^{1/3},\qquad J=\lceil\sqrt{s/t}\rceil
$$

for fixed $0<\epsilon<1/2$. [Frobenius classes at growing division level and shrinking heat time](https://yanshaoqwq.github.io/gln-corollaries/papers/sato-tate-division-fields/) also proves convergence for $M\ll X^a$, $t\gg X^{-2b}$ and $4a+3b<1$ with $a,b\ge0$, under the transfers and the critical-line hypothesis for nonconstant modes through $\lceil\sqrt{2\log X/t}\rceil$. In the opposite direction, $X\sqrt t/(M^2\log X)\to0$ forces total variation to tend to one by sampling alone.

[Lean](FrobeniusHeat.lean) checks the [summation, projection, conditioning and covering arguments](FrobeniusHeat.md#8-scope-of-the-lean-companion) given the coefficient, geometric, pairing and approximation hypotheses. The prime estimates and entropy bounds are written proofs.

## How large is the lead in the greatest prime factor race?

Let $P(n)$ be the greatest prime factor of $n$ and let $f_b(x)$ count $2\le n\le x$ with $P(n)\equiv b\pmod 4$. [The bias in the greatest prime factor race modulo four](https://yanshaoqwq.github.io/gln-corollaries/papers/greatest-prime-factor-race/) answers [Sinha’s Question 2](https://mathoverflow.net/questions/433862/) assuming RH for the Dirichlet beta function alone. As $x\to\infty$,

$$
 f_3(x)-f_1(x)\sim\frac12\sum_{2\le n\le x}\frac1{\sqrt{P(n)}}
 \sim\frac{x}{4}\int_2^x\rho\!\left(\frac{\log x}{\log t}\right)\frac{dt}{t^{3/2}},
$$

where $\rho$ is the Dickman function. The pointwise comparison with the exact sum has relative error smaller than every fixed inverse power of $\log x$. For the [Dickman integral](SinhaBias.md#8-the-dickman-integral) the relative error has order $\sqrt{\log\log x/\log x}$. [Section 9](SinhaBias.md#9-removing-the-hypothesis-on-zeta) removes the initial assumption of RH for $\zeta$. The eventual lead leaves open whether another tie occurs after $3$.

[Lean](SinhaBias.lean) checks finite regrouping, prime powers, strict cutoffs and a Fourier identity given a root of the required order. The analytic comparison is a written proof.

## How often must two cuspidal traces differ?

Take two inequivalent unitary cuspidal representations of $\mathrm{GL}_3$ over a number field. Assume neither is induced from a character over **any cubic extension**, including a non-Galois one, in the sense of the local polynomial identity in [equation (1)](WaljiDensity.md#1-the-question-and-the-answer). Under the [common parameter, local compatibility and prime sum hypotheses](WaljiDensity.md#2-hypotheses) and the [finite projective classification](WaljiDensity.md#53-a-single-finite-projective-image), the natural and Dirichlet densities of primes with unequal Satake traces coincide. The value is $2/7$, $1/3$ or at least $10/27$.

[Trace disagreement on $\mathrm{GL}_3$ and components of joint parameter groups](https://yanshaoqwq.github.io/gln-corollaries/papers/walji-gl3-trace-disagreement/) characterizes the first two values and allows arbitrary unitary norm twists. Excluding only **cyclic** cubic induction admits a [conditional example of density $5/18$](WaljiDensity.md#62-a-pair-missed-by-every-cyclic-cubic-test), with the ground field allowed to vary.

[Lean](WaljiDensity.lean) checks the two actions in [§6.2](WaljiDensity.md#62-a-pair-missed-by-every-cyclic-cubic-test), the obstruction to cyclic induction and the count $30/108$ under the [stated scalar assumptions](WaljiDensity.md#lean-companion). The field construction, automorphic transfer and density theorem are written arguments.

## How many quadratic fields admit an unramified alternating extension?

Count quadratic fields $K$ of absolute discriminant at most $X$ that admit a Galois extension $L/K$ with group $A_n$ unramified at every finite and infinite place. Require $L/\mathbf Q$ to be unramified above a fixed finite set $S$ of rational primes. Write $N^+_{n,S}(X)$ for the real count and $N^-_{n,S}(X)$ for the imaginary count. For fixed $n\ge5$ and every $\varepsilon>0$, [Distinct quadratic discriminants and unramified alternating extensions](https://yanshaoqwq.github.io/gln-corollaries/papers/unramified-alternating-extensions/) proves unconditionally that

$$
 N^\pm_{n,S}(X)\gg_{n,S,\varepsilon}X^{(2n-1)/(n(n-1))-\varepsilon}.
$$

Each base counts once. The construction uses polynomials with all roots real for the real count and with one nonreal pair for the imaginary count. With a positive even number of nonreal pairs, [both real places ramify](DistinctDiscriminants.md#inertia-at-infinity-and-signatures) in $L/K$.

[Lean](DistinctDiscriminants.lean) checks [finite multiplicity and sieve estimates](DistinctDiscriminants.md#lean-companion) from supplied data. The asymptotic bound and field construction are written proofs.

## How much can missing prime data hide?

Form a matrix with a column for each normalized unitary cuspidal representation and a row of weighted traces for each prime in a smooth dyadic window. If the column degrees are $d_i$, the elementary lower bound for the surviving energy degenerates at erased weight $1/\sum_i d_i^2$.

[Critical erasure of prime traces](https://yanshaoqwq.github.io/gln-corollaries/papers/critical-density-prime-traces/) describes what happens near that threshold under the parameter and analytic hypotheses of §4 and the window and erasure bounds (H). For a sufficiently small least squared singular value $\ell$, the columns contain almost all the constituents of an induced character, measured by squared degree. For the unique minimizing triple, let $m$ be the missing fraction and $t$ the surviving weight of the corresponding Frobenius class times the extension degree. Then

$$
\ell=m+t+O_w((m+t)^2).
$$

The estimate holds at fixed small tolerances. As those tolerances and the score tend to zero, the second-order correction is $-mt$. The paper gives a separate estimate for individual vectors and an exact criterion for rank loss. [PrimeErasure.lean](PrimeErasure.lean) checks finite row and completion inequalities. The quadratic estimate uses additional entrywise bounds in §6.4.

## Which field produced a Hecke eigenfunction?

Consider a compact tower for an inner form of $\mathrm{PGL}_{25}$ over $\mathbb Q(i)$. Under forward finite-image reciprocity, a prescribed quintic with Galois closure group $S_5$ gives a subspace of a single Laplace eigenspace on each component at level $7^r$ for $r\ge2$. The subspace has dimension comparable to $\operatorname{vol}^{21/52}$. For sufficiently large $r$, one can simultaneously approximate arbitrary targets in $[0,25]$ for about $r/(\log r)^2$ commuting positive Hecke operators.

[A quintic field in the joint Hecke spectrum](https://yanshaoqwq.github.io/gln-corollaries/papers/hecke-spectrum-quintic-field/) also gives fixed tests that recognize the inducing field among finite-image matches. Spherical Ramanujan at the complex place in **rank five** makes the eigenvalue the first positive one at $25/26$ of the symmetric-space threshold. A separate converse supplies finite image at that minimum. The uniform operator bound on the whole mean-zero space uses finite-place Ramanujan. [QuinticSpectrum.lean](QuinticSpectrum.lean) and [QuinticRay.lean](QuinticRay.lean) check the [finite models and conditional cubature argument](QuinticSpectrum.md#10-scope-of-the-lean-component).

## Can all quadratic twists meet independent targets?

Take the $2^r-1$ quadratic subfields of $\mathbb Q(\sqrt{q_1},\ldots,\sqrt{q_r})$ for distinct primes $q_i$ in a prescribed progression in $(X,2X]$. Fix a list of distinct mixed symmetric powers of odd total degree formed from pairwise geometrically nonisogenous non-CM elliptic curves over $\mathbb Q$. Prescribe a large or small value at $s=1$ independently for each power and each quadratic twist. Under the hypotheses of [Simultaneous edge values](https://yanshaoqwq.github.io/gln-corollaries/papers/quadratic-twists-edge-values/), the worst pattern's optimal common signed logarithmic margin is asymptotic to

$$
\frac{c}{D_r}\big(\log\log\log X-\log(r\log 2)\big),
\qquad 2\le r=o(\log\log X).
$$

Here $c$ is a joint trace integral and $D_r$ a Walsh norm. For even $r$, $D_r=(2^r-1)2^{-r/2}$. The same leading term applies to the interpolation radius at tolerance $C/(D_r(\log\log X)^3)$ for sufficiently large fixed $C$. The count of tuples applies separately to each target. The paper specifies when the finer additive loss in growing even rank stays bounded.

The [Lean verification](TwistExtremes.md#9-scope-of-the-lean-verification) covers [Walsh inequalities](TwistExtremes.lean), [finite counts for a fixed prescription](TwistPools.lean) and [exchange and limit arguments](TwistMeasures.lean) under explicit hypotheses. The analytic estimates and realization by primes remain in the paper.

## Can many zeros and poles survive in the same short interval?

If two number fields of degree $n\ge3$ have different Dedekind zeta functions, their quotient has both zeros and poles in many intervals of length two high in the critical strip. In each dyadic block $[T,2T]$ the paper gives at least $T\exp(-C\log T/(\log\log T)^2)$ disjoint such intervals. Each contains at least $c(\log T/\log\log T)^{1/n}$ of **each** sign, counted with multiplicity after cancellation at identical complex points.

[Zeros and poles after cancellation](https://yanshaoqwq.github.io/gln-corollaries/papers/zeta-zeros-poles-cancellation/) proves this field bound and the separate microscopic result for quadratic fields using classical inputs. Prescribed patterns of sharp counts for general automorphic products use the additional critical-line and pair hypotheses in §8. [Finite proofs in Lean](ZetaSeparation.lean)

## How many strict sign patterns can primes realize?

Take $d$ non-CM elliptic curves over the rationals, pairwise non-isogenous over the algebraic closure. Under the [specified lift, Grand Riemann and equidistribution hypotheses](JointSatoTate.md#2-arithmetic-hypotheses), all $2^d$ strict signs of their Frobenius traces occur among the primes in $(X,2X]$ for sufficiently large $X$ if

$$
d\le\left(\frac{1}{2\log B}-\epsilon\right)\log X,\qquad
B=4+\frac{256}{15\pi},\qquad
1+\log N=X^{o(1)},
$$

where $\epsilon>0$ is fixed and $N$ is the product of the distinct primes of bad reduction. The coefficient of $\log X$ before subtracting $\epsilon$ is about **0.2228**. The constant $B^d$ is the exact minimum norm for a supported test of integral one. The true prime threshold remains open in this argument.

[Joint Sato–Tate in logarithmic dimension](https://yanshaoqwq.github.io/gln-corollaries/papers/joint-sato-tate-growing-dimension/) gives a separate sharp-count estimate. In the setting above the relative error is $O(X^{-1/64})$ for $d\le(\log X)/40$. The paper also treats products of intervals, a finite Galois condition and compatible signs of quadratic twists.

[JointBudget.lean](JointBudget.lean) checks the conductor bounds and finite sums for a single product given local and analytic estimates. [JointSatoTate.lean](JointSatoTate.lean) checks the truncation, the dual inequality and norm remainder, and the passage from parity estimates to realized and missing words. The [scope section](JointSatoTate.md#7-scope-of-the-lean-verification) identifies the inputs to each calculation.

## When equal Frobenius traces miss different Euler factors

Under finite-image Artin reciprocity, there are infinitely many imaginary quadratic fields with two cuspidal representations of $\mathrm{GL}_{14}$ whose full local Euler polynomials agree at a set of finite places of density **$7/9$**. Both have conductor one, trivial central character and the same complex parameter. They are inequivalent even up to twisting. Their local polynomials agree modulo $3$ at **every** finite place.

The construction can force agreement above any specified finite set of rational primes. Taking products gives $2^r$ cuspidal representations of rank $14^r$ over a CM field. The exact matching density of two of them depends only on the Hamming distance between their labels. One trace, taken at the **140th power** of Frobenius, detects equality of the full polynomial throughout this family.

## Two ways to hide a local difference

**Keep the field fixed and increase the rank.** Given a finite set $S$ of rational primes and $b\ge\max(64,6+4\#S)$, one imaginary quadratic field works for every $n=2^a$, $a\ge1$. At rank $14n$ there are at least $2^{(b-1)n}$ pairs, all inequivalent up to twist. Every pair has the **same** Euler matching set of density $7/9$, including every place over $S$. Yet the ordinary traces of the entire family agree on a set of density at least $1-13/(28n)$. On one density-one set of places they even vanish eventually as the rank grows. The argument combines a tower with prescribed splitting, ray class constraints and induction. See [the proof over a fixed field](https://yanshaoqwq.github.io/gln-corollaries/papers/class-field-tower-euler-matching/) and [the Lean file](ClassTower.lean).

**Keep the rank fixed and increase the discriminant.** For each fixed $0<\delta<1/6$ and $0<\beta<3/(16\log 2)$, every sufficiently large $X$ gives at least $X^\delta$ distinct imaginary quadratic fields of absolute discriminant at most $X$. Each supports a rank-14 pair with matching density $7/9$ and full agreement at every place above every rational prime

$$
p\le\beta\log X\,\log\log\log X.
$$

The proof counts all the allowed residue patterns, then bounds collisions of quadratic fields. It gives a relative asymptotic for the fields in this construction. See [the proof of the lower bound for the first mismatch](https://yanshaoqwq.github.io/gln-corollaries/papers/least-distinguishing-prime/) and [the Lean file](DelayedMismatch.lean).

Both constructions give finite-image Galois representations unconditionally. Their cuspidal interpretations use the Artin hypothesis below. The papers specify which parts of each proof have been formalized.

## How often do excess Picard ranks occur at K3 reductions?

At good reductions of Costa and Tschinkel's two quartic K3 surfaces, the geometric Picard number increases from one to at least two. Under the analytic hypothesis (H) in [Prescribed Frobenius angles](K3SparsePicard/SparsePicard.md), the proportion of primes up to $B$ where it exceeds two satisfies

$$
\gamma(X,B)\ll_X B^{-1/40}(\log(2B))^{1/20}.
$$

The [report](K3SparsePicard/REPORT.md) explains the power and the gap to the predicted $B^{-1/2}$ asymptotic. The paper gives local counts for prescribed Frobenius angles, a determinant formula through collisions and a bound for interval discrepancy. The [Lean file](K3SparsePicard/SparseWeyl.lean) checks selected finite inequalities. See [verification](K3SparsePicard/VERIFICATION.md) for the separate Mathlib setup and numerical checks.

## When do products of Frobenius eigenvalues first come close to one?

For the two quartics above, let $t_1,\ldots,t_{10}$ be the ten angles in turns after determinant normalization. Scan every $H$ from 1 to $V=B^b$ and record each primitive integer pair $(m,n)$ up to sign as soon as $0<|m|_\infty\le H$ and $H^{10}|m\cdot t-n|\le \tau/\log V$. Under (H), for a uniform good prime in $(B,2B]$ and $0<b<1/2310$, the count approaches a Poisson law of mean $10240\tau/\zeta(11)$. Including multiples produces clusters of size $K$ with tail $\Pr(K\ge k)=k^{-11}$ in the limiting model.

[Poisson approximation for near relations](RareRelations/PoissonRelations.md) gives a total variation error and treats irregular sampling and marked counts. See the [report](RareRelations/REPORT.md), [Lean file](RareRelations/RareRelations.lean) and [verification record](RareRelations/VERIFICATION.md).

## How many self-powers can pass the divisor test before it fails?

In every characteristic there is an ordinary absolutely simple abelian variety of dimension 1024 over a finite field for which the first self-power with a geometric rational Tate class outside the divisor algebra is exactly $2^{58}$. For $g=2^a$ and $n=2^{\lfloor a/2\rfloor}$, the largest finite first power among ordinary absolutely simple $g$-folds with Galois Frobenius field has logarithm $n\log n+O(n)$, uniformly in the characteristic.

[First exceptional powers](FirstPower/FirstPower.md) gives the construction, upper bounds and a complex CM analogue. The [report](FirstPower/REPORT.md) and [verification notes](FirstPower/VERIFICATION.md) describe the scope and checks.

The [follow-up](FirstPower/AllDimensions/Powers.md) proves $\log T_p(g)\le\tfrac12\sqrt g\log g+O(\sqrt g)$ in every dimension without a Galois hypothesis. For a fixed prime $s$ and $g=s^a$ it proves $\log T_p(g)=n\log n+O_s(n)$, with $n=2^{\lfloor a/2\rfloor}$ for $s=2$ and $n=s^{\lfloor(a-1)/2\rfloor}$ for odd $s$. In dimension $3125$ two examples have the same first power $5^{36}$ and angle rank. One attains its minimum exceptional codimension there, the other at $2\cdot5^{36}$. See the [summary](FirstPower/AllDimensions/REPORT.md) and [checks](FirstPower/AllDimensions/VERIFICATION.md).

For the original variety in dimension $27$, [Five exceptional Tate polynomials](FirstPower/Dimension27/Dimension27.md) completes the case raised by Xie on the last possible first codimension. Exactly five polynomials occur, with angle ranks $25$, $21$ and $19$. Under a Galois Frobenius field, the two nonabelian groups of order $27$ remove two of the possibilities, as recorded in the theorem table. The exact enumerations, explicit witnesses and selected Lean lemmas are documented in the [verification record](FirstPower/Dimension27/VERIFICATION.md).

## How many positive Dedekind zeros lie near the real axis?

Let $K$ have degree $n$, absolute discriminant $D$, and $W=n+\log D$. Under ERH for $\zeta_K$, for each $\varepsilon>0$ and all sufficiently large $W$ there are $\gg_\varepsilon W/(\log W)^3$ zeros with

$$
 0<\gamma<\frac{3\pi/2+\varepsilon}{\log W}.
$$

The same lower bound holds in **every** open interval of length $(3\pi+\varepsilon)/\log W$ on the nonnegative half-line. Counts include multiplicity. Disjoint intervals then give at least $(T/(3\pi)-o(1))\log W$ distinct positive ordinates below each fixed $T>0$. [Many low Dedekind zeros](https://yanshaoqwq.github.io/gln-corollaries/papers/low-dedekind-zeros-erh/) treats [Odlyzko's Open Problem 6.2](https://doi.org/10.5802/jtnb.22) and gives an Artin variant for nonnegative characters. See the [verification record](LowDedekindZerosVerification.md) for the twelve local Lean lemmas and numerical comparisons.

Without ERH, [Unconditionally many positive Dedekind zeros approaching the real axis](https://yanshaoqwq.github.io/gln-corollaries/papers/unconditional-low-dedekind-zeros/) proves that, for $0<T\le1/4$,

$$
1+N_K((h,T))\ge\frac{W T^3}{65536\,4^m},\qquad
h=\frac{T}{2m+2},\qquad
m=\left\lceil\frac{30\log(1/T)}{1-r}\right\rceil,
$$

where $r=\tanh(\pi(1/2+T)/(4T(1-T)))$. This counts zeros with multiplicity in a genuinely shrinking interval and uses neither RH nor ERH. It gives a first positive ordinate at most $(\pi/4+o(1))/\log\log W$ and at least $\log^*W-O_T(1)$ distinct positive ordinates below every fixed $T$. The [verification record](StripZerosVerification.md) and [independent checks](StripZerosChecks.cjs) state the finite Lean and Node.js scope. The written proof uses standard completed-zeta properties and makes no priority claim.

## Which number fields have the highest first zeros?

Among fields of degree at least two, the three largest first positive ordinates occur at the quadratic fields of discriminants $-3,5,-4$, in that order. They are approximately $8.03973716$, $6.64845334$ and $6.02094890$. Every other such field has a zero with $1/2<\gamma<6$. The ranking is unchanged if real zeros count as height zero.

[The three largest first zero heights](FirstHeights.md) gives an unconditional proof. A three-point comparison alone puts a zero in $(\sqrt8,10)$ in every degree $n\ge2$ and in $(\sqrt3,6)$ for $n\ge3$. For Dirichlet characters the paper gives a conductor-dependent count in the open band $1/2<|\gamma|<6$ and identifies the same three quadratic exceptions. See the [verification record](FirstHeightsVerification.md), [local Lean proofs](FirstHeights.lean) and [finite certificate](FirstHeightsChecks.py).

## When must a Dirichlet zero have absolute height at most two?

The sharp conductor cutoff is **242**. Exactly 247 primitive characters of conductor greater than one have no nontrivial zero of absolute height at most two. The last exception is the quadratic character of conductor 241, whose first height is between $2.1738321015$ and $2.1738321016$.

[Sharp conductor cutoffs](DirichletCutoffs.md) determines the least cutoff at every real height $t\ge2$, including when a nonreal zero is required. At height one the paper gives the unconditional sufficient cutoffs $3.28\cdot10^9$ for even characters and $3.03\cdot10^8$ for odd characters, allowing real zeros. See the [verification record](DirichletCutoffsVerification.md), [Lean proofs](DirichletCutoffs.lean), [finite verifier](DirichletCutoffsChecks.py) and [exceptional characters up to conjugation](DirichletCutoffs.csv).

## How many separated zeros must a short interval contain?

For the Riemann zeta function, every fixed window $0<|\gamma-t|<T$ contains $\gg_T\log\log |t|$ zeros at large height, with pairwise distances greater than $(\log(3+|t|))^{-1/128}$ in the complex plane. This counts different points, possibly at a common ordinate.

[Separated zeros in short intervals](https://yanshaoqwq.github.io/gln-corollaries/papers/separated-zeros-short-intervals/) proves the unconditional bound uniformly in the degree $m$ for the class of $L$-functions in §1. With $X=\log C(t)/m$ and $A=\pi(1+2\vartheta)/4$, the lower bound is $2^{-17}e^{-A/T}\log X$ whenever $0<T\le1/4$ and $e^{-A/T}\log X\ge2^{17}\log(1/T)$. A second inequality counts the multiplicity left after deleting prescribed disks and a central band. See the [verification record](UniformGapsVerification.md), [Lean proofs](UniformGaps.lean) and [finite checks](UniformGapsChecks.py).

## How narrow can the centre of a butterfly region be?

For fixed $0<\alpha<1$ and $X=\log C(t)/m$, the region
$0<|\gamma-t|<\max(T,|\beta-1/2|\tan(\pi\alpha/2))$
contains $\gg_\alpha T^{1/\alpha}\log X$ separated zeros as soon as
$T\ge C_\alpha(\log X)^{-\alpha}$, $T\le1/4$, for sufficiently large $X$.
Here one may fix the pairwise separation at $X^{-1/128}$.

[Zeros in butterfly regions](https://yanshaoqwq.github.io/gln-corollaries/papers/littlewood-gap-butterfly-regions/) gives a weighted version
allowing disk deletions. For ordinary short intervals the same method
gives a radius $A/(v-\log\log\log v-O(1))$ with $v=\log\log X$
and $A=\pi(1+2\vartheta)/4$. The proof uses the negative contributions
of exterior zeros to bound the error in a smoothed contour integral.
See the [verification record](ButterflyVerification.md),
[Lean proofs](Butterfly.lean) and [numerical checks](ButterflyChecks.py).

## How many low Dedekind zeros remain after removing clusters?

Put $W=n+\log D$ for a number field of degree $n$ and absolute discriminant $D$. [Separated low zeros of Dedekind zeta functions](https://yanshaoqwq.github.io/gln-corollaries/papers/separated-low-dedekind-zeros/) gives $\gg_\delta\log\log W$ complex zeros in $0<\gamma<(1+\delta)\pi/(4\log\log W)$, pairwise farther apart than $W^{-\varepsilon}$ for fixed $\delta,\varepsilon>0$ and all sufficiently large $W$. This is unconditional even for bounded root discriminant. The paper also counts multiplicity outside prescribed disks and a band around the real axis. See the [verification record](SeparatedDedekindVerification.md), [Lean proofs](SeparatedDedekind.lean) and [finite tests](SeparatedDedekindChecks.py).

## What does a sector sign cost in the explicit formula?

[Fourier tests on sectors](https://yanshaoqwq.github.io/gln-corollaries/papers/sector-signs-explicit-formula/) gives matching upper and lower
bounds for the logarithm of the normalized pole value. With a sector
of opening $\pi/q$, a real cutoff at one and the Fourier sign required
for $|u|\ge(\log 2)/R$, the order for the Dedekind test is

$$
 R^{q/(q-1)}
 \left(1+\log\left(1+\int_1^R x^{2-q}\,dx\right)\right).
$$

The change at $q=3$ persists for growth on a disk with just one
Fourier difference. For a difference of order $2m$ it moves to
$q=2m+1$. The arithmetic application counts at least
$W^{1-\varepsilon}$ nonreal zeros with positive ordinate and
multiplicity in a [butterfly region](SectorTests.md#5-applying-the-tests-to-number-fields)
for $W=n+\log D$ sufficiently large, even with bounded root
discriminant. See the [verification record](SectorTestsVerification.md),
[Lean proofs](SectorTests.lean) and [numerical tests](SectorTestsChecks.py).

## Do signs at the primes control the pole?

[Sampling Fourier signs at primes](https://yanshaoqwq.github.io/gln-corollaries/papers/prime-samples-fourier-signs/) shows that for the
sector tests, nonpositive Fourier samples at $(\log l)/R$ for primes
$l$, a nonnegative value at frequency zero and one nonnegative
archimedean term force $-f(iR/2)$ to approach the supremum of
$|f|$ on the closed strip in relative error. Without the archimedean
conditions the pole value can be set to zero even with the sign at
every integer sample $l\ge2$. The paper also bounds the extra strip
width that rules out this construction. See the
[verification record](SampledPolesVerification.md),
[Lean proofs](SampledPoles.lean) and [numerical tests](SampledPolesChecks.py).

## How much tail control do prime samples need?

[The prime moment bounds](https://yanshaoqwq.github.io/gln-corollaries/papers/prime-sampling-tail-weights/) show that a fixed zero-free
half-plane for the Riemann zeta function makes $\log\log t$ the
sharp order of the weight on the real tail. It controls the modulus
on the whole closed strip. Necessity holds unconditionally even for
all integer logarithms. The paper also gives unconditional sufficient
weights for the strip and for the pole alone.

With a uniform fixed zero-free half-plane for Dirichlet $L$-functions,
a single reduced class of primes modulo $d$ suffices when
$\log d\le cE$, where $E$ is the sector growth scale. Under the
same hypothesis the resulting prime weights are equidistributed
in this range when all the large-prime signs hold and the weighted
tail is small. A perturbation supported in two frequency intervals
gives counterexamples for $\log d\ge CE$.
See the [verification record](PrimeMomentsVerification.md),
[Lean proofs](PrimeMoments.lean) and [numerical tests](PrimeMomentsChecks.py).

## How many prime Fourier signs can be omitted?

[Missing Fourier signs](https://yanshaoqwq.github.io/gln-corollaries/papers/missing-prime-fourier-signs/) charges each omitted prime
$(\log p)/p$. For sector tests with a controlled real tail the
limiting cost of making the pole value zero is $4\pi/\tan\theta$,
even with scattered omissions. The result for all primes with
the larger tail weight is unconditional. At the threshold the
exceptions concentrate in a single logarithmic interval and the
normalized complex edge has an explicit limiting shape after
modulation. The paper also gives the first-order change in the
optimal pole fraction on both sides of the threshold.
See the [verification record](MissingSignsVerification.md),
[Lean proofs](MissingSigns.lean) and [numerical tests](MissingSignsChecks.py).

## How much of the strip maximum remains at the pole?

Let $L=4\pi/\tan\theta$ be the cancellation threshold above.
[The exact pole curve](https://yanshaoqwq.github.io/gln-corollaries/papers/sharp-pole-bound-missing-signs/) gives the limiting minimum
of $-f(iR/2)/M$ for a missing sign budget $0\le b\le L$,
where $M$ is the supremum of the modulus on the strip. The limit stays
at one up to $2L/3$, then decreases as $2\cos(\pi b/(2L))$.
Throughout the decreasing part, near equality forces the
exceptions into a single interval and determines the limiting
complex values along the edge after modulation. The proof includes
a sharp inequality for the positive set of a bandlimited function
and the maximum modulus of its transform.
See the [verification record](PoleCurveVerification.md),
[Lean proofs](PoleCurve.lean) and [numerical tests](PoleCurveChecks.py).

## How short can the positive set be under a power weight?

Let $p>-1$. Consider nonzero real entire functions of type at
most two, integrable with nonnegative integral against
$|x|^p\,dx$. [The length theorem](BesselLengths.md) gives
the infimum of the ordinary length of the positive set.
For $0<p<2$ it is the gap between the first two positive zeros
of $J_{(p-1)/2}$. For $p>2$ the infimum is $\pi$ and no test
attains it. For small excess length $\varepsilon$, a single
component accounts for all but $O_p(\varepsilon)$ of the length,
and the normalized function is within $O_p(\sqrt{\varepsilon})$
of an explicit profile in weighted $L^1$.
See the [verification record](BesselLengthsVerification.md),
[Lean proofs](BesselLengths.lean) and [numerical tests](BesselLengthsChecks.py).

## Which spherical caps minimize positive area locally?

A mean-zero polynomial on $S^d$ can have a very small positive
set. [The classification](SphericalCaps.md) finds all axially
symmetric local minima under arbitrary perturbations of degree
at most $k$, for $d\ge2$. There is one orbit. Odd degrees give
a single cap, as do even degrees on $S^2$. For $d>2$ and
$k=2n$ two unequal opposite caps improve the single-cap bound
by order $n^{-d-2d/(d-2)}$ at fixed $d$. The excess area
controls squared distance to the orbit locally. The global
minimum among all polynomials remains open.
See the [verification record](SphericalCapsVerification.md),
[Lean proofs](SphericalCaps.lean) and [numerical tests](SphericalCapsChecks.py).

## How small can the positive set be for an ultraspherical weight?

On $[-1,1]$ take both the mean and the measure with weight
$(1-t^2)^\alpha$, for any real $\alpha>0$.
[The global minimum](WeightedIntervals.md) for nonzero mean-zero
polynomials is attained on one end interval in odd degree and on
two unequal end intervals in even degree. The minimizing polynomial
is unique up to reflection and positive scaling. This determines
the global minimum in the zonal class on $S^d$ for $d>2$.
The proof compares the cumulative mass traversed by moving
quadrature nodes and rules out a bounded positive interval.
See the [verification record](WeightedIntervalsVerification.md),
[Lean proofs](WeightedIntervals.lean) and [numerical checks](WeightedIntervalsChecks.py).

## How does Dirichlet depth change near the mean?

[Eriksson](https://airr.science/papers/ARR-2026-1598PK68ZV86TVZ5/) gives the depth and stationary
directions at the mean for arbitrary positive parameters.
[The slice proof](https://yanshaoqwq.github.io/gln-corollaries/papers/dirichlet-distribution-tukey-depth/) uses conditional moments,
gives bounds with prescribed signs and shows that the mean is
deepest exactly at symmetry.
[Moving the point](DirichletDepth.md#5-moving-the-point) gives
the second-order expansion of depth and the analytic median
near equal parameters. See the [verification record](DirichletDepthVerification.md),
[Lean proofs](DirichletDepth.lean) and [finite tests](DirichletDepthChecks.py).

## How sharp are the Gaussian trace thresholds?

[Colbrook](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/65c865e13754b1687ab3794ab22db9cd8550304c/references/colbrook-transfer-2026-09-11/manuscripts/04_gamma_auxiliary_counterexamples.tex) disproved two auxiliary bounds.
Stepaniants proved the conjectured trace bounds for
[relative](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/65c865e13754b1687ab3794ab22db9cd8550304c/randomized-and-low-rank-approximation/RA-12/solution.md) and [absolute](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/65c865e13754b1687ab3794ab22db9cd8550304c/randomized-and-low-rank-approximation/RA-13/solution.md) error.
[The threshold paper](https://yanshaoqwq.github.io/gln-corollaries/papers/gaussian-trace-estimation-thresholds/) gives replacement
bounds with sharp first-order constants for arbitrary pairs,
a three-exponential counterexample and sharpness tests for
individual tails along paths to the extremal spectra.
See the [verification record](TraceThresholdsVerification.md),
[Lean proofs](TraceThresholds.lean) and [finite checks](TraceThresholdsChecks.py).

## Where do noncentral gamma tails cross the extremal gamma tail?

[Eriksson](https://airr.science/papers/ARR-2026-1598PK68ZV86TVZ5/) determined the minimum probability of
exceeding the mean. For signed noncentral gamma sums of
variance one, [the skewness comparison](https://yanshaoqwq.github.io/gln-corollaries/papers/noncentral-gamma-tail-crossings/)
relates the excess to a third moment. The first shifts
of the two crossings as the minimum shape grows
have sharp range $[2\sqrt2-3,1)$ after scaling by the square
root of the minimum shape.
[Repeated Gaussian samples](GammaSigns.md#13-sharp-bounds-at-a-prescribed-distance)
give sharp constants at a prescribed distance from rank one.
See the [verification record](GammaSignsVerification.md),
[Lean proofs](GammaSigns.lean) and [finite checks](GammaSignsChecks.py).

## How many Gaussian measurements suffice for two crossings?

[The explicit crossing theorem](https://yanshaoqwq.github.io/gln-corollaries/papers/gamma-density-crossings/) interlaces
two survival crossings with three density crossings against
the standardized gamma reference, apart from equality. Shape
five suffices, or two in the central case. For repeated
Gaussian quadratics this gives ten measurements with a linear
term or four without. The comparison also allows a reference
chosen from the positive coefficients.
See the [verification record](GammaCrossingsVerification.md),
[Lean proofs](GammaCrossings.lean) and [finite checks](GammaCrossingsChecks.py).

## Which quadratic polynomials are extremal at fixed skewness?

For a centered Gaussian quadratic polynomial of variance one,
[the fourth-order comparison](https://yanshaoqwq.github.io/gln-corollaries/papers/fourth-convex-order-skewness/) gives sharp lower
and upper bounds for every test with convex second derivative.
A polynomial in one normal variable and a weighted difference of
two squares attain them. At zero skewness the two laws are a
normal and a product of independent normals. An ordered path
between the extrema realizes every intermediate fourth moment
in two dimensions. The proof covers signed noncentral gamma sums
with any positive lower bound on the shapes.
See the [verification record](GammaOrderVerification.md),
[Lean proofs](GammaOrder.lean) and [finite checks](GammaOrderChecks.py).

## Can a fifth moment be isolated?

For centered signed sums of independent central gamma variables
with optional normal noise and a positive lower bound on the shapes,
[the fifth moment range](GammaFifth.md) at fixed first four moments
is one or two closed intervals. One interval can be a single point.
An algebraic test decides when there is a gap. Three terms suffice
for every attainable value and are sometimes necessary, even for
data from a quadratic form in three real normals. The two outer
laws also extremize every fourth power of a positive part and give
the diameter in the fifth Zolotarev metric.
See the [verification record](GammaFifthVerification.md),
[Lean proofs](GammaFifth.lean) and [finite checks](GammaFifthChecks.py).

## How many scales approximate an entire gamma sum?

[Gamma compression](GammaCompression.md) gives an approximation
with $N$ terms and total variation error $O_D(q_D^N/N)$ for
signed centered gamma sums with shapes at least $D>0$ and
optional normal noise. For Gaussian quadratic forms we can keep
integer degrees of freedom, take $q_D=\sqrt{\sqrt2-1}$ and
match through moment $\lceil N/2\rceil-1$. Examples rule out a
uniform superexponential rate even if the fit can change its
mean, variance and shapes. The paper also gives sharp counts of
distinct nonzero scales for exact matching with integer
multiplicities, including the parity effect of a two-sided cap.
See the [verification record](GammaCompressionVerification.md),
[Lean proofs](GammaCompression.lean) and [finite checks](GammaCompressionChecks.py).

## What can noisy moments recover about a quadratic polynomial?

[Moment stability](GammaStability.md) compares any two centered
variance-one Gaussian quadratic polynomials, allowing arbitrary
linear terms. Matching moments through order $n+2$ gives total
variation distance $O(e^{-cn})$ independently of dimension.
For normalized moments with a common absolute error budget,
exponential accuracy requires and is guaranteed by order $n^2$
bits per entry. With a fixed positive floor on independent normal
variance this drops to order $n\log n$. The paper gives the
transition, including sharp orders in the exponent for recovery
from a fixed frequency interval. The results cover signed
noncentral gamma sums with a shape floor.
See the [verification record](GammaStabilityVerification.md),
[Lean proofs](GammaStability.lean) and [finite checks](GammaStabilityChecks.py).

## How many Gaussian coordinates match the first moments?

[Sharp moment bounds and dimension reduction](https://yanshaoqwq.github.io/gln-corollaries/papers/gaussian-quadratic-coordinate-compression/) give a unique
law on $N$ normal coordinates matching a centered Gaussian quadratic
polynomial through degree $2N+1$. A linear term is allowed. This law
minimizes the next moment, while $N+1$ coordinates give the maximum
and every intermediate value. Both bounds hold in higher convex order.
The paper gives the odd-order analogues and the exact condition on
allowed input shapes for a common fitted gamma shape.

See the [manuscript](CoordinateCompression.md),
[verification record](CoordinateCompressionVerification.md),
[Lean proofs](CoordinateCompression.lean) and
[exact checks](CoordinateCompressionChecks.py).

## How many moments can a noncentral fit match exactly?

[Noncentral gamma compression](NoncentralCompression.md) matches
through order $2N+1$ with $N$ terms. A normal counts once.
The fit can keep each original shape and move each scale along
its segment toward zero. This applies to signed sums and to
Gaussian quadratic polynomials with linear terms. Matching one
more moment can require another term, even with unrestricted
positive fitted shapes. A separate fit retaining the largest
scales gives total variation error $O(\rho^N)$ for Gaussian
quadratics, where $\rho^3+\rho^2+\rho=1$ and $\rho>0$.
See the [verification record](NoncentralCompressionVerification.md),
[Lean proofs](NoncentralCompression.lean) and
[exact finite checks](NoncentralCompressionChecks.py).

## Further results and complete proofs

| Result | Written proof | Lean verification |
|---|---|---|
| Restriction from A₇ to A₆ gives a common rank-nine summand. The remaining rank-five pair still matches at density **7/9**. | [Point stabilizer](https://yanshaoqwq.github.io/gln-corollaries/papers/alternating-groups-point-stabilizer/) | [PointStabilizer.lean](PointStabilizer.lean) |
| Two icosahedral rank-three forms over infinitely many real quadratic fields match at density **3/5**. Their polynomials agree modulo √5 at every finite place. | [Icosahedral pair](https://yanshaoqwq.github.io/gln-corollaries/papers/icosahedral-cusp-forms/) | [Icosahedral.lean](Icosahedral.lean) |
| For complementary words as the length grows, ordinary trace matching tends to **1** and full polynomial matching tends to **0**. The argument also gives examples over a fixed number field if finite ramification is allowed. | [Trace gap](https://yanshaoqwq.github.io/gln-corollaries/papers/trace-vs-euler-factor-matching/) | [TraceGap.lean](TraceGap.lean) |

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

The default build needs only Lean. The optional proofs for the [marked tower and finite spectral estimates](MathlibProofs/README.md) and the [K3 inequalities](K3SparsePicard/VERIFICATION.md) have their own build instructions and use Mathlib at a pinned revision.

| Source | What Lean proves |
|---|---|
| [PsiChanges.lean](PsiChanges.lean) | Resonance packing under the finite relation hypothesis, error budgets and strict grid alternations given the moment and quadrature bounds |
| [PsiIncrements.lean](PsiIncrements.lean) | Frequency collisions and a diagonal sum under restricted independence, plus an increment bound for positive natural heights |
| [SimpleZeroMoments.lean](SimpleZeroMoments.lean) | Finite diagonal identities, the contradiction from signed variation inequalities, probability estimates and the transfer of supplied analytic and sampling bounds to moment inequalities, plus finite shell and product bounds |
| [SunPoint.lean](SunPoint.lean) | Finite arithmetic comparison for the generalized Sun sum, terminal weights, recurrence errors, alternating sums, polynomial tests and the algebra of the sharp constants |
| [PhasePeak.lean](PhasePeak.lean) | Dyadic jump estimates, counts of multiples, comparisons of powers and ordered-ring implications for the maximizing phase |
| [CubicPrimes.lean](CubicPrimes.lean) | Height and packing inequalities, trace equations, pair and triple bounds from stated inputs, the class bounds and exact prime sets in the examples |
| [RadicalCounts.lean](RadicalCounts.lean) | Finite signed-solution, primitive-pair, local-radical and supplied-list estimates for the stated radical-count construction. It does not formalize the asymptotic analytic proof or guarantee an input list |
| [MonogenicCubics.lean](MonogenicCubics.lean) | The signed equation for a power basis, its integral solutions and [finite counts for small denominators](MonogenicCubics.md#lean-companion) with the stated decomposition data |
| [RadicalLimits.lean](RadicalLimits.lean) | [Finite steps in §§1–4](RadicalLimits.md#lean-companion) including interpolation from rank hypotheses, primitive grid and image counts, congruences and inequalities from supplied logarithmic bounds |
| [HigherRootMinima.lean](HigherRootMinima.lean) | Power fibers, two families of witnesses and lower bounds from explicit local group and counting hypotheses |
| [PrimeTables.lean](PrimeTables.lean) | Odd-prime linear tests, the progression in the coordinate sum, diagonal counts and a lower bound from local group and dimension hypotheses |
| [RootTables.lean](RootTables.lean) | Signed residue sums, the paired tests and binary counts. The modules, permutation actions and prime ideal results have written proofs |
| [ChebotarevLeads.lean](ChebotarevLeads.lean) | Finite phase returns and sign-measure witnesses from the stated periodic and local bounds. It does not prove Artin hypotheses, explicit-formula estimates or prime-counting conclusions |
| [FrobeniusHeat.lean](FrobeniusHeat.lean) | Coefficient, heat-energy, Parseval, projection, component-conditioning and sampling-cover bounds under explicit pairing and approximation hypotheses. It does not prove prime estimates, transfers or entropy conclusions |
| [SinhaBias.lean](SinhaBias.lean) | Smooth cofactors, prime powers, strict jumps and a finite Fourier identity given a root of the required order |
| [WaljiDensity.lean](WaljiDensity.lean) | Induction from a nonnormal subgroup, the cyclic obstruction after pullback and the count $30/108$ under the stated scalar assumptions |
| [DistinctDiscriminants.lean](DistinctDiscriminants.lean) | Divisibility from the missing linear term, counting distinct signed values given factor and injectivity data, and sieve deletions given local bounds |
| [PrimeErasure.lean](PrimeErasure.lean) | Weighted row bounds, minima, extraction of a central coset in finite groups and the matrix estimate for conductor comparisons |
| [QuinticSpectrum.lean](QuinticSpectrum.lean) | Last-layer arithmetic, height and norm inequalities, finite averaging identities and box estimates |
| [QuinticRay.lean](QuinticRay.lean) | Finite quotient and label models, block sizes and sign, and cubature from supplied norm data |
| [TwistExtremes.lean](TwistExtremes.lean) | Walsh duality, sharp even-rank bounds, deletion estimates and finite support bounds |
| [TwistPools.lean](TwistPools.lean) | Joint sign moments, collision bounds and counts of ordered tuples passing all integer tail tests |
| [TwistMeasures.lean](TwistMeasures.lean) | Exchange of positive functionals, exact correction, interpolation and limits under supplied construction and test bounds |
| [ZetaSeparation.lean](ZetaSeparation.lean) | Weighted grid sampling, disjoint spans, cancellation at individual points, signed localization and simultaneous integer relations |
| [SubsetPairs.lean](SubsetPairs.lean) | Coverage of the sorted partitions, the character tables and inner products, class weights, power checks and exact counts for both densities |
| [TensorMatching.lean](TensorMatching.lean) | Trace factorization for all powers, the power-140 criterion and the weighted coefficient recurrence for arbitrary finite words |
| [JointSatoTate.lean](JointSatoTate.lean) | Multiscale bounds, finite dual certificate, explicit norm remainder, Walsh inversion, missing words and parity conditions |
| [JointBudget.lean](JointBudget.lean) | Normalized conductor and deletion bounds, conditional moment inequalities and finite Fourier sums |
| [ClassTower.lean](ClassTower.lean) | Finite quotient argument, discriminant lifts, dimension and packing bounds, twist obstruction, coefficient congruences and power traces |
| [DelayedMismatch.lean](DelayedMismatch.lean) | Square-class arithmetic, spacing and collision bounds, progressions and an explicit primorial bound |

The two Chebyshev papers give written proofs of the analytic limits. Their Lean modules cover the finite steps listed here.

The remaining three modules have scope descriptions in the linked proofs above. The 33 default libraries build with Lean alone and contain 2,460 public theorem and lemma declarations. The field constructions, Haar integrals, spectral geometry, prime estimates, analytic continuation and automorphic consequences are written arguments. In particular, the default build does not import the upstream correspondence. [PrimeSpectralBounds](MathlibProofs/PrimeSpectralBounds.lean) separately proves the quadratic inequality for a supplied candidate with the required entrywise estimates.

For background, see [Walji on matching densities](https://doi.org/10.1090/proc/12996) and [Martin and Walji on distinguishing characters](https://doi.org/10.4064/aa170120-1-5). We make no claim of priority.

## Independent checks and references

Run `node verify.mjs` with Node.js 22 or newer. The [verification script](verify.mjs) enumerates actual permutations, obtains Euler polynomials by Newton's identities and checks them against the orbits on subsets. It also compares all six pairs of words on the 81 ordered conjugacy-class pairs of $A_7^2$ and checks the reductions of the two defining polynomials at 2 and 3.

Run `node verify-cubics.cjs` with Node.js 22 to reproduce the [finite checks](verify-cubics.cjs) for [monogenic cubic fields](MonogenicCubics.md#lean-companion). They cover changes of generator, local tests at the six primes through 13 and examples of the phase reduction. The estimates for the tails of the sums are written arguments.

From this directory with Node.js 22, run `node verify-walji.cjs`. The [script](verify-walji.cjs) uses only Node’s built-in assertion module. It checks group counts, the two monomial actions and their induced columns, $30$ disagreements among $108$ elements, the Hessian trace counts and the degree-eleven polynomial reductions. It also checks the class sizes and possible remaining degrees for $\mathrm{PSL}_2(\mathbb F_7)$. These are finite calculations. They do not establish the prime densities.

Run `node verify-tower.mjs` to reproduce the [explicit field](ClassTower.md#a-reproducible-instance). The [script](verify-tower.mjs) certifies the 256 auxiliary primes and checks all 321 specified discriminant valuations with exact integers. This calculation may take several minutes.

For [the finite sign bound](https://yanshaoqwq.github.io/gln-corollaries/papers/chebyshev-psi-sign-changes/), run `node PsiCertificate/verify.cjs` and `node PsiCertificate/test.cjs` with Node.js 22. The [certificate](PsiCertificate/README.md) checks zero brackets, Bessel bounds and quadrature. The [tests](PsiCertificate/test.cjs) cover rounding and other finite checks. The integer exclusion (B) remains an external input.

For [small increments](https://yanshaoqwq.github.io/gln-corollaries/papers/chebyshev-error-short-increments/), run `node verify-increments.cjs` with Node.js 22. The [verifier](verify-increments.cjs) bounds the resonance integral using integer arithmetic. The proof requires RH and the infinite condition (D). Neither follows from the finite certificate.

See [Related work and search scope](RELATED.md) for references and limitations.
