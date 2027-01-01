# Poisson approximation for near relations among Frobenius angles

**yanshao**  ·  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

> All contributions to these manuscripts and their accompanying original code were made by GPT-6.3 Astra. No human has reviewed the work. yanshao is listed as author in name only.
>
> 声明：均由gpt6.3astra贡献，未经人工审核，作者仅挂名。

[Index](../README.md) · [Original file](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/RareRelations/PoissonRelations.md) · [PDF](../papers/02-PoissonRelations.pdf)

Research draft, 31 December 2026. The torus theorems are unconditional. The application to prime ideals uses the explicit analytic hypothesis (H) of [Prescribed Frobenius angles, §2](../K3SparsePicard/SparsePicard.md#2-arithmetic-input-and-uniformity).

## 1. A scan over exponent sizes

Write $\mathbb T=\mathbb R/\mathbb Z$, $e(t)=\exp(2\pi i t)$, and let $t\in\mathbb T^r$, $r\ge1$. We are interested in products of the $e(t_i)$ close to one. At height $H$ the test is

$$
 0<|m|_\infty\le H,\qquad H^r|m\cdot t-n|\le z,
 \qquad m\in\mathbb Z^r,\quad n\in\mathbb Z.                    \tag{1}
$$

Use any lift for $t$, changing $n$ accordingly. Count up to simultaneous change of sign, once at first detection, however long the test continues to hold. A pair is **primitive** if $\gcd(m_1,\ldots,m_r,n)=1$. In the **raw** count all pairs are allowed.

Here is a consequence for the two Costa–Tschinkel K3 quartics in [the earlier paper, §3](../K3SparsePicard/SparsePicard.md#3-from-picard-jumps-to-a-finite-list-of-angles). Choose a good prime $B<p\le2B$ uniformly. On the 21-dimensional transcendental representation twisted to weight zero, multiply Frobenius by its determinant and write the eigenvalues as $1,e(\pm t_1),\ldots,e(\pm t_{10})$. Scan **all real heights** from 1 to $V=B^b$, with
$$
 0<b<1/2310,\qquad z=\tau/\log V,\quad \tau>0\ \text{fixed}.
$$
Under (H) the primitive and raw counts jointly have total variation distance
$O_{b,\tau,X}(\log\log B/\log B)$ from
$$
 \left(P,\ \sum_{i=1}^{P} K_i\right),\qquad
 P\sim {\rm Pois}\left(\frac{10\cdot 2^{10}}{\zeta(11)}\tau\right),
 \qquad \Pr(K_i\ge k)=k^{-11}\quad(k=1,2,\ldots).                \tag{2}
$$
The $K_i$ are independent of each other and of $P$. With probability tending to one the ten numbers $e(t_i)$ have **no exact multiplicative relation of any height**, even modulo roots of unity. Thus (2) also holds, with the same error, conditional on multiplicative independence. In particular these statistics can be seen at reductions of geometric Picard rank exactly two.

The primitive law below allows a growing number of labels and retains the entire vector of dyadic shell counts. Its proof uses two facts. Distinct primitive hits have a uniform pair bound even along a common line. After grouping parallel frequencies, the low-frequency part of a shell count has small energy. Together they control dependence on an arbitrary bounded test of earlier observations. Section 8 discusses previous Poisson laws, in particular those of Dolgopyat and Fayad and of Dolgopyat, Fayad and Liu.

### 1.1. Sampling and first detection

Fix a nonempty compact set $\mathcal S\subset[1,\infty)$ with minimum $U$ and maximum $V$, and $0<z<1/8$. For $0<h=|m|_\infty\le V$ put
$$
 H_m=\min(\mathcal S\cap[h,V]),\qquad w_m=z/H_m^r.
$$
Take one representative of each $\{\pm m\}$, for instance with first nonzero coordinate positive. The pair is detected exactly when $|m\cdot t-n|\le w_m$. Its first detection is at $H_m$. Each $m$ gives at most one such $n$. Dividing by a positive common divisor preserves detection, so the existence of any hit is equivalent to a primitive hit.

Define the dimensionless sampling weight
$$
 A(\mathcal S)=1+r\int_U^V \frac{(\max(\mathcal S\cap[U,x]))^r}{x^{r+1}}\,dx,
 \qquad C_r=2^r/\zeta(r+1),\qquad \lambda=C_r z A(\mathcal S).   \tag{3}
$$
For the continuous scan $\mathcal S=[U,V]$, $A=1+r\log(V/U)$. For a grid $U=h_0<h_1<\cdots<h_N=V$ the formula is
$$
 A=1+\sum_{i=1}^N(1-(h_{i-1}/h_i)^r).
$$
This describes the change from sparse to dense sampling without imposing a minimum gap. For $h_i=Uq^i$ the coefficient per unit of log time is $(1-q^{-r})/\log q$, tending to $r$ as $q\downarrow1$. At a single height $A=1$.

### 1.2. Recording the hits

Write $m=d u$, $d=\gcd(m)>0$, with $u$ primitive and use $j=n\bmod d$. Only reduced residues $j$ occur for primitive hits, with one residue at $d=1$. Choose $0\le j<d$. The fraction $j/d$ identifies the root of unity approached by $e(u\cdot t)$. Work with the normalized signed error $v=(m\cdot t-n)/w_m\in[-1,1]$. All these data are unchanged by changing the lift of $t$.

Use shell zero for $h\le U$ and shell $i\ge1$ for $2^{i-1}U<h\le2^i U$, always stopping at $V$. Write $J=\lceil\log_2(V/U)\rceil$. On each shell use at most $L\ge1$ labels. For each $m,j$ one may partition $[-1,1]$ into at most $L$ intervals (allowing singleton endpoints) and assign each piece a label or discard it. These rules can depend arbitrarily on $m,j$. In rank one the rule for a given $m$ must be the same for all $j$. Write $X_{ia}$ for the number of primitive hits of label $a$ on shell $i$, and set
$$
 \mu_{ia}=\sum_{m\text{ in }i}\frac{w_m}{d}
   \sum_{j\in(\mathbb Z/d)^\times}
   \operatorname{length}\{v:\text{label }a\text{ at }m,j\}.          \tag{4}
$$
The outer sum uses the chosen representatives. Total variation is the supremum over events. In particular the comparison below applies to every statistic of the recorded count vector. It does not assert total variation convergence for exact real-valued errors at primes.

## 2. Quantitative comparison

Let $W$ be a fixed nonnegative trigonometric polynomial of integral one on the torus. Write $\mathcal P_\mu$ for the product of independent Poisson laws of means (4). Set
$$
 Z=\frac{2+L+\log(2V)}{z},\qquad
 \beta_r(U)=
 \begin{cases}
 \log(2U)/U & r=1,\\
 U^{1-r} & r\ge2.
 \end{cases}
$$

**Theorem 1 (torus).** Under $W(t)\,dt$,
$$
 d_{\rm TV}(\mathcal L(X),\mathcal P_\mu)
 \ll_{r,W} z\beta_r(U)+ z^2 A(\mathcal S)\log Z.                   \tag{5}
$$
The first term may be omitted for $W=1$. If no hits are discarded, the sum of all means is
$$
 \mu_* = 2\sum_m w_m\frac{\varphi(d)}d
        =\lambda+O_r(z\log(2U)/U).                                \tag{6}
$$
There is no bound on the number of sampled heights, and the constant is independent of the labeling.

**Theorem 2 (prime ideals).** Take the hypotheses of [Theorem A of the earlier paper](../K3SparsePicard/SparsePicard.md#1-questions-and-results), with transcendental dimension $2r+1$ and including (H). Normalize by the determinant as in §1 and divide the angles in radians by $2\pi$. Use the uniform empirical law on good places with $B<q_v\le 2B$, removing the same fixed exceptions. Require that the recorded vector be invariant under signed permutations of the angles, including any accompanying change of representatives. Use for $W$ the Weyl density of $\mathrm{SO}(2r+1)$. For $D=r(2r+1)$ and $0<\eta<1/4$ the bound (5) holds with the additional error
$$
 O_X\left(E+
 \sqrt{\min(1,zA(\mathcal S)+E)}
 \ \frac{\log(2B)\log(2B+1/\eta)}{\sqrt B}\,\eta^{-D/2}\right),
 \qquad E=L V^{r+1}\eta.                                           \tag{7}
$$
Here and below the fixed arithmetic data, including the ground field and auxiliary prime, are understood in $X$. The estimate concerns large $B$ and uses no independence assumption on primes.

For example take $U=B^a,V=B^b$, $0\le a<b$, and a continuous scan. If $D(r+1)b<1$, $L$ is at most a fixed power of $\log B$ and $z=\tau/\log(V/U)$, the error in (7) is a negative power of $B$ by taking $\eta=B^{-\gamma}$ with $(r+1)b<\gamma<1/D$. The full error in (5) is then $O(\log\log B/\log B)$. For $z=B^{-c}$, $c>0$, the same transfer gives error $o(z)$ for bounded $L$ if
$$
             D((r+1)b+c)+c<1,                                    \tag{8}
$$
by taking $(r+1)b+c<\gamma<(1-c)/D$ and absorbing logarithms. Section 5 gives the resulting small probabilities, with a direct bound that avoids the factor $\log Z$.

## 3. Proof on the torus

### 3.1. Pair bounds and intensities

The primitive event $E_m$ consists of arcs
$$
   \|u\cdot t-j/d\|_{\mathbb T}\le w_m/d,\qquad (j,d)=1 .
$$
Their interiors and endpoints are disjoint. Lebesgue measure pushes forward under $u\cdot t$ to uniform measure, proving (4). For nonparallel $m,m'$ the corresponding two-coordinate homomorphism is surjective and hence sends Haar measure to Haar measure. This gives independence for this pair of events.

For parallel vectors write $m=au,m'=bu$, $a<b$. Then $x=w_m\ge y=w_{m'}$. The reduced fractions $j/a,k/b$ cannot agree modulo one. Overlap requires a **nonzero** residue $bj-ak\bmod ab$ at distance at most $T=bx+ay$ from zero. On the full grid of $ab$ pairs the image is the subgroup of multiples of $g=\gcd(a,b)$ and the fiber size is $g$. Indeed the image is generated by $a,b$, and all fibers are cosets of the kernel. There are at most $2\lfloor T/g\rfloor$ eligible residues, even allowing wraparound. Each eligible pair contributes at most $2y/b$ in length. Thus in all cases
$$
                  |E_m\cap E_{m'}|\le 8 w_m w_{m'}\quad(m\ne m').   \tag{9}
$$
We use this also after multiplying the probability bound by $\|W\|_\infty$. The nonzero restriction is essential here. With raw pairs the assertion fails.

Put $s(x)=\max(\mathcal S\cap[U,x])$. For any weighted count $N(H)=\sum_{0<|m|_\infty\le H}a_m$ with **both signs**, the identity
$$
 \sum_{0<|m|_\infty\le V} w_m a_m
 = z V^{-r}N(V)+rz\int_U^V N(s(x))\,x^{-r-1}\,dx                 \tag{10}
$$
follows by integrating from $H_m$ to $V$ for each term. With $a_m=1$, the count is bounded by $O_r(H^r)$, so $\sum_m w_m\ll_r zA$. With $a_m=\varphi(d)/d$, Möbius inversion gives
$$
 N(H)=\sum_{e\le H}\frac{\mu(e)}e\left((2\lfloor H/e\rfloor+1)^r-1\right)
     = C_r H^r+O_r(H^{r-1}\log(2H)).
$$
Here the error per $e$ is $O_r((H/e)^{r-1}/e)$, and the tail of the leading series costs $O_r(1)$. Applying (10) and $s(x)\le x$ proves (6). Also $z$ times the sum in the grid formula (3) is exactly the increment from successive newly eligible exponent ranges in the volume approximation.

We record the first-moment bias for later use. With $W$ in place of 1, sum the absolute changes of all label means. A nonzero frequency of $W$ contributes only for $u$ parallel to it. In dimension $r\ge2$, even charging all widths on these finitely many lines costs $O_{r,W}(z/U^{r-1})$, by summing $z/\max(U,d)^r$. For $r=1$, the common rule for all reduced residues gives at nonzero frequency $k$ an absolute bound for the sum over labels at $m=d$ of
$$
             2 w_d |c_d(k)|/d,\qquad
 c_d(k)=\sum_{j\in(\mathbb Z/d)^\times} e(kj/d)
       =\sum_{e\mid(d,k)} e\,\mu(d/e).                             \tag{11}
$$
The last equality follows by inserting the Möbius formula for coprimality into the finite sum. Since $|c_d(k)|\le\sum_{e\mid |k|}e$, the cost for fixed $k$ is $O_k(z\log(2U)/U)$. This proves the bound $O_{r,W}(z\beta_r(U))$ in all ranks. When labels do not depend on the residue, (11) applies along each exceptional line in any rank and gives the sharper $O_{r,W}(z\log(2U)/U^r)$.

### 3.2. Exchange one shell

We give details of the comparison because the labels may change with the parameters. In rank $r\ge2$ first omit $d>Z$ from both vectors. With $H=2^iU$ the top of a shell (possibly truncated), each width is $O_r(z/H^r)$, including shell zero. There are $O_r((H/d)^r)$ possible $m$ of gcd $d\le H$. The probability of any omission and the sum of omitted Poisson means together are therefore
$$
              \ll_{r,W} (1+J) z Z^{1-r}\ll_r z^2
$$
with dependence on $W$ understood. Compare Poisson vectors by adding independent Poisson variables of the omitted means. No truncation is made in rank one.

Write $b_i=\sum_{m\text{ in }i}w_m$ before any discards or omissions. Then $b_i\ll_r z$ and $\sum b_i\ll_r zA$. Let $N_i=\sum_a X_{ia}$ after truncation. By (9)
$$
 \mathbb E_W[N_i(N_i-1)]\ll b_i^2,\qquad
 \mathbb E_W[N_iN_j]\ll b_i b_j\quad(i\ne j).
$$
The Poisson counterparts have the same bounds for independent shells. The single-shell second moment for either torus density $1,W$ is $O_r(z)$ with the appropriate density constant.

Fix a test of absolute value at most 1 on the full count vector. Telescope between the actual vector and the product law by using the actual history up to the shell being exchanged, followed by independent Poisson shells. Average over this independent future. Let $F(h,x)$ be the resulting test of the preceding history $h$ and current counts $x$. Write $h'$ for $h$ with its last
$$
                      g=\lceil 20\log_2 Z\rceil
$$
shells set to zero (or the entire history if shorter). For $N=\sum x_a$, and $b$ the number of hits in the erased history, one has
$$
 \left|F(h,x)-F(h,0)-\sum_a x_a G_a(h')\right|
 \le 3 N(N-1)+4 N b,\qquad
 G_a(h')=F(h',\mathbf e_a)-F(h',0).                               \tag{12}
$$
For $N=0$ this is exact, and for $N=1$ there is a cost at most 4 only if $b\ge1$. For $N\ge2$ use $2+2N\le3N(N-1)$. This also proves (12) for repeated occurrences of a label.

Apply (12) twice, once for the actual shell and once for the independent Poisson shell on the same history. The baseline cancels. All quadratic terms together cost $O_{r,W}(z^2 A\log Z)$ by (9) and the bounds on $b_i$. Indeed, for either comparison the contribution at shell $i$ is bounded by a constant times $b_i^2 + b_i\sum_{\max(0,i-g)\le j<i} b_j$. With $f_a(t)=X_{ia}(t)$ and $\bar f_a=\int f_a\,dt$ for the retained hits, it remains to control the sum over shells and labels of
$$
 \left|\int_{\mathbb T^r}(f_a-\bar f_a)\,W(t)G_a(h'(t))\,dt\right|. \tag{13}
$$
When $i\le g$, the history here is constant. The total cost of these terms is $O_{r,W}(z\beta_r(U))$ by §3.1, zero for $W=1$.

### 3.3. Old history and low frequencies

For $i>g$ set $T=\lfloor H^{r+1}/Z^{16}\rfloor$. In particular $T\gg H^{r+1}/Z^{16}\ge1$. All nonzero frequencies of $f_a$ lie on integer lines $\mathbb Z u$. For $r\ge2$, on a given line there are at most $Z$ retained denominators. A single denominator contributes at most $2w_m$ to any coefficient by its mass. Since $|u|_\infty>H/(2Z)$, there are at most $4TZ/H$ nonzero frequencies of max norm at most $T$ per line. There are $O_r(H^r)$ lines, unique up to the chosen sign. Hence
$$
 \sum_{0<|k|_\infty\le T}|\widehat f_a(k)|^2
       \ll_r z^2 Z^3\,T/H^{r+1}.                                 \tag{14}
$$
For $r=1$, (11) and $H/2<d\le H$ give for $k\ne0$
$$
 |\widehat f_a(k)|\ll zH^{-2}\sum_{d\le H}\sum_{e\mid(d,k)} e
                    \ll z H^{-1}\tau_0(|k|)
$$
where $\tau_0$ counts positive divisors. Its squared sum up to $T$ is $O(T\log^3(2T))$, since $\tau_0^2$ is bounded by the fourfold divisor function, prime power by prime power. Summing over the first three factors gives the bound. Here $H\le2V$ and $\log(2T)\ll\log(2V)$, so (14) holds also for $r=1$.

Put $Q(t)=W(t)G_a(h'(t))$. For a displacement $y$ of max circle norm $|y|$, the old history can change only if some old coordinate crosses an interval boundary. For one $m=d u$ there are $O(Ld)$ endpoints in the variable $u\cdot t$ and the displacement is at most $r|m|_\infty |y|/d$. Lebesgue probability of a change is at most $O_r(L|m|_\infty |y|)$. The old exponents have norm at most $H2^{-g}$, so the union bound and smoothness of $W$ give
$$
        \|Q(\cdot-y)-Q\|_2^2\ll_{r,W}(1+L(H2^{-g})^{r+1})|y| .
$$
Convolve with a nonnegative product kernel of integral 1, frequencies at most $T$ and first absolute moment $O_r(1/T)$. In each variable the normalized square of a Fejér kernel of order $\lfloor T/2\rfloor+1$ works, by the sine quotient bound $O(T(1+T\|y\|_{\mathbb T})^{-4})$ after normalization. Jensen gives a polynomial $Q_T$ of bounded $L^2$ norm with
$$
 \|Q-Q_T\|_2^2\ll_{r,W} (1+L(H2^{-g})^{r+1})/T
                  \ll_r Z^{-23}.
$$
Indeed $H\ge 2^g\ge Z^{20}$, $L\le Z$ and $r+1\ge2$. By Cauchy–Schwarz, (14), Parseval and the second moment, (13) is
$$
              \ll_{r,W} z Z^{-13/2}+\sqrt z\, Z^{-23/2}.
$$
As $L(1+J)\ll Z^2$ and $Z\ge1/z$, the total is $O_{r,W}(z^2)$. This proves (5).

## 4. From torus records to prime ideals

We specify the analytic input used here. Take a K3 surface over a number field $K$ of geometric Picard number $21-2r$ whose transcendental part $T$ in $H^2_{\rm et}(1)$ has connected algebraic monodromy group $\mathrm{SO}(T)$, meaning the identity component. Use a good auxiliary prime and the semisimplified realization of [§2 of the earlier paper](../K3SparsePicard/SparsePicard.md#2-arithmetic-input-and-uniformity). For each nontrivial irreducible constituent of mixed tensors of $T,T^\vee$, (H) uses the usual Weil–Deligne local factors, Artin conductors and weight-zero Hodge gamma factors, an entire completion of order at most one, the unitary functional equation, RH and local weight-monodromy purity. Use the corresponding pole-cleared statement for the trivial character. The classical interpretation of [constantterm/gln at 9924a35](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451), specifically Results.galois_to_automorphic, Field.PureRepresentations and the compatibility and completion clauses listed in that §2, is the project input behind (H). No new verification of the upstream solution or its translation is claimed.

The determinant twist takes the possibly disconnected image into $\mathrm{SO}(2r+1)$ and preserves its identity component. The character of highest weight $\ell=(\ell_1,\ldots,\ell_r)$, $\ell_1\ge\cdots\ge\ell_r\ge0$ integral, occurs in tensor degree $\le (2r+2)\sum\ell_i$ of $T$, using exterior powers as in the earlier paper, §§3–4. Write $\mathbb E_B$ for prime averaging. Equation (6) there and its unweighted version imply, for $\ell\ne0$,
$$
 |\mathbb E_B \chi_\ell|\ll_X
   \dim(\ell)\,B^{-1/2}\log(2B)\log(2B+\ell_1).                    \tag{15}
$$
Indeed split the sharp cutoff into a smooth interior and $O(\log B)$ smooth endpoint pieces, halving the width down to $B^{-1/2}$ as in §7 there. Each costs $O_X(\dim(\ell)\sqrt B\log(2B+\ell_1)/\log B)$ before normalization. For the residual two strips the bound $|\chi_\ell|\le\dim(\ell)$ and the trivial-character smooth upper estimate suffice. For the denominator the trivial-character version gives $\sim B/\log B$ in total. Constants here are uniform in the tensor degree by the local bounds in that §2.

Let $F$ be the indicator of **any** event on the count vector. Complement if needed so that the all-zero vector is excluded. Its Lebesgue mass is $O_r(\min(1,zA))$. The union of all boundaries in the variables $u\cdot t$ has an $\eta$-neighborhood in $t$ of measure $O_r(E)$, by the same interval calculation as in §3.3 summed over $|m|_\infty\le V$. This controls any ties, including exact equalities at prime angles. Thicken the set by $\eta$ in max norm, or remove its inner boundary strip of width $\eta$, then convolve both indicators with a smooth nonnegative signed-permutation-invariant bump of integral 1 supported in the open ball of radius $\eta/2$. These class functions sandwich $F$ **pointwise** and their Weyl integrals differ by $O_r(E)$. Each underlying indicator $f$ has $L^2(dt)$ norm $O_r(\sqrt{\min(1,zA+E)})$.

For clarity, the Weyl density is $W=|\Delta|^2/(2^r r!)$ with
$$
 \Delta(t)=\sum_w\det(w)e(\langle wa,t\rangle),\qquad
 a=(r-\tfrac12,r-\tfrac32,\ldots,\tfrac12)
$$
over signed permutations. The coefficient of $\chi_\ell$ in the smoothed function is the Fourier coefficient at $\ell+a$ after multiplication by $\Delta$, by alternation on the doubled torus. It is a signed sum of a fixed number of coefficients of $f$ shifted by $a-wa$, times the bump transform at those integer frequencies. The transform decays as $O_{r,M}((1+\eta|k|_\infty)^{-M})$ for any $M$. By the Weyl dimension formula $\sum_{\ell_1\le R}\dim(\ell)^2\ll_r R^{2r^2+r}$ for $R\ge1$. Write $c_\ell$ for the character coefficients. Cauchy–Schwarz and Parseval up to $1/\eta$, then in successive dyadic ranges above it, bound
$$
 \sum_\ell |c_\ell|\dim(\ell)\log(2B+\ell_1)
     \ll_r \|f\|_2\,\eta^{-D/2}\log(2B+1/\eta).
$$
Absolute uniform convergence follows from the character bound, so (15) applies even on the walls by continuity. This proves (7) uniformly over tests, without a factor for the number of possible records. Exactly the same argument works for tests of raw and primitive counts together, provided the labels satisfy the boundary bound and Weyl invariance. Raw intervals use all $d$ residue classes and have Lebesgue mass $2w_m$.

### 4.1. Removing exact multiplicative relations

There is a fixed finite list of nonzero exponent vectors such that dependence modulo roots of unity at a good place implies one of the listed products is exactly one. Here is a proof not requiring a classification of relation lattices.

Write $\alpha_i=e(t_i)$. The roots lie in a splitting field over $\mathbb Q$ of degree at most $(2r+1)!$, by rationality of the normalized characteristic polynomial as in the earlier §3. All their archimedean absolute values equal one. Both $q_v\alpha_i$ and $q_v/\alpha_i$ are integral, by integrality in degree two and reciprocal pairing. Thus all valuations away from the rational residue characteristic $p$ vanish, and at $\mathfrak p\mid p$ the ordinary integer valuations are bounded in magnitude by $[K:\mathbb Q]\cdot (2r+1)!$. There are boundedly many rows in this integer matrix with $r$ columns. A product is torsion exactly when its exponent vector is in its kernel, by Kronecker's theorem for algebraic integer units. Only finitely many matrices occur, and each with nonzero kernel admits a fixed nonzero integral kernel vector. Torsion orders are bounded by the same field-degree bound on their totients. Taking suitable multiples gives the required list. Include its signed permutations.

For any fixed vector the exact hyperplane has a neighborhood of measure $O_r(\eta)$ with constant depending on that vector. Apply the upper estimate in §4 to their union, with underlying mass $O_X(\eta)$, taking $\eta=(B^{-1}\log^4(2B))^{1/(D+1)}$. The exceptional proportion is
$$
                    O_X(B^{-1/(D+1)}\log^{4/(D+1)}(2B)).           \tag{16}
$$
This is a convenient sufficient bound. It does not use the sharper point-locus estimates available in special cases. Under (8) it is $o(z)$, and it is negligible in (2). Conditioning on the complement changes total variation by at most the exceptional probability. No extra torsion pair then occurs, so the Tate argument of the earlier §3 gives geometric rank $\rho+1$.

## 5. Rare hits and their marks

Here is a second estimate, useful when the mean tends to zero. Write $Y=zA(\mathcal S)$. For existence of a hit the probability under $W\,dt$ is
$$
                C_r Y+O_{r,W}(Y^2+z\log(2U)/U).                   \tag{17}
$$
The same estimate holds at primes with (7) added, for a bounded label set. Indeed the sum of all primitive single-event probabilities follows from (6) and the last, residue-independent bound of §3.1. The sum over distinct pairs is $O(Y^2)$ by (9). This also bounds the probability of at least two primitive hits. At primes use the comparison of **event probabilities** proved in §4, before any Poisson approximation, for each of these two events. Thus no high moments at prime angles are being assumed.

For the continuous scan take $U=B^a,V=B^b,z=B^{-c}$ as in (8). Given at least one hit there is, with probability $1-o(1)$, a unique primitive pair. Its marks
$$
 \left(\frac{\log(H_m/U)}{\log(V/U)},\
       |v|,\ \operatorname{sort}(|m_1|,\ldots,|m_r|)/|m|_\infty,\
       d,\ \{\pm j\}\right)                                      \tag{18}
$$
are defined up to the stated symmetry. In rank one omit the last two marks. The time and error tend to independent uniforms on $[0,1]$. For the direction take one 1 and $r-1$ independent uniforms on $[0,1]$ and sort. For $r\ge2$ draw $d$ with law
$$
                p_d=\frac{\zeta(r+1)}{\zeta(r)}
                      \frac{\varphi(d)}{d^{r+1}},                 \tag{19}
$$
then draw a uniform reduced residue modulo $d$ and quotient by sign. The time, error, direction and arithmetic data are independent in the limit, with the indicated dependence of the residue on $d$.

For the proof, fix time and absolute error initial intervals ending at $x,y\in[0,1]$, a signed-permutation-invariant polyhedral cone of cube-volume fraction $\omega$, a fixed $d$ and a sign-stable subset $I$ of its reduced residues. Replace $V$ by $U(V/U)^x$ and widths by $y w_m$. For $r\ge2$ the number of signed $m$ in the cone with gcd $d$ and $|m|_\infty\le H$ equals
$$
  \frac{\omega(2H)^r}{d^r\zeta(r)}
           +O_{r,d,\mathrm{cone}}(H^{r-1}\log(2H)).
$$
To see this, tile the dilated polytope by unit cubes up to a boundary error of its surface scale and invert over common divisors. The sum of the boundary errors at scales $H/(de)$ is bounded by the indicated error, as is the tail of the leading series. Multiply by $|I|/d$ in the signed convention of (10). The contribution from $W-1$ is $O(z)$ by §3.1. The resulting leading term divided by $C_rY$ tends to $xy\omega p_d|I|/\varphi(d)$. Pair and transfer errors disappear by (17) and (8), also when $a=0$ because $\log(V/U)\to\infty$. At zero error one can bound by arbitrarily small positive $y$. Cone volume disintegrates into the stated cube-face law. Finally $\sum p_d=1$ by $\varphi(d)/d=\sum_{e\mid d}\mu(e)/e$, excluding escape of mass. For $r=1$ apply (6) directly. A primitive hit at the earliest height is also a first raw hit, by division.

The same intensity computation works in the Poisson regime $z=\tau/\log(V/U)$, for any finite collection of fixed mark boxes with null boundaries. Theorem 2 gives joint convergence of counts in disjoint boxes to independent Poisson variables of means $r C_r\tau$ times the mark probabilities. One can assign the finitely many labels inside each shell and add the independent shell counts. In particular the first normalized time has survival probability converging to $\exp(-r C_r\tau x)$ for $0\le x\le1$, with no hit counted as time $+\infty$. Conditional on at least one hit it has the truncated exponential law. This differs from the limiting uniform first time in (18).


## 6. The raw count and its clusters

Let $N_{\rm prim},N_{\rm raw}$ count all distinct primitive and raw hits up to sign. The cluster law is independent of the sampling schedule to the following accuracy.

**Theorem 3.** For $P\sim{\rm Pois}(\lambda)$ of (3), take independent positive integers $K_i$ independent of $P$ with $\Pr(K_i\ge k)=k^{-r-1}$. The total variation distance between $(N_{\rm prim},N_{\rm raw})$ and $(P,\sum_{i\le P}K_i)$ under $W\,dt$ is
$$
              \ll_{r,W} z\log^2(2U)/U+ z^2 A(\mathcal S)\log Z_0,
 \qquad Z_0=(3+\log(2V))/z.                                      \tag{20}
$$
At primes add (7) with $L$ an absolute constant. In particular $\mathbb E K_i=\zeta(r+1)$ in the comparison model. Total variation alone gives no unbounded-moment assertion at primes.

**Proof.** For a primitive hit at $(m,n)$ the number $K$ of detected positive multiples is characterized by
$$
           K\ge k\quad\Longleftrightarrow\quad
           k|m|_\infty\le V,\qquad |v|\le \frac{H_m^r}{k H_{km}^r}.
                                                                    \tag{21}
$$
The thresholds decrease. Conversely every raw hit reduces uniquely to a primitive hit. This partitions the raw hits even when several primitive hits have parallel exponent vectors.

Let $M_k$ be the Lebesgue mean number of primitive hits with $K\ge k$. Multiplying the single probabilities by the thresholds, then using the integration argument of (10), gives the exact identity
$$
 M_k=\frac zk\left(V^{-r}N(V/k)+r\int_U^V N(s(x)/k)\,x^{-r-1}\,dx\right),
                                                                    \tag{22}
$$
where $N$ is the signed totient-weighted count of §3.1 and vanishes below one. For $H\ge1$,
$$
 \sum_{k\ge1}\frac1k |N(H/k)-C_r(H/k)^r|
       \ll_r H^{r-1}\log^2(2H).
$$
For $k\le H$ bound the sum by $O_r(H^{r-1}\log(2H)\sum_{k\le H}k^{-r})$, and use the tail of $\sum k^{-r-1}$ otherwise. Inserting this bound into (22) and integrating $\log^2(2x)/x^2$ yields
$$
              \sum_{k\ge1}|M_k-\lambda k^{-r-1}|
                        \ll_r z\log^2(2U)/U.                       \tag{23}
$$

Apply Theorem 1 recording $\min(K,Q)$, $Q=\lceil Z_0\rceil$, with $L=2Q+2$. This is a permitted partition of the signed error, also for $r=1$. Adding over shells gives independent Poisson counts by capped cluster size, of means $M_k-M_{k+1}$ for $k<Q$ and $M_Q$ for the last label. By (23), replacing the tails by $\lambda k^{-r-1}$ costs at most twice its right side in total variation, by coupling the common means first. The new vector has precisely the law of the numbers of Poisson points of each capped size, by independent marking. The chance of an uncapped size $>Q$ in either model costs $O_{r,W}(z^2)$ in total since $N(H)\ll_r H^r$ for all $H>0$, so $M_{Q+1}\ll_r zA/(Q+1)^{r+1}$, and $A\ll\log(2V)$. This proves (20). For the prime transfer use the **original pair of counts** in §4. The boundaries come just from the raw and primitive hits indexed by all $m$ and do not require $Q$ cuts per exponent. This proves the assertion and, taking $r=10$, also (2).

For instance, if $z A\to t_0>0$, $z\to0$ and $z\log Z_0\to0$, the limiting probability that some primitive hit has at least $k$ multiples is $1-\exp(-C_r t_0/k^{r+1})$. To see this use the same proof with the extra indicator from (21). At primes the transfer again needs only a bounded number of endpoints per residue for fixed $k$, and requires (7) to vanish. At $k=1$ this is the hitting probability. At $k=2$ it measures a source of dependence lost by treating every raw hit as a separate Poisson arrival.

## 7. Verification and limits

The file [RareRelations.lean](RareRelations.lean) checks finite pieces of the argument. The [verification notes](VERIFICATION.md) describe these results and the independent [checks](finite-checks.cjs). No formalization of the prime estimates, compact integrals or probability laws as a whole is claimed. The exponents in (7) are sufficient conditions from the dimension sum, with no optimality statement. In particular observations of a fixed reduction at a much larger exponent scale need not follow the model. The prime statement averages one record at one place. It does not assert independence between different places.

## 8. Comparisons and references

* [Dolgopyat and Fayad, *Deviations of ergodic sums for toral translations II. Boxes*, arXiv:1211.4323v3, Theorem B](https://arxiv.org/abs/1211.4323v3) already give a marked Poisson limit for small divisors. Their product of transformed coordinates and auxiliary phases belongs to a different sampling problem from (1).
* [Dolgopyat, Fayad and Liu, *Multiple Borel Cantelli Lemma in dynamics and MultiLog law for recurrence*, arXiv:2103.08382v1](https://arxiv.org/abs/2103.08382v1), Definition 9.1 and Theorem 9.2, treat primitive linear forms across the full height range with the Euclidean norm and give a multiple zero-one law. Their Theorems 2.10–2.11 are abstract Poisson and marked count limit theorems. These are important precedents for a qualitative law. [Dolgopyat, Fayad and Vinogradov, arXiv:1605.00311v1](https://arxiv.org/abs/1605.00311v1) study central limit theorems for simultaneous approximation.
* [Björklund and Gorodnik, *Poisson approximation and Weibull asymptotics in the geometry of numbers*, arXiv:2201.05116v1, Theorem 1.10](https://arxiv.org/abs/2201.05116v1) treat systems of linear forms over logarithmically separated parameter sets. For one output, equal input bounds and sparse heights, the intensity in (3) reproduces their constant. [Das, Ghosh and Narasimhan, arXiv:2608.23401v2, Theorems 1.5–1.6](https://arxiv.org/abs/2608.23401v2) also assume logarithmic separation in extreme laws for toral translations, including higher neighbors. In rank one compare [Ghosh, Kirsebom and Roy, arXiv:1904.07582v2, Theorem 1.1](https://arxiv.org/abs/1904.07582v2) for a rate in Poisson approximation of continued-fraction digit exceedances.
* [Aggarwal and Ghosh, *Counting and Joint equidistribution of approximates*, arXiv:2401.02747v3, Theorems 1.4–1.5](https://arxiv.org/abs/2401.02747v3) study joint geometric and arithmetic marks, including profinite data, in almost-sure long counts at fixed tolerance. Our focus is on total variation of shell records with small tolerance, allowing arbitrary label rules as specified in §1.2, and on (21)–(23) with arbitrary sampling.
* For the arithmetic distinction compare [Li, *Frobenius Relation Lattices and Finite Detection of the Tate Conjecture for Powers of K3 Surfaces*, v4 on Zenodo](https://zenodo.org/records/25220153) on exact relations modulo torsion at a finite-field K3 surface. The elementary argument of §4.1 needs only finiteness for a bounded-degree family and yields no classification. [Mok and Zheng, arXiv:2301.12823v2](https://arxiv.org/abs/2301.12823v2) discuss pseudorandomness of Sato–Tate angles across primes. The prime sample in this paper concerns dependence between exponent tests **within** a place.
* The analytic assumptions and the data on Costa–Tschinkel's Examples 1 and 2 are those of [Prescribed Frobenius angles, §§2–3 and references](../K3SparsePicard/SparsePicard.md). In particular, identifying a challenge declaration does not verify the solution. The arithmetic statements here remain conditional on (H).

These comparisons delimit the claims of this paper. They do not establish priority.
