# Ordinary traces and local polynomials for the $A_7$ tensor family

## Statement

Let $G=A_7$. Write $M_j$ for the complex permutation representation on
the $j$-element subsets of seven letters, restricted to $G$. Write
$V_2,V_3$ for the irreducibles with characters $\chi_j=\chi_{M_j}-\chi_{M_{j-1}}$
for $j=2,3$, respectively. Their existence is verified below.
For a word $a\in\{2,3\}^r$ put

$$
  R_a=V_{a_1}\boxtimes\cdots\boxtimes V_{a_r}
  \qquad\text{on }G^r.
$$

Thus the coordinates vary independently. For two words $a,b$, let
$d=\#\{i:a_i\ne b_i\}$. Take $g$ uniform in $G^r$. Let $T_{r,d}$
be the probability of equality of the two traces at $g$ and $F_{r,d}$
the probability of equality of the polynomials
$\det(I-XR_a(g))$ and $\det(I-XR_b(g))$.

Define the return probability

$$
 H_d(p)=[x^0]\big(1-2p+p(x+x^{-1})\big)^d
 =\sum_{j=0}^{\lfloor d/2\rfloor}
 \binom d{2j}\binom{2j}j p^{2j}(1-2p)^{d-2j}.
$$

Indeed, a constant term uses equally many $x$'s and $x^{-1}$'s.
With $q=13/28$, the exact formulas are

$$
 \boxed{\begin{aligned}
 T_{r,d}&=1-q^r+q^r H_d(28/117),\\
 F_{r,d}&=H_d(1/9),\\
 T_{r,d}-F_{r,d}&=1-H_d(1/9)-q^r\big(1-H_d(28/117)\big).
 \end{aligned}}
$$

The difference is the probability that only the traces match. It is
positive exactly for $r\ge 2$ and $d\ge 1$. As $r=d=n\to\infty$,

$$
 1-T_{n,n}\sim (13/28)^n,\qquad
 F_{n,n}\sim \frac{3}{2\sqrt{\pi n}},\qquad
 T_{n,n}-F_{n,n}\longrightarrow 1 .
$$

These formulas also give the matching densities at the unramified places
in the arithmetic realization below.

## The single-coordinate calculation

If $p$ lists the cycle lengths of $g_i$, then a fixed subset is a union
of cycles. Consequently

$$
 \chi_j(p)= [u^j](1-u)\prod_{e\in p}(1+u^e).
$$

For multiplicities $m_e$, the row size is
$7!/\prod_e(e^{m_e}m_e!)$. We take all even cycle types and keep the
whole row even when it splits into two $A_7$-classes. Both characters
depend only on cycle type. The last column is the signed increment for
the ordered pair $(2,3)$.

| Cycle type | Size | $\chi_2$ | $\chi_3$ | Increment |
|---|---:|---:|---:|---:|
| $1^7$ | 1 | 14 | 14 | 0 |
| $1^4 3$ | 70 | 2 | −1 | 1 |
| $1^3 2^2$ | 105 | 2 | 2 | 0 |
| $1^2 5$ | 504 | −1 | −1 | 0 |
| $1\,2\,4$ | 630 | 0 | 0 | 0 |
| $1\,3^2$ | 280 | −1 | 2 | −1 |
| $2^2 3$ | 210 | 2 | −1 | 1 |
| $7$ | 720 | 0 | 0 | 0 |

The weighted sums of $\chi_2^2,\chi_3^2,\chi_2\chi_3$ are $2520,2520,0$.
Each difference is a virtual character with integral irreducible
multiplicities. Norm one leaves a single multiplicity $1$ or $-1$,
and the value $14$ at the identity forces $1$. The cross term proves
distinctness. The same inner product on the direct product factors by
coordinate. Hence the $R_a$ are irreducible of degree $14^r$, with
distinct words giving inequivalent representations.

## Two pointwise criteria

For a differing coordinate use the increment from the table if
$(a_i,b_i)=(2,3)$ and its negative for $(3,2)$. For an agreeing
coordinate always use zero. Denote these numbers by $s_i$, set
$S=\sum_i s_i$, and let $Z$ mean that at least one coordinate lies
in either of the two rows with both traces zero.

The trace of a tensor product is the product of the traces. On $Z$
both products vanish. Off $Z$ their ratio is $(-2)^S$, equal to one
exactly when $S=0$, by taking absolute values. Thus

$$
 \{\text{ordinary match}\}= Z\ \cup\ \{S=0\}.
$$

For the stronger test, equality of the two polynomials is equivalent to
equality of traces of all positive powers. Indeed, each polynomial
determines the eigenvalues with multiplicity, and conversely the first
$14^r$ power sums determine its coefficients by Newton's identities.
For the $k$-th power we can use $g_i^k$ in each coordinate.

* If $3\mid k$, no cycle of any $g_i^k$ has length divisible by three.
  The two traces are equal in every coordinate.
* If $3\nmid k$, the rows $1^4 3$ and $1\,3^2$ retain their cycle
  types. The row $2^2 3$ either retains its type or becomes $1^4 3$,
  with the same ordered trace pair. All other rows stay free of cycles
  of length divisible by three and give equal traces. Thus the two
  products at power $k$ are either both zero or have ratio $(-2)^S$.

It follows that $S=0$ suffices for agreement at every power. For
necessity choose $k=140$. This is divisible by $2,4,5,7$ and prime
to three. It turns every row free of 3-cycles into the identity, and
the other rows still give nonzero traces. The ratio is now always
defined. Hence

$$
 \{\text{polynomial match}\}=\{\text{match at power }140\}=\{S=0\},
 \qquad
 \{\text{trace match only}\}=Z\cap\{S\ne0\}.
$$

In particular, a zero at a position where the two words agree can
conceal an imbalance elsewhere.

## Exact weights

The two zero rows have weight $630+720=1350$, leaving $1170$ of
$2520$ elements. Hence $\Pr(Z^c)=q^r$. At a differing coordinate
the two nonzero increments each have weight $280$ in either orientation.
The neutral weight is $1960$ without restriction and $610=1+105+504$
after excluding zeros. On conditioning on $Z^c$ the coordinates are
still independent, since this condition restricts each to the same
subset of size $1170$. The probabilities of each of the steps $+1,-1$
are therefore $1/9$ unconditionally and $28/117$ conditionally.
The $r-d$ agreeing positions contribute no steps, but all of them
matter to $Z$.

Multiplying the $d$ step generating functions gives
$\Pr(S=0)=H_d(1/9)$ and $\Pr(S=0\mid Z^c)=H_d(28/117)$.
The disjoint decomposition of the ordinary event into $Z$ and
$Z^c\cap\{S=0\}$ proves all three displayed formulas. If $d=0$
then $S=0$, and if $r=1$ a zero forces $S=0$. The empty word
also gives both probabilities one. Otherwise take a differing
position in an exceptional row, another position in a zero row, and
all remaining positions at the identity. This has positive probability
and gives a trace match only, proving the strictness claim.

For the integer form of the calculation let $A=2520$ for all samples
or $A=1170$ for samples with no zero. Let $W_A(d,z)$ count the choices
on the differing positions that have total increment $z$, with this
restriction. Splitting off one position gives

$$
 W_A(0,z)=\mathbf 1_{z=0},\qquad
 W_A(d+1,z)=(A-560)W_A(d,z)+280W_A(d,z-1)+280W_A(d,z+1).
$$

Including the agreeing positions multiplies this by $A^{r-d}$.
Subtracting the count for $A=1170$ from the count for $A=2520$
at any fixed $z$ gives the weight of $Z\cap\{S=z\}$.
Thus the unrestricted and no-zero balanced counts are respectively
$2520^{r-d}W_{2520}(d,0)$ and $1170^{r-d}W_{1170}(d,0)$.
Adding $2520^r-1170^r$ to the latter gives the ordinary count.

For example, when $r=d=2$ the gap event requires one zero row and
one exceptional row. Its probability is
$2(1350/2520)(560/2520)=5/21$, consistent with
$T_{2,2}=164/189$ and $F_{2,2}=17/27$.

## Asymptotic separation

First, there is an elementary bound that also admits a proof entirely
in integer arithmetic. Write $A_n,B_n,C_n$ for the coefficients of
$x^0,x^1,x^2$ in $P(x)^n$, where $P=1960+280(x+x^{-1})$.
Symmetry and multiplication by $P$ give

$$
 A_{n+1}=1960A_n+560B_n,\qquad
 B_{n+1}=1960B_n+280(A_n+C_n).
$$

Taking the coefficient of $x$ in $x(P^{n+1})'$ gives
$B_{n+1}=280(n+1)(A_n-C_n)$. Eliminating $C_n$ yields

$$
 (n+2)B_{n+1}=(n+1)(1960B_n+560A_n).
$$

We claim $(4n+9)B_n\le 4nA_n$. The base case is $B_0=0$. By the
two recursions for $A_{n+1},B_{n+1}$, the next inequality reduces to
$(20n+75)B_n\le (20n+30)A_n$. This follows by adding five times the
induction hypothesis to $30B_n\le30A_n$, itself a consequence of that
hypothesis.

Putting $f_n=A_n/2520^n=H_n(1/9)$ now gives

$$
 f_{n+1}\le\frac{4n+7}{4n+9} f_n,\qquad (n+2)f_n^2\le 2.
$$

The second inequality follows by induction from $f_0=1$ and
$(n+2)(4n+9)^2-(n+3)(4n+7)^2=8n+15$. Also
$1-T_{r,d}\le q^r\le 1/(r+1)$, since $q<1/2$ and $2^r\ge r+1$.
For every integer $m\ge1$, if $r\ge d\ge8m^2$, both $F_{r,d}$
and $1-T_{r,d}$ are at most $1/(2m)$. Thus the gap is at least
$1-1/m$.

For the leading constants, fix either of the two step probabilities
$p$. Integration extracts the constant term, giving

$$
 H_n(p)=\frac{1}{2\pi}\int_{-\pi}^{\pi}\phi(t)^n\,dt,\qquad
 \phi(t)=1-4p\sin^2(t/2).
$$

Both values satisfy $0<p<1/4$. On this interval of integration
$0<\phi(t)\le\exp(-4pt^2/\pi^2)$, by the chord bound for sine.
Near zero, $\log\phi(t)=-pt^2+O_p(t^4)$. Set $y=\sqrt n\,t$.
For sufficiently small fixed $\delta>0$ and $|y|\le\delta\sqrt n$,
the mean value theorem applied to the exponential gives

$$
 \left|\phi(y/\sqrt n)^n-e^{-py^2}\right|
 \le \frac{C_p y^4}{n}\exp(-4py^2/\pi^2).
$$

Indeed the two exponents differ by at most $C_p y^4/n$, and both
are at most $-4py^2/\pi^2$. The right side has integral $O_p(1/n)$.
The remaining tails of the scaled integral and of the Gaussian are
exponentially small by the same Gaussian bound. Thus

$$
 H_n(p)=\frac{1}{2\sqrt{\pi p n}}+O_p(n^{-3/2}).
$$

In particular

$$
 \begin{aligned}
 T_{n,n}&=1-q^n+q^n\left(\sqrt{\frac{117}{112\pi n}}+O(n^{-3/2})\right),\\
 F_{n,n}&=\frac{3}{2\sqrt{\pi n}}+O(n^{-3/2}),\\
 T_{n,n}-F_{n,n}&=1-\frac{3}{2\sqrt{\pi n}}+O(n^{-3/2}).
 \end{aligned}
$$

This proves the asserted separation and gives the order of its deficit.

## Arithmetic interpretation

Let $L/K$ be Galois with group $\Gamma=G^r$, and inflate the $R_a$
along the quotient of the absolute Galois group of $K$. Surjectivity
preserves irreducibility and inequivalence. By the assumed finite-image
Artin correspondence these give cuspidal representations of
$\mathrm{GL}_{14^r}(\mathbb A_K)$. At every unramified finite place the
local compatibility in the question identifies the trace and the
reciprocal Euler polynomial with the two tests above on Frobenius.
In particular, equality of the full polynomials tests equality of the
semisimple unramified parameters. The finitely many omitted places do
not affect the densities.

For prime distribution it suffices to use the standard prime ideal
theorem for number fields (which admits an elementary proof),
$\pi_E(X)\sim X/\log X$. Both tests are invariant under conjugacy
and under replacing an element by any generator of its cyclic subgroup,
since the latter preserves every cycle type. For each cyclic subgroup
$D$ up to conjugacy in $\Gamma$, let $\psi_D$ count fixed cosets
on $\Gamma/D$. These functions span all functions with the two
invariances. In fact, evaluate them at a generator of each cyclic
subgroup up to conjugacy, ordered by size. The matrix is triangular
with positive diagonal, since a coset is fixed exactly when the
generated subgroup is contained in the corresponding conjugate of
$D$.

The uniform average of $\psi_D$ is one by transitivity. Its value
at an unramified Frobenius counts the primes of $L^D$ over that place
of relative residue degree one, by the orbit description of splitting.
Among primes of $L^D$ of norm at most $X$, the ones of higher
relative residue degree lie over primes of $K$ of norm at most
$\sqrt X$, with bounded multiplicity. The prime ideal theorem for
$L^D$ and $K$ therefore gives Frobenius average one as well.
By linearity the two indicators and their difference have natural
densities equal to the uniform probabilities above, hence the same
Dirichlet densities by partial summation.

### Realizing independence over a fixed $K$

Here is an elementary construction to ensure that the direct-product
quotients exist for arbitrarily large $r$. Let $E/\mathbb Q$ be a
finite Galois extension containing the normal closure of $K$ and
the splitting fields already chosen. We construct an $A_7$-extension
of $\mathbb Q$ disjoint from $E$.

Choose a prime $\ell$ outside $2,3,7,23$ and the primes ramified in
$E$, and an integer $t\equiv1\bmod 23$, with
$v_\ell(t^2+7^7)=1$. To see that this is possible, take $M$ to be
the product of the excluded primes and take $\ell$ dividing
$7^7M^2+1$. Then $7^7M$ is a simple root of $t^2+7^7$ modulo
$\ell$. All but one of its lifts modulo $\ell^2$ have the required
valuation. Combine such a lift with the condition modulo $23$.

Put $b=-6^6/(t^2+7^7)$ and $f(Y)=Y^7+Y^6+b$. Its monic reciprocal
$Y^7+b^{-1}Y+b^{-1}$ is Eisenstein at $\ell$, giving transitivity
and ramification there. From $f'=Y^5(7Y+6)$, the discriminant is
$-b^5(7^7 b+6^6)=b^6t^2$, a nonzero square. Thus the group is in
$A_7$. Modulo $23$ the polynomial is

$$
 Y^7+Y^6-2=(Y-1)(Y-5)(Y-8)(Y-12)(Y^3+4Y^2-2Y+16).
$$

The cubic has no root modulo $23$ by substitution. This squarefree
factorization gives a 3-cycle in the group.

For completeness, a transitive group of degree seven containing a
3-cycle contains $A_7$. Join the letters in the support of each
conjugate of this cycle. Connected components have equal size by
transitivity, so primality of seven gives one component. Starting with
one triple, suppose the generated group contains the alternating group
on the letters already reached. A new triple meeting them in two
letters brings in its third letter, since the old alternating group is
transitive on unordered pairs and we can invert cycles. This supplies
all 3-cycles on the enlarged set. If a triple $(x\,u\,v)$ meets the
old set only in $x$, conjugate it to $(y\,u\,v)$ for another old
letter $y$. Multiplying the first by the inverse of the second gives
$(x\,u\,y)$, so the preceding argument adds $u$, then $v$.
Connectivity finishes the proof.

The new splitting field has group $A_7$. Its intersection with $E$
is Galois over $\mathbb Q$, hence trivial or the whole new field by
simplicity. Ramification at $\ell$ excludes the latter. Iteration
therefore gives linearly disjoint factors even after adjoining $K$,
as required.

## Lean verification

`TraceGap.lean` imports only `SubsetPairs` and works in the namespace
`TraceGap`. A list of Boolean pairs encodes the two words, with
`false` selecting $V_2$ and `true` selecting $V_3$. The function
`weighted` sums the products of the row sizes. All counts have common
denominator $2520^r$.

* `row_masses` and `joint_law` verify the one-coordinate weights.
  `ordinary_iff`, `full_iff` and `test_full` establish the pointwise tests
  for products, with full matching expressed as equality at every
  positive power.
* `recurrence`, `distribution`, `nonzero_distribution` and
  `zero_distribution` treat arbitrary words at every integer balance.
  `walk false` is $W_{2520}$ and `walk true` is $W_{1170}$.
* `trace_count`, `full_count` and `gap_count` prove the three numerator
  formulas. `full_bound` and `asymptotic_separation` give the integer
  inequalities used for the limit.

The representation-theoretic interpretation, Newton identities,
Gaussian asymptotics and passage to number fields are proved or
applied in the written argument above.
