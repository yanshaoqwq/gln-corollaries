# The point-stabilizer law from $A_7$ to $A_6$

Let $G=A_7$ act on seven letters and put $H=\operatorname{Stab}_G(7)\simeq A_6$.
Write $F_j^{(n)}(g)$ for the number of $j$-element subsets fixed **setwise**
by $g$ on $n$ letters. Put $F_j=F_j^{(6)}$, so $F_0=1$, and set

$$
\begin{gathered}
 X=F_2^{(7)}-F_1^{(7)},\qquad Y=F_3^{(7)}-F_2^{(7)},\\
 C=F_2-F_1,\qquad B=F_1-F_0,\qquad D=F_3-F_2.
\end{gathered}

$$

For a character $V$ write $\rho_V$ for its representation and
$P_V(g,T)=\det(I-T\rho_V(g))$ for its Euler polynomial. The Euler factor
is $P_V(g,T)^{-1}$.

**Theorem.** The degree-$14$ irreducibles $X,Y$ restrict as

$$
 \rho_X|_H \simeq \rho_C\oplus\rho_B,\qquad
 \rho_Y|_H \simeq \rho_C\oplus\rho_D.

$$

Here $C,B,D$ are pairwise inequivalent orthogonal irreducibles of degrees
$9,5,5$. The two degree-five representations are not character twists.
Their full Euler polynomials agree precisely on elements of order prime
to $3$, a proportion $7/9$. Each of the two possible discrepancies occurs
with proportion $1/9$.

Under the assumed finite-image Artin correspondence, passage to the
degree-seven point field of an unramified $A_7$ extension thus gives two
isobaric sums with one common cuspidal $\mathrm{GL}_9$ summand. The remaining
cuspidal $\mathrm{GL}_5$ representations match locally at a set of places of
density $7/9$ and are inequivalent even up to Hecke character twist.

## Restriction and irreducibility

A subset either contains the distinguished letter or avoids it. Consequently,
for $h\in H$ and $j\ge 1$,

$$
 F_j^{(7)}(h)=F_j(h)+F_{j-1}(h).

$$

Taking adjacent differences gives $X|_H=C+B$ and $Y|_H=C+D$.
Both identities hold in particular at every power of $h$.

We first realize the differences over the reals. Let $M_i$ be the real
permutation space on $i$-subsets with its orthonormal subset basis. The map
$U_i:M_i\to M_{i+1}$ sends each subset to the sum of its one-letter
enlargements. These maps are equivariant and satisfy

$$
 U_i^*U_i-U_{i-1}U_{i-1}^*=(n-2i)I

$$

with the second term zero at $i=0$. Indeed the diagonal entries of the
two products are $n-i$ and $i$, respectively. Off the diagonal both
entries are one if the subsets differ by one exchange and zero otherwise.
Thus $\|U_i v\|^2\ge (n-2i)\|v\|^2$.
For all indices here $i\le 2$ and $n\ge 6$, so $U_i$ is injective.
The orthogonal complement of its image has character
$F_{i+1}^{(n)}-F_i^{(n)}$. We test irreducibility after complexification.
For $X,Y$ the identity values are $14,14$ and the unnormalized character
Gram matrix on $G$ is $2520I_2$, by `SubsetPairs.ranks` and
`SubsetPairs.even_orthogonality`.

For a cycle list $p$, a fixed subset is a union of cycles, so

$$
 F_j(p)=[u^j]\prod_{d\in p}(1+u^d).

$$

If $m_d$ counts the parts of size $d$, the number of permutations of that
type in $S_6$ is $w(p)=6!/\prod_d(d^{m_d}m_d!)$, by rotation of each cycle
and permutation of cycles of equal length. The sign is $(-1)^{6-\ell(p)}$.
Keeping just the even types gives the table below. The $1\,5$ row counts
both $A_6$ classes of five-cycles together. All entries depend only on
cycle type.

| Type $p$ | $w(p)$ | $F_1$ | $F_2$ | $F_3$ | $C$ | $B$ | $D$ |
|:--|--:|--:|--:|--:|--:|--:|--:|
| $1^6$ | 1 | 6 | 15 | 20 | 9 | 5 | 5 |
| $1^3\,3$ | 40 | 3 | 3 | 2 | 0 | 2 | $-1$ |
| $1^2\,2^2$ | 45 | 2 | 3 | 4 | 1 | 1 | 1 |
| $1\,5$ | 144 | 1 | 0 | 0 | $-1$ | 0 | 0 |
| $2\,4$ | 90 | 0 | 1 | 0 | 1 | $-1$ | $-1$ |
| $3^2$ | 40 | 0 | 0 | 2 | 0 | $-1$ | 2 |

The weights sum to $360$. With $v_p=(C(p),B(p),D(p))^{\mathsf t}$ the
last three columns give

$$
 \sum_p w(p)v_pv_p^{\mathsf t}
 =\begin{pmatrix}360&0&0\\0&360&0\\0&0&360\end{pmatrix}.

$$

For example, the $B,D$ entry is $25-80+45+90-80=0$. Dividing by $|H|$
gives an orthonormal triple, just as dividing the seven-letter matrix by
$|G|$ gives an orthonormal pair. By character orthogonality each
representation is irreducible and those in each list are pairwise
inequivalent. The restriction identities therefore give the asserted
decompositions. All five determinants are trivial because $A_6$ and
$A_7$ are perfect.

## Full Euler matching and the two discrepancies

For every $h\in H$,

$$
 P_X(h,T)=P_C(h,T)P_B(h,T),\qquad
 P_Y(h,T)=P_C(h,T)P_D(h,T).

$$

The common factor has constant term one, so it cancels. From the table
$B(h)=D(h)$ holds exactly on the four types
$1^6,1^2\,2^2,1\,5,2\,4$. Equivalently, $3\nmid\operatorname{ord}(h)$,
since the order is the least common multiple of the cycle lengths.
This condition persists under every power, so on these types
$B(h^k)=D(h^k)$ for every $k\ge 1$. These are equal power sums of the
eigenvalues. In fact, if $P_V(h,T)=\sum_{r=0}^m a_rT^r$, Newton's identities give

$$
 a_0=1,\qquad r a_r=-\sum_{j=0}^{r-1}a_j V(h^{r-j})
 \quad (1\le r\le m).

$$

Thus the first five power sums suffice for $B,D$. Conversely equality of
the polynomials implies equality of the traces by the linear coefficient.
The exact full matching proportion is

$$
 \frac{1+45+144+90}{360}=\frac{280}{360}=\frac{7}{9}.

$$

On the two remaining types $h$ has order three. Let $\zeta_3$ be a
primitive cube root of unity. For a real representation of degree $m$
and trace $t$ at $h$, the multiplicities of $1,\zeta_3,\zeta_3^2$ are
$m-2r,r,r$ with $r=(m-t)/3$. Indeed the two nonreal roots have equal
multiplicity and $\zeta_3+\zeta_3^2=-1$, so $t=m-3r$. On $1^3\,3$ this gives
multiplicities $(3,1,1)$ for $B$ and $(1,2,2)$ for $D$. Hence

$$
 \begin{aligned}
 P_B(h,T)&=(1-T^3)(1-T)^2,\\
 P_D(h,T)&=(1-T^3)(1+T+T^2),\\
 P_B(h,T)-P_D(h,T)&=-3T(1-T^3).
 \end{aligned}

$$

On $3^2$ the polynomials exchange roles and the difference changes sign.
Each type has weight $40$, giving $40/360=1/9$ in each direction. The
common factor is exactly $1-T^3$ up to a constant. The remaining pair of
eigenvalues changes from $1,1$ to $\zeta_3,\zeta_3^2$ or conversely.
Here $P_C=(1-T^3)^3$, since $C(h)=0$, so the two degree-$14$ polynomials
share the factor $(1-T^3)^4$ and have the same residual discrepancy.

A one-dimensional character of a finite group takes values of absolute value one.
On $1^3\,3$ we have $|B(h)|=2$ and $|D(h)|=1$. This rules out a twist.
It also rules out a twist after inflation to any group surjecting onto $H$,
since such a twisting character must be trivial on the kernel of the
surjection and hence factor through $H$.

## The degree-seven point field

Let $E/F$ be a Galois extension of number fields with group $G$, unramified
at all finite places, and put $K=E^H$. Then $[K:F]=7$ and
$\operatorname{Gal}(E/K)=H$. Both $K/F$ and $E/K$ are unramified at every
finite place by multiplicativity of ramification indices. The subgroup
$H$ is not normal, so $K/F$ is non-Galois.

Use the assumed constantterm/gln finite-image Artin correspondence over
$F$ and $K$, with full local compatibility and irreducibility equivalent
to cuspidality. Inflate the representations through the indicated Galois
quotients. Write $\Pi_X,\Pi_Y$ for the resulting distinct cuspidal
representations on $\mathrm{GL}_{14}(\mathbb A_F)$ and
$\pi_C,\pi_B,\pi_D$ for the cuspidal representations on
$\mathrm{GL}_9,\mathrm{GL}_5,\mathrm{GL}_5$ over $K$. They are unramified
at all finite places, with trivial central characters by the determinant
calculation.

Finite-image base change means restricting the Galois parameter to the
absolute Galois group of $K$ and applying the correspondence there.
A direct sum of irreducible parameters yields the isobaric sum of their
cuspidal images, since the isobaric sum has their direct-sum local
parameters. Thus

$$
 \begin{aligned}
 \mathrm{BC}^{\mathrm{fin}}_{K/F}(\Pi_X)&=\pi_C\boxplus\pi_B,\\
 \mathrm{BC}^{\mathrm{fin}}_{K/F}(\Pi_Y)&=\pi_C\boxplus\pi_D.
 \end{aligned}

$$

Both base changes are noncuspidal. This construction only uses the
correspondence for finite-image parameters. Local compatibility identifies
the parameters at every place with the local restrictions.

For a finite place $w$ of $K$ let $h_w$ denote a Frobenius element in
$H$. The unramified parameters are semisimple because they have finite
order. Their Euler factors are $P_V(h_w,(\mathrm{N}w)^{-s})^{-1}$. The
polynomials determine the conjugacy classes of the parameter matrices
and hence the unramified local representations. In particular

$$
 \pi_{B,w}\simeq\pi_{D,w}
 \quad\Longleftrightarrow\quad
 \mathrm{BC}^{\mathrm{fin}}_{K/F}(\Pi_X)_w
   \simeq\mathrm{BC}^{\mathrm{fin}}_{K/F}(\Pi_Y)_w
 \quad\Longleftrightarrow\quad
 3\nmid\operatorname{ord}(h_w).

$$

Chebotarev applied to $E/K$ gives natural and Dirichlet density $7/9$
for this set and $1/9$ for each of the two exceptional polynomial patterns.
These densities count places of $K$. The original pair over $F$ also has
matching density $1960/2520=7/9$ by the seven-letter power count
(`SubsetPairs.even_count` and Newton's identities).
At archimedean places the finite local image has order at most two, so
the restrictions of $\rho_B$ and $\rho_D$ to it also agree by the table.

More explicitly, let $v$ be below $w$, $g_v\in G$ a Frobenius element,
and $f=f(w/v)$. The cycles of $g_v$ on $G/H$ correspond to places above
$v$, with lengths their residue degrees. For the cycle containing $xH$
that gives $w$, a representative of $h_w$ is $x^{-1}g_v^f x$ in $H$.
This follows because the unramified decomposition group acts on the
cosets by Frobenius and $f$ is the least positive return time to $xH$.
Thus the six-letter type is obtained by taking the $f$-th power and
deleting one fixed letter. Since each cycle has length at most seven,
$9\nmid\operatorname{ord}(g_v)$. Using
$\operatorname{ord}(h_w)=\operatorname{ord}(g_v)/\gcd(\operatorname{ord}(g_v),f)$,
the matching condition becomes

$$
 3\nmid\operatorname{ord}(g_v)\quad\text{or}\quad 3\mid f.

$$

For instance, a Frobenius of type $2^2\,3$ gives two degree-two places
with exceptional type $1^3\,3$ and one degree-three place with matching
type $1^2\,2^2$. For degree-one places the role of the distinguished
letter can also be seen by counting. If $w_7(1,p)$ is the number of
seven-letter elements of type $(1,p)$, marking a fixed letter gives
$(1+m_1(p))w_7(1,p)=7w(p)$, since one may first choose the marked
letter and then permute the other six with type $p$.

Finally, if $\pi_D\simeq\pi_B\otimes\chi$ for a Hecke character $\chi$,
the trivial central characters give $\chi^5=1$. At any unramified place
of type $1^3\,3$ outside the conductor of $\chi$, twisting would preserve
the absolute value of the trace. Such places exist by the positive
density just proved, and their absolute traces are $2$ and $1$. This
proves the claimed automorphic non-twist.

## Lean verification

`PointStabilizer.lean` imports `SubsetPairs` and uses only Lean 4.34.1 core.
`branching` and `power_gap` are identities for arbitrary cycle lists.
`all_even_types6`, `enumeration`, `table6` and `orthogonality6` certify the
weighted character calculation. `criterion` handles cycles in any order
and unbounded exponents. `finite_tests` compares the five- and
fourteen-dimensional tests. `polynomial_check` verifies the Newton
equations without division, `newton_unique` proves uniqueness, and
`euler_density` and `exceptional_polynomials` check the polynomials
directly. `point_stabilizer_law` proves the residue-degree rule for
every seven-letter even cycle type and every part of that type. The
representation-theoretic and number-field arguments are given above.

To reproduce these checks from the repository root, run

```sh
lake build PointStabilizer
```
