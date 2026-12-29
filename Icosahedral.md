# A pair of unramified icosahedral cusp forms of degree three

## Statement

Assume the constantterm/gln finite-image Artin correspondence over number fields, with full local compatibility and irreducibility equivalent to cuspidality. Let $m$ be a positive integer with $m\equiv 1\pmod 6$. Put

$$
 f_m(X)=X^5-X-m,\qquad D_m=3125m^4-256,\qquad
 F_m=\mathbf Q(\sqrt{D_m}),
$$

and let $K_m$ be the splitting field of $f_m$ over $\mathbf Q$.

Then $D_m$ is the polynomial discriminant, $F_m$ is real quadratic, and $K_m/\mathbf Q$ has group $S_5$. The extension $K_m/F_m$ has group $A_5$ and is unramified at every finite place. Infinitely many distinct $F_m$ occur.

For every such $m$ there are two distinct self-dual cuspidal representations $\pi,\pi'$ of $\mathrm{GL}_3(\mathbf A_{F_m})$ with trivial central character, finite conductor the unit ideal, and identical parameters at both real places. At a finite place $v$, write $P_v(T)$ and $P'_v(T)$ for their full local polynomials in Artin normalization, so the local factors are their reciprocals at $T=(Nv)^{-s}$. Then

* $P_v=P'_v$ exactly when $\operatorname{Frob}_v(K_m/F_m)$ has order different from $5$. These places have natural and Dirichlet density $3/5$ among the finite places of $F_m$.
* At every place in the complementary set of density $2/5$, the local representations are inequivalent even up to an arbitrary character twist. In particular the global representations are not twists of each other.
* At every finite place the polynomials are coefficientwise congruent modulo $(\sqrt5)$ in $\mathbf Z[(1+\sqrt5)/2]$. At every place of disagreement this congruence fails modulo $(5)$.

## The quintic and the quadratic field

Fix $m$ and abbreviate $f=f_m$, $D=D_m$, $F=F_m$ and $K=K_m$. For the five roots $r_i$, counted with multiplicity, $\prod_i r_i=m$. We have

$$
 X f'(X)-5f(X)=4X+5m.
$$

The sign in the derivative formula for the discriminant is $(-1)^{5\cdot4/2}=1$. Hence

$$
 m\,\operatorname{disc}(f)
 =\prod_i r_i f'(r_i)
 =\prod_i(4r_i+5m)
 =-4^5 f(-5m/4)
 =m(3125m^4-256).
$$

Cancelling $m$ proves the formula. We have $D\ge 2869$ and $D\equiv5\pmod8$ since $m$ is odd. Thus $D$ is positive and nonsquare. We will not need it to be squarefree.

Modulo $2$ the factorization is

$$
 X^5+X+1=(X^2+X+1)(X^3+X^2+1).
$$

Neither factor has a root in $\mathbf F_2$, so both are irreducible. Modulo $3$ the polynomial is $X^5-X-1$. If $x\in\mathbf F_9$ were a root, then

$$
 x=x^9=x^4(x+1)=x+1+x^4,
$$

whence $x^4=-1$ and $-x=x^5=x+1$. In characteristic $3$ this gives $x=1$, a contradiction. This rules out factors of degree one and two over $\mathbf F_3$, so the quintic is irreducible there.

Both reductions are squarefree. By the Frobenius factorization rule the Galois group contains a permutation of type $(2,3)$ and a $5$-cycle. Cubing the former gives a transposition. Label the letters by $\mathbf Z/5$ so that the cycle acts by translation by $1$. The conjugates of the transposition by this cycle interchange $i$ and $i+d$ for all $i$ and some fixed $d\ne0$. These edges form a connected graph since $d$ generates $\mathbf Z/5$. Edge transpositions of a connected graph generate the symmetric group, by conjugating along paths. This proves $\operatorname{Gal}(K/\mathbf Q)=S_5$. The Vandermonde product of the roots squares to $D$ and transforms by the sign. Consequently $F=K^{A_5}$.

## Finite inertia and infinitely many fields

Fix any prime of $K$ above a rational prime $p$. The roots are integral, and inertia acts trivially on their reductions. At $p=2$ the reduction is squarefree, and at $p=5$ its derivative is $-1$. For all other $p$, a multiple root $x$ in the algebraic closure of the residue field must satisfy

$$
 4x+5m=0,\qquad 5x^4=1.
$$

There is at most one such $x$, and $x\ne0$. Moreover $f''(x)=20x^3\ne0$, so it has multiplicity exactly two. Reducing the factorization $\prod_i(X-r_i)$ now shows that at most one pair of roots can have equal reductions. Inertia in $K/\mathbf Q$ therefore acts either trivially or through the single transposition of that pair. Its intersection with $A_5$, the inertia group in $K/F$, is trivial. This applies even at primes dividing $D$ to high multiplicity.

For infinitude take $m_0=1$ and $m_{i+1}=m_iD_{m_i}$. Since $3125-256\equiv1\pmod6$, each $D_{m_i}$ and each $m_i$ is $1$ modulo $6$. For $i<j$ we have $D_{m_i}\mid m_j$, so

$$
 D_{m_j}\equiv-256\pmod{D_{m_i}}.
$$

It follows that $\gcd(D_{m_i},D_{m_j})=\gcd(D_{m_i},256)=1$ since $D_{m_i}$ is odd. Two coprime positive integers with square product would each be squares. Thus $D_{m_i}D_{m_j}$ is nonsquare, so their classes in $\mathbf Q^\times/\mathbf Q^{\times 2}$ differ. This gives pairwise distinct real quadratic fields. The corresponding splitting fields are also distinct since $S_5$ has a unique subgroup of index two.

## The two icosahedral characters

Write $G=A_5$. Besides the identity, there are $5\cdot3=15$ double transpositions, $\binom53\cdot2=20$ three-cycles and $4!=24$ five-cycles. The first two types each give one class in $G$ because their centralizers in $S_5$ contain odd permutations. For a double transposition take one of its transpositions, and for a three-cycle interchange its two fixed letters.

A five-cycle $g$ has centralizer $\langle g\rangle$ in $S_5$, entirely even, so the five-cycles split into two classes of size $12$. With $g$ acting by translation on $\mathbf Z/5$, multiplication by $-1$ is even and multiplication by $2$ is odd. These permutations conjugate $g$ to $g^{-1}$ and $g^2$, respectively. All conjugators sending $g$ to $g^2$ have the same parity because they differ by elements of its centralizer. Thus $g^{-1}$ belongs to the class of $g$, while $g^2$ and $g^3$ belong to the other class. Every class is stable under inversion, so all characters are real-valued.

Put $\phi=(1+\sqrt5)/2$ and $\phi'=1-\phi$. We derive the following table, where $1$ denotes the trivial character.

| Class | Size | $1$ | $\chi_4$ | $\chi_5$ | $\chi$ | $\chi'$ |
|---|---:|---:|---:|---:|---:|---:|
| Identity | 1 | 1 | 4 | 5 | 3 | 3 |
| Double transpositions | 15 | 1 | 0 | 1 | $-1$ | $-1$ |
| Three-cycles | 20 | 1 | 1 | $-1$ | 0 | 0 |
| $5A$ | 12 | 1 | $-1$ | 0 | $\phi$ | $\phi'$ |
| $5B$ | 12 | 1 | $-1$ | 0 | $\phi'$ | $\phi$ |

Let $p$ and $q$ be the permutation characters on letters and unordered pairs of letters. A fixed pair consists of two fixed letters or a two-cycle. This gives the displayed values for $\chi_4=p-1$ and $\chi_5=q-p$. The sums of their squared values weighted by class size are respectively $16+20+24=60$ and $25+15+20=60$. Each is a virtual character of norm one and positive degree, hence irreducible by the integral expansion in irreducible characters.

There are five irreducible characters. The remaining two degrees have squares summing to $60-1-16-25=18$, forcing $3,3$. If their values on a nonidentity element $g$ are $x,y$, the regular character and column orthogonality give

$$
 3(x+y)=-1-4\chi_4(g)-5\chi_5(g),\qquad
 x^2+y^2=|C_G(g)|-1-\chi_4(g)^2-\chi_5(g)^2.
$$

For orders $2,3,5$ the pairs $(x+y,x^2+y^2)$ are $(-2,2),(0,0),(1,3)$, respectively. Thus the values are both $-1$, both $0$, or the two roots of $X^2-X-1$. Orthogonality of each degree-three character to the trivial character gives $3-15+12(\chi(5A)+\chi(5B))=0$, and likewise for $\chi'$. The roots therefore occur in opposite orders, as displayed after labeling.

Let $\rho,\rho'$ afford $\chi,\chi'$. They are faithful since only the identity has trace $3$, and self-dual by inversion invariance. Both determinants are trivial since the trivial character is the only character of degree one. By self-duality and Schur's lemma each preserves a nondegenerate bilinear form, symmetric or alternating. Odd dimension rules out the alternating case. Thus these are faithful icosahedral representations in $\mathrm{SO}_3(\mathbf C)$ after a choice of basis.

## Local polynomials and twists

Inflate $\rho,\rho'$ along the surjection from the absolute Galois group of $F$ to $G$. They remain irreducible. The assumed correspondence gives cuspidal $\pi,\pi'$ with the indicated local parameters. In particular they are unramified at all finite places, have trivial central character by the determinant, and are self-dual by local compatibility with duality.

At a finite place $v$ let $g$ represent its Frobenius class in $G$. Either Frobenius convention gives the same class. Write $t=\chi(g)$ and $t'=\chi'(g)$. For three eigenvalues of product one the second elementary symmetric function is the sum of their inverses. Here this is $\chi(g^{-1})=t$, so

$$
 P_v(T)=\det(1-T\rho(g))=1-tT+tT^2-T^3,\qquad
 P'_v(T)=1-t'T+t'T^2-T^3.
$$

Thus the full polynomials coincide exactly for orders $1,2,3$. Since the matrices have finite order and are semisimple, equality also gives isomorphic unramified local parameters and hence isomorphic local representations.

Suppose instead that $g$ has order $5$. A local character twist identifying the representations would have to be unramified, since on inertia the twisted parameter acts by that character times the identity and the target acts trivially. On Frobenius the twist would multiply all three eigenvalues by some $z\in\mathbf C^\times$. Equality of determinants forces $z^3=1$, so equality after twisting forces $t^3=(t')^3$. But $a^3=2a+1$ for either root of $a^2=a+1$, and $t\ne t'$. This excludes every such twist.

## Density, congruence and infinity

The matching classes have total size $1+15+20=36$ out of $60$. The Chebotarev proportions for agreement and disagreement in $K/F$ are therefore $36/60=3/5$ and $24/60=2/5$. We can prove these densities directly using the prime ideal theorem.

Take $H$ generated by a five-cycle. Let $b(g)$ and $r(g)$ count fixed points of $g$ on $G/H$ and $G$ under left translation. The identity fixes $12$ and $60$ points, respectively. A coset $xH$ is fixed exactly when $x^{-1}gx\in H$. For $g$ of order five, its class meets $H$ in two elements. Each gives $|C_G(g)|=5$ choices of $x$, so $b(g)=2\cdot5/|H|=2$. Other nonidentity elements fix no cosets. Hence

$$
 \mathbf 1_{\operatorname{ord}(g)=5}=\tfrac12\big(b(g)-r(g)/5\big).
$$

For $g=\operatorname{Frob}_v$, the two counts are the numbers of primes of relative residue degree one over $v$ in $K^H$ and $K$, respectively, by the Frobenius orbit description of splitting. Each count has limiting mean $1$ over $Nv\le X$. Indeed, in either field the prime ideal theorem gives $\sim X/\log X$ primes of norm at most $X$. Those of relative degree at least two lie over $Nv\le\sqrt X$, with at most $60$ primes above each $v$, so they contribute $o(X/\log X)$. The primes of degree one have the same norm as $v$, and the number of $v$ with $Nv\le X$ is also $\sim X/\log X$.

Taking means in the identity gives natural density $(1-1/5)/2=2/5$ for disagreement, hence $3/5$ for agreement. Partial summation gives the same Dirichlet densities. Since the set of disagreement is nonempty, the local obstruction rules out any global Hecke character twist.

The coefficients lie in $\mathcal O=\mathbf Z[\phi]$. In this ring $\sqrt5=2\phi-1$ and $\mathcal O/(\sqrt5)\simeq\mathbf F_5$ by $\phi\mapsto3$, since the quotient has $5=0$ and $2\phi=1$, and $3^2=3+1$ in $\mathbf F_5$. At every finite place, including those above $5$,

$$
 P_v(T)-P'_v(T)=(t-t')(T^2-T),\qquad
 t-t'\in\{0,\sqrt5,-\sqrt5\}.
$$

This proves the congruence. On either five-cycle class the coefficients of the difference generate exactly $(\sqrt5)$, so congruence fails modulo $(\sqrt5)^2=(5)$.

Finally $f(x)<0$ for $x\le1$. For $x\le-1$ or $0\le x\le1$ we have $x^5-x\le0$, and for $-1<x<0$ we have $x^5-x<-x<1$. On $[1,\infty)$ the polynomial is strictly increasing to infinity. Thus it has one real root and two nonreal conjugate pairs. At either real place of $F$, complex conjugation acts on the roots by a double transposition. Its trace in both representations is $-1$, so its eigenvalues are $1,-1,-1$. Both real Weil parameters are trivial on $\mathbf C^\times$ and equal to

$$
 \mathbf 1\oplus\operatorname{sgn}\oplus\operatorname{sgn}.
$$

This proves equality of infinity types and completes the proof.

## Lean verification

`Icosahedral.lean` uses Lean 4.34.1 core in the namespace `Icosahedral`. Run `lean Icosahedral.lean` in this directory.

* `Quintic.discriminant` proves the derivative product formula from a factorization over a field. The other quintic results check the reductions, the multiple-root bound, and the distinct square classes in the sequence.
* The character calculations use integer pairs $(a,b)$ for $a+b\phi$ and the class data derived above. Lean checks all character inner products. For $t=\chi(g)$, $s=\chi(g^2)$ and $u=\chi(g^3)$ it verifies $t^2-s=2t$ and $t^3-3ts+2u=6$ for each degree-three character. By Newton's identities these give the second elementary symmetric function and determinant.
* The remaining checks cover the full polynomial comparison, the scalar obstruction, congruence and its sharpness, the involution polynomial, the class counts and the fixed-point identity.

The English proof supplies the field-theoretic, character-theoretic, analytic and automorphic deductions.
