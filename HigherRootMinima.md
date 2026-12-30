# A gap in the orders of finite groups with unequal higher-root counts

**Abstract.** For an odd prime $p$, how small can a finite group be if, among positive squarefree exponents, two elements of the same order first have different root counts at $2p$? For $p\ge7$ the only possible order below $16p(p+1)$ is $16p(p-1)$, and this occurs precisely when $p-1$ is a power of two. The upper endpoint occurs precisely when $p+1$ is a power of two. A stronger restriction below $24p^2$ reduces the order to at most one candidate. We obtain Hayani's minimum degrees $n_7=896$, $n_{11}=2816$, $n_{13}=3328$ and $n_{31}=15872$, and exact formulas for Fermat and Mersenne primes. The proof uses elementary counting in finite groups. We give explicit constructions of the groups and of the associated number fields.

## 1. The two minima

Write $r_j^G(z)=\#\{g\in G\mid g^j=z\}$ and omit $G$ if clear. In a finite group $G$, for squarefree $b\ge2$, write $P(b;x,y)$ for the conditions

$$
 |x|=|y|=m,\qquad r_j(x)=r_j(y)\quad(1\le j<b,\ j\text{ squarefree}),\qquad r_b(x)<r_b(y).
$$

Here $|x|$ denotes element order. This is [H, Definition 3.1]. In particular **every smaller squarefree exponent is tested**. For odd squarefree $d\ge3$, our group problem is to minimize $|G|$ subject to $P(2d;x,y)$ for some $x,y\in G$.

For the field problem let $L/\mathbb Q$ be finite Galois, $\mathbb Q\subseteq K\subseteq L$, $U=\operatorname{Gal}(L/\mathbb Q)$ and $G=\operatorname{Gal}(L/K)$. Require that $U$ have no irreducible complex representation of symplectic type, meaning an irreducible admitting a nondegenerate invariant alternating form. For $x,y\in G$ set

$$
 t=t_{x,y}=|G|\left(\frac{\mathbf1_{x^G}}{|x^G|}-\frac{\mathbf1_{y^G}}{|y^G|}\right),
 \qquad f_j(g)=g^j.
$$

The superscript on an element denotes its conjugacy class. With $\langle a,b\rangle_G=|G|^{-1}\sum_{g\in G}a(g)\overline{b(g)}$, put

$$
 \gamma(t)=\min\{j\mid \langle t,r_j^G\rangle_G\ne0\},\qquad
 \iota_U(t)=\min\{j\mid \operatorname{Ind}_G^U(t\circ f_j)\ne0\}.
$$

In both definitions $j$ runs over the positive squarefree integers, with empty minimum $\infty$. In particular $\langle t,r_j^G\rangle_G=r_j(x)-r_j(y)$.

**Convention.** For odd squarefree $d\ge3$ we seek the least relative degree $[L:K]$ among such towers admitting an ordered pair of classes with

$$
 \gamma(t)=2\iota_U(t)=2d,\qquad \mu(2d)\langle t,r_{2d}^G\rangle_G<0,
 \tag{1}
$$

where $\mu$ is the Möbius function. We denote the minimum by $n_d$ when the family is nonempty. We use [H, (1.2), Definition 1.1, pp. 4–5 and Definition 3.13]. The defining paragraph for $\mathcal E_d$ on p. 4 writes $2\iota=\gamma$ without the final $=2d$. Taken literally it would lose the dependence on $d$. We include the equality explicit on p. 5, consistently with [H, Theorem 1.5 and §5].

**Proposition 1 (consequence of Chen's embedding theorem).** The field and group problems above have the same set of attainable positive integers. In particular, whenever one of the two problems has a witness,

$$
 n_d=\min\{|G|\mid G\text{ finite with } P(2d;x,y)\text{ for some }x,y\in G\}.
 \tag{2}
$$

Section 2 gives a construction and proof, including the choice of orientation. Our explicit groups will establish existence for all odd primes.

### Main results

**Theorem 2 (gap).** Let $p\ge7$ be prime and suppose $G$ satisfies $P(2p;x,y)$.

1. If $|G|<16p(p+1)$, then $p-1$ is a power of two and $|G|=16p(p-1)$. Conversely this order is attained whenever $p-1$ is a power of two.
2. A witness of order $16p(p+1)$ exists if and only if $p+1$ is a power of two.

**Theorem 3 (wider range).** Under the same hypotheses, if $|G|<24p^2$ then

$$
 G=C_p\rtimes H,\qquad H\text{ a }2\text{-group acting through }\{1,-1\}
 \text{ with both signs occurring}.
$$

Write $N$ for the kernel in $H$ and $n=|N|$. After independent conjugations $x,y$ are involutions in $N$, with $y\in Z(N)$. Write $A_z,B_z$ for the numbers of square roots of $z$ in $N,H\setminus N$ respectively. Then

$$
 A_y-A_x=4p,\qquad B_x-B_y=4,\qquad
 6p<n<12p,\qquad |G|=2pn.
 \tag{3}
$$

In particular the only candidate in this strict range has $n$ the unique power of two between $6p$ and $12p$. There is no witness of order $24p^2$.

**Theorem 4 (degrees).** For every odd prime $p$ put $R_\pm=\operatorname{rad}_{\rm odd}(p\pm1)$, the product of the distinct odd prime divisors, with empty product one. Then

$$
 16p(p-1)\le n_p\le16p\min\{(p-1)R_-,(p+1)R_+\}.
 \tag{4}
$$

More precisely,

$$
 \begin{aligned}
 n_p&=16p(p-1) &&\text{if }p-1\text{ is a power of two},\\
 n_p&=16p(p+1) &&\text{if }p\ge7\text{ and }p+1\text{ is a power of two}.
 \end{aligned}
$$

If neither neighbor is a power of two, then $n_p>16p(p+1)$ and

$$
 n_p\ge \min\left\{24p^2+2p,\ 16p\cdot 2^{\lceil\log_2(p+1)\rceil}\right\}.
 \tag{5}
$$

In particular,

$$
 \boxed{n_7=896,\qquad n_{11}=2816,\qquad n_{13}=3328,\qquad n_{31}=15872.}
$$

The two families are exactly the Fermat primes and the Mersenne primes, with $3$ assigned to the first formula. Indeed if $2^a+1$ is prime then $a$ has no odd divisor greater than one, and if $2^a-1$ is prime then $a$ is prime, by the geometric sum identities. No infinitude assumption is made.

### Relation to earlier work

Hayani [H, Theorems 1.5, 4.1 and 4.2] gives the lower bound $8p^2$, the first upper bound in (4), and the exact answers $96,320$ for $3,5$. We recover both small cases directly. The expression in [H, (5.1)] was proposed in Question 1. **Chen already disproved the universal identity.** Chen [C, Theorems 1.1–1.3] gives the embedding at each divisor of the first index, metabelian existence for each squarefree index greater than one, the group interpretation of the degree minimum, and several counterexamples. The minimum $4p$ in [C, Theorem 1.2] concerns first index $p$. Here the first index is $2p$.

| $p$ | Proposed in [H, (5.1)] | Upper bound in [C, Theorem 1.3] | Minimum here |
|---:|---:|---:|---:|
| 7 | 2016 | 896 | 896 |
| 11 | 8096 | 5632 | 2816 |
| 13 | 7488 | 6656 | 3328 |
| 31 | 223200 | 15872 | 15872 |

The four exact minima in the table are among those left open on p. 2 of [C]. At $7,31$ it is the lower bound that supplies equality. The $p+1$ construction in the power-of-two case is [C, Proposition 4.1] with $e=0$. At $11,13$ we give smaller groups than those of [C, §4.2]. Chen's Theorems 4.2 and 4.3 state $n_{17}=4352$ and $n_{19}=16416$. Our formula includes $17$ independently and uses neither computation. The simultaneous prescription problem of [T, §§1, 6–9] is separate. We only need Chen's single-pair embedding at $d$.

The algebraic results here are unconditional. Their analytic interpretation is discussed separately at the end.

### Proof strategy

The main step is to extract a large difference of square counts in a smaller group. After the field construction in §2, we prove two parity lemmas in §3. Section 4 uses the tests at $2,p,2p$ to find a normal subgroup of order $p$. The square roots in a complement split into two sets according as they centralize or invert that subgroup. Their different lift multiplicities force a positive multiple of $p$ as the difference of the two square counts in the action kernel. Section 5 shows that the targets are involutions and that this multiple is exactly $4p$.

At that point the tests at $q,2q$ for smaller odd primes $q$ become decisive. Section 6 eliminates odd divisors of the kernel order and proves Theorem 3. Below $16p(p+1)$ the difference $4p$ exceeds half the kernel order. Section 7 analyzes this strict majority by counting in cosets of an abelian normal subgroup. Sections 8–9 give the constructions and §10 deduces the numerical bounds.

## 2. From a group to an explicit tower

We prove Proposition 1. We use the root decomposition and permutation idea of [C, Lemmas 2.1–2.2 and Theorem 1.1]. We give integral orbit multiplicities and a polynomial recipe so the construction also specifies fields for the examples below.

### 2.1. Orders and induction

Following [H, Definition 3.9], call a $j$-th root of an element of order $m$ primitive if its order is $mj$. Denote the number by $\kappa_j(z)$. For squarefree $j$,

$$
 r_j(z)=\sum_{\substack{e\mid j\\ \gcd(j/e,me)=1}}\kappa_e(z).
 \tag{6}
$$

Indeed $g^j=z$ gives $|g|=me$ for $e=\gcd(|g|,j)$. Thus $\gcd(j/e,m)=1$, and squarefreeness gives $\gcd(j/e,e)=1$. On the elements of order $me$ the map $g\mapsto g^{j/e}$ is a bijection, with inverse given by an inverse exponent modulo $me$. It takes just those $j$-th roots onto the primitive $e$-th roots. For $P(b;x,y)$, triangular subtraction gives equality of the primitive counts at every squarefree $j<b$, hence equality by order at each such $j$, and $\kappa_b(y)>\kappa_b(x)$. A primitive $b$-th root at $y$ supplies a primitive $e$-th root there by taking its $(b/e)$-th power for every $e\mid b$.

Also $m>1$ and $\langle x\rangle,\langle y\rangle$ are not conjugate in $G$. Replacing a generator by any other preserves every root count. Indeed a unit modulo $m$ lifts to a unit modulo $|G|$ by prescribing residue one at the additional primes. Powering by this lift permutes $G$ and transports the root sets. Conjugation also preserves them.

For $G\le U$, $D$ a conjugacy class of $U$, $u\in D$, let $r_{j,D}(z)$ count $g\in G\cap D$ with $g^j=z$. Then, as in [C, (2.3)],

$$
 \operatorname{Ind}_G^U(t\circ f_j)(u)
 =\frac{|U|}{|D|}\bigl(r_{j,D}(x)-r_{j,D}(y)\bigr).
 \tag{7}
$$

Indeed induction sums the values at $v^{-1}uv\in G$ over $v\in U$ and divides by $|G|$. Each element of $G\cap D$ occurs $|U|/|D|$ times. The number powering into $x^G$ is $|x^G|r_{j,D}(x)$ by conjugation in $G$, and similarly for $y$. This explains both class-size denominators.

From (1) the induction at $1$ vanishes since $d>1$. By (7), $x,y$ are conjugate in $U$, so have the same order. The condition on $\gamma$ gives $P(2d)$ on orienting the pair by increasing last count. This proves one inclusion in Proposition 1.

### 2.2. A permutation action

Conversely suppose $P(2d;x,y)$. Take a primitive $2d$-th root $v$ of $y$, set $w=v^2$, $h=md$ and $W=\langle w\rangle$. Thus $|W|=h$ and $w^d=y$. On cyclic subgroups $C\le G$ let $\epsilon(C)$ be one for conjugates of $W$, zero otherwise.

Form a disjoint union $\Omega$ of $|D|a(D)$ copies of the left coset action on $G/D$ for **each** cyclic subgroup $D$, including all conjugates. The nonnegative integer weights are conjugacy invariant. For each size $s$ in descending order set

$$
 b(C)=\sum_{D\supsetneq C}a(D),\quad M_s=1+\max_{|C|=s} b(C),\qquad
 a(C)=M_s+\epsilon(C)-b(C)\quad (|C|=s),
$$

using only cyclic subgroups and sizes occurring. These positive weights include a regular orbit at $D=1$. The action is faithful. Counting $g$ with $g^{-1}Cg\le D$ in each coset action, then summing first over $D$ for each $g$, gives

$$
 |\Omega^C|=|G|\sum_{D\supseteq C}a(D)=|G|(M_{|C|}+\epsilon(C)).
$$

All elements of any one order below $h$ have the same cycle type. The fixed-point counts of their corresponding powers agree, and for a permutation with $c_i$ cycles of length $i$ the $k$-th power fixes $\sum_{i\mid k} i c_i$ points. This recovers the $c_i$ successively. For squarefree $j<d$ all roots have order at most $mj<h$, so equality by order gives equality in every symmetric class.

At $j=d$ the class of $w$ contains no $d$-th root of $x$. Such a root would have order $h$ and by its fixed-point count would generate a conjugate of $W$. Comparing the unique subgroups of order $m$ gives the forbidden conjugacy in $G$. Thus (7) gives $\iota_{S_\Omega}(t)=d$.

### 2.3. The absolute extension

The following single polynomial works for every degree $a=|\Omega|$ we use. In §2.2 we have $a\ge |G|\ge2dm\ge12$ by (6). For any integer $a\ge4$ set

$$
 F_a(X)=(X^2+36a^4)\bigl(X-6(a-2)-2\bigr)
              \prod_{j=1}^{a-3}(X-6j)+6.
 \tag{8}
$$

We prove that its splitting field $L$ over $\mathbb Q$ has group $S_a$. Thus the recipe uses just the degree and requires no auxiliary polynomial choices.

Modulo two the polynomial is $X^a$ and its constant coefficient is $2\bmod4$. Hence it is Eisenstein at two and irreducible over $\mathbb Q$. Modulo three it is $X^{a-1}(X-2)$ and its constant term is $6\bmod9$. We show that the stabilizer of a root acts transitively on the other roots.

For this, work in the ring $\mathbb Z_3$ of compatible residues modulo $3^k$ for $k\ge1$. Its units are the elements nonzero modulo three, by taking compatible inverses. Each nonzero element is a power of three times a unit, by dividing out the highest power of three for which its residue vanishes, using residues at correspondingly higher levels for the division. Thus it is a domain with a valuation on its fraction field $\mathbb Q_3$. The simple root $2\bmod3$ lifts to $\beta\in\mathbb Z_3$. Indeed given a root $b\bmod3^k$, the expression

$$
 F_a(b+3^k t)\equiv F_a(b)+3^k t F_a'(b)\pmod{3^{k+1}}
$$

determines a unique $t\bmod3$ giving the next lift since the derivative remains a unit. Dividing by $X-\beta$ gives a monic polynomial over $\mathbb Z_3$ reducing to $X^{a-1}$, with constant coefficient divisible by three exactly once since $\beta$ is a unit. This quotient is Eisenstein at three.

For both Eisenstein applications, the minimum valuation of the coefficients of a polynomial is additive under multiplication. This follows by scaling each polynomial to have minimum zero and multiplying the nonzero reductions over the residue field. Thus monic factors of an integral monic polynomial over the fraction field have integral coefficients, since both minima are nonpositive and sum to zero. Reduction of a nontrivial monic factorization of a polynomial reducing to a pure power of $X$ would force both constant terms divisible by the prime, impossible here.

In particular $F_a/(X-\beta)$ is irreducible over $\mathbb Q_3$ and therefore over $\mathbb Q(\beta)$. By the irreducibility of $F_a$ over $\mathbb Q$ the same conclusion holds over the field generated by any one root, on removing that root. The action on all roots is transitive and the stabilizer of one is transitive on the remainder, giving double transitivity.

Finally write $r_1,\ldots,r_{a-2}$ for the positive integers in the linear factors of (8). They are spaced at least six apart. At $r_i-1$ and $r_i+1$ the product before addition of six has opposite signs and absolute value at least $36a^4$. There are at least $a-2$ real roots in disjoint intervals. But the sum of squares of all the roots is

$$
 \sum_{i=1}^{a-2} r_i^2-72a^4<0
$$

by the first two coefficients below the leading one, unchanged by adding six, and $r_i<6a$. Hence there is exactly one nonreal conjugate pair. Complex conjugation gives a transposition. Double transitivity supplies all its conjugates on arbitrary pairs, so the Galois group is $S_a$. Label the roots $\alpha_i$ by $i\in\Omega$ to identify it with $S_\Omega$.

### 2.4. Absence of symplectic irreducibles

We first relate the form condition to the Frobenius–Schur indicator of [H, §1.3]. For an irreducible $V$ of a finite group $U$ with character $\chi$, average the action on $V^*\otimes V^*$ to project onto invariant bilinear forms. The trace of the flip composed with this projection is

$$
 \frac1{|U|}\sum_{g\in U}\chi(g^{-2})=\frac1{|U|}\sum_{g\in U}\chi(g^2),
$$

since the flip composed with $A\otimes A$ has trace $\operatorname{tr}(A^2)$ by the matrix entries. The space of invariant forms is zero or a line by Schur's lemma, and a nonzero form is nondegenerate by irreducibility. Thus indicator $-1$ means precisely the existence of an invariant nondegenerate alternating form.

Complex representations of finite groups split into irreducibles by averaging an inner product. Restriction of an irreducible $V$ of $S_a$ to $S_{a-1}$ is multiplicity free. Indeed every permutation is conjugate to its inverse by a permutation fixing the last letter, by reversing its cycles and keeping that letter fixed. Thus the subalgebra of $\mathbb C[S_a]$ invariant under $S_{a-1}$-conjugation is fixed pointwise by the linear anti-automorphism $g\mapsto g^{-1}$ and is commutative.

This algebra maps onto $\operatorname{End}_{S_{a-1}} V$. To see surjectivity, the full group algebra spans $\operatorname{End}V$ in the representation $\rho$. Averaging $\rho(g)E_{ij}\rho(g)^{-1}$ for a matrix unit gives $\delta_{ij}I/\dim V$ by irreducibility and trace. Reading entries in a unitary basis gives orthogonality of all the coefficient functions $g\mapsto\rho(g)_{ij}$ with positive norms, so no nonzero linear functional on matrices annihilates the image.

Average a preimage of an equivariant endomorphism over $S_{a-1}$-conjugation to obtain the assertion. Repeated equivalent summands would give a noncommutative matrix algebra in this commutant.

Each irreducible of any symmetric group is self-dual, since every element is conjugate to its inverse. Indeed the dual character therefore agrees with the original, and the dimension of the intertwiner space is the character inner product by taking the trace of the averaging projection on the space of linear maps. Induct on $a$ starting with the trivial group. On restriction, an invariant nondegenerate alternating form would pair inequivalent self-dual summands trivially, by irreducibility. It would therefore be nondegenerate alternating on each summand, contradicting induction.

Finally identify $G$ with its permutation image and take $K=L^G$. Equivalently, $K$ is generated over $\mathbb Q$ by the coefficients of $\prod_{g\in G}(T-\sum_iY_i g(\alpha_i))$, since their common stabilizer is exactly $G$ by the identity factor. Galois correspondence gives $[L:K]=|G|$. Use $t_{x,y}$ when $\mu(2d)=1$ and $t_{y,x}$ otherwise. This gives (1) since reversal changes the sign and preserves both indices. This proves Proposition 1. The polynomial and fixed field specify a tower for each construction, without seeking small absolute degree.

## 3. Counting lemmas

All groups below are finite unless an infinite cyclic group is explicitly used. An involution has order exactly two. We write $J[2]=\{g\in J\mid g^2=1\}$, a set which includes the identity, and $S_J(z)=\{u\in J\mid u^2=z\}$. A square involution is an involution with a square root. We use the Sylow theorems, Cauchy's theorem, the decomposition of finite abelian groups into cyclic factors and elementary orbit counting.

### 3.1. Two large square fibers

**Lemma 5.** If $|S_J(z)|>3|J|/4$ then $J$ has exponent dividing two and $z=1$. If $z\ne1$ and $|S_J(z)|>2|J|/3$, then $J$ is a $2$-group, $|S_J(z)|=3|J|/4$ and every square lies in $\{1,z\}$.

**Proof.** Write $S=S_J(z)$. For any $g$, at least $2|S|-|J|$ elements $u$ satisfy $u,gu\in S$. Each gives $ugu^{-1}=g^{-1}$. The inverters, when nonempty, form a coset of $C_J(g)$. Above three quarters every centralizer is all of $J$ and every element is its own inverse. More generally above half every central element squares to one.

Now suppose $z\ne1$ and $|S|>2|J|/3$. Then $z$ is central since $S\subseteq C_J(z)$, so it is an involution. Each centralizer has index at most two by the inverter count. There are noncommuting $a,b\in S$. Otherwise $S$ generates an abelian group, necessarily all of $J$ by size, and its center has exponent dividing two. Each of $a,b$ has order four, with class consisting of itself and its inverse. Thus they invert one another and $(ab)^2=z$.

The two centralizers are distinct of index two, since $a$ belongs to just one of them. Their intersection $C$ has index four, with representatives $1,a,b,ab$ distinguished by their conjugations on $a,b$. Since $C$ commutes with both,

$$
 \tfrac83|C|<|S|=|S_C(z)|+3|C[2]|\le |C|+2|C[2]|.
$$

Hence $|C[2]|>5|C|/6$. The first assertion makes $C$ elementary abelian. This proves the second assertion by the four cosets. $\square$

### 3.2. Square counts modulo four

**Lemma 6.** Let $z$ be an involution of $J$ and suppose $|S_J(z)|\equiv2\pmod4$. All square involutions of $J$ are conjugate. In each Sylow $2$-subgroup $T$ there is just one involution that is a square in $T$. If $T$ has another involution, it has a characteristic cyclic subgroup $D$ of index two and order at least four, with every element outside $D$ acting on $D$ by a power congruent to $-1$ modulo four.

**Proof.** First take $T$ Sylow in $C_J(z)$, so $z\in T$. A root of $z$ has order four and the two generators of its cyclic subgroup are exactly the roots there. Each such cyclic subgroup acts on the odd-sized set of Sylow $2$-subgroups of $C_J(z)$, fixing an odd number. The fixed Sylow subgroups are precisely those containing it, since a $2$-subgroup normalizing a Sylow $2$-subgroup lies in it. Counting incidences, using Sylow conjugacy in the centralizer, gives

$$
 |S_J(z)|\equiv |S_T(z)|\pmod4.
 \tag{9}
$$

This congruence holds for every involution with $T$ chosen as above. Under the hypothesis, an odd number of the cyclic subgroups in $T$ with square subgroup $\langle z\rangle$ are normal in $T$, by conjugation on their odd-sized set.

Consider the preimage $D_0$ in $T$ of the elementary abelian group
$V=Z(T/\langle z\rangle)[2]$. Squaring a lift defines $Q$ on $V$ with values in $\langle z\rangle=\mathbb F_2$, identifying $z$ with $1$ additively. The values one correspond bijectively to the normal cyclic subgroups just counted. Indeed the two lifts then are the two generators and normality is exactly conjugation fixing the coset.

Commutators on $D_0$ lie in the central $\langle z\rangle$ and give the bilinear polar form of $Q$. Indeed, the square of a product of two lifts is the product of their squares times their commutator, and the central commutators multiply in each variable. Multiplying lifts of basis vectors shows that $Q$ is a polynomial of degree at most two, with constant term zero. It has odd weight, so $\dim V\le2$ since in larger dimension every monomial has an even number of ones.

If $T$ has a normal Klein four subgroup, there is one containing $z$. Indeed any such subgroup meets the center nontrivially by orbit counting, and if it misses $z$ use a central involution in it together with $z$. Its image of order two is central in $T/\langle z\rangle$, giving a nonzero zero of $Q$. Hence $\dim V=2$ and the polar form is nondegenerate, since a linear form on a plane has even weight. Thus $Z(D_0)=\langle z\rangle$.

Conjugation by any $t\in T$ on $D_0$ changes lifts by a linear functional on $V$, and nondegeneracy realizes each such functional by an inner conjugation in $D_0$. Therefore $T=D_0 C_T(D_0)$. If $C_T(D_0)/\langle z\rangle$ were nontrivial it would have a central involution. This would be central in $T/\langle z\rangle$ and lift into $D_0$, contradicting $D_0\cap C_T(D_0)=\langle z\rangle$. Thus $T=D_0$ has order eight. A cyclic subgroup of order four and an involution outside it generate $T$, with inversion action by noncommutativity. This gives the stated conclusion in $T$.

Otherwise take an abelian normal subgroup $D$ maximal among those containing $z$. It is self-centralizing. Indeed a nontrivial $C_T(D)/D$ would meet $Z(T/D)$ nontrivially, and a subgroup of order two in that intersection has abelian normal preimage. Also $D$ is cyclic. Otherwise $D[2]$ has dimension at least two and has a $T$-invariant plane, by taking a fixed nonzero vector and then a fixed nonzero vector modulo its line, both by parity. This gives a normal Klein four subgroup.

Write $D=\langle c\rangle$ of order $2^a$. Since $T$ contains an element of order four and $C_T(D)=D$, we have $a\ge2$. Conjugation embeds $T/D$ in the units modulo $2^a$. If its intersection with the units $1\bmod4$ were nontrivial, it would contain an involution there. For $a\ge3$ this must be $1+2^{a-1}$, by considering $(u-1)(u+1)$ with $u\equiv1\bmod4$.

A lift $b$ has $b^2=c^j$ fixed by the action, so $j$ is even. Replacing $b$ by $c^i b$ adds $(2+2^{a-1})i$ to $j$. We may thus arrange $b^2=1$. Exactly $b,bz$ are then involutions in $Db$. This coset is conjugation invariant since $T/D$ is abelian, giving a normal Klein four subgroup again.

It follows that $[T:D]\le2$. In the index-two case the outside action is $-1\bmod4$ and the fixed points on $D$ are just $1,z$. Every outside square belongs to these fixed points. Hence only $z$ is a square involution in $T$. When $|D|\ge8$, the elements of order $|D|$ generate $D$, making it characteristic. For $|D|=4$ an outside involution would give a Klein four subgroup of index two, already excluded. The cyclic case is immediate.

In all cases $z$ is characteristic in $T$. If $T$ were proper in a Sylow $2$-subgroup of $J$, its normalizer there would be larger, by counting fixed cosets modulo two under $T$. This would enlarge $T$ inside $C_J(z)$. Thus $T$ is Sylow in $J$. Any square involution has a root in some Sylow $2$-subgroup, so conjugacy proves the lemma. $\square$

**Lemma 7.** Suppose $N$ has index two in $H_0$ and $x,y\in N$ are involutions nonconjugate in $H_0$ but both squares there. Then

$$
 r_2^N(x)\equiv r_2^N(y)\pmod4.
$$

**Proof.** Both counts are even by inversion. If one is $2\bmod4$, say at $y$, the other is zero by Lemma 6. Take $s^2=x$ in $H_0\setminus N$ and a Sylow $2$-subgroup of $H_0$ containing $s$. Its intersection $T$ with $N$ is Sylow in $N$ and normalized by $s$. It contains $x$ and also a square involution different from $x$ by Lemma 6. The characteristic cyclic subgroup $D$ there cannot contain $x$, since its involution is a square. But the action of $x=s^2$ on $D$ has exponent a square of an odd unit, hence $1\bmod4$, contradicting the outside action in Lemma 6. $\square$

## 4. Reduction to a normal subgroup of order $p$

We will prove the wide restriction and recover the two small lower bounds at the same time. Throughout §§4–5 assume $P(2p;x,y)$ for an odd prime $p$ and

$$
 |G|<T_p,\qquad T_3=96,\quad T_5=320,\quad T_p=24p^2\quad(p\ge7).
 \tag{10}
$$

In every case $T_p\le24p^2$, $T_p<4p^3$ and $T_p<2p^4$. The argument at $7$ will use the second part of Lemma 5.

### 4.1. Tools for the reduction

By §2.1 there is a primitive $2p$-th root of $y$, and primitive square and $p$-th roots of both targets. In particular

$$
 2pm\mid |G|.
 \tag{11}
$$

If $m=q^a$ for a prime $q$, conjugate the two cyclic subgroups of order $m$ into a common Sylow $q$-subgroup. They are distinct and intersect in order at most $m/q$, so their set product has at least $qm$ elements.

If $q=2$ or $p$, use instead the two cyclic subgroups of order $qm$ furnished by the primitive $q$-th roots. The intersection still has order at most $m/q$, as otherwise their subgroups of order $m$ coincide. The set product now has size at least $q^3m$. These are powers of $q$ and therefore divisibility bounds on the Sylow order. Compare the coarser divisibilities in [H, Lemma 4.7]. The same argument works in any subgroup containing the required roots and targets.

For an odd prime $q$ prime to $|z|$, put $W_q(s)=\{a\in C_G(s)\mid a^q=1\}$. We use the coprime case of [H, Lemma 4.3],

$$
 r_q(z)=|W_q(z)|,\qquad r_{2q}(z)=\sum_{s^2=z}|W_q(s)|.
 \tag{12}
$$

Indeed the part of a $q$-th root of order prime to $q$ is the unique $q$-th root in $\langle z\rangle$, by separating the two commuting parts inside the cyclic group of the root. Its other part can be any element of $W_q(z)$. Apply the same formula to the possible $s=g^q$ for $g^{2q}=z$, since $|s|$ divides $2|z|$.

We record the splitting argument we need. For an abelian normal subgroup $P$ of order coprime to its index, write it additively and let $H=G/P$ act on it by conjugation. A section $s$ with $s(1)=1$ has $s(h)s(k)=c(h,k)s(hk)$, where

$$
 c(h,k)+c(hk,t)=h c(k,t)+c(h,kt).
$$

Average over $t$, using invertibility of multiplication by $|H|$ on $P$. For $b(h)$ the mean of $c(h,t)$ this gives $c(h,k)=b(h)+h b(k)-b(hk)$. Changing the section by $-b(h)$ gives a complement, also denoted by $H$. Two multiplicative sections differ by $d(hk)=d(h)+h d(k)$, and averaging over $k$ gives $d(h)=a-ha$ for the mean $a$ of $d$. This is conjugation by $a$.

Applied over the projection of a cyclic subgroup of order coprime to $|P|$, the argument moves its generator into the chosen complement. We may conjugate the two targets independently throughout, since all their counts and the nonconjugacy of their cyclic subgroups are preserved.

### 4.2. When $p$ divides the target order

**The $p^2$ exception.** One cannot deduce $p^2\parallel |G|$ from $m=pk$, $k\ge2$, (11) and $|G|<4p^3$ alone. The numerical possibilities $p=7,m=49,|G|=686$ and $p=11,m=121,|G|=2662$ lie even below $16p(p+1)$ and $24p^2$ respectively. If $p^2\mid m$, (11) and $|G|<4p^3$ force $m=p^2$ and $|G|=2p^3$. The primitive $2p$-th root then generates all of $G$. A cyclic group cannot have the two required distinct subgroups of order $m$. This excludes the exception in both ranges.

If $m=p$, the product bound gives $p^4\mid |G|$ and evenness gives $|G|\ge2p^4$, impossible. Thus for the remaining multiples $m=pk$ we have $k\ge2$ and $p\nmid k$. Now $p^3\mid |G|$ would imply $2kp^3\mid |G|$, impossible. Hence $p^2\parallel |G|$.

The cyclic subgroup of order $2kp^2$ from (11) normalizes its cyclic Sylow subgroup $P$ of order $p^2$. The Sylow count is at most $|G|/(2kp^2)<p+1$ by (10), so $P$ is normal. Every root of either target centralizes the unique order-$p$ subgroup of $P$, generated by a power of its target. The kernel of restriction of $\operatorname{Aut}(C_{p^2})$ to that subgroup has order $p$, whereas the conjugation image factors through $G/P$. Hence all these roots centralize $P$.

In $C_G(P)=P\times J$ by §4.1, the $P$-component of either target has order $p$, with one square root and $p$ roots at exponent $2p$. On the group $J$ of order prime to $p$, raising to $p$ is bijective. Thus $r_{2p}(z)=p r_2(z)$ for each target, a contradiction. We have proved $p\nmid m$.

### 4.3. When $p^2$ divides the group order

Suppose $|G|=vp^2$. Then $2m\mid v<24$ and $p\nmid v$, since otherwise $|G|\ge 2mp^3\ge4p^3$. The only possibilities before imposing the smaller cutoffs are

$$
 (m,v)=(2,16),\ (3,18),\ (6,12),\ (10,20).
$$

Indeed $2\le m\le11$, a power of two requires $8m\mid v$, an odd prime power $q^a$ requires $2qm\mid v$, and the remaining $m$ are $6,10$. For the latter two, every square root $s$ of $y$ has order $2m=v$. Any $a\in W_p(s)$ centralizes both $s$ and a Sylow $p$-subgroup containing $a$, since groups of order $p^2$ are abelian. These subgroups generate $G$ by the size of their set product. Hence $W_p(s)$ is exactly the central $p$-torsion. For every square root at $x$ the corresponding set contains that torsion, contradicting (12) and equal square counts.

The cases $v=16,18$ require $p\ge7$ by (10). Suppose first that the Sylow subgroup $P$ of order $p^2$ is normal. Write $G=P\rtimes H$ and arrange $x,y\in H$ as above. Let $a_z=r_2^H(z)>0$. For $h^j=z$ in $H$, the number of lifts powering to $z$ is the kernel size of $1+h+\cdots+h^{j-1}$ on $P$, by multiplication in the semidirect product. Each size is a power of $p$, hence the equal square counts imply

$$
 a_y\equiv a_x\pmod{p-1}.
$$

We show they differ. If $P$ is elementary abelian, for $h^{2p}=z$ the kernel is exactly $C_P(z)$. Multiplying the sum by $h-1$ proves containment. On the fixed space of $z$ we have $h^2=1$ since $h$ has order prime to $p$, so the sum vanishes there. The map $h\mapsto h^p$ permutes $H$ and bijects projected $2p$-th roots with square roots. Consequently $r_{2p}(z)=a_z|C_P(z)|=a_z r_p(z)$ by (12), proving the claim.

If $P$ is cyclic, the primitive $p$-th roots imply that both targets centralize its order-$p$ subgroup, hence $P$. For $h^{2p}=z$, the action of $h$ has order dividing two since $p\nmid |H|$. It is trivial or inversion, unchanged on passing to $h^p$. The corresponding numbers of lifts are $1,p^2$ at exponent two and $p,p^2$ at exponent $2p$. Equal $a_z$ and equal square counts would thus give equal numbers of each type and equal last counts.

At $v=18$ each $a_z$ is between one and six, by counting at most one root in each coset of $\langle z\rangle$ in $C_H(z)$ for $m=3$. At $v=16$ the counts are positive multiples of four by Lemma 6, since the two square involutions are nonconjugate. Their sum is at most $15$, so the difference has absolute value at most four. Neither case allows a nonzero multiple of $p-1$.

If $P$ is nonnormal, the number $l>1$ of Sylow subgroups divides $v$ and is $1\bmod p$. This leaves $(p,v,l)=(7,16,8)$ or $(17,18,18)$. In both, the normalizers have orders $2p^2,p^2$ respectively, admitting no element of order $2m$ (four or six). If an element $a$ of order $p$ commutes with $s$ of order $2m$, it cannot lie in a unique Sylow subgroup, as $s$ would normalize it. The number containing $a$ is $1\bmod p$ by its action on the Sylow set, hence all $p+1$ contain it.

Such a pair exists by taking powers of the primitive $2p$-th root of $y$. The common intersection $D$ has order $p$ and is the intersection of any two distinct Sylow subgroups. All centralize $D$ by abelianness.

At $17$ their union has size $p+18(p^2-p)>|G|/2$, so $D$ is central.

At $7$, if $D$ is not central, $C_G(D)$ has index two since the action order divides both $6$ and $16\cdot49$. Its quotient by $D$ has order $56$ and eight distinct Sylow $7$-subgroups. Their $48$ nonidentity elements leave just eight elements for a Sylow $2$-subgroup, making it unique and normal. An order-seven subgroup acts nontrivially on it, as trivial action gives a direct product with just one Sylow $7$-subgroup. The action is therefore transitive on the seven nonidentity elements, which are all involutions since one is. But the element $s$ above centralizes $D=\langle a\rangle$ and retains order four in the quotient. This contradiction proves centrality in both cases.

Consequently $W_p(s)=D$ for every primitive square root of either target. At $m=3$ there is also just one nonprimitive square root of each, generating the same cyclic subgroup as its target, so its weight in (12) is $r_p(z)$. At $m=2$ all roots are primitive. In either case equality at $2,p$ gives equality at $2p$, a contradiction.

### 4.4. The Sylow subgroup of order $p$

Now $p\parallel |G|$. By (12), $r_p(z)=1+(p-1)l$ where $l$ is the number of Sylow $p$-subgroups centralized by $z$. This number is the same for both targets and positive by the primitive roots. Arrange by conjugation that $x,y$ both centralize one specified $P$ of order $p$. Write $C_G(P)=P\times J$ by §4.1. The targets belong to $J$ because $p\nmid m$.

Set $a_z=r_2^J(z)$. As in [C, (4.2) and the following display],

$$
 r_2^G(z)\equiv a_z\pmod p,\qquad
 r_{2p}^G(z)=r_2^G(z)+(p-1)l a_z.
 \tag{13}
$$

For the congruence let $P$ conjugate the square roots. The fixed roots in $P\times J$ have trivial $P$-component. For the equality sum (12) first over the nonidentity $p$-elements. Each lies in a unique Sylow subgroup, one of the $l$ in $C_G(z)$. These groups are conjugate there, so each centralizes exactly $a_z$ square roots of $z$. In particular $a_y-a_x$ is a positive multiple of $p$.

If $P$ is nonnormal then $|J|\le |G|/(p(p+1))$. For odd $m$, there is at least one square root of $x$ inside $\langle x\rangle$, and at most one per coset of $\langle y\rangle$ in $C_J(y)$. Thus $|J|\ge m a_y\ge3(p+1)$, impossible under (10). For even $m$, translation by $z^{m/2}$ pairs roots of $z$, so $a_y\ge2p$. At $3,5$ we have respectively $|J|<8,\,32/3$, contradicting $a_y\le3|J|/4$. For $p\ge11$ we have $|J|<24$ and $2p>18$. **At $p=7$** the wide cutoff gives $|J|<21$. Then $a_y\ge14>2|J|/3$. Lemma 5 forces $J$ to be a $2$-group, hence $|J|\le16$ and $a_y\le12$. This deals separately with the small prime in the wider range.

Thus $G=P\rtimes H$ with $P=C_p$. Let $N=C_H(P)$ and let $H_0$ be the inverse image of $\{1,-1\}$ in $H$ for the action on $P$. Then $C_G(P)=P\times N$, so $x,y\in N$ and we may take $J=N$. Every square root in $H$ of either target belongs to $H_0$. Write

$$
 A_z=|S_N(z)|,\qquad B_z=|S_{H_0}(z)\setminus N|.
$$

A projected square root acts on $P$ by $1$ or $-1$, so it has respectively one or $p$ lifts. Together with (13) for $l=1$ this gives, as in [H, Proposition 4.12],

$$
 \begin{aligned}
 r_2^G(z)&=A_z+pB_z,& r_{2p}^G(z)&=p(A_z+B_z),\\
 \Delta&=A_y-A_x=p(B_x-B_y)>0.
 \end{aligned}
 \tag{14}
$$

In particular $B_x>0$, so $H_0$ contains an element inverting $P$ and $[H_0:N]=2$. Both targets are squares in $H_0$ by projection from $G$, and

$$
 n=|N|\le |G|/(2p)<12p,\qquad p\nmid n.
 \tag{15}
$$

Here $n<16$ at $3$ and $n<32$ at $5$.

## 5. The targets must be involutions

Write $C=C_N(y)$ and $j=[N:C]$. All square roots of $y$ in $N$ lie in $C$. We use (14)–(15) throughout.

### 5.1. Odd $m$

Here $A_z=|C_N(z)[2]|$ by removing the unique square root in $\langle z\rangle$. This number is one or even by inversion pairing. At most one root occurs per coset of $\langle y\rangle$ in $C$, so

$$
 jm A_y\le n<12p.
$$

We have $A_y>1$ even. If $A_x$ is even, $A_y\ge2p+2$, so $jm<6$. Hence $m=3$ or $5$, $j=1$ and $\Delta=2p$ since $A_y<4p$. Conjugation by $x$ on $N[2]$ has $A_x$ fixed points and remaining orbits of length $m$, a prime. This gives $m\mid 2p$ despite $m>1$ odd and $p\nmid m$.

Now $A_x=1$ and $A_y=1+p$ or $1+3p$, since the difference is odd and $A_y<4p$. The quotient $C/\langle y\rangle$ has exactly $A_y$ elements squaring to one. Each such coset has a unique self-inverse lift by bijectivity of squaring on the odd central subgroup. If $A_y=1+3p$, then $jm<4$, forcing $j=1$ and $m=3$. More than three quarters in this quotient square to one, contradicting Lemma 5 since $x$ has nontrivial odd-order image.

If $A_y=1+p$, then $jm<12$. Thus $m$ is an odd prime power. If $j\le2$ then $x\in C$ by odd order, and the $p$ involutions of $C$ have no fixed point under conjugation by $x$ since $A_x=1$. Every orbit length is divisible by the prime under $m$, impossible. Otherwise $j=m=3$. Again $C/\langle y\rangle$ has more than three quarters squaring to one, so is a $2$-group. Thus $3\parallel |C|$ and $9\parallel n$. A Sylow $3$-subgroup of $N$ containing $y$ is abelian of order nine and lies in $C$, impossible.

### 5.2. Even $m$ divisible by four

For any even $m$, $A_z$ is even and $\Delta\ge2p$. Each occupied coset of $\langle y\rangle$ in $C$ contains two roots and the identity coset contains none. Hence

$$
 jm(1+A_y/2)\le n<12p.
 \tag{16}
$$

If $4\mid m$, the images of the roots in $C/\langle y\rangle$ form a product-free set. Indeed if the product of two of these involutions belongs to the set, it has order two and the factors commute in the quotient. For lifts $a,b$ with $a^2=b^2=y$, their commutator lies in the central cyclic subgroup and has square one since $a^2$ is central. It lies in $\langle y^{m/2}\rangle\subseteq\langle y^2\rangle$. Thus the entire coset of $ab$ squares into $\langle y^2\rangle$, a contradiction. Translation by a member gives a disjoint set of the same size, so $jm A_y\le n$. This forces $m=4,j=1$, $A_y<3p$ and $\Delta=2p$.

If $x^2\ne y^2$, multiplication by the four-group $\langle x^2,y^2\rangle$ acts freely on $S_N(x)$, since $y$ is central in $N$. Thus $4\mid A_x$ and $A_y\equiv2\bmod4$. In $N/\langle y^2\rangle$ the central involution $\bar y$ has exactly $A_y$ roots, by pooling the fibers of $y,y^{-1}$ of equal size and dividing by two. By Lemma 6 it is the only square involution there. But $\bar x^2$ is a different square involution, since $x^2\ne y^2$ and $x^2$ cannot equal $y^{\pm1}$.

If $x^2=y^2$, the common subgroup of order two is normal in $H_0$, since it is central in $N$ and fixed by an outside root of $x$ from (14). On dividing by it, the images of $x,y$ are involutions with counts $A_x,A_y$ in the quotient of $N$, again by pooling inverses. Thus they are nonconjugate even in the quotient of $H_0$, which normalizes that of $N$. Both are squares there. Lemma 7 contradicts $\Delta=2p$.

### 5.3. Orders twice an odd number

Suppose $m=2r>2$ with $r$ odd. By (16), $jm<12$, so $r=3,5$, $j=1$, $A_y<4p$ and $\Delta=2p$. Put $z=y^r$, $U=\langle y^2\rangle$. In $N/\langle y\rangle$ the identity and the root images give at least $1+A_y/2\ge p+1$ elements squaring to one, a strict majority since $n/m<2p$. Its center has exponent dividing two by the translate argument in Lemma 5. Hence $U$ consists precisely of the central elements of odd order in $N$. It is characteristic in $N$ and normal in $H_0$.

If $x^r\ne z$, translation by $\langle x^r,z\rangle$ gives $4\mid A_x$. In $N/U$ the central involution $yU$ has $A_y\equiv2\bmod4$ roots, since each solution coset can be corrected uniquely by an element of the odd central $U$. Thus by Lemma 6 it is the only square involution in $N/U$. The involution $x^rU$ is distinct since $x^r z$ is a nonidentity involution. It has no roots there, but is a square in $H_0/U$ by powering a root of $x$. The unequal counts ensure nonconjugacy as before. Lemma 7 gives a contradiction.

If $x^r=z$, removing the square root of the odd component in $\langle y^2\rangle$ identifies $S_N(y)$ with $S_N(z)$. Removing the corresponding root in $\langle x^2\rangle$ identifies $S_N(x)$ with the roots of $z$ commuting with $x^2$. Indeed any root commutes with its target and hence with both components, and the reverse operation multiplies by the removed root. Conjugation by $x^2$ on $S_N(z)$ therefore has exactly $A_x$ fixed points and all other orbits have length $r$. This gives $r\mid2p$, impossible.

### 5.4. The resulting counts

We have proved $m=2$. Applying the product bound of §4.1 to the two cyclic subgroups generated by square roots in $H_0$ gives $16\mid |H_0|$, so $8\mid n$. By Lemma 7 and (14), $4p\mid\Delta$. At $3$ we have $n<16$, at $5$ we have $n\le24$ by divisibility. Both contradict $4p\le A_y\le3n/4$. This proves the lower bounds $96,320$.

Henceforth $p\ge7$. Since $A_y\ge4p>n/3$, a proper $C$ would have index two. It would be normal, hence contain the disjoint square fibers of both conjugates of $y$, impossible since $2A_y>n/2$. Thus $y\in Z(N)$. The bound $A_y\le3n/4<9p$ leaves $\Delta=4p,8p$. If $\Delta=8p$ then $A_y>2n/3$. By Lemma 5, $A_x=0$ and $\Delta=3n/4$, impossible since $3\nmid 8p$. Hence

$$
 \Delta=4p,\qquad B_x-B_y=4.
$$

The same lemma excludes $n<6p$, since it would give $4p=3n/4$. Equality $n=6p$ is impossible by $p\nmid n$. Therefore $6p<n<12p$. It follows already that **$H=H_0$**, since a larger $H$ would have order at least $4n>24p$. Establishing this before excluding odd divisors will let us use exact equality at odd exponents.

## 6. The wider gap

### 6.1. Smaller odd primes

Suppose an odd prime $q<p$ divides $n$. For $z=x,y$ every $q$-th root in $G$ has positive sign, hence belongs to $P\times N$ and has trivial $P$-component. Conjugation by $P$ on the $2q$-th roots fixes precisely those in $N$, again because $p\nmid2q$. Since both $q,2q$ are squarefree and smaller than $2p$,

$$
 r_q^N(x)=r_q^N(y),\qquad
 r_{2q}^N(x)\equiv r_{2q}^N(y)\pmod p.
 \tag{17}
$$

As $y$ is central, (12) and the equality in (17) show that **$x$ centralizes every element of order $q$ in $N$**.

For subgroups $Q\le N$ of order $q$ let $d_z(Q)$ count the square roots of $z$ in $C_N(Q)$. All $d_z(Q)$ are even by inversion of elements of order four. Grouping nonidentity $q$-elements by their cyclic subgroups in (12) gives

$$
 r_{2q}^N(z)=A_z+(q-1)\sum_{|Q|=q}d_z(Q).
 \tag{18}
$$

Each left side is divisible by $q$. Indeed work inside $K=C_N(z)$, which contains every root and has order divisible by $q$ by (17) and Cauchy's theorem. In (12) group the square roots $s$ into $K$-classes. Either a class size is divisible by $q$ or $q\mid |C_K(s)|$. In the latter case cyclically rotate $q$-tuples in $C_K(s)$ with product one. Their total number $|C_K(s)|^{q-1}$ is divisible by $q$, so the same holds for the fixed tuples, which count precisely the elements killed by $q$-th powering there. This is the weight of $s$ in (12).

Let $D_q=r_{2q}^N(y)-r_{2q}^N(x)$. From (18) it is congruent to $4p$ modulo $2(q-1)$, hence is divisible by four. Thus $4pq\mid D_q$, while $|D_q|\le n<12p$. We obtain $D_q=0$, so $2(q-1)\mid4p$. As $q<p$ is odd this forces $q=3$. Also $A_x>0$ since the common mixed count is at least $A_y>0$ and cubing a sixth root gives a square root.

We now show that $D_3\equiv4p\bmod8$, the required contradiction. Each $d_x(Q)$ is a multiple of four by free multiplication by $\langle x,y\rangle$, since $y$ is central and both targets centralize $Q$. For $y$ we need only the sum of the $d_y(Q)$ to be divisible by four.

Choose a Sylow $2$-subgroup $T$ of $N$ containing a square root of $x$. It contains a square root of $y$ as well by centrality and Sylow conjugacy. Conjugation by $T$ permutes the subgroups $Q$ of order three. The $d_y(Q)$ are even and constant on each orbit, so only fixed $Q$ matter modulo four.

For a fixed $Q$ put $S=C_T(Q)$. Then $[T:S]\le2$ because $|\operatorname{Aut}(Q)|=2$. Both $x,y$ lie in $S$ since squares in $T$ act trivially on $Q$. Moreover $T$ is Sylow in the normalizer of $Q$ and $C_N(Q)$ is normal there, so $S$ is Sylow in $C_N(Q)$. Here we use that intersecting a Sylow subgroup with a normal subgroup gives a Sylow subgroup of the latter, by conjugating a Sylow subgroup of the latter into the former.

The count $r_2^S(x)$ is divisible by four by the same free action. At index two, Lemma 7 applied in $S\le T$ gives $4\mid r_2^S(y)$. If $S=T$, Lemma 6 gives this divisibility since $x,y$ are nonconjugate squares in $T$. As $y$ is central, (9) in $C_N(Q)$ gives $d_y(Q)\equiv r_2^S(y)\pmod4$. This proves the sum assertion. Equation (18) now contradicts $D_3=0$.

### 6.2. Larger odd primes

If $q>p$ is a prime divisor of $n$, the bounds $8\mid n$ and $n<12p$ imply $n=8q$ and $p<q<3p/2$. The Sylow $q$-subgroup is normal since $q>8$. Conjugate the targets separately within $N$ into a Sylow $2$-subgroup of order eight, which is a complement. A projected square root acting on $C_q$ by a scalar $\lambda$ has one lift if $1+\lambda\ne0$ and $q$ lifts otherwise. Thus

$$
 A_z=a_z+q b_z
$$

where $a_z,b_z$ count these two kinds of projected roots. We have $|a_y-a_x|\le6$ by Lemma 5 in the complement and $b_y-b_x$ even by inversion pairing. If this coefficient is at most two then $\Delta\le 2q+6<4p$. If it is at least four then $\Delta\ge4q-6>4p$ since $q\ge p+2$. Both are impossible. Since $p\nmid n$, $N$ and hence $H$ are $2$-groups. This proves the strict-range assertion of Theorem 3. The interval $(6p,12p)$ contains exactly one power of two because its endpoints differ by a factor two and neither is a power of two.

### 6.3. The order $24p^2$

We give a separate argument at equality, using only §2.1 and (11). Suppose $p\ge7$ and $|G|=24p^2$. Then $m\mid12p$. By conjugating the targets independently we can align the odd parts of their cyclic subgroups. Indeed the odd order in question is one of $1,3,p,3p$. For order three use Sylow conjugacy. If $p\mid m$, the primitive $2p$-th root supplies a cyclic Sylow $p$-subgroup of order $p^2$, so the order-$p$ subgroups are conjugate.

In the case $3p$, that root has order at least $6p^2$ and normalizes its Sylow $p$-subgroup. Thus the Sylow count is at most four, hence one. The subgroup of order $p$ is then unique, so aligning the subgroups of order three aligns the entire odd parts.

Write $U$ for the common odd part. If $m$ is odd this already contradicts nonconjugacy. Otherwise let $2^a\parallel m$, $a\ge1$. Square roots of the two targets centralize $U$ and their $2$-parts have order $2^{a+1}$. Conjugate those parts into the same Sylow $2$-subgroup of $C_G(U)$. The two cyclic groups so obtained intersect in size at most $2^{a-1}$, since coincidence of the order-$2^a$ subgroups would, on adjoining $U$, give conjugate target subgroups. Their product has size at least $2^{a+3}\ge16$, whereas $8\parallel |G|$. This proves the last assertion of Theorem 3.

## 7. The strict gap from a majority of square roots

Suppose $p\ge7$ and $|G|<16p(p+1)$. Since $16p(p+1)<24p^2$, Theorem 3 gives a $2$-group $N$ of order $n<8(p+1)$ divisible by eight. As $p\nmid n$, we have

$$
 n\le8(p-1),\qquad A_y-A_x=4p>n/2.
 \tag{19}
$$

We analyze (19) using cosets of an abelian normal subgroup. The distinction between a large fiber and a large **difference** of fibers is important here.

### 7.1. The coset count

Choose an abelian normal subgroup $D$ of $N$ maximal subject to containing $y$. It is self-centralizing by the centralizer argument in Lemma 6. Write $D$ additively, $d=|D|$, $F=N/D\le\operatorname{Aut}(D)$ via conjugation, $k=|F|$. If a coset has representative $u$ squaring to $y$ and acting by $\alpha$, the squares of $au$ for $a\in D$ are

$$
 y+(1+\alpha)a.
$$

Thus the fraction of roots of $y$ in that coset is $1/|(1+\alpha)D|$. It is zero if no representative works. Since $A_y>n/2$, some coset contributes more than half, hence all, and must act by $-1$. There is just one such coset by faithfulness. The group $D$ cannot have exponent two, as the full coset would then be $D$ itself, where all squares would be trivial. Thus $-1\ne1$ on $D$.

Every other coset contributes at most half, and none is empty of roots since one empty coset would offset the full coset. In particular $y\in 2D$, and $F$ has exponent two since every coset has a representative squaring into $D$. Put $s=|2D|\ge2$. The exact excess is

$$
 \frac{A_y-n/2}{d}
 =\frac1s-\sum_{\alpha\in F\setminus\{1,-1\}}
 \left(\frac12-\frac1{|(1+\alpha)D|}\right)>0.
 \tag{20}
$$

In a given coset all nonempty square fibers have the same size, including a fiber at $x$ if present.

### 7.2. Excluding $k\ge4$

Assume $k\ge4$. The terms subtracted in (20) are zero or at least $1/4$.

**Case $s\ge4$.** There can be no positive term. For each $\alpha\ne\pm1$, the images of $1+\alpha$ and $1-\alpha$ have order two and their sum contains $2D$. Therefore $s=4$, the two images are distinct lines spanning $2D$, and $2D$ is elementary abelian. Both maps vanish on $D[2]$, since they agree there and their images meet trivially. Hence there is a unique linear map $R_\alpha$ on $2D$ given by

$$
 (1-\alpha)a=R_\alpha(2a).
$$

The same formula gives $R_1=0$, $R_{-1}=I$. This is an injective additive representation of $F$, since every $1-\alpha$ vanishes on $2D\subseteq D[2]$ and thus $R_{\alpha\beta}=R_\alpha+R_\beta$. For $\alpha\ne\pm1$ both $R_\alpha$ and $I+R_\alpha$ have rank one. Expanding $\det(I+R_\alpha)$ in dimension two gives $\operatorname{tr}R_\alpha=1$ over $\mathbb F_2$. On the additive image $R(F)$ the trace therefore has kernel $\{0,I\}$. The trace has image of order two since $k>2$. Hence $k=4$. The excess $A_y-n/2$ is $d/4$, the smallest nonempty fiber size in a single coset.

**Case $s=2$.** With no positive term the excess is $d/2$, again the smallest nonempty fiber size. Otherwise exactly one term is positive. Pair its $\alpha$ with $-\alpha$. The two maps $1\pm\alpha$ sum to the doubling map, of image size two, and the smaller image has size two. The larger one therefore has size four. The excess is $d/4$, also the smallest nonempty fiber size.

In this last situation $k=4$ as well. In detail, $2D=\langle y\rangle$ and $D$ has exponent four. Every $1\pm\alpha$ takes values in $D[2]$ and kills $2D$, because $\alpha$ fixes $2D$ pointwise. Regard these maps as maps $D/2D\to D[2]$ over $\mathbb F_2$. The doubling map has image $2D$ and kernel $D[2]/2D$. When both maps have rank one they have either the same image or the same kernel, since otherwise their sum would have rank two. The shared image or kernel is then that of doubling. In either case $\alpha$ acts trivially on $D[2]/2D$. This holds also for $\pm1$.

For the exceptional pair the rank-one map has both image and kernel different from those of doubling, since its sum with doubling has rank two. It is therefore nonzero on $D[2]/2D$ even after reducing its values modulo $2D$. Exactly the two elements of this pair act nontrivially on $D[2]/2D$. The kernel of the action has size $k-2\le k/2$, proving $k=4$.

In every case just considered a positive $A_x$ would be at least the excess, contradicting (19). Thus $A_x=0$ and $4p=A_y$. For excess $d/4$ we have $4p=(2k+1)d/4$ with $k=4$, impossible since the odd part would be nine.

For excess $d/2$ we get $4p=(k+1)d/2$, forcing $d=8$ and $p=k+1$. Here $s=2$ and $D\cong C_4\times C_2$. Its automorphism group has order eight and is nonabelian. Indeed the long generator $a$ has four possible images of order four, and the short generator $b$ two possible involutions outside the generated cyclic subgroup. The automorphisms $a\mapsto a+b$ and $b\mapsto b+2a$, each fixing the other generator, do not commute. Thus the elementary abelian $F$ has order at most four, contradicting $p\ge7$.

### 7.3. The abelian subgroup of index two

It follows that $k=2$. All elements outside $D$ invert $D$ and square to $y$. Both involutions $x,y$ belong to $D$. In $D$ the fiber of $y$ has size $t=|D[2]|$, and that of $x$ is empty or has the same size. The latter would give difference exactly $n/2$. Thus

$$
 A_x=0,\qquad 4p=d+t,\qquad t\ge4,\qquad t\mid d.
$$

Since $t$ is a power of two it must equal four. Hence $d=4(p-1)$, $n=8(p-1)$ and $|G|=16p(p-1)$, with $p-1$ a power of two.

This also gives the kernel structure in the strict gap. Indeed $D$ has two cyclic factors by $t=4$, and one has order two since otherwise every involution would be a square. Thus $D\cong C_{2(p-1)}\times C_2$ and $y$ is the involution of the long factor. We can take $x$ as generator of the short factor. A generator of the long factor together with any outsider generates $Q_{4(p-1)}$ in the presentation of §8.1, since the outsider inverts it and squares to $y$. The resulting subgroup meets $D$ exactly in the long factor and centralizes $x$, so $N\cong Q_{4(p-1)}\times C_2$.

At $|G|=16p(p+1)$, Theorem 3 applies directly. It gives $n=8(p+1)$ a power of two. This proves both necessities of Theorem 2, including the endpoint independently of (19).

## 8. Explicit groups at the two ends

We use the following observation twice. Suppose a group $G_0$ of order $16p(p\pm1)$ has distinct central involutions $x,y$ with equal square counts and $r_{2p}(x)<r_{2p}(y)$. Let $R=R_\pm$. Take

$$
 G=G_0\times C_R,\qquad (x,c),\ (y,c)
$$

with $c$ a generator, allowing $R=1$. The target orders are both $2R$. A power whose exponent meets $R$ in a common prime cannot give $c$, while for exponents coprime to $R$ the cyclic component has exactly one solution. For odd exponents multiplication by $xy$ interchanges the fibers in $G_0$. For squarefree even $j<2p$ prime to $R$, the integer $j/2$ is odd, smaller than $p$ and coprime to $|G_0|$. Raising to it permutes $G_0$, giving the square counts. Also $2p$ is prime to $R$, so the strict inequality survives. This proves $P(2p)$ for the augmented pair.

### 8.1. The $p-1$ construction of Hayani

For $h\ge2$ let $Q_{4h}$ have a cyclic subgroup $\langle a\rangle$ of order $2h$ and a second coset represented by $u$ with $u^2=a^h=-1$ and $uau^{-1}=a^{-1}$. This group exists by taking the semidirect product of $\langle a\rangle$ with an infinite cyclic group acting by inversion and imposing $u^2=a^h$. The relation kills a central infinite cyclic subgroup meeting $\langle a\rangle$ trivially and leaves exactly two cosets.

As in [H, Proposition 3.11 and Corollary 3.12] take

$$
 G_0=Q_{4p}\times Q_{4(p-1)},\qquad x=(-1,1),\qquad y=(1,-1).
$$

In $Q_{4h}$ there are two square roots of $1$. All $2h$ elements of the outside coset square to $-1$. Inside, the equation $2i\equiv h\bmod 2h$ gives two more roots if $h$ is even and none if $h$ is odd. At exponent $2p$ the first factor gives $2p$ roots of either target component, by taking $p$-th powers of squares, while the second retains its square counts by coprimality. Consequently

$$
 (r_2(x),r_2(y))=(4p,4p),\qquad
 (r_{2p}(x),r_{2p}(y))=(4p,4p^2).
$$

The observation above gives the first upper bound of (4), with no extra factor when $p-1$ is a power of two.

### 8.2. A presentation for the $p+1$ construction

Put $M=2(p+1)$ and take $w,a,u,v$ of orders $p,M,4,2$, respectively. Define

$$
 G_0=\big(\langle w\rangle\times(\langle a\rangle\rtimes\langle u\rangle)\big)
        \rtimes\langle v\rangle
$$

where $u$ inverts $a$, and $v$ fixes $a$ and inverts $u,w$. The last action is well defined since $u^{-1}$ also inverts $a$. The order is $16p(p+1)$. The targets $x=a^{M/2}$ and $y=u^2$ are distinct central involutions. The square of $w^k a^i u^j v^e$ is given by

| $e$ | $j$ even | $j$ odd |
|---:|---|---|
| $0$ | $w^{2k}a^{2i}$ | $w^{2k}y$ |
| $1$ | $a^{2i}$ | $1$ |

In particular the $a$-exponent is $(1+(-1)^j)i$ and the $u$-exponent is $(1+(-1)^e)j$. Since $4\mid M$ there are two choices of $i$ solving $a^{2i}=x$. In the first row $k=0$ is necessary at exponent two, and taking $p$-th powers of the squares frees $k$ without changing the tests on $a,u$. Thus

$$
 (r_2(x),r_2(y))=(4+4p,4(p+1)),\qquad
 (r_{2p}(x),r_{2p}(y))=(8p,4p(p+1)).
$$

Applying the observation with $R_+$ proves the other upper bound. The extra factor controls the smaller mixed exponents. For example, if an odd prime $q\mid p+1$, the same square table in $G_0$ gives $4q(p+1)$ and $4(p+1)$ at $2q<2p$, since the number of admissible $i$ for $x$ is now $2q$.

When $p+1$ is a power of two this is precisely the $e=0$ case of [C, Proposition 4.1] up to presentation. In Chen's notation the complement is the subgroup of $D_8\times D_{2M}$ consisting of $(a_C^i b_C^j,r^k s^l)$ with $i\equiv l\bmod2$, using rotations $a_C,r$ of orders $4,M$ and reflections $b_C,s$. Map $a,u,v$ to $(1,r),(a_C,s),(b_C,1)$. They satisfy the stated relations and generate the subgroup by the parity condition. Its order is $8M$, the sign on $w$ is $(-1)^j$ in these coordinates and the two targets are Chen's. The presentation above also works for $M$ with odd divisors, using the cyclic factor just described.

This proves both converses of Theorem 2. Section 2 gives explicit fields from both families.

## 9. Two complements of order 256

We construct witnesses of order $256p$ for $p=11,13$. We first check exactly what the wider theorem permits. At these primes neither neighbor is a power of two. The full interval in Theorem 3 gives

| $p$ | $6p<n<12p$ | Only power of two $n$ | $2pn$ | Strict cutoff $24p^2$ |
|---:|---:|---:|---:|---:|
| 11 | $66<n<132$ | 128 | 2816 | 2904 |
| 13 | $78<n<156$ | 128 | 3328 | 4056 |

In each row the candidate itself lies below the cutoff. Hence all smaller orders are excluded. Attainment requires a construction in each row.

### 9.1. Extension and count formulas

In each construction $N$ has order $128$ and $x,y$ are distinct involutions. We give an automorphism $\alpha$ of $N$ with $\alpha(x)=x$ and $\alpha^2=\operatorname{Inn}(x)$, using $\operatorname{Inn}(x)(u)=xux^{-1}$. Adjoin $t$ with $tut^{-1}=\alpha(u)$ and $t^2=x$ to obtain $H$. In $N\rtimes_\alpha\mathbb Z$ the element $x^{-1}t^2$ is central by the two conditions, and its cyclic subgroup misses $N$ by projection to $\mathbb Z$. Quotienting by it therefore gives exactly the two cosets $N,Nt$. In particular

$$
 (ut)^2=u\alpha(u)x,\qquad
 B_x=\#\{u\in N\mid u\alpha(u)=1\},\qquad
 B_y=\#\{u\in N\mid u\alpha(u)=yx\}.
 \tag{21}
$$

Let $G=C_p\rtimes H$ with $N$ acting trivially and $t$ by inversion. For $z=x,y$,

$$
 r_2^G(z)=A_z+pB_z,\qquad r_p^G(z)=p,\qquad
 r_{2p}^G(z)=p(A_z+B_z).
 \tag{22}
$$

Indeed $p$-th powering permutes the $2$-group $H$ and fixes $z$. The only projection of a $p$-th root is $z$, with all $p$ lifts working. A projected $2p$-th root squares to $z$, and every lift has square in $C_p\times N$ with projection $z$, hence works. The square count follows from the two signs. For any squarefree $j<2p$, removing prime factors other than $2,p$ leaves $1,2$ or $p$ and preserves the counts by bijective powering. Thus for both constructions it suffices to prove

$$
 (A_x,A_y,B_x,B_y)=(0,4p,4,0).
 \tag{23}
$$

### 9.2. The group for $p=11$

First form $R$ of order $16$ with generators $r,a$ satisfying

$$
 |r|=8,\qquad ara^{-1}=r^3,\qquad a^2=r^4.
$$

This is the index-two construction of §9.1 on $C_8$, since the action squares to the identity and fixes $r^4$. Take another copy with generators $s,b$. In the direct product identify $r^4=s^4=y$ by dividing by $\langle(r^4,s^4)\rangle$. On these $128$ elements, write

$$
 u=r^i s^j a^k b^l,\qquad i,j\bmod8,\quad (i+4,j+4)\sim(i,j),\qquad k,l\in\{0,1\}.
$$

Change the multiplication of $u$ by $u'=r^{i'}s^{j'}a^{k'}b^{l'}$ by the central factor $y^{ji'}$. This defines $N$. Indeed rotation parities are well-defined homomorphisms, unchanged by the factor. For three inputs the two exponents agree modulo two by $ji'+(j+j')i''=j'i''+j(i'+i'')$. The identity is unchanged, and cancellation follows by projection modulo $y$ and the unchanged multiplication by $y$. The relations are those of the two copies with $r^4=s^4$ and all cross generators commuting except $sr=yrs$. They suffice since collection gives at most the displayed $128$ forms.

Set $x=ab$ and define

$$
 \alpha(r)=s,\quad \alpha(s)=r^3,\quad
 \alpha(a)=b,\quad \alpha(b)=a.
$$

The relations within each copy are preserved since $r^3$ has order eight and $(r^3)^4=y$. The commuting cross relations remain valid, and $r^3s=ysr^3$ preserves the exceptional relation. Thus we have an endomorphism fixing $y$ and the involution $x$. Its square sends $r,s$ to $r^3,s^3$ and fixes $a,b$, so it equals $\operatorname{Inn}(x)$ and is invertible. This verifies the extension conditions.

A square has trivial $a,b$ bits, so $A_x=0$. In one copy, $(r^i)^2=r^{2i}$ and $(r^ia)^2=r^{4i+4}$. Thus six elements square to $1$ and six to $y$. Among these twelve, the only odd rotation exponents occur in the four $r^ia$ squaring to $1$. For a square in $N$ to equal $y$, both component squares must lie in $\{1,y\}$, by projection modulo $y$. Before changing multiplication there are $2\cdot6^2$ pairs of lifts with product of squares $y$. The extra factor changes the answer only for the $4^2$ pairs with both exponents odd, adding all of these. Dividing by two for the identification gives $A_y=(72+16)/2=44$.

For $B_x,B_y$ write $\oplus$ for addition modulo two. Collecting the product gives

$$
 u\alpha(u)=r^{i+3^{k+1}j+4(ij+j^2)}
             s^{j+3^l i}a^{k\oplus l} b^{k\oplus l}.
 \tag{24}
$$

Indeed $\alpha(u)=s^i r^{3j} b^k a^l$. Moving $r^{3j}$ past $s^i$ and then past $s^j$ contributes the two terms with coefficient four. The two carries from $a^2,b^2$ cancel. For $1$ or $yx$ both rotation exponents must vanish modulo four.

If $k=l$, the two congruences reduce to $j\equiv-3^l i\bmod4$ and $2i\equiv0\bmod4$. Thus $i,j$ are both zero or both two modulo four. At representatives $(0,0)$ the product is $1$, and at $(2,2)$ it is $y$ for either bit. Shifting $i$ or $j$ by four changes both rotation exponents by four modulo eight, preserving the element. The zero residues give two choices modulo the identification for each common bit, hence four occurrences of $1$.

If $k\ne l$, substitute $j=-3^l i+4d$. Then $ij+j^2$ is even, and both exponents in (24) are $4d\bmod8$ since $3^{k+1+l}=9$. The product is $x$, never $yx$. This proves (23) at $11$.

### 9.3. The group for $p=13$

Let $a$ have order $32$ and $y=a^{16}$. Successively adjoin involutions $b,x$ acting by

$$
 bab^{-1}=a^{15},\qquad xax^{-1}=a^{17},\qquad xbx^{-1}=yb.
$$

These are semidirect products. Both exponents square to one modulo $32$ and fix $y$. The second substitution preserves $b^2=1$ and the relation with $a$ since $y$ is central and the two power actions commute. Its square is the identity. We obtain $128$ forms $u=a^i b^j x^k$, with $i\bmod32$ and $j,k$ bits. Define

$$
 \alpha(a)=a^{25}x,\qquad \alpha(b)=a^8 b,\qquad \alpha(x)=x.
$$

For $A=a^{25}x$ and $B=a^8b$ we have

$$
 A^d=a^{25d+16\binom d2}x^{d\bmod2},\qquad A^{16}=y,\qquad B^2=1.
$$

The power formula follows by multiplying by $A$ and using $17=1+16$ modulo $32$. Direct substitution yields $BAB^{-1}=a^7x=A^{15}$, $xAx^{-1}=a^9x=A^{17}$ and $xBx^{-1}=yB$. Hence $\alpha$ is an endomorphism. Its square sends $a,b,x$ to $a^{17},yb,x$ respectively by the same power formula, proving $\alpha^2=\operatorname{Inn}(x)$ and invertibility.

Put $\lambda=15^j17^k\bmod32$. Moving $x$ past $b$ contributes $y$ and moving $b^j x^k$ past a rotation acts by $\lambda$. Thus

$$
 u^2=a^{(1+\lambda)i+16kj}.
$$

In particular $A_x=0$. The four bit pairs $(0,0),(0,1),(1,0),(1,1)$ give the congruences $2i=16$, $18i=16$, $16i=16$, $0i+16=16$ modulo $32$ for a square equal to $y$. These give $2,2,16,32$ solutions, respectively, hence $A_y=52$.

Using $A^i B^j x^k$ for $\alpha(u)$ gives

$$
 \begin{aligned}
 u\alpha(u)&=a^E x^{i\bmod2},\\
 E&=i+\lambda\left(25i+16\binom i2+8j+16ij\right)+16kj\pmod{32}.
 \end{aligned}
$$

For $j=0$ and $i=2d$ this reduces to $4d\bmod32$, and for odd $i$ it is $2\bmod4$. For $j=1$ it reduces to $8(i^2-1)+16k(i+1)$, which is zero modulo $32$ for odd $i$ and $8\bmod16$ for even $i$. Consequently $1$ occurs just at $j=0$, $i=0,16$, either $k$, and $yx=a^{16}x$ never occurs. This proves (23) at $13$.

By (22)–(23) the square counts are $4p,4p$ and the final counts $4p,4p^2$. The final pairs are $(44,484)$ and $(52,676)$, in the required order. This proves attainment in both rows and gives the corresponding fields by §2.

### 9.4. Explicit fields of lower absolute degree for the sharp examples

For the groups attaining the displayed minima there is a shorter choice of $\Omega$ in (8). Suppose $|G|$ is of the form $2^b p$ with $p$ an odd prime, the targets are involutions with $P(2p;x,y)$, and $y$ is central. Choose $c$ of order $p$, put $W=\langle cy\rangle$ and $e=|x^G|$. Take

$$
 \Omega=\coprod_{i=1}^{p}G/W\ \sqcup\ \coprod_{i=1}^{e}G/\langle x\rangle,
 \qquad a=|\Omega|=\frac{1+e}{2}|G|.
 \tag{25}
$$

The stabilizers $W,\langle x\rangle$ intersect trivially since the only involution of $W$ is $y$. Thus this action is faithful. On the first part $y$ fixes all points and $x$ none. On the second $y$ fixes none and $x$ fixes $e|C_G(x)|/2=|G|/2$ points. The involutions therefore have the same cycle type. No element of order four fixes any point. The square roots of either target all have order four and the same cycle type, since their squares have the same cycle type.

For squarefree $j<p$ a root has order two if $j$ is odd and four if $j$ is even, by $|G|=2^b p$ and $p\nmid j$. In the odd case the root is the target itself. In the even case its square is the target. Thus the counts cancel in (7) for $j<p$. At $p$ the element $cy$ has order $2p$, has fixed points and powers to $y$. No element of order $2p$ powering to $x$ can fix a point, since conjugates of $W$ have just the involution $y$. This proves $\iota=p$.

In §8.1 take $c$ to be the square of the first rotation generator, and in §8.2 use $w$. In §§9.2–9.3 take a generator of the normal $C_p$. In both of these last cases $y$ is central also in $G$, and $x$ commutes with $t$ and $C_p$, so $e=[N:C_N(x)]$.

For $11$, conjugation by $x$ sends $(i,j)$ to $(3i,3j)$, fixing the bits. Equality of the two rotation pairs requires $(2i,2j)$ to be $(0,0)$ or $(4,4)$ modulo eight. This gives eight pairs before the identification, four after, and $16$ centralizing elements with the bits. For $13$ the condition is $16(i+j)=0\bmod32$, giving $64$ centralizing elements. Thus $e=8,2$ respectively. In the two families of §8 the involutions are central, so $e=1$.

For example, the following are actual inputs to (8) and (25), with $L$ the splitting field of (8) and $K$ given by the coefficient construction of §2.4.

| $p$ | Group | $[L:K]$ | Degree $a$ of $F_a$ | $\operatorname{Gal}(L/\mathbb Q)$ |
|---:|:---|---:|---:|:---|
| 7 | §8.2 | 896 | 896 | $S_{896}$ |
| 11 | §9.2 | 2816 | 12672 | $S_{12672}$ |
| 13 | §9.3 | 3328 | 4992 | $S_{4992}$ |
| 31 | §8.2 | 15872 | 15872 | $S_{15872}$ |

Here $[L:\mathbb Q]=a!$. For instance, at $7$ the absolute extension is the splitting field of

$$
 (X^2+36\cdot896^4)(X-5366)\prod_{j=1}^{893}(X-6j)+6.
$$

Its subgroup in (25) acts on seven copies of the cosets of $\langle wy\rangle$ and one copy of the cosets of $\langle x\rangle$. The minimality assertion concerns $[L:K]$ alone.

## 10. Consequences and scope

For $p=3,5$ the lower bounds of §5.4 and the first construction give $96,320$. For $p\ge7$ Theorem 2 gives the lower bound in (4) and exact equality for $p-1$ a power of two. If $p+1$ is a power of two then $p-1$ cannot be one, since the only powers of two differing by two are $2,4$. Theorem 2 and §8.2 therefore give $16p(p+1)$ for these $p$. In particular $7$ and $31$ give $16\cdot7\cdot8=896$ and $16\cdot31\cdot32=15872$. At $17$ we get $16\cdot17\cdot16=4352$.

For neither neighbor a power of two, Theorem 2 excludes all orders through $16p(p+1)$. **Only for orders below $24p^2$** do we now apply the structural conclusion of Theorem 3. There the order divided by $p$ is a power of two strictly above $16(p+1)$, hence at least $16\cdot2^{\lceil\log_2(p+1)\rceil}$ because $p+1$ is not a power of two. At the cutoff itself §6.3 gives exclusion. Above it (11) gives at least $24p^2+2p$. Taking the lesser bound gives (5), without asserting existence at either candidate. Section 9 settles the two additional rows. This completes the proof of Theorem 4.

### Comparison with the proposed minimum

The expression in [H, (5.1)] minimizes $16h(h-1)P_h$ over odd integers $h\ge3$ with $p\mid h(h-1)$, where $P_h$ is the product of the odd primes **strictly less** than $p$ dividing $h(h-1)$. To check the entries of §1, for $p=7,11,13$ only $h=p,2p+1$ occur below $3p$. The two values in these rows are respectively $(2016,50400)$, $(8800,8096)$ and $(7488,33696)$. In each row $16(3p)(3p-1)$ exceeds the smaller value. At $31$ the only eligible $h<125$ are $31,63,93$, with $P_{31}=15$, $P_{63}=21$ and $P_{93}\ge3$. The first gives $223200$, smaller than the other two and than $16\cdot125\cdot124$.

For every Mersenne prime $p\ge7$ the $h=p$ term costs at least $48p(p-1)$ since $p-1$ has an odd divisor greater than one. Every other eligible $h$ is at least $2p+1$. Thus the proposal exceeds the attained $16p(p+1)$ throughout this family. This comparison already follows from Chen's upper construction. The lower bounds above establish its sharpness here.

### Analytic interpretation

All the field constructions and degree assertions are unconditional. For comparison, Hayani's Corollaries 1.3–1.4 under the hypotheses of [H, §1.3] give the following **conditional** interpretation of (1). For $t$ in the orientation of (1) consider

$$
 \pi(X;L/K;t)=\sum_{\mathrm N\mathfrak p\le X} t(\operatorname{Frob}_{\mathfrak p}),
$$

over nonzero prime ideals of $K$, with the class function averaged over the inertia coset at ramified primes as in [H, (1.1)].

For the irreducible characters of the absolute group $U$ assume entireness of the Artin $L$-function for each nontrivial irreducible character, the Riemann hypothesis for the Artin $L$-functions of all irreducibles including the trivial character, and Hayani's $\mathrm{LI}(L)$. The latter requires rational linear independence of the multiset of positive imaginary parts of zeros in $\Re s\ge1/2$ over all these functions, and nonvanishing at $1/2$ for orthogonal and unitary irreducibles. Since there are no symplectic irreducibles this covers all central values.

Under those hypotheses the set where $\pi(X;L/K;t)>0$ has logarithmic density in $(1/2,1)$, with density defined by integrating its indicator against $dX/X$ from $2$ to $B$, dividing by $\log B$ and letting $B\to\infty$. This is an application of the cited conditional result. No such hypothesis enters the minimization.

## 11. Verification and scope

[HigherRootMinima.lean](HigherRootMinima.lean) compiles with Lean 4.34.1 and imports only `Init`.

```sh
lean -DwarningAsError=true HigherRootMinima.lean
```

The file defines a finite group by a multiplication law and an enumeration containing each element once. It counts actual power fibers. `Law.primitive_order` and `root_facts` derive the primitive roots, the proper divisor $2pm$ of the group order and the separation of the target cyclic subgroups. In particular, if $p^2\mid m$ and $|G|<4p^3$, the numerical constraints force $m=p^2$ and $|G|=2p^3$, contradicting properness.

**The lower bounds in Lean require local inputs.** `GroupInputs p` requires the local group and counting data of §§3–7 for every witness below the cutoff. These include Sylow products, centralizer and lift counts, quotient and orbit constraints, and the coset data. From these inputs Lean proves the strict gap, the separate upper endpoint criterion and the Fermat and Mersenne minimum formulas. The majority calculation uses the smallest occupied coset fiber and needs no classification theorem.

**The two families in §8 are verified directly.** `Quaternion.attain` and `Plus.attain` verify the two group laws, all smaller positive squarefree tests and strict separation at $2p$ for the respective power-of-two neighbors. The following counts are for the second construction.

| $p$ | Group order | $r_2(x),r_2(y)$ | $r_p(x),r_p(y)$ | $r_{2p}(x),r_{2p}(y)$ |
|---:|---:|---:|---:|---:|
| 7 | 896 | 32, 32 | 7, 7 | 56, 224 |
| 31 | 15872 | 128, 128 | 31, 31 | 248, 3968 |

The agreement of attainable group orders with relative field degrees is a written argument. `degree_transfer` requires that correspondence explicitly.

The constructions at $11$ and $13$ in §9 and the proof that the hypotheses of `GroupInputs` hold are written arguments. The Lean proofs do not construct the fields or deduce a density.

Run `node HigherRootMinimaChecks.mjs` with Node 22 for the [finite checks](HigherRootMinimaChecks.mjs). The script tests the two complements of order $256$, enumerates powers in the resulting groups and compares cycle types in (25). It also checks fourteen examples from the two families and the four numerical comparisons in §10. These calculations test the specified examples and do not exclude other groups.

## References

- [H] Mounir Hayani, [*On the role of higher roots in prime ideal races*](https://arxiv.org/abs/2607.23150v1), arXiv:2607.23150v1, 25 July 2026. See especially pp. 4–5, Definitions 1.1, 3.1 and 3.13, Theorems 1.5, 4.1 and 4.2, and [§5, p. 37](https://arxiv.org/pdf/2607.23150v1#page=37).
- [C] Jingzhi Chen, [*Higher roots in prime ideal races and prescribed symmetric embeddings*](https://doi.org/10.5281/zenodo.25683915), Zenodo, version 1.0, 27 December 2026. See Theorems 1.1–1.3, Lemmas 2.1–2.2, §4.2, Proposition 4.1 and Theorems 4.2–4.3.
- [T] [*Simultaneous higher-root counts and prime ideal races*](RootTables.md), especially Theorems 1 and 5.
