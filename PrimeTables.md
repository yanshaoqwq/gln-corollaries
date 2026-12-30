# The size of a metabelian group with prescribed prime-root counts

**Abstract.** Fix distinct primes $p,q$. How many different numbers of $p$-th roots can elements of order $q$ with equal conjugacy class sizes have in a metabelian group of exponent $pq$? We determine the least possible logarithmic group order up to absolute constant factors, even if the counts must form an arithmetic progression. The answer for $N$ different counts is $f\log q\log N$, where $f$ is the multiplicative order of $q$ modulo $p$. The lower bound counts the possible contributions of the simple modules in the derived subgroup. For the construction we sum three linear tests over an extra variable. Six such sums give a function whose odd part detects two simultaneous equations. A chain of these functions reads the bits of an integer.

## 1. The result

Write $r_k(x)=\#\{g\in G:g^k=x\}$. Fix distinct primes $p,q$, write $f$ for the least positive integer with $p\mid q^f-1$ and let $N\ge2$ be an integer.

**Theorem.** Suppose that $G$ is finite metabelian of exponent $pq$. Let $x_0,\ldots,x_{N-1}$ have order $q$ and distinct values of $r_p$. Suppose their conjugacy class sizes have the same $p$-part. Then

$$
 |G|\ \ge\ p\,q^{f\lceil\log_2 N\rceil}.
 \tag{1}
$$

Conversely there is such a group with

$$
 \log |G|\ \le\ 426 f\lceil\log_2 N\rceil\log q
 \tag{2}
$$

and with equal conjugacy class sizes. One can require the elements to commute, with pairwise nonconjugate cyclic subgroups, and

$$
 r_p(x_m)=B+Cm\qquad(0\le m<N)
 \tag{3}
$$

for positive integers $B,C$. Each $x_m$ has a $p$-th root of order $pq$. For every positive $k$ the count is zero if $q\mid k$, given by (3) if $p\mid k$ and $q\nmid k$, and one otherwise.

In particular both bounds apply to the whole box of [Theorem 1 on simultaneous higher-root counts](RootTables.md#theorem-1) at $L=p$, by taking $N=2X+1$ and shifting the origin to $m=X$. The lower bound does not require a prescribed spacing, commuting elements or a split extension. Since $p<q^f$ and $f\le p-1$, the upper bound is at most linear in $p$ for fixed $q,N$. Sections 3–5 give the odd-prime construction. Section 6 uses binary linear forms for $p=2$. The constants in (2) are convenient for counting the summands. We do not expect them to be sharp.

## 2. A bound on the number of different counts

Let $D=[G,G]$. By metabelianity and the exponent condition $D=K\times W$, with $K$ elementary abelian at $p$ and $W$ elementary abelian at $q$. We allow either to be trivial. For $x$ of order $q$,

$$
 r_p(x)=\#\{g\in C_G(x):g^p=1\}.
$$

Indeed a root centralizes $x$, and one can divide by a fixed $p$-th root in $\langle x\rangle$.

Pass to $\bar G=G/K$. The map from $C_G(x)$ to $C_{\bar G}(\bar x)$ is onto. In fact, if $\bar g$ centralizes $\bar x$, then $g x g^{-1}$ is in $K\langle x\rangle$ and generates a Sylow $q$-subgroup there. Sylow conjugacy with $\langle x\rangle$ can be effected by $K$, and the image modulo $K$ fixes the generator. Above a centralizing element killed by $p$, all the lifts in the centralizer have $p$-power order and hence are killed by $p$. Consequently

$$
 r_p(x)=|C_K(x)|\,r_p^{\bar G}(\bar x).
 \tag{4}
$$

Let $A$ be the $p$-part of $G/D$. Its preimage in $\bar G$ is $W\rtimes A$, by taking a Sylow $p$-subgroup as a complement. It contains every element killed by $p$. The map $C_{\bar G}(\bar x)\to G/D$ need not have image containing $A$. We will account for its image explicitly.

Conjugation by $\bar x$ on $W\rtimes A$ induces the identity on $A$ modulo $W$ and acts by a linear map $T$ on $W$ commuting with $A$. It takes the chosen complement to a conjugate by $W$, again by Sylow conjugacy. Thus for some $b\in W$ the action is

$$
 (w,a)\longmapsto(Tw+(1-a)b,a).
$$

Decompose the $\mathbf F_q[A]$-module $W$ into its isotypic components. Concretely one can diagonalize the commuting operators over $\mathbf F_{q^f}$ since their orders divide $p$. Every nontrivial character has image of order $p$, so its orbit under the $q$-power Frobenius has size $f$. Group the eigenspaces by these orbits. The projection onto an orbit is defined over $\mathbf F_q$, since it is fixed by Frobenius. For each nontrivial orbit $i$ that occurs write $W_i$ for this component over $\mathbf F_q$ and $m_i$ for the common multiplicity of its characters. Thus $\dim W_i=fm_i$. Write $H_i\le A$ for the common kernel. The trivial component is fixed by all $a$. Each $W_i$ is $T$-stable.

An element $(w,a)$ is killed by $p$ just when $w\in(1-a)W$. Indeed the sum of the first $p$ powers of $a$ starting with the identity acts by $p$ on the fixed space and by zero on the other eigenspaces. The active components of $(1-a)W$ are exactly the $W_i$ with $a\notin H_i$. On such a component $1-a$ is invertible. Writing $w_i=(1-a)v_i$, the centralizer condition is

$$
 (1-T)v_i=b_i .
$$

For each $i$ record a failure if this equation is insoluble. Otherwise record $d_i=\dim_{\mathbf F_q}\ker(1-T|_{W_i})/f$. This is an integer from $1$ to $m_i$, since the kernels in conjugate eigenspaces have the same dimension and $T^q=1$ in characteristic $q$.

Write $S$ for the intersection of the $H_i$ at failures, with empty intersection $A$. Put $d_i=0$ at a failure. The record determines

$$
 r_p^{\bar G}(\bar x)=\sum_{a\in S}q^{f\sum_{i:\ a\notin H_i}d_i}.
 \tag{5}
$$

Moreover $S$ is the $p$-part of the image of $C_{\bar G}(\bar x)$ in $G/D$. The displayed formula gives a lift for each $a\in S$, and even for unrestricted $w$ the equations on the active components are necessary. As $W$ is a $q$-group, the $p$-part of $|C_G(x)|$ is therefore $|C_K(x)|\,|S|$.

Equality of the $p$-parts of the conjugacy class sizes fixes this last product. Hence (4) and (5) give at most

$$
 \prod_i(m_i+1)\le 2^{\sum_i m_i}
$$

possible counts. Since $p\mid |G|$ and $\dim W\ge f\sum_i m_i$, this proves (1).

Some control of the class sizes is needed for (1). In the direct product of a dihedral group of order $14$ with a cyclic group of order two, a reflection and the central involution have seventh-root counts $1$ and $7$. The two class sizes are $7$ and $1$. Here $p=7$, $q=2$ and $f=3$, so the order $28$ is below $7\cdot2^3$.

## 3. Three linear tests

From now on $p$ is odd. We first describe a way to weight a sum over a vector space $A$ over $\mathbf F_p$. Choose an element $\xi$ of order $p$ in $\mathbf F_{q^f}^\times$. For each linear form $l$ we may include one summand $\mathbf F_{q^f}$ on which $a\in A$ acts by multiplication by $\xi^{l(a)}$. We use a separate copy at every occurrence. Its fixed space has codimension zero or $f$ according as $l(a)=0$ or $l(a)\ne0$. Set

$$
 t=q^{-f},\qquad k(u)=1+(t-1)\mathbf1_{u=0}.
$$

The corresponding power of $q$ with the codimension as exponent is $q^f k(l(a))$. We suppress the common factors $q^f$ for now.

For linear forms $U,V$ use a fresh scalar coordinate $w$ and the three forms $w,w-U,w-V$. Summing over this coordinate gives

$$
 W(U,V)=\sum_{w\in\mathbf F_p} k(w)k(w-U)k(w-V).
$$

Let $b=p+3(t-1)$, $c=b+(t-1)^2$, $d=b+3(t-1)^2+(t-1)^3$. The value of $W$ is $b,c,d$ according as $0,U,V$ have three, two or one distinct values. All three weights are positive, including at $p=3$. With $z=t-1<0$ we have

$$
 db^2-c^3=b^2 z^3-3b z^4-z^6<0 .
 \tag{6}
$$

For endpoint variables $a,a'$ and another scalar $X$, put

$$
 K(a,a';X)=\prod_{s=\pm1}
 W(X,-s(a-a'))\,W(a,-a')\,W(X+sa,-sa').
 \tag{7}
$$

This is a product of six independent sums. It is unchanged by negating both endpoints or by negating $X$. Define its even and odd parts in the second endpoint by

$$
 E=\frac{K(a,a';X)+K(a,-a';X)}2,\qquad
 O=\frac{K(a,a';X)-K(a,-a';X)}2 .
$$

By simultaneous sign invariance these have the indicated parities in the first endpoint as well.

**Lemma.** With $D=((db^2)^2-c^6)/2<0$,

$$
 O(a,a';X)=D\,\mathbf1_{X=0}
 \big(\mathbf1_{a=a'}-\mathbf1_{a=-a'}\big).
 \tag{8}
$$

**Proof.** Either endpoint zero gives zero odd part. For nonzero endpoints, first consider a fixed $s$. A single equality among the three arguments $0,U,V$ of a sum changes its value from $b$ to $c$. Thus the product would be $b^3(c/b)^j$ if $j$ counts all pairwise equalities in the three sums and there is no triple equality. The list of differences to test for zero, up to nonzero factors, is

$$
 \begin{array}{ccc}
 X & a-a' & X+s(a-a')\\
 a & a' & a+a'\\
 X+sa & a' & X+s(a+a').
 \end{array}
$$

The total $j$ is invariant under $a'\mapsto-a'$. The only possible triple equality is in the first row, when $X=0$ and $a=a'$. If neither orientation has it the odd part vanishes. For $X=0$, $a=a'\ne0$, the three sums are $d,b,b$ for each $s$, and after reversing $a'$ they are $c,c,c$. This proves (8) and (6) gives the strict sign. $\square$

Put $J=K(1,1;1)>0$. In particular for every $\lambda\ne0$, when $a,a'\in\{\lambda,-\lambda\}$ and $X\in\{\lambda,-\lambda\}$ we have $K(a,a';X)=J$. This follows from (8), the sign symmetries and invariance under common nonzero scaling.

## 4. A chain with prescribed signs

Let $r=\lceil\log_2 N\rceil$. Use scalar coordinates over $\mathbf F_p$

$$
 h_0,\ldots,h_r,\qquad u_j,v_j,w_j\quad(0\le j<r).
$$

Here the $w_j$ are distinct from all the private summation coordinates in (7). Use a further free variable $\lambda$. For a given integer $0\le m<N$ impose

$$
 u_j=0\ \text{if bit }j\text{ of }m\text{ is set},\qquad
 v_j=0\ \text{otherwise}
 \tag{9}
$$

with bit zero least significant.

A link takes two endpoints $a,a'$. We use the following three functions of them, keeping the other coordinates fixed.

1. For an equation $X=0$ take $K(a,a';X)$.
2. For a condition $X\in\{0,\lambda\}$ take $K(a,a';X)K(a,a';X-\lambda)$.
3. For a digit with coordinates $u,v$ take
$$
 K(a,a';u+v)\,K(a,-a';u+2v-\lambda)\,K(a,a';2u+v-\lambda).
 \tag{10}
$$

Every link has even and odd parts as above. All are invariant under simultaneous sign change of the endpoints. Under (9) exchanging $u,v$ preserves the **even part** of (10), for all $\lambda$. Indeed when $u+v=0$ both are zero. Otherwise the first factor is even by (8) and the exchange has the effect of reversing $a'$ in the other two factors.

For the moment take $\lambda\ne0$. By (8) the odd part of every link is supported on $a'=\pm a\ne0$. On writing $a=\epsilon\lambda$ and $a'=\epsilon'\lambda$ with $\epsilon,\epsilon'\in\{1,-1\}$, it is given as follows.

* An equation has odd part $\epsilon\epsilon'D$ on success and zero on failure.
* A membership has odd part $\epsilon\epsilon'DJ$ on success and zero on failure. Exactly one factor then has argument zero.
* In (10), under (9) and $u+v\in\{0,\lambda\}$, the odd part is $\epsilon\epsilon'DJ^2$ except at $(u,v)=(\lambda,0)$, where it is $-\epsilon\epsilon'DJ^2$. Indeed one argument is zero and the other two are each $\pm\lambda$. We will impose the membership separately.

Take links for $h_0=\lambda$ and $h_r=0$. At each $j$ take the equation

$$
 u_j+v_j-h_j+h_{j+1}=0,
$$

the five memberships in $\{0,\lambda\}$ for

$$
 h_j,\quad h_j-h_{j+1},\quad w_j,\quad h_{j+1}-w_j,\quad u_j+v_j
$$

and the digit link (10). Add the equation $0=0$ if needed to make the number $T$ of links even. Place the $h_0$ equation first. For each bit in increasing order use its equation, the membership of $u_j+v_j$, the digit link, then the first four listed memberships in order. End with the $h_r$ equation and any padding. Use successive endpoints $a_0,\ldots,a_T$, where $a_0=a_T=\lambda$ and the intervening coordinates are independent.

Sum the product of links over the intervening endpoints. Expand each link into its even and odd parts. Any selection that changes parity at an internal vertex sums to zero by negating the coordinate there. Thus only the product of all even parts and the product of all odd parts remain. For the first, exchanging $u_j,v_j$ at any changed bit matches the sums for different $m$ by (9) and the observation after (10). An extra weight symmetric under each exchange of $u_j,v_j$ preserves this comparison of the even terms. To preserve the cancellation of mixed terms we also require invariance under negation of each internal endpoint.

The term with all odd parts vanishes for $\lambda=0$. Otherwise every intermediate endpoint must be $\pm\lambda$ and the product of the endpoint signs is one. All equations and memberships have to hold. Starting at $\lambda$, the states $h_j$ must stay at $\lambda$ until a unique drop to zero. Indeed rising would give $-\lambda$ in the second membership, impossible at odd $p$. When $h_{j+1}=\lambda$ either $0$ or $\lambda$ is allowed for $w_j$. When $h_{j+1}=0$ only zero is allowed. By (9) and the equation at each step, the digit pair is zero except at the drop, where its free coordinate is $\lambda$. The drop at $j$ therefore gives $2^j$ paths and its sign in (10) is positive for a set bit and negative for an unset bit.

The sum of the products of all odd parts over the endpoints and the block coordinates subject to (9), including $\lambda$, is exactly

$$
 (p-1)2^{T-1}D^T J^{7r}
 \big(2m-(2^r-1)\big).
 \tag{11}
$$

Here $5r$ powers of $J$ come from the memberships and $2r$ from the digit links. The coefficient of $m$ is strictly positive since $T$ is even. On each contributing path exactly one of the $2r$ digit coordinates is nonzero.

## 5. The group

Take the acting group $A$ to be the additive space of all coordinates just described, including the six extra summation coordinates per occurrence of (7). Do not impose (9) on $A$. The number of occurrences of (7) is $U=14r+2+(r\bmod 2)$ and $T=7r+2+(r\bmod 2)$. Take an $\mathbf F_q[A]$-module $V$ with

* the $18U$ summands of §3, one for each linear form in the construction,
* one more such summand for each $u_j,v_j$ separately, called the marked summands,
* a trivial line over $\mathbf F_q$.

Take $G=V\rtimes A$. This group is metabelian of exponent $pq$. The dimension of $A$ over $\mathbf F_p$ is $4r+1+T+6U$. That of $V$ over $\mathbf F_q$ is $f(18U+2r)+1$. As $\log p\le f\log q$, the logarithm of the order, divided by $f\log q$, is at most $349r+52+25(r\bmod 2)\le426r$. This proves (2).

Let $x_m$ be the translation whose vector has entry one on the trivial line and in the marked summands corresponding to the coordinates required to vanish by (9), with all other entries zero. These translations commute and have order $q$. The stabilizer in $A$ is exactly (9), so every class has size $p^r$. Conjugation and nonzero scalar multiplication preserve the support among the marked summands. Distinct bit strings therefore give nonconjugate cyclic subgroups.

The trivial line precludes roots with $q\mid k$. When $\gcd(k,pq)=1$ the power map is bijective by taking an inverse exponent. In the remaining case the projection $\alpha$ of a root to $A$ must fix $x_m$, since a root centralizes its power. For such $\alpha$ the sum of its first $k$ powers as operators on $V$, starting with the identity, acts by $k$ on its fixed space and zero on the other summands. Thus the equation on the translation component has the particular solution $k^{-1}x_m$ and the count is

$$
 \sum_{\alpha\in A:\ \text{(9) holds}}q^{\operatorname{codim} V^\alpha}.
 \tag{12}
$$

In particular the identity acting element already gives a root, and for $k=p$ any nonzero stabilizer element gives a root of order $pq$.

Pull out $q^{18Uf}$ for the first family of summands. Summing over the private coordinates gives precisely the products in §4. The marked summands give an extra weight $q^{f\,\#\{\text{nonzero digit coordinates}\}}$, symmetric in each pair and equal to $q^f$ on the paths contributing to (11). Therefore the part with all even factors is independent of $m$, and (11) yields (3) with

$$
 C=q^{(18U+1)f}(p-1)2^T D^T J^{7r}>0.
$$

This number is integral by subtracting the counts at $m=0$ and $m=1$. Taking $B=r_p(x_0)$ proves the assertion for odd primes.

### A smaller example for two counts

For any distinct primes write $Q=q^f$. Let $A=\mathbf F_p^2$ have coordinates $u,v$. Use three copies of $\mathbf F_Q$ with forms $u,v,v$ and the trivial line. For the two translations use the line and one marked copy, first a $v$-copy and then the $u$-copy. The stabilizers have index $p$, and the root counts are $1+(p-1)Q$ and $1+(p-1)Q^2$. Thus $p^2 q Q^3$ suffices for $N=2$ with all the additional properties. The argument of §5 applies also at $p=2$, with the nonidentity scalar $-1$.

## 6. The binary construction

Let $p=2$, so $q$ is odd and $f=1$. Each binary linear form $l$ gives a line with action $(-1)^l$ and weight $q^l$, reading the exponent as zero or one. We first record how to impose a relation on several bits.

Take endpoints $a,a'$, a vector $z$ of $h\ge1$ linear forms, a set $Y\subseteq\mathbf F_2^h$, a bit $\lambda$ and a sign bit $c$ given by a linear form. With $s=a+a'+c$, use the following list, with repetitions and the zero functional included.

$$
 s+\ell(z+\lambda y),\qquad
 y\in Y,\quad \ell\in(\mathbf F_2^h)^* .
 \tag{13}
$$

For a nonzero vector exactly $2^{h-1}$ functionals take the value one, by pairing functionals differing by one with value one there. When $\lambda=1$ and $z\notin Y$ the product weight is $q^{2^{h-1}|Y|}$ independently of $s$. When $\lambda=1$ and $z\in Y$ it is

$$
 q^{2^{h-1}(|Y|-1)+2^h s}.
$$

In a product of links sharing successive endpoints, write each link as its average over $s=0,1$ plus its half-difference times $(-1)^s$, taking the value at zero first. Every mixed product sums to zero after toggling an internal endpoint between different choices. Here $z,c$ use no internal endpoints. In the product of all differences every link requires its relation and contributes a fixed negative half-difference, with the sign $(-1)^c$ and the endpoint signs. The internal signs cancel. With $T$ links, fixing the endpoints at $0$ and $(T\bmod 2)\lambda$ compensates for all $T$ negative signs when $\lambda=1$.

For the theorem take $r=\lceil\log_2 N\rceil$. Use the variables of §4 with $h_0=\lambda$, $h_r=0$, free $\lambda$, and only $r$ links. At step $j$ put

$$
 z=(h_j,h_{j+1},w_j,u_j+v_j),\qquad c=u_j,\qquad
 Y=\{1100,1110,0000,1001\}.
$$

Here each string denotes a vector in the displayed order. Take the module from (13), the marked lines for $u_j,v_j$ and the trivial line. The dimensions are $5r-1$ for the acting group and $66r+1$ for the module, so (2) holds. Use the translations of §5 and the same stabilizer conditions (9). The group, class size, cyclic subgroup and power assertions follow as there.

At $\lambda=0$ every factor is independent of $s$ unless $z=0$. In that case (9) forces $u_j=v_j=0$. Thus the exchange of digit coordinates at changed bits preserves the whole sum at zero. At $\lambda=1$ the product of averages is also independent of the digits after this exchange. The product of differences permits two choices on a stay at one, one on a stay at zero and one on the drop to zero. No rise is permitted. The weight from the marked lines is $q$ and the sign contributed by $u_j$ on the drop is positive precisely for a set bit. Summing over the $2^{r-1}$ internal endpoint assignments and over the possible drops, this product contributes

$$
 \frac{q}{2}(q^{40}-q^{24})^r
 \big(2m-(2^r-1)\big).
 \tag{14}
$$

This proves (3) with $C=q(q^{40}-q^{24})^r$ and finishes the proof.

## 7. Comparison and verification

[Hayani, Definition 3.1 and Question 2](https://arxiv.org/abs/2607.23150v1) asks for groups and minimum orders for a pair first separated at a prescribed squarefree power. Here every pair in increasing score order has that property at $p$. [Jingzhi Chen, Theorem 1.2](https://doi.org/10.5281/zenodo.25683915) gives the unrestricted minimum $4p$ at prime index and metabelian existence at every squarefree index greater than one. The fixed-space sum in Chen's §3 counts roots of the identity for a cyclic action. We fix both primes, the exponent and the length of the list. In the minimum problem the class size must be common to the list but may vary between groups. For the lower bound only its $p$-part needs to be common. The [minimum-order problem at $2p$](HigherRootMinima.md#1-the-two-minima) requires equality at $p$. The [earlier Definition 3.1 of Hayani](https://arxiv.org/abs/2404.06804v1) requires a zero count on one side, impossible here at $p$ by coprimality.

For antecedents of the counting problem, [Cellini, pp. 105–106](https://doi.org/10.1007/BF01760002) compares the maximum over $d\mid |G|$ of $r_d(1)/d$ with the index of a largest cyclic subgroup. [Prajapati and Sarma](https://doi.org/10.1142/S1005386717000062) study root numbers through Frobenius–Schur indicators. For the latter we have consulted the abstract only. Equal class sizes also occur in the setting of [Fiorilli and Jouve, Theorem 1.1 and the following remark](https://arxiv.org/abs/2012.12245v2), on fusion and unequal square-root counts.

[Root tables, Theorem 1](RootTables.md#theorem-1) already gives all the additional properties, including the arithmetic progression. For $L=p$ that proof gives $\log |G|\ll p^3\log(2pX)\log q$ for a centered box of size $2X+1$. Its order of growth in $X$ is sharp for fixed $p,q$. Here both bounds hold uniformly as the primes vary, with the same dependence on the extension degree $f$. The lower bound allows arbitrary spacing. These comparisons make no claim of priority.

[PrimeTables.lean](PrimeTables.lean) proves (8) for every odd modulus with arbitrary integer weights. For odd primes it verifies the three-test sum, the strict signs, cancellation of mixed products, the digit signs, the count of $2^j$ paths dropping at $j$, and (11) with denominators cleared. It proves a positive integral progression for the explicit coordinate sum and checks the translation counts for supplied diagonal actions. It derives (1) from the local counts, centralizer, dimension and divisibility hypotheses of §2. The group and finite-field constructions, the justification of those hypotheses and the binary case have written proofs.

Run `node PrimeTablesChecks.mjs` with Node.js 22. The [script](PrimeTablesChecks.mjs) sums (12) by matrix multiplication, including failed tests. It uses exact integers for $40$ rows and reduction modulo $1000003$ for $28$ more. It checks all order-three targets in a group of order $1296$ with a nontrivial action on each part of its derived subgroup. For the smaller example it enumerates the power maps through two periods in groups of orders $324$, $1152$ and $204800$. For §6 it enumerates all acting elements through four bits, comparing polynomials in $q$ by their coefficients. These computations only check the specified finite cases.
