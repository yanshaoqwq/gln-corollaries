# Simultaneous higher-root counts and prime ideal races

**Abstract.** We prescribe differences between the numbers of $k$-th roots of many elements in a single finite metabelian group. Every entry of an integer table occurs with the same positive multiplier. For fixed exponent the group containing the entire box of tables has order polynomial in the side length. The chosen elements commute and have conjugacy classes of equal size. We also determine the simultaneous equality patterns of the induced power functions in symmetric groups. For linear combinations of prime ideal counts whose coefficients sum to zero, we determine all relations at each residue degree in the regular embedding. We also give the natural densities of the local values of these combinations. We can choose the extension so that every such combination vanishes over every ramified rational prime.

## 1. The counting problem

For a finite group $G$ put $r_k(x)=\#\{g\in G:g^k=x\}$. Compare these functions at elements of a common order. In [Hayani, Definition 3.1 and Question 2](https://arxiv.org/pdf/2607.23150v1#page=37) the index of interest is the first squarefree $k$ at which two counts differ. [Chen Jingzhi, Theorems 1.2 and 1.1](https://doi.org/10.5281/zenodo.25683915) realizes every squarefree index greater than one in a metabelian group, and every divisor of the first index as a first induction index for a given pair. We ask for simultaneous control of the whole table, including ties, the sizes of the differences and exponents with repeated prime factors.

We use the comparison in that version of Hayani's paper. In the [earlier paper, Definition 3.1](https://arxiv.org/abs/2404.06804v1), one of the two counts at the separating index must vanish. Our distinguished elements have a root on both sides at every separating index. We do not address that stronger condition or the minimum-order problem for a single pair.

### Theorem 1

Let $L\ge2$, let $q$ be any prime not dividing $L$, and let $X\ge1$ be an integer. Put $\mathcal D=\{d>1:d\mid L\}$. A score is any function $s:\mathcal D\to[-X,X]\cap\mathbf Z$, extended by $s(1)=0$.

There is a single finite metabelian group $G$ of exponent $qL$ containing an element $x_s$ for **every** score. All these elements have order $q$, commute with one another and have conjugacy classes of the same size. Their cyclic subgroups are pairwise nonconjugate. There are positive integers $C$ and $B(n)$ for $n\mid L$, independent of the score, with

$$
 r_k(x_s)=
 \begin{cases}
  0 & q\mid k,\\
  B(n)+Cs(n),\quad n=\gcd(k,L) & q\nmid k
 \end{cases}
 \qquad(k\ge1).
 \tag{1}
$$

Each $x_s$ has a $d$-th root of order $qd$ for every $d\mid L$. With $\tau$ denoting the number of divisors and $P$ the product of the distinct primes dividing $L$, one can take

$$
 \log |G|\ll L^2P\tau(L)\log(2LX)\log q
 \tag{2}
$$

with an absolute implied constant.

For fixed $L,q$ this gives polynomial order in $X$. The lower bound $|G|\ge 1+(q-1)(2X+1)^{|\mathcal D|}$ follows by counting the nonidentity elements of the distinguished cyclic subgroups. Thus $\log |G|$ has the correct order of growth in $X$ for fixed $L,q$. The dependence on $L$ in (2) is at most $L^{3+o(1)}$ apart from the displayed logarithms. We make no optimality claim in $L$.

For $a$ specified scores, allowing repetitions, one may adjoin a central direct factor $\mathbf F_q^u$ with $u$ least such that $q^u\ge a$, and append different labels to the elements. Their order and class sizes stay the same and (1) is unchanged. Each constructed element has a common nonzero coordinate in a central direct factor of order $q$. Hence a power conjugating one labelled generator to another would have exponent one modulo $q$, and so equal labels. The extra factor has size less than $qa$.

For example, taking $L=\operatorname{lcm}(1,\ldots,N)$ and $q>N$ gives arbitrary weak rankings independently at all $2\le k\le N$. More precisely, for rational tables one can clear denominators once. Every difference between rows within a column then occurs up to one common positive multiplier for the whole table.

### How the count works

For a translation in an abelian group acted on by another abelian group, the number of roots can be expressed as a sum of positive powers of $q$. The identity count in [Chen, proof of Theorem 1.2, §3](https://doi.org/10.5281/zenodo.25683915) uses a sum of this form for a cyclic action. Here we make each exponent a sum of local terms. Some tests carry a negative sign. They occur in pairs designed so that a negative outcome at one position forces the other test to vanish. A sum constraint on auxiliary residues removes all dependence on the chosen score whenever even one local test is omitted. When all tests are used, a transition at position $j$ gives $2^j$ choices exactly when the corresponding binary digit is one. The score enters through the stabilizer of the translation. This allows the same action to serve the whole box.

## 2. A signed test on a finite abelian group

Put $C_m=\mathbf Z/m\mathbf Z$, $P=\prod_{p\mid L}p$ over primes and $M=\varphi(L)$. Each $\varphi(d)$ for $d\mid L$ divides $M$. For a module $V$ over $\mathbf F_q$ and an acting element $x$, put $e_V(x)=\dim V-\dim V^{\langle x\rangle}$.

We use a family of small auxiliary groups. Fix $e\in\mathcal D$, a prime $p\mid e$ and set

$$
 (b,\kappa)=
 \begin{cases}
 (5,1)&p=2,3,\\
 (1,p)&p\ge5.
 \end{cases}
 \qquad
 Q=C_L\times\prod_{\ell\mid L}\mathbf F_\ell\times\mathbf F_p^b .
$$

Here and in products indexed by $\ell$ only primes occur. Write $h=|Q|=LPp^b$ and $Z=C_L\times 0$ for the first axis. Denote the order-$e$ subgroup of $Z$ by $T^0$. For $w\in\mathbf F_p^{1+b}$, let $T(w)$ be generated by the tuple with first entry $L/e$, entries $w$ in the elementary factors at $p$, and zeros at the other primes. The order is $e$ and $T(0)=T^0$.

**Lemma 2.** Take at most $3^5$ distinct vectors $w$ with signs $\sigma_w\in\{1,-1\}$. For $p\ge5$ assume that $\sum_w\sigma_w=1$. Put

$$
 f(x)=\mathbf1_{x\in Z}-\mathbf1_{\langle x\rangle=T^0}
           +\sum_w\sigma_w\mathbf1_{\langle x\rangle=T(w)} .
 \tag{3}
$$

There is an $\mathbf F_q[Q]$-module of dimension $R$ with

$$
 e(x)=R-F(|x|)-\delta+\delta f(x),\qquad
 \delta=\frac{h}{\kappa}\prod_{\ell\mid L}(1-1/\ell).
 \tag{4}
$$

Here $|x|$ denotes the order. The same $R$ and $F$ work for all these tests at fixed $L,p$. They satisfy

$$
 R\ge\delta,\qquad R\ll L^2P,\qquad 0<F(d)\le R.
$$

For every $\ell\mid L$, $\ell-1$ divides $F(d)$ at all $d\mid L$.

### Membership and generation

Write $Q=\prod_\ell Q_\ell$ as the product of its primary components. Fix $\ell^a\Vert L$, so that $Q_\ell$ is $C_{\ell^a}$ times elementary abelian factors. Put $h_\ell=|Q_\ell|$, $U=Q_\ell[\ell]$ and $\kappa_\ell=\kappa$ if $\ell=p$, $1$ otherwise. For a subgroup $K\le Q_\ell$ put

$$
 K^+=\{x:\ell x\in K\},\qquad
 P_K=\mathbf F_q[Q_\ell/K],\qquad
 Z_\ell(K)=|K|P_K-\frac{|K^+|}{\ell}P_{K^+}.
$$

Signed sums mean that dimensions and fixed dimensions are evaluated additively. The coefficients are integers since $U\le K^+$. If $o$ is the order of $x+K$, the order of $x+K^+$ is $o/\gcd(o,\ell)$. Counting the orbits of the translation on each coset space gives

$$
 \dim Z_\ell(K)^{\langle x\rangle}
 =\frac{h_\ell}{o}\left(1-\frac{\gcd(o,\ell)}{\ell}\right)
 =h_\ell(1-1/\ell)\mathbf1_{x\in K}.
$$

To detect generation of a nonzero cyclic group $K$, use $Z_\ell(K)-Z_\ell(\ell K)$. For the zero subgroup use $Z_\ell(0)$. Fixed dimensions multiply under external tensor products over the primes, since an element generates the product of the subgroups generated by its primary components. Equivalently the orbits on a product of permutation bases are products of the local orbits.

At $p\ge5$ we divide the local signed sums by $p$. For the axis membership term, the local subgroup has order $p^a$ with $a=\nu_p(L)$. For the other terms, all primary subgroups away from $p$ agree. The groups $pT(w)_p$ and $pT^0_p$ also agree, since multiplying by $p$ kills the elementary coordinates. Thus the terms removing nongenerators at $p$ cancel by the sign condition in the lemma. Only membership tests for nonzero cyclic $K$ at $p$ remain. In each such test $p\mid |K|$ and $p^2\mid |K^+|$ since $Q_p[p]$ has order $p^3$. Both coefficients can therefore be divided by $p$. This cancellation accounts for the saving of a factor $p$ in the dimension.

We have obtained a signed sum $J$ with fixed dimension $\delta f(x)$. At zero this is $\delta$, since $f(0)=1$. We explain how to subtract $J$ from a genuine module.

### A common choice of modules

Use local modules

$$
 W_\ell=A_\ell P_0\oplus B_\ell P_U,\qquad
 W=\mathop{\boxtimes}_{\ell\mid L} W_\ell .
$$

We choose $A_\ell,B_\ell$ with $\ell-1\mid A_\ell+B_\ell$. At each prime we will write each required local test as a signed sum of modules whose direct sum, ignoring signs, is a summand of $W_\ell$. Quotient modules split by averaging since $q$ is prime to $L$. For instance $P_K$ embeds into $P_0$ by sending a coset to the average of its members.

At the selected prime $\ell=p$, take $A_\ell=\ell^a+\ell^{a-1}$ for $\ell=2,3$ and $A_\ell=\ell^{a-1}$ for $\ell\ge5$. Take $B_\ell$ least subject to the congruence and $B_\ell\ge 2h_\ell/(\ell\kappa_\ell)$. The $P_K$ terms of one test need at most $A_\ell$ regular copies. For the small primes this follows by adding the orders of a cyclic group and its subgroup of nongenerators. For the large primes only membership tests remain, with first coefficient $|K|/\ell$. The $P_{K^+}$ terms fit in $B_\ell$ copies of $P_U$ because $U\le K^+$ and the coefficients in absolute value total at most $2h_\ell/(\ell\kappa_\ell)$.

At all other primes take $A_\ell=\ell^a$ and $B_\ell=\ell-2$. Here $Q_\ell=C_{\ell^a}\times\mathbf F_\ell$. We use cancellation within each test before counting copies. Along a chain of subgroups in increasing order the quotient modules form a decreasing chain inside $P_0$, as functions constant on cosets. Split this chain into successive complements and the last module. In a signed sum of the original modules, the coefficient on each layer is the corresponding prefix sum of the coefficients, with identical subgroups combined first. If these prefix sums are bounded in absolute value by $\ell^a$, then the layers with their absolute multiplicities fit into $\ell^a P_0$.

For zero-subgroup membership the expression is $P_0-\ell P_U$, and for the entire local axis $Z'$ it is $\ell^a(P_{Z'}-P_{Q_\ell})$. Both satisfy the bound. For generation of the axis subgroup $K$ of order $t=\ell^j>1$, put $J'=(\ell K)^+=K+U$ of order $\ell t$. The chain and coefficients are

$$
 \begin{array}{c|rrrr}
     &\ell K & K & J' & K^+\\ \hline
     & -t/\ell & t & t & -|K^+|/\ell .
 \end{array}
$$

If $j=a$, then $J'=K^+$ and the last two coefficients cancel. Otherwise the first three prefix sums have absolute value at most $2t\le\ell^a$. The last subtracts $\ell t$ from a number in $[0,2t]$, so its magnitude is at most $\ell t\le\ell^a$. This gives the desired splitting in all cases.

Distributing the tensor product of these decompositions shows that all the terms, with signs removed, of one product test fit as separate summands of $W$. Use $245$ copies of $W$ for the at most $2+3^5$ product tests in $J$. Remove the positive terms of $J$ as summands and add the negative terms with their signs reversed. Adding $\delta$ trivial lines restores dimension $R=245\dim W$. Before the changes the fixed dimension at order $d$ was

$$
 F(d)=245\prod_{\ell^a\Vert L}
 \left(\frac{A_\ell h_\ell}{\ell^j}
 +\frac{B_\ell\ell^{a-1}}{\ell^{\max(j-1,0)}}\right),
 \qquad j=\nu_\ell(d)
$$

with $j$ local to each factor. Indeed $Q_\ell/U$ has order $\ell^{a-1}$ and an element of order $\ell^j$ maps to one of order $\ell^{\max(j-1,0)}$. This proves (4). The $\ell$-factor is congruent to $A_\ell+B_\ell$ modulo $\ell-1$.

For $\ell\ne p$ the ratio $\dim W_\ell/(\ell^a h_\ell)$ is $1+(\ell-2)/\ell^{a+2}\le1+1/\ell^2$. At the one selected prime $\ell=p$, we have $h_\ell\ge\kappa_\ell\ell^2$ and $B_\ell\le3h_\ell/(\ell\kappa_\ell)$, hence

$$
 \dim W_\ell\le\frac{h_\ell\ell^a}{\kappa_\ell}
        (1+1/\ell+3/\ell^2).
$$

Since $\sum_\ell\ell^{-2}$ converges and $h/\kappa\le3^5LP$, we obtain $R\ll Lh/\kappa\ll L^2P$. The regular copies alone give $R\ge\delta$. This completes the proof of Lemma 2.

## 3. Encoding the scores

Put

$$
 b_s(d)=\sum_{n\mid d}\mu(d/n)s(n),\qquad c_d=X\tau(d),\qquad
 m_s(d)=\frac M{\varphi(d)}(b_s(d)+c_d)
 \quad(d\in\mathcal D).
$$

Each $m_s(d)$ is an integer in $[0,2MX\tau(L)]$. Choose the least $r\ge2$ with $2^r>2MX\tau(L)$. Write $\epsilon_{s,d,j}$ for bit $j$ of $m_s(d)$, starting at zero.

For each $e\in\mathcal D$ choose a prime $p_e\mid e$. We build an abelian group $A$ with one coordinate $z\in C_L$ and a block for each $e$, consisting of independent coordinates

$$
 h_{e,0},\ldots,h_{e,r},\qquad
 u_{e,j},v_{e,j},w_{e,j}\quad(0\le j<r)
 \qquad\text{over }\mathbf F_{p_e}.
$$

There will be a list $I$ of positions, each assigned to a block. Adjoin to $A$ one factor for each prime $\ell\mid L$,

$$
 Y_\ell=\{(y_{\ell,i})_{i\in I}\in\mathbf F_\ell^I:\sum_i y_{\ell,i}=0\}.
$$

At a position $i$ of block $e$ put $p=p_e$. Use a homomorphism $\pi_i:A\to Q$ recording $z$, the entries $y_{\ell,i}$ for all $\ell$, and $b$ linear forms in the block coordinates. Use (3) as the test $f_i$ on this projection. If $|z|\ne e$, the test is one exactly when all recorded entries apart from $z$ vanish, and zero otherwise, including the same rule when $z=0$.

At $|z|=e$ write $z=(L/e)a$ for a unit $a$ modulo $e$ and let $\lambda=a\bmod p$. We normalize the recorded field entries at $p$ by dividing by $\lambda$. This uses the unit $a$ even when $p\mid L/e$. Require $y_{\ell,i}=0$ at every $\ell\ne p$. What follows specifies precisely the vectors $w$ and signs of (3) by listing the permitted normalized entries. The unlisted inputs give zero. Indeed a generator of $T(w)$ with first entry $z$ has field entries at $p$ equal to $\lambda w$.

We suppress $e$ from the block subscripts.

### Primes 2 and 3

Use one position per bit $j$, recording the five entries $(h_j,h_{j+1},u_j,v_j,w_j)$. Require $h_0=\lambda$ at $j=0$ and $h_r=0$ at $j=r-1$. Require $y_{p,i}=u_j$ and

$$
 (h_j,h_{j+1},u_j+v_j,w_j)/\lambda
 \in\{(1,1,0,0),(1,1,0,1),(1,0,1,0),(0,0,0,0)\}.
$$

Each permitted vector has sign $+1$. There are at most $p^5$ such vectors.

### Larger primes

Record one scalar at a time. Each equality below uses one position, with the left side as the recorded scalar and sign $+1$. Each membership in $B_\lambda=\{0,\lambda\}$ uses **two** positions recording the same scalar. In both, the normalized scalar $0$ or $1$ has sign $+1$. Give the additional normalized value $2$ sign $-1$ in the first position and $3$ sign $-1$ in the second. Thus the signs sum to one in each position and both tests can be nonzero together only on $B_\lambda$. The residues $0,1,2,3$ are distinct because $p\ge5$.

Use $y_{p,i}=0$ except at the two positions recording $u_j$, where $y_{p,i}=u_j$ also at the additional negative value. Use the following list.

* Take $h_0=\lambda$ and $h_r=0$.
* For each $j$ take $h_j\in B_\lambda$, $h_j-h_{j+1}\in B_\lambda$, $w_j\in B_\lambda$, $h_{j+1}-w_j\in B_\lambda$.
* For each $j$ take $u_j+v_j-h_j+h_{j+1}=0$, $u_j\in B_\lambda$ and $v_j\in B_\lambda$.

Write $t=|I|$. Each large-prime block has $13r+2$ positions. Thus $t\ll\tau(L)\log(2LX)$.

## 4. The group and the elements

At each position $i$ pull back the module of Lemma 2 along $\pi_i$. Write $R_i,F_i,\delta_i$ for its parameters. Put

$$
 R_0=\sum_i R_i,\qquad F_0(d)=\sum_i F_i(d),\qquad
 R_1=\sum_i(R_i-\delta_i).
$$

Take the direct sum $V$ of these modules with the following further $\mathbf F_q$-spaces acted on by $A$.

1. For $d\in\mathcal D$ write $F_0(d)/(p_d-1)=a_d(P/p_d)+b_d$ by Euclidean division, $0\le b_d<P/p_d$. Use $b_d$ copies of the regular module of the additive group of $\mathbf F_{p_d}$ via $h_{d,0}$. For each $1\le j\le\max_d a_d$ also use one copy of the regular module of $\prod_{\ell\mid L}\mathbf F_\ell$ via the map

   $$
   a\longmapsto \left(\sum_{\substack{d\in\mathcal D\\p_d=\ell,\ a_d\ge j}}h_{d,0}\right)_{\ell\mid L}.
   $$

2. For each $u_{d,j}$ and $v_{d,j}$ separately take $M/(p_d-1)$ regular copies of $\mathbf F_{p_d}$ via that coordinate. Mark one copy for each coordinate.
3. Add one trivial line.

The divisibilities in Lemma 2 and $p_d-1\mid M$ give integral multiplicities. Put $G=V\rtimes A$. The derived subgroup is contained in $V$. The exponent divides $qL$ by the extension and is divisible by both $q$ and $L$.

The element $x_s$ is a translation. It has entry one in the trivial line. For each $d,j$ it has the identity basis vector in the marked copy for $u_{d,j}$ if $\epsilon_{s,d,j}=1$ and for $v_{d,j}$ otherwise. All remaining entries vanish. The stabilizer $A_s$ is given by

$$
 \begin{array}{ll}
 u_{d,j}=0 & \text{if }\epsilon_{s,d,j}=1,\\
 v_{d,j}=0 & \text{if }\epsilon_{s,d,j}=0.
 \end{array}
 \tag{5}
$$

The conjugacy class has size $[A:A_s]=\prod_{d\in\mathcal D}p_d^r$. Distinct scores give distinct bit arrays by divisor inversion. Conjugation and multiplication by a nonzero scalar preserve the support in the marked summands, so the distinguished cyclic subgroups are pairwise nonconjugate.

The trivial line rules out roots for $q\mid k$. Suppose $q\nmid k$ and put $n=\gcd(k,L)$. A root commutes with its power, so its projection $a$ lies in $A_s$ and satisfies $na=0$. For such $a$ the operator $1+a+\cdots+a^{k-1}$ on $V$ is $k$ times the averaging projection onto the $a$-fixed space. The translation part has particular solution $k^{-1}x_s$ and the kernel has size $q^{e_V(a)}$. Thus

$$
 r_k(x_s)=\sum_{\substack{a\in A_s\\na=0}}q^{e_V(a)}.
 \tag{6}
$$

For $k=d\mid L$ take $a$ supported on $C_L$ with order $d$. The translation $d^{-1}x_s$ commutes with $a$, giving a root of order $qd$.

For the size, $|A|\le L^{1+6t}$ since the product of the $Y_\ell$ has order $P^{t-1}$ and at most $5t$ other field coordinates occur. The first family of additional modules has dimension at most $P\tau(L)+P\max_d a_d\le P\tau(L)+2R_0$, since $p_d/(p_d-1)\le2$. The second family costs at most $4tM$. Thus Lemma 2 gives $\dim V\ll tL^2P$.

Together with the bound on $t$ and $q\ge2$ this proves (2).

## 5. Cancellation and recovery of the digits

Let $D(a)$ denote the fixed-space codimension in the first family of additional modules in Section 4. It depends only on the $h_{d,0}$. If just one $h_{d,0}$ is nonzero then $D(a)=b_d(p_d-1)+a_dP(1-1/p_d)=F_0(d)$, by the orbit lengths in the regular modules.

Write $f_i$ for $f_i(\pi_i(a))$ when the argument is understood. The exponent in (6) is

$$
 \begin{aligned}
 e_V(a)&=E(a)+\sum_i\delta_i f_i,\\
 E(a)&=R_1-\sum_i F_i(|\pi_i(a)|)
       +D(a)
       +M\sum_{d,j}(\mathbf1_{u_{d,j}\ne0}+\mathbf1_{v_{d,j}\ne0}).
 \end{aligned}
 \tag{7}
$$

Here $E(a)$ is an integer that can be negative. We factor out $q^{E(a)}$ in the rationals.

### The sum over residues

Fix $z$ of order $d>1$ dividing $n$, put $p=p_d$, and fix every remaining coordinate except $Y_p$. This entire factor is available since $p\mid n$ and (5) does not involve its entries. Varying it preserves each projection order because the order of $z$ is divisible by $p$. Thus $E(a)$ is fixed. At each position the test has the form $f_i=\eta_i\mathbf1_{y_{p,i}=\alpha_i}$ with $\eta_i\in\{0,1,-1\}$ independent of $Y_p$. The prescribed residue $\alpha_i$ is zero outside the active block $d$, and is the indicated $u_j$ or zero within that block. Set $D_i=q^{\delta_i\eta_i}-1$. The weight remaining after the factor $q^{E(a)}$ is taken out is $\prod_i(1+D_i\mathbf1_{y_{p,i}=\alpha_i})$.

**Lemma 3.** For prescribed $\alpha_i\in\mathbf F_p$ and rational $D_i$,

$$
 \sum_{y\in Y_p}\prod_{i\in I}(1+D_i\mathbf1_{y_i=\alpha_i})
 =
 \sum_{J\subsetneq I}p^{t-|J|-1}\prod_{i\in J}D_i
 +\mathbf1_{\sum_i\alpha_i=0}\prod_{i\in I}D_i .
 \tag{8}
$$

*Proof.* Expand the product. For a proper subset, choose all but one of the free residues arbitrarily. Their sum determines the last one. For the full subset the prescribed residues themselves must sum to zero.

### Changing the score

Swap $u_j,v_j$ wherever two score bits differ. In a block at $p_e\ge5$, also exchange the two positions for $u_j$ with those for $v_j$, matching the additional value $2$ with $2$ and $3$ with $3$. Permute the positions in every $Y_\ell$ accordingly. These operations preserve the sum conditions and $na=0$ and biject the two stabilizers. Projection orders are preserved up to this permutation. At small primes this follows because both entries are recorded together, and at larger primes the remaining linear forms use the pair only through its sum. The parameters $R_i,F_i,\delta_i$ match at exchanged positions.

At $z=0$ each test asks for all recorded entries to vanish. Hence the entire contribution at $z=0$ is independent of the score. For $|z|=d>1$ the swaps preserve each $\eta_i$ up to the same permutation, including the negative signs. Indeed the asymmetric requirement on $y_{p,i}$ is recorded only in $\alpha_i$. Permuting $J$ in (8) now proves that all proper subsets together make a contribution independent of the score, after summing over the fixed data. Call this contribution together with that for $z=0$ the background $B_0(n)$.

### The term using all positions

A negative sign in one of the paired tests forces the other test to vanish. Thus a nonzero full product in (8) requires every $\eta_i=1$. All blocks other than $d$ vanish, since every recorded entry in an inactive block must be zero and the list records each variable directly somewhere. Likewise $Y_\ell=0$ for $\ell\ne p$.

In the active block normalize by $\lambda$. At the small primes the list of four transitions in Section 3 forces the state to start at one, stay at one up to a single transition, then remain at zero. At the larger primes each state is zero or one, and the condition on $h_j-h_{j+1}$ rules out a rise because $-1$ is neither zero nor one. The two conditions involving $w_j$ allow it to take both values exactly when the next state is one, and force zero otherwise. The equation for $u_j+v_j$ gives the same four transitions. In every case the endpoint conditions force exactly one drop.

If the drop is at $j$, the earlier $w$ entries have two choices apiece and all the others vanish. By (5) one of each pair $u,v$ vanishes. Both entries vanish except at the drop, where their sum is $\lambda$. The prescribed residues sum to $u_j$ for $p=2,3$ and to $2u_j$ for $p\ge5$, owing to the two positions recording $u_j$. Hence the sum is zero exactly for a set bit $\epsilon_{s,d,j}=1$. There are $2^j$ choices for this bit and all the coordinates are killed by $n$. Summing over drops gives $m_s(d)$ choices.

For every surviving tuple all projection orders are $d$. Only $h_{d,0}$ among the initial states is nonzero, so $D(a)=F_0(d)$ in (7), and exactly one marked coordinate is nonzero. Thus $E(a)=R_1+M$. Put

$$
 H=q^{R_1+M}\prod_{i\in I}(q^{\delta_i}-1).
$$

There are $\varphi(d)$ choices of $z$ of order $d$. By divisor inversion,

$$
 \begin{aligned}
 r_k(x_s)&=B_0(n)+H\sum_{\substack{d\mid n\\d>1}}\varphi(d)m_s(d)\\
         &=B_0(n)+MH\sum_{\substack{d\mid n\\d>1}}c_d+MHs(n).
 \end{aligned}
$$

Here $H$ is a positive integer. Taking the zero score shows that the baseline $B(n)$ in (1) is a positive integer, since the zero projection in (6) contributes one. This proves Theorem 1 with $C=MH$.

## 6. Separating conjugacy classes in a permutation action

Let $G$ now be any finite group. For an embedding into a finite group $H$, write

$$
 t_x=\frac{|G|}{|C_x|}\mathbf1_{C_x},\qquad
 U_{x,k}=\operatorname{Ind}_G^H(t_x\circ f_k),\qquad
 f_k(g)=g^k,
$$

where $C_x$ is the $G$-conjugacy class of $x$. Here $f_k$ denotes a power map, replacing the local tests of Section 3. For an $H$-conjugacy class $B$,

$$
 U_{x,k}|_B=\frac{|H|}{|B|}\#\{g\in B\cap G:g^k=x\}.
 \tag{9}
$$

Indeed every element of $B\cap G$ occurs $|H|/|B|$ times in the conjugation sum, and the root count in that intersection is the same for each representative of $C_x$. In particular the $H$-average is $r_k(x)$. The difference of (9) for a pair is the class calculation in [Chen, (2.3)](https://doi.org/10.5281/zenodo.25683915), after multiplying by $|B|/|H|$.

We first give a device for putting roots in specified symmetric group classes. It uses the adjustment by cyclic coset actions in [Chen, Lemma 2.2](https://doi.org/10.5281/zenodo.25683915) simultaneously at several orders. The inversion below is the cyclic case of the usual fixed-point calculation on a finite $G$-set. For a related realization theorem, [Park, Theorem 1](https://arxiv.org/abs/1508.05667v1) realizes a fusion system on a finite $p$-group inside a finite group. Here we specify exactly which generators have the same cycle type in a symmetric group, for arbitrary finite $G$.

**Lemma 4.** A partition of the cyclic subgroups of $G$ is realized by equality of the cycle types of their generators in a faithful finite action if and only if the following conditions hold.

* Each part is a union of conjugacy orbits and consists of subgroups of one order.
* If two subgroups belong to the same part, their unique subgroups of each divisor order also belong to the same part as one another.

For $g=|G|$ and $l=\exp G$, the degree can be taken at most $g(2g+2)^{1+\Omega(l)}+g^2$, where $\Omega$ counts prime factors with multiplicity.

*Proof.* Generators of a cyclic subgroup have the same cycle type. Equality of cycle types is preserved by taking powers, and faithfulness preserves orders. This proves necessity.

For sufficiency, assign different integers $\lambda(C)$ to different parts, between $0$ and $g$. There are at most $g$ cyclic subgroups by disjointness of their generator sets. For each actual cyclic subgroup set

$$
 F(C)=g\big((2g+2)^{1+\Omega(l/|C|)}+\lambda(C)\big),\qquad
 b(C)=\sum_{\substack{K\ge C\\K\text{ cyclic}}}\mu([K:C])F(K).
$$

The latter numbers are conjugacy invariant, divisible by $g$ and strictly positive. Indeed, if $j=\Omega(l/|C|)\ge1$, the total $F$ over proper cyclic overgroups is at most $g^2((2g+2)^j+g)<g(2g+2)^{j+1}$. For $j=0$ there are none. The interval between two comparable cyclic subgroups is a divisor lattice, so $F(C)=\sum_{K\ge C}b(K)$ over cyclic overgroups.

For one representative $C$ of each conjugacy orbit take $b(C)/[N_G(C):C]$ copies of $G/C$. There are exactly $b(K)$ points with stabilizer any specified conjugate $K$ of $C$. These orbits give $F(C)$ fixed points for a generator of $C$, and a regular orbit occurs. The degree is $F(1)$. At a common order, different parts have distinct fixed point counts. Within a part all corresponding powers have equal fixed point counts by the divisor condition. These counts determine the cycle type since a $k$-th power fixes $\sum_{d\mid k}d a_d$ points when the permutation has $a_d$ cycles of length $d$. This proves the lemma.

## 7. First induction indices for a fixed group

Let $\mathcal I$ be a nonempty divisor-closed set of positive integers. The squarefree integers give the indices in [Hayani, Definition 1.1](https://arxiv.org/abs/2607.23150v1). Let $x_1,\ldots,x_a$ have order $m$ in $G$. Use the empty minimum $\infty$ and define

$$
 \gamma_{ij}=\min\{k\in\mathcal I:r_k(x_i)\ne r_k(x_j)\},\qquad
 \iota_{ij}=\min\{k\in\mathcal I:U_{x_i,k}\ne U_{x_j,k}\}.
$$

Write $P_x(f)$ for the number of $f$-th roots of $x$ of order $mf$.

### Theorem 5

A symmetric array $b_{ij}\in\mathcal I\cup\{\infty\}$ with diagonal $\infty$ occurs as $(\iota_{ij})$ for **one** embedding in a finite symmetric group if and only if

1. $b_{ij}\le\gamma_{ij}$ and $b_{ij}\ge\min(b_{ih},b_{hj})$ for all $i,j,h$,
2. $b_{ij}=\infty$ when $\langle x_i\rangle$ and $\langle x_j\rangle$ are conjugate in $G$,
3. for each finite $f=b_{ij}$ one has $P_{x_i}(f)+P_{x_j}(f)>0$.

*Proof.* If $g^k$ has order $m$, then $|g|=mf$ for $f=\gcd(k,|g|)$. For elements of order $mf$ the condition is precisely $f\mid k$ and $\gcd(k/f,m)=1$. In that case choose $u\equiv k/f\bmod m$ prime to $mf$ by the Chinese remainder theorem. The lift allows $k$ to have repeated prime factors. Raising to $u$ permutes this order stratum, preserves cycle types in any symmetric action and gives $(g^u)^f=g^k$ there. Consequently

$$
 r_k(x)=\sum_{\substack{f\mid k\\\gcd(k/f,m)=1}}P_x(f).
 \tag{10}
$$

For squarefree $k$ see [Hayani, Lemmas 2.5–2.6](https://arxiv.org/abs/2404.06804v1) for the order decomposition and induction argument. Formula (10) in this case is [Chen, Lemma 2.1](https://doi.org/10.5281/zenodo.25683915). The same formula holds within each symmetric group class, using the corresponding restricted counts on both sides.

Necessity of the first condition follows by averaging (9) and by transitivity of equality at all earlier indices. For the second, conjugating and changing a generator preserves every count in (9). To change generator, lift its exponent to a unit modulo $|G|$ and use the resulting power bijection on roots. For the third, at a first difference $k$ all strata of order $mf$ with $f<k$ give equal counts by the preceding transport and (9) at $f$. Thus some root of order $mk$ must occur.

For sufficiency, at each order $mf$ partition the indices by $b_{ij}>f$. This is an equivalence relation by condition 1. Label each cyclic subgroup of that order by the part of $i$ if its unique order-$m$ subgroup is conjugate to $\langle x_i\rangle$. This is well-defined by condition 2. Use a neutral label for the other subgroups, including all orders not divisible by $m$. At each order group together precisely the equal labels. This partition satisfies Lemma 4. Indeed passing to a divisor order still divisible by $m$ retains the same base subgroup and uses a coarser partition. The other divisor orders have only the neutral label.

Fix $i,j$ and $k\in\mathcal I$ with $k<b_{ij}$. For every $f\mid k$ the primitive counts $P_{x_i}(f),P_{x_j}(f)$ agree, by triangular induction in (10) and condition 1. At each contributing order $mf$, all the roots on both sides have the same cycle type by their labels. Hence (9) gives equality at $k$. If $k=b_{ij}$ is finite, the order-$mk$ roots on opposite sides have disjoint cycle types and at least one side is nonempty by condition 3. This proves the theorem.

For a pair with finite $\gamma$, the possible indices are exactly $f\in\mathcal I$ at most $\gamma$ with $P_x(f)+P_y(f)>0$. Finiteness rules out conjugate base subgroups. Every divisor of $\gamma$ is possible, since (10) gives unequal primitive counts at $\gamma$ and taking powers gives witnesses at its divisors. Other indices can occur. Take $G=D_{10}\times C_2\times C_3$, with the dihedral factor of order ten, $x$ a reflection and $y$ the involution of $C_2$, supported on their respective factors. There is no element of order four. Both elements have three cube roots, two of order six, and the fifth-root counts are respectively one and five. On the squarefree indices the first root difference is at $5$ and the possible induction indices are precisely $1,3,5$.

## 8. Prescribing all equality partitions

Return to Theorem 1, allowing the additional labels there. Choose any list of scores $s_i$ and corresponding elements $x_i$ with pairwise nonconjugate cyclic subgroups. At each $k\mid L$ prescribe a partition $\mathcal P_k$ of the indices.

**Theorem 6.** A single symmetric embedding realizes $\mathcal P_k$ as the equality partition of the functions $U_{x_i,k}$ for every $k\mid L$ if and only if

* $\mathcal P_k$ refines $\mathcal P_f$ whenever $f\mid k$,
* the numbers $s_i(k)$ are constant on each part of $\mathcal P_k$.

For $q\nmid k$ the induced functions at an arbitrary $k$ equal those at $\gcd(k,L)$. For $q\mid k$ they vanish.

*Proof.* All roots have order $qf$ for $f\mid L$ by the exponent condition. For $q\nmid k$ the contributing orders are $qf$ with $f\mid\gcd(k,L)$, and the distribution at each such order among cycle types is exactly the corresponding primitive distribution, by the argument for (10). For $q\nmid k$, equality at $k$ therefore forces equality at every divisor of $k$, and $U_{x_i,k}=U_{x_i,\gcd(k,L)}$. For $q\mid k$ the trivial line rules out every root of $x_i$, giving the zero function by (9). Averaging gives the second condition by (1).

Conversely label the cyclic subgroups of order $qf$ over $\langle x_i\rangle$ or its conjugates by the part of $i$ in $\mathcal P_f$. Use the neutral label otherwise, as in Theorem 5. The refinement condition gives Lemma 4. Within a part of $\mathcal P_k$, all root counts at divisors of $k$ agree, so the primitive counts agree by (10). At each contributing order all these roots have the same cycle type. Distinct parts are separated at order $qk$, where every index has a primitive root by Theorem 1.

In particular, on the squarefree indices one can simultaneously prescribe two arrays of first differences. Let $\gamma$ and $b$ be symmetric, with diagonal $\infty$ and all finite entries squarefree, with finite $\gamma$ entries greater than one. Require the minimum inequality of Theorem 5 for each array and $b_{ij}\le\gamma_{ij}$. These conditions suffice. Take $L$ divisible by every finite entry and choose $q$ larger than all of them. At each squarefree divisor $k>1$ of $L$ give distinct integers to the parts defined by $\gamma_{ij}>k$ and use those integers as scores. Give the other divisors score zero. Formula (1) realizes $\gamma$, since any earlier squarefree $k$ has $\gcd(k,L)\le k$. Theorem 5 then realizes $b$ because of the primitive roots and the extra labels for repeated rows.

## 9. Rational primes and individual residue degrees

Use the **regular** action of $G$ of Theorem 1, possibly with the extra central factor, and write $g=|G|$, $H=S_g$. Let $E/\mathbf Q$ be a Galois extension with group $H$ and $K=E^G$. Such an $E$ exists by the classical realization of symmetric groups. One may also take a monic degree-$g$ polynomial with squarefree reductions at three distinct primes larger than $g$, of factor degrees $(g)$, $(g-1,1)$ and $(2,1,\ldots,1)$ respectively. Finite fields and the Chinese remainder theorem give the polynomial. The Frobenius cycle types make the group transitive and then doubly transitive by the $(g-1)$-cycle, so its transposition gives all transpositions by conjugation.

For real coefficients $v=(v_i)$ with $\sum_i v_i=0$ use the notation

$$
 t_v=\sum_i v_i t_{x_i},\qquad U_{v,k}=\sum_i v_i U_{x_i,k},\qquad
 S_v(e)=\sum_i v_i s_i(e)\quad(e\mid L).
$$

For a rational prime $\ell$ unramified in $E$ use arithmetic Frobenius $\xi\in H$ and put

$$
 D_m(\ell;v)=\sum_{\substack{\mathfrak p\mid\ell\text{ in } K\\
                              N\mathfrak p=\ell^m}}
 t_v(\mathrm{Frob}_{\mathfrak p}(E/K)).
$$

All distinguished classes have the same size, so this is the corresponding linear combination of ordinary class counts multiplied by the fixed factor $g/|C_{x_1}|$. For $f\mid L$ let $B_f\subset H$ be the class with all cycles of length $qf$.

### Theorem 7

Fix $m\ge1$. If $S_v(e)=0$ for every squarefree $e\mid\gcd(m,L)$, then $D_m(\ell;v)=0$ for every such $\ell$. The converse holds whenever $qm\mid g$ and $g\ge 2qm$, in particular for each $m\mid L$.

If there is a least squarefree $d\mid L$ with $S_v(d)\ne0$, then $D_m(\ell;v)=0$ for every $m<d$ and

$$
 D_d(\ell;v)
 =\frac{\mu(d)|H|C}{d|B_d|}S_v(d)\,\mathbf1_{B_d}(\xi).
 \tag{11}
$$

If no such $d$ exists, all degrees vanish at every unramified rational prime.

*Proof.* The following identity works in any embedding, for any class function in place of $t_v$ and its corresponding induced power functions.

$$
 mD_m(\ell;v)=\sum_{k\mid m}\mu(k)U_{v,k}(\xi^{m/k}).
 \tag{12}
$$

One can already obtain (12) by taking the jump at $\ell^m$ in [Hayani, (2.2)](https://arxiv.org/abs/2607.23150v1) and using [Fiorilli and Jouve, Proposition 3.11, (53)](https://arxiv.org/abs/2001.05428v2) on each prime-power sum. The jump on the left before division by $\log\ell$ is $m\log\ell\,D_m(\ell;v)$. We give the orbit argument to keep track of the individual degrees.

The cycles of $\xi$ on $H/G$ correspond to primes of $K$ above $\ell$. To see this, choose a prime of $E$ giving $\xi$ and restrict its translate by $a^{-1}$ for the coset $aG$. The orbits of the decomposition group $\langle\xi\rangle$ give exactly these restrictions, by transitivity of $G$ above each prime of $K$. An orbit of length $b$ gives residue degree $b$ and relative Frobenius represented by $a^{-1}\xi^b a$, by the tower law. In the induction sum for $\xi^{m/k}$ this orbit contributes zero unless $b\mid m/k$, when its contribution is $b\,t_v(\mathrm{Frob}_{\mathfrak p}^{m/b})$. For $b\mid m$ its total coefficient is $b\sum_{k\mid m/b}\mu(k)$, giving (12).

In the regular action all elements of a given order have the same cycle type. For $q\nmid k$ the only possible contributions in (9) are on $B_f$ with $f\mid\gcd(k,L)$. There we have

$$
 U_{v,k}|_{B_f}=\frac{|H|}{|B_f|}A_f(v),\qquad
 A_f(v)=\sum_i v_i P_{x_i}(f)=C\sum_{e\mid f}\mu(f/e)S_v(e).
 \tag{13}
$$

This follows from (10) and (1), using $f\mid L$ and $\sum_i v_i=0$. All terms with $q\mid k$ vanish. Since only squarefree $k$ contribute to (12), the sufficient condition follows. At the first nonzero $d$ only $k=f=d$ can contribute, proving (11).

For the converse suppose $qm\mid g$ and $g\ge2qm$. Let $T$ be any squarefree divisor of $\gcd(m,L)$. Use a permutation with one cycle of length $qm$ and all remaining cycles of length

$$
 b_T=q^{1+\nu_q(m)}\prod_{p\mid T}p^{\nu_p(m)},
$$

where $\nu_p$ denotes the exponent of $p$. This length divides $qm$ and there is space for at least one additional cycle. By the [ordinary Chebotarev density theorem](https://arxiv.org/pdf/2012.12245v2#page=2) such a type occurs at unramified rational primes. For a proof with an effective error term see [Thorner and Zaman, Theorem 1.1](https://arxiv.org/pdf/1803.02823v3#page=2) applied to the fixed nontrivial Galois extension $E/\mathbf Q$. Its possible exceptional term $\operatorname{Li}(x^{\beta_1})$ is $o(\operatorname{Li}(x))$ since $\beta_1<1$ is fixed. For squarefree $k\mid m$ with $q\nmid k$ its $(m/k)$-th power has cycle lengths $qk$ and $q\gcd(k,T)$, possibly equal. Thus (12) at that type reads

$$
 m D_m(\ell;v)=\sum_{k\mid T}\mu(k)\frac{|H|}{|B_k|}A_k(v).
$$

If $D_m$ always vanishes, divisor inversion over all $T$ gives $A_k(v)=0$ for every squarefree $k\mid\gcd(m,L)$. A second inversion using (13) proves the converse. For $m\mid L$ the size hypotheses hold since $L\mid |A|$ and $|V|$ is divisible by $q^2$.

### Consequences for races

The space of relations at degree $m\mid L$ is therefore cut out in $\sum_i v_i=0$ by the columns at squarefree divisors of $m$. The space of relations valid **through** degree $M_0$ is cut out by the squarefree columns $e\mid L$ with $e\le M_0$, by (11). A contrast with a nonzero score only at column $2$ for $L=6$ is invisible at degree $3$ and visible at degrees $2$ and $6$.

In fact, let $V_1\supseteq\cdots\supseteq V_J$ be rational subspaces with $V_1$ the whole hyperplane $\sum_i v_i=0$. A single construction realizes $V_m$ as the space of relations through degree $m$ for every $1\le m\le J$ exactly when $V_m=V_{m-1}$ at each nonsquarefree $m$ and $\dim V_{m-1}-\dim V_m\le1$ at each squarefree $m>1$. Necessity follows from the column description above. At a drop choose one rational linear form cutting out the next subspace in the previous one. Use its integral multiple as the corresponding score column. Use zero at all other steps, take $L$ divisible by the specified steps and choose $X$ to accommodate the entries. This realizes the sequence by exact relations at every unramified rational prime, with equality tested cumulatively through each step.

Finally suppose the first nonzero column is $d$ as in (11). For fixed $E,v$, summing over the unramified rational primes gives

$$
 \sum_{\ell^m\le Z}D_m(\ell;v)
 \sim\frac{\mu(d)C}{d}S_v(d)\operatorname{Li}(Z^{1/d}).
 \tag{14}
$$

Indeed (11) and ordinary Chebotarev give this main term. For $m>d$ only $\ell\le Z^{1/(d+1)}$ occur, and the total number of primes above any one $\ell$ is bounded by $[K:\mathbf Q]$. The omitted primes ramified in $E$ affect an ideal count by at most a bounded amount. The global asymptotic (14) also follows from [Hayani, Proposition 2.2(2)](https://arxiv.org/abs/2607.23150v1), which gives an error term. In the regular embedding (13) and averaging give the common first index $d$, as in Hayani's Proposition 3.2 for pairs. The degree statements (11)–(13) give local counts before summation. No hypothesis on zeros or their independence is required.

### The criterion at arbitrary degree

Even when the size hypotheses of Theorem 7 fail, there is a finite test for every degree $m$. Write $m=q^aN$ with $q\nmid N$ and put

$$
 Q=q^{a+1},\qquad M_*=\operatorname{rad}(\gcd(N,L)),\qquad
 W_T(v)=\sum_{k\mid T}\mu(k)\frac{|H|}{|B_k|}A_k(v)
 \quad(T\mid M_*).
$$

In particular $W_1(v)=0$. For a list of cycle lengths of $\xi$, with repetitions, consider the conditions

$$
 \ell_j=Qd_j,\qquad d_j\mid N,\qquad \operatorname{lcm}_j d_j=N.
 \tag{15}
$$

When these hold, set

$$
 T=\prod_{\substack{p\mid M_*\\p^{\nu_p(N)}\mid d_j\text{ for every }j}}p .
 \tag{16}
$$

**Theorem 8.** At any unramified rational prime the value of $mD_m(\ell;v)$ is zero if (15) fails, and $W_T(v)$ otherwise. Thus the kernel at this degree is given by $W_T(v)=0$ for all attainable $T$.

There are no attainable $T$ unless $Q\mid g$. For $Q\mid g$ put $s=g/Q$ and $F_T=\prod_{p\mid T}p^{\nu_p(N)}$. To be attainable, $T$ must satisfy $F_T\mid s$. Subject to these divisibilities, write $u=s/F_T$ and $R=N/F_T$. Then $T$ is attainable exactly when

$$
 u\ge
 \begin{cases}
  1 & R=1,\\
  p^b+\mathbf1_{p\mid M_*} & R=p^b,\ b\ge1,\\
  \displaystyle\sum_{p^b\Vert R}p^b & R\text{ has at least two distinct prime factors}.
 \end{cases}
 \tag{17}
$$

*Proof.* Only squarefree $k\mid N$ can contribute in (12). The lengths after taking the $(m/k)$-th power must all be $qf$ for some $f\mid\gcd(k,L)$. As each new length is $\ell_j/\gcd(\ell_j,m/k)$, the $q$-valuation forces $\nu_q(\ell_j)=a+1$ and the other valuations force $d_j\mid N$. After powering, the lengths arising from cycle $j$ are then

$$
 q\prod_{\substack{p\mid k\\p^{\nu_p(N)}\mid d_j}}p.
$$

If some $p\mid N$ reaches its full exponent in no $d_j$, pair each $k$ omitting $p$ with $pk$. The powered cycle types agree, including the multiplicities. Either both terms vanish or both use the same $f$ prime to $p$ in (13). Their Möbius factors are opposite. This proves the necessity of the lcm condition for a nonzero contribution.

If a prime reaches its full exponent in some cycles and misses it in others, any $k$ containing that prime gives unequal lengths. Thus under (15), for a contributing $k$ every prime dividing $k$ reaches its full exponent in all cycles. Now $f=k$ and $k$ must divide $L$. Precisely the terms indexed by $k\mid T$ remain, giving $W_T(v)$. Every permutation type occurs by Chebotarev, which proves the assertion about the kernel.

The size condition $\sum_j\ell_j=g$ gives the two divisibilities. After removing $F_T$ from each $d_j$ we need positive divisors of $R$ with sum $u$ and lcm $R$. Each prime of $M_*$ still in $R$ must miss its full exponent in at least one divisor. For every prime power exactly dividing $R$ choose one divisor that contains it. Each chosen divisor is at least the product of the powers assigned to it, hence at least their sum by $ab\ge a+b$ for $a,b\ge2$. With two or more prime powers, taking those powers separately and filling out the sum with ones gives the lower bound and all larger sums. With only one power, a full divisor is required and one additional $1$ suffices whenever a second divisor is required. With $R=1$ take $u$ ones. This proves (17).

The formula also gives natural densities of the values at a fixed degree. For a given attainable $T$, sum

$$
 \prod_{d\mid N}\frac{1}{(Qd)^{a_d}a_d!}
$$

over the nonnegative multiplicities $a_d$ defining types in (15) and (16) with $\sum_d Qd\,a_d=g$. This is the density of those types, by the cycle count in $S_g$ and Chebotarev. Add the densities for coincident nonzero values $W_T(v)/m$. The remaining mass belongs to zero.

### Rank at a given degree

Put $c_k=|H|/|B_k|$. Interchanging the divisor sums in $W_T$ gives

$$
 \frac{W_T(v)}{C}=\sum_{1<e\mid T}\mu(e)S_v(e)
                     \sum_{e\mid k\mid T} c_k .
 \tag{18}
$$

Indeed $\mu(k)\mu(k/e)=\mu(e)$ for squarefree $k$. Over the nontrivial divisors of $M_*$ this is triangular with diagonal entries $\mu(T)c_T\ne0$. In the full score box the zero row and the unit rows allow the columns $S_v(e)$ to vary independently with $\sum_i v_i=0$. Thus the rank of the map from contrasts $v$ to the sequence $(D_m(\ell;v))_\ell$ is exactly the number of attainable $T>1$. For a shorter list of scores take the rank of (18) restricted to attainable $T$ and composed with $v\mapsto(S_v(e))_e$.

In particular the converse in Theorem 7 holds for all contrasts in the full box if and only if every nontrivial $T\mid M_*$ is attainable. If one is missing, setting just that transformed coordinate to one and all others to zero gives a rational counterexample by triangular inversion. For $M_*=1$ the converse always holds. Otherwise write $F=F_{M_*}$, $R_*=N/F$, and set $\rho(1)=1$ and $\rho(R)=\sum_{p^b\Vert R}p^b$ for $R>1$. A single equivalent test is

$$
 QF\mid g,\qquad \frac{g}{QF}\ge
 \max\big\{\rho(R_*),\,1+\mathbf1_{M_*\text{ has at least two prime factors}}\big\}.
 \tag{19}
$$

Indeed $T=M_*$ forces the divisibility and the first lower bound by (17), since $\gcd(R_*,M_*)=1$. If $R_*=1$ and $M_*$ has at least two prime factors, $g=QF$ makes $T=M_*/p$ impossible for any $p\mid M_*$, because the prime power left over needs one extra unit. Conversely put $h=g/(QF)$ and consider a proper nontrivial $T$. Write $B=F/F_T>1$, so $u=hB$ and $R=R_*B$. When $R_*>1$, $R$ has at least two prime factors and $\rho(R)=\rho(R_*)+\rho(B)\le h+B\le hB$. When $R_*=1$, we have $h\ge2$ and $u\ge B+1$, sufficient also in the prime-power case.

### Two boundary cases

To see the role of both size hypotheses in the converse of Theorem 7, take $L=6$, $q=5$, $X=1$, and four rows given by zero and the three coordinate vectors at $2,3,6$ in that order. Only $2,3,5$ divide $g$, and all three occur. First take $m=g/q$, so $s=N$ and $M_*=6$. Equation (17) allows only $1$ and $6$. Choose

$$
 v=(-c_2-2c_6,\ c_6,\ 0,\ c_2+c_6).
$$

Then $S_v(2)=c_6\ne0$, while $A_2=Cc_6$, $A_3=0$ and $A_6=Cc_2$. This gives $W_6(v)=0$, so the counts cancel identically at degree $m$ even though the first visible degree is $2$.

Next take $m=2^{\nu_2(g)+1}$. Here $g\ge2qm$ since $3$ and $5^2$ divide $g$. However $m\nmid g/q$ and $T=2$ is impossible. Thus the difference of the second row and the zero row vanishes at this degree despite $S_v(2)=1$.

### An extension with identities at every prime

**Corollary 9.** One can choose $E$ so that $E/K$ is unramified at all finite places. In this realization $D_m(\ell;v)$ is defined for every rational prime and vanishes for every $m,v$ at each rational prime ramified in $E$. In particular the relations and ranks above are unchanged on including all primes.

*Proof.* We arrange for every nontrivial finite inertia group of $E/\mathbf Q$ to be generated by a transposition. Retain the three squarefree patterns at primes greater than $g$ in the construction of $S_g$. Also prescribe a monic irreducible polynomial of degree $g$ at each prime at most $g$ and the polynomial $x^g-x$ at one more prime $r>g$. First choose just the nonconstant coefficients by the Chinese remainder theorem, giving a monic $f\in\mathbf Z[x]$ with $f(0)=0$.

Modulo $r$ the derivative has $g-1$ simple roots $\alpha$ in the algebraic closure, with distinct critical values $-(g-1)\alpha/g$. Thus the resultant $\operatorname{Res}_x(f'(x),Y-f(x))$ has degree $g-1$ and nonzero discriminant in $Y$ modulo $r$. Its leading coefficient and discriminant are nonzero integers. Outside their prime divisors and the primes at most $g$, every reduction of $f+c$ has at most one multiple root, and that root is double. Indeed a repeated critical point or two critical points with equal image would give a repeated root of the resultant. For each additional exceptional prime greater than $g$ avoid the at most $g-1$ bad constants from critical values. Choose $c$ by the Chinese remainder theorem subject to these restrictions and the original prescribed constants. All prescribed reductions remain squarefree.

In the splitting field an inertia element fixes every reduction of an integral root. The only possible nontrivial permutation within the reduction classes exchanges the two roots reducing to one double root. No conjugate of the regular $G$ contains a transposition since $g>2$. Thus the relative inertia groups in $E/K$ are trivial.

We use the inertia average of [Fiorilli and Jouve, (52)](https://arxiv.org/abs/2001.05428v2) on the rational side of the tower. For a rational prime ramified in $E$ fix a decomposition group $\Delta$, its inertia group $I$ of order two and a lift $\xi\in\Delta$ of arithmetic residue Frobenius. In (12) replace each $U_{v,k}(\xi^j)$, $j=m/k$, by

$$
 \frac1{|I|}\sum_{i\in I} U_{v,k}(\xi^j i).
$$

To verify the substitution consider one $\Delta$-orbit on $H/G$, corresponding to a prime of $K$ of residue degree $b$. The inertia group acts freely, and this orbit consists of $b$ inertia orbits permuted cyclically by $\xi$, by the residue degree formula in the tower. If $b\nmid j$, no lift of $\xi^j I$ fixes a coset of this orbit. If $b\mid j$, exactly one lift fixes each given coset. Conjugated into $G$ using that coset, this lift is a representative of the relative Frobenius raised to $j/b$, by triviality of relative inertia. Summing over the $b|I|$ cosets and dividing by $|I|$ gives the same contribution $b\,t_v(\mathrm{Frob}_{\mathfrak p}^{m/b})$ as in (12). The same inversion applies.

Every element of $\Delta$ normalizes $I$, hence preserves the pair of letters exchanged by its generator. Such a permutation cannot have all cycles of length $qf>2$. The remaining possibility $q=2$, $f=1$ has $A_1(v)=0$. Thus every summand of every average vanishes by (13) and the vanishing for $q\mid k$. This proves the corollary.

## 10. Verification and scope

[RootTables.lean](RootTables.lean) proves Lemma 3 for rational weights of either sign and any positive modulus. The declaration `explicit_sum` equates the weighted enumeration of residue assignments with the recursive sum over proper subsets and the term using every position. The declaration `compare_assignments` allows arbitrary changes of the prescribed residues together with a permutation of the weights. The declarations `paired_product` and `double_centre` check the two exceptional values and the doubled residue for odd moduli. The recursions in `count_paths` and `compare_scores` check the binary count and its contribution to the difference. The group construction, the passage from positions to the recursions, the permutation embeddings and the arithmetic statements are written proofs.

Run `node RootTablesChecks.mjs` with Node 22 for the [finite checks](RootTablesChecks.mjs). The script computes primary quotient orbit lengths by first return and checks the local membership and generation identities, including the layer multiplicities in small rank-two examples. It compares the polynomials in $q$ exactly at $L=2$, $X=1$. At $L=2,3,4,5,6,10,25$ and $X=1$ it sums (6) using (4) modulo $1{,}000{,}003$ over all 81 rows across those boxes. It keeps the initial states separate until evaluating the shared regular modules and checks the contributions at each fixed $z$ and the total for every divisor. It uses neither (8) nor the path counts in this enumeration.

A second part enumerates cycle types for small degrees and compares the coefficients in (12)–(13) with (15)–(17) and (19). It also checks the inertia average by direct coset enumeration for cyclic regular groups of orders three through six. These are tests on small inputs. They do not construct the number fields or formally verify the general theorems.
