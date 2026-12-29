# How long can the first mismatch wait?

## The result

Use natural logarithms and put $\ell_3 t=\log\log\log t$ for large $t$. For $i=2,3$ let $P_i(g,T)=\det(1-T\rho_i(g))$. For the pairs over $K$ below write

$$
P_{i,v}(T)=P_i(\operatorname{Frob}_v,T),\qquad
N_{\rm dist}=\min_{P_{2,v}\ne P_{3,v}} Nv .
$$

We use finite places $v$, absolute ideal norms and the Artin normalization of the reciprocal Euler polynomial. Our two representations of the absolute Galois group of $K$ are unramified at every finite place.

**Input.** As in the [README](README.md), assume the finite-image Artin correspondence of constantterm/gln at commit `9924a353b78b2920c20fdf585ae0e302d6206451` ([clauses](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/GaloisRepresentations/Artin/Statement.lean#L33-L51), [entry point](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/GaloisRepresentations/Artin/Main.lean#L11)). We use cuspidality for irreducibles and matching local parameters, with the usual compatibilities for characters, determinants and unramifiedness. Only the automorphic conclusions require this hypothesis.

**Theorem.** Fix any $c>0$ and $0<\delta<1/6$. For every sufficiently large real $X$ there are at least $X^\delta$ **distinct imaginary quadratic fields** with $|\operatorname{disc}K|\le X$ such that each field supports a pair $\pi_2,\pi_3$ on $\mathrm{GL}_{14}(\mathbf A_K)$ with all the following properties.

* Both are cuspidal with conductor ideal $(1)$, trivial central character and complex parameter $1^{\oplus14}$.
* The prime ideals with $P_{2,v}=P_{3,v}$ have natural and Dirichlet density exactly $7/9$. The polynomials are congruent modulo $3$ everywhere finite.
* At every mismatch even local character twisting cannot identify the two parameters. In particular there is no global twist relating the representations.
* There is full polynomial agreement at **every** $v\mid p$ for **every** rational prime $p\le c\log X$.

In fact the last cutoff can be replaced by

$$
y=\beta\log X\,\ell_3 X,\qquad 0<\beta<\frac{3}{16\log 2}.
$$

One can also require $|\operatorname{disc}K|>X^\delta$. For a numerical example, write $d=|\operatorname{disc}K|$ and let $\mathcal Q=d^{14}$ denote the absolute arithmetic conductor of either representation. For at least $X^{4/25}$ fields we obtain

$$
\boxed{\displaystyle
 N_{\rm dist}>\frac{27}{100}\log d\,\ell_3 d,\qquad
 N_{\rm dist}>\frac{1}{52}\log\mathcal Q\,\ell_3\mathcal Q .}
$$

### What is counted

Set

$$
a=7^7=823543,\quad b=6^6=46656,\quad
M=\left\lfloor (X/a)^{1/6}\right\rfloor,\qquad
F(m)=a m^6-b=d_m u_m^2
$$

with $d_m$ positive squarefree and $u_m>0$ for $m\ge1$. Use all **eligible** $m$, meaning $1\le m\le M$ and $m\equiv\pm1\pmod 6$. For $p\ge5$ let

$$
\Omega_p=\{t\in\mathbf F_p:\text{every irreducible factor of } x^7-x-t
                    \text{ has degree prime to }3\},\qquad
\alpha_p=\frac{|\Omega_p|}{p}.
$$

Let $\mathcal F(X,y)$ be the set of fields $\mathbf Q(\sqrt{-d_m})$ for eligible $m$ with $m\bmod p\in\Omega_p$ for all $5\le p\le y$. Products and sums indexed by $p$ run over rational primes. We will prove, uniformly for $7\le y\le\beta\log X\,\ell_3 X$ with $\beta$ as above,

$$
\boxed{\displaystyle
 |\mathcal F(X,y)|=(1+o(1))\,\frac M3\prod_{5\le p\le y}\alpha_p,\qquad
 \alpha_p=\frac59+O(p^{-1/2}).}
\tag{1}
$$

For $y\le c\log X$ the relative error in the field count is $O_c(X^{-\kappa_c})$. One may take

$$
k_c=\lceil 6c\rceil+1,\qquad \kappa_c=\frac{1}{192\,k_c\,2^{k_c}}.
$$

This is an asymptotic for the specified construction. The cutoff $m\le M$ itself limits the field exponent to $1/6$.

The proof has two levels. In Section 4, a single condition from the Chinese remainder theorem (CRT) gives every $c+\delta<1/6$, using the prime number theorem for the size of a primorial. To remove the cost $c$ in the exponent, we count all the acceptable residues using point counts on curves and repeated Cauchy–Schwarz. The same elementary spacing estimate works for both counts. Section 4 also gives a finite bound for a prescribed prime cutoff and target count.

## 1. The fields and the local test

Write $L_m$ for the splitting field of $f_m=x^7-x-m$. At each root $r$ of $f_m'$ one has $r^6=1/7$ and $f_m(r)=-6r/7-m$. Hence the resultant with the derivative is $7^7\prod_r f_m(r)=F(m)$, and the discriminant is $D=-F(m)$ by the sign $(-1)^{21}$. It is negative and coprime to $42m$ by reduction modulo each prime divisor of $42m$. Since $F(m)\equiv3\bmod 4$, $u_m$ is odd and $d_m\equiv3\bmod 4$. Thus

$$
K_m=\mathbf Q(\sqrt D)=\mathbf Q(\sqrt{-d_m}),\qquad
\operatorname{disc}K_m=-d_m,\qquad d_m<a m^6\le X.
$$

Two such fields are isomorphic exactly when their labels $d_m$ agree, by the quadratic discriminant formula. No squarefreeness of $F(m)$ is assumed.

Modulo $2$ the polynomial $x^7+x+1$ has no root in $\mathbf F_4$ or $\mathbf F_8$. For nonzero $x$ in these fields one has respectively $x^7=x$ and $x^7=1$, and zero is no root. This excludes all factors of degrees $1,2,3$ and proves irreducibility in degree seven, also over $\mathbf Q$ by reduction. Modulo $3$ one may take $m=1$ since changing its sign negates the roots. There are no linear roots. For $x\in\mathbf F_9^\times$ one has $x^7=x^{-1}$, so the roots there are exactly the roots of $x^2+x-1$, irreducible over $\mathbf F_3$ since its discriminant is $2$ there. The reduction is separable with just one quadratic factor, leaving an irreducible quintic.

Consequently rational Frobenius gives a $7$-cycle and an element of type $(2,5)$, whose fifth power is a transposition. The translates of the transposition by the cycle connect all seven letters since the step between its endpoints is nonzero modulo seven. Edge transpositions on a connected graph generate the symmetric group. The Galois group is $S_7$, and the Vandermonde determinant cuts out $K_m$ by the sign, giving $\operatorname{Gal}(L_m/K_m)=A_7$.

For $p\mid D$ a multiple root satisfies $x^6=1/7$ and hence $x=-7m/6$, and $f_m''(x)=42x^5$ is nonzero there. There is just one double root and all others are simple. Inertia acts within the sets of roots with equal reduction. Thus at worst it can swap the two above the double root. At $p\nmid D$ all reductions are distinct. In either case the intersection of inertia with $A_7$ is trivial, proving finite unramifiedness over $K_m$.

Here is the exact local test, including primes dividing $D$. For $v\mid p$ in $K_m$ the residue degree $f_v$ is one or two. A Frobenius in $L_m/K_m$ acts on the distinct reductions by the $p^{f_v}$-power map. The simple roots lift uniquely among the seven roots. The double root, if present, is rational over $\mathbf F_p$ and the action on its two lifts has order at most two. A cycle on simple reductions of degree $j$ over $\mathbf F_p$ becomes cycles of length $j/\gcd(j,f_v)$. Therefore for $p\ge5$

$$
3\nmid\operatorname{ord}(\operatorname{Frob}_v)
\quad\Longleftrightarrow\quad m\bmod p\in\Omega_p
\qquad(v\mid p).
\tag{2}
$$

The types at $2,3$ already have order prime to three. At $7$ Frobenius sends a root to itself plus $m$, so $\alpha_7=1$. At every $p\ge5$ the choice $t=0$ works since $x(x^6-1)$ is separable there and $p^2\equiv1\bmod6$, so all roots lie in $\mathbf F_{p^2}$. In particular all $\alpha_p$ are positive.

## 2. From the local test to cusp pairs

Use the two subset characters of the README. Let $R_j$ be the permutation character on $j$-subsets of seven letters, restricted to $A_7$, and let $\chi_j=R_j-R_{j-1}$ for $j=2,3$. For $1\le i,j\le3$ the inner product of $R_i,R_j$ counts orbits on ordered pairs of subsets. There are $\min(i,j)+1$ intersection sizes. Each gives one orbit even under $A_7$ because among the four membership regions at least one has two letters and its transposition stabilizes the pair. Taking differences gives norm one and mutual inner product zero. The degrees are $\binom72-7=14$ and $\binom73-\binom72=14$. An integral virtual character of norm one is a signed irreducible by orthonormality, and the positive degrees fix the signs. The corresponding representations $\rho_2,\rho_3$ have trivial determinant since $A_7$ is perfect.

For cycle counts $c_j$ the fixed subset counts are

$$
R_1=c_1,\qquad R_2=\binom{c_1}{2}+c_2,\qquad
R_3=\binom{c_1}{3}+c_1c_2+c_3 .
$$

These follow by taking unions of cycles. Omitting fixed points, the even types of order prime to three are $1,2^2,4\,2,5,7$, giving common traces $14,2,0,-1,0$. On $3,3\,2^2,3^2$ the trace pairs are respectively $(2,-1),(2,-1),(-1,2)$. These exhaust the even types. The first set is closed under taking powers, so Newton's identities give equality of the full polynomials there. The other types already differ at the first trace. Their counts are $70,210,280$ by $7!/\prod_j(j^{c_j}c_j!)$. Chebotarev over $K_m$ gives exactly

$$
1-\frac{70+210+280}{2520}=\frac79
$$

for full matching, and ensures $N_{\rm dist}$ exists. All coefficients are integers, being rational by the power traces and algebraic integers by finite order. Every cube in $A_7$ has order prime to three, since no cycle length can be divisible by nine. Reducing the eigenvalue product modulo a prime over three gives $P_i(g,T)^3\equiv P_i(g^3,T^3)\pmod3$ for the integral polynomials. Equality on cubes and injectivity of cubing in $\mathbf F_3[T]$ give the claimed congruence.

Inflate the two irreducibles through the quotient $A_7$ of the absolute Galois group of $K_m$ and apply the stated input. This gives the two cuspidal representations, conductor ideals $(1)$ and trivial central characters. The complex parameters are trivial in dimension fourteen because the absolute Galois group at a complex place is trivial. A twist identifying the parameters at a mismatch would have to be unramified by inertia. Equality of determinants forces its Frobenius scalar to have fourteenth power one, impossible since the absolute traces are $2$ and $1$. This also rules out global twists. By (2), the residue conditions defining $\mathcal F(X,y)$ give exactly the desired agreement through $y$ for the parameter in question.

## 3. A determinant bounds collisions

Here and in the counting arguments, eligibility means the congruence condition on positive integers, with the upper bound indicated separately. A common label $d$ gives the Pell-type equation

$$
(7^4 m^3)^2-7d u^2=7b .
$$

There is no square degeneracy here. We have $d\equiv3\bmod4$ and $7\nmid d$, so $d$ is nonsquare and $7d$ has odd valuation at seven. The next estimate even works without either nonsquare condition.

Suppose $m<n$ and

$$
d u^2+b=a m^6,\qquad d v^2+b=a n^6
$$

in positive integers. Write $x=m^3$, $z=n^3$, $s=xv$, $t=zu$. Cross multiplication gives

$$
d(s^2-t^2)=b(z^2-x^2)>0.
$$

In particular $\Delta=s-t$ is a **positive integer**. Since $d u^2\ge(a-b)x^2$ and $2dt\Delta\le d(s+t)\Delta<bz^2$, squaring gives

$$
4(a-b)d\Delta^2 x^2 z^2\le (2dt\Delta)^2<b^2 z^4 .
$$

Here $b^2<4(a-b)\cdot701$. Cancelling proves the uniform gap

$$
\boxed{d\Delta^2 m^6<701 n^6.}
\tag{3}
$$

There are two useful ways to extract more information from this inequality.

**Common multiples.** If $Q$ divides both parameters, then $Q^3\mid\Delta$. So $3n\le Qm$ is impossible in a collision, since $3^6=729>701$. In particular the eligible multiples of $Q$ in $[3M/Q,M]$ give distinct fields.

**Injectivity on $[T,4T]$.** There is a second integer that controls the size of the determinant. Put

$$
P=a xz-d uv.
$$

It is positive since $(d uv)^2=(a x^2-b)(a z^2-b)<a^2 x^2 z^2$. The identity

$$
P^2-ad\Delta^2=(a x^2-d u^2)(a z^2-d v^2)=b^2
$$

follows by expansion. In particular $P>b$. The two positive factors $P-b,P+b$ have product divisible by $a=7^7$. As $7\nmid 2b$, one of the factors is divisible by all of $7^7$. For eligible parameters $m,n$, all of $x,z,d,u,v$ are odd. Thus $P$ and both factors are even. It follows that $P+b\ge 2a$, giving

$$
d\Delta^2=\frac{P^2-b^2}{a}\ge4(a-b)
=3107548>701\cdot4^6 .
$$

By (3), **every collision has $n>4m$**. In particular a dyadic interval has multiplicity at most **one**.

### A uniform bound over the whole range

From **any** set of eligible $m\le M$ one can retain distinct fields after discarding at most

$$
\left\lceil M^{1/7}\right\rceil^6
\tag{4}
$$

parameters. Keep those with $d_m m^6\ge176 M^6$. The determinant of a collision is even by oddness of its four entries, hence $\Delta^2\ge4$. By (3) and $4\cdot176>701$, no retained parameter can collide with a larger one up to $M$.

We give the finite count behind (4). Modulo three we have $d_m u_m^2\equiv1$, so $d_m\equiv1\bmod3$. Together with $d_m\equiv3\bmod4$ and $7\nmid d_m$, this puts the labels in the sequence $19,31,43,\ldots$. In particular the number of possible labels below an integer $U\ge0$ is at most $\lfloor U/12\rfloor$, since each has the form $12j+7$ with $j\ge1$.

For every positive integer $T$, at most $U/9$ eligible $m\ge T$ satisfy $d_m m^6<U T^6$. Induct on $U$ simultaneously for all $T$. For $U\le3$ the set is empty. For $U\ge4$ there are at most $U/12$ in $[T,2T]$ by injectivity and $d_m<U$. Beyond $2T$ apply the induction hypothesis with $2T$ and $V=\lceil U/64\rceil$, since $UT^6\le V(2T)^6$. For $U\ge4$ we have $4V\le(U+63)/16<U+1$, so integrality gives $4V\le U$. This gives at most $U/12+V/9\le U/9$ in total.

Take $B=\lceil M^{1/7}\rceil$, $T=2B^6$, $U=3B^6$. Then $176M^6\le176B^{42}\le UT^6$. Below $T$ there are at most $\lfloor(T+1)/3\rfloor$ eligible parameters. Indeed each block $3j,3j+1,3j+2$ contains exactly one, and the first entry is always ineligible. The loss from $T$ onwards is at most $\lfloor U/9\rfloor$. Adding gives at most $\lfloor(2B^6+1)/3\rfloor+\lfloor B^6/3\rfloor\le B^6$, proving (4).

## 4. A short proof with the primorial

For $y\ge7$ impose only the sufficient condition

$$
Q\mid m,\qquad Q=\prod_{\substack{5\le p\le y\\p\ne7}}p
    =\frac{\exp(\vartheta(y))}{42},\qquad
\vartheta(y)=\sum_{p\le y}\log p .
$$

This works by Section 1. Since $Q$ is coprime to six, all eligible multiples of $Q$ take the two forms $Q(6i+1),Q(6i+5)$ with $i\ge0$. There are $M/(3Q)+O(1)$ up to $M$. For a finite lower bound put

$$
H=\left\lfloor\frac{M}{6Q}\right\rfloor,\qquad
L=\left\lfloor\frac{3H}{Q}\right\rfloor+1 .
$$

Keep the two parameters for each $L\le i<H$. They are at most $6QH\le M$ and greater than $6QL$. For any two of them $m<n$ one has $3n\le18QH\le6Q^2L<Qm$. Thus Section 3 gives **$2\max(0,H-L)$ distinct fields**. The loss from counting just these complete blocks is $O(1+M/Q^2)$, small even when the progression is too thin to use (4).

For fixed $0<c<1/6$ take $y=c\log X$. The prime number theorem gives $\vartheta(y)=y+o(y)$, hence $Q=X^{c+o(1)}$, $H\to\infty$ and $L=o(H)$. This construction alone gives

$$
(1+o(1))\,14M\exp(-\vartheta(y))=X^{1/6-c+o(1)}
$$

distinct fields, sufficient for any $\delta<1/6-c$. The next two sections improve the tradeoff by using the full sets $\Omega_p$.

### An explicit version without a prime number theorem

Here is a sufficient finite test for a target of $N$ distinct fields. For integers $y\ge7$ and $N\ge1$ it suffices that

$$
\boxed{X\ \ge\ 7^7\big(4^y(N+2)\big)^6 .}
$$

This time impose divisibility by **all** primes $5\le p\le y$, including seven. Denote their product by $q$. We show $6q\le4^y$ by proving the same upper bound for the product of any selection of distinct primes at most $y$.

Use strong induction on $y$, the empty product being immediate. For $y\ge2$ write $i=\lceil y/2\rceil$, $j=\lfloor y/2\rfloor$. The primes up to $i$ contribute at most $4^i$ by induction. Each selected prime above $i$ divides $\binom{y}{i}$ because it divides $y!$ and is coprime to both $i!$ and $j!$. Their product divides the binomial coefficient by pairwise coprimality. Every entry in row $y\ge1$ of Pascal's triangle is at most $2^{y-1}$ by induction from row one, adding adjacent entries with zeros outside the row. The total product is at most $4^i2^{y-1}\le4^y$ since $2i\le y+1$.

Now $M\ge4^y(N+2)$, so $H=\lfloor M/(6q)\rfloor\ge N+2$. With $L=\lfloor3H/q\rfloor+1$ we have $2L\le H+2$ as $q\ge7$. The same complete blocks as above supply $2(H-L)\ge N$ distinct labels. This part of the proof, through the finite arithmetic count, is checked in Lean.

## 5. Local independence for translated polynomials

We give the details needed for the growing number of shifts below. All constants in this section are absolute. First, the proportion of permutations in $S_7$ of order prime to three is $\theta=5/9$. An order divisible by three requires a $3$-cycle or a $6$-cycle. The expected number of $3$-cycles is $1/3$, and the proportion with two is $1/(2\cdot3^2)$. A further disjoint proportion $1/6$ have a $6$-cycle. These follow from counting cycles on chosen letters. The excluded proportion is $1/3-1/18+1/6=4/9$. This calculation concerns rational specializations. The density $7/9$ in Section 2 concerns primes of the quadratic field.

### A uniform point count

Take $p\ge11$, $A\in\mathbf F_p^\times$ and $b_1,\ldots,b_h\in\mathbf F_p$. Consider the $h$ polynomials

$$
x^7-x-(At+b_i)
$$

over $\mathbf F_p(t)$. Suppose their finite branch sets in the $t$-line over $\overline{\mathbf F}_p$ are pairwise disjoint. For each unbranched $t\in\mathbf F_p$ write $g_t$ for the tuple of Frobenius conjugacy classes. For any real class function $\Phi$ on $G=S_7^h$ we claim

$$
\left|\frac1p\sum_{t\ {\rm unbranched}}\Phi(g_t)
 -\frac1{|G|}\sum_{g\in G}\Phi(g)\right|
 \le C_0^h \|\Phi\|_\infty p^{-1/2}.
\tag{5}
$$

To see the Galois group, work first over $\overline{\mathbf F}_p$. Each map $x\mapsto(x^7-x-b_i)/A$ is separable of degree seven, so the extension of rational function fields has degree seven. In particular each polynomial is irreducible over $\overline{\mathbf F}_p(t)$ and the geometric group is transitive in each coordinate. The six critical points $r$ satisfy $7r^6=1$ and are simple, and their images $(-6r/7-b_i)/A$ are distinct. Each finite branch point has one point of index two with all other points unramified. Infinity is totally ramified in this degree-seven map.

The simultaneous splitting group embeds in $S_7^h$, whose order is prime to $p$, so all ramification is tame. In the Galois closure the cycle lengths of a tame inertia generator on the sheets are the ramification indices over the algebraically closed constant field. Thus each finite inertia generator is a transposition in one coordinate only. The normal subgroup generated by all finite inertia is the whole geometric group. Otherwise the quotient would give a connected tame cover of the projective line of degree $e>1$ branched at most at infinity. Riemann–Hurwitz would give $2g-2\le-2e+e-1<-2$. In each coordinate the generating transpositions therefore form a transitive group and generate $S_7$ by the connected graph argument. As each generator acts in just one coordinate the full group is $G$. The arithmetic group contains the geometric one and embeds in the same $G$, so they coincide. In particular the splitting cover is geometrically connected over $\mathbf F_p$.

Let $Y$ be its smooth projective curve, of degree $N=5040^h$ over the line. All deck transformations are defined over $\mathbf F_p$ by equality of the two groups. Write $\operatorname{Frob}_p$ here for the arithmetic Galois action on geometric points. There are at most $6h+1$ geometric branch points including infinity, so $2g(Y)-2\le(6h-1)N$ by Riemann–Hurwitz. For each $g\in G$, the number of points $P\in Y(\overline{\mathbf F}_p)$ satisfying $\operatorname{Frob}_p P=gP$ is $p+1+O(2g(Y)\sqrt p)$ by Hasse–Weil on the twist. Indeed $g^{-1}\operatorname{Frob}_p$ is the descent action for a form of $Y$ by finite Galois descent. The cocycle condition over the extension of degree $\operatorname{ord}(g)$ follows from commutation with Frobenius and $g^{\operatorname{ord}(g)}=1$. The form has the same geometric genus, and its rational points correspond to the fixed points of this action.

Omit the branch fibers and infinity, at a cost at most $(6h+1)N$ points for each $g$. Weight the remaining counts by $\Phi(g)$ and sum over $g$. Each unbranched rational fiber contributes $N\Phi(g_t)$, since the deck action on its geometric points is simply transitive and the elements obtained from different points are conjugate. Inverting the permutation convention has no effect on conjugacy classes in $S_7^h$. After division by $pN$, the error is at most

$$
\|\Phi\|_\infty\left(\frac{2g(Y)}{\sqrt p}+\frac{1+(6h+1)N}{p}\right).
$$

This proves (5), since $O((h+1)5040^h)$ is bounded by an absolute constant to the power $h$.

Using $h=1$ with the order condition, and allowing the at most six exceptional values, gives $\alpha_p=\theta+O(p^{-1/2})$. Positivity at every prime and this estimate imply $\inf_{p\ge5}\alpha_p>0$. Define the real functions

$$
Z_p(t)=\frac{\mathbf 1_{\Omega_p}(t)}{\alpha_p}-1 .
$$

They have mean zero and are bounded in absolute value by an absolute $B_0\ge1$.

### The complete averages used below

For a finite set, $\mathbb E$ denotes the uniform average unless a different probability law is specified. For $k\ge1$ put $h=2^k$. For every $p\ge5$, $A\ne0\bmod p$ and $b_0\in\mathbf F_p$,

$$
\left|
\mathbb E_{t,w_1,\ldots,w_k\in\mathbf F_p}
  \prod_{\omega\in\{0,1\}^k}
  Z_p\big(A(t+\omega\cdot w)+b_0\big)
\right|
\le C_1^h p^{-1/2}.
\tag{6}
$$

For $p\ge11$ fix $w$. A collision between two of the $h$ branch sets imposes a prescribed value on $A(\omega-\omega')\cdot w$ for one of at most $36$ differences of critical values. At least one coefficient is nonzero, so at most a fraction $36\binom h2/p$ of $w$ are exceptional, even counting differences in the algebraic closure. Bound their contribution using $B_0^h$.

Otherwise use (5) for the product of the functions $\mathbf 1_{3\nmid\operatorname{ord}(g_i)}/\alpha_p-1$ on the factors, with at most $6h$ branched $t$ added back at cost $6h B_0^h/p$. The group mean is $(\theta/\alpha_p-1)^h=O(C_2^h p^{-h/2})$ by independence in $G$. Combining the bounds proves (6), absorbing polynomial factors in $h$ into $C_1^h$. Enlarging $C_1$ handles $5,7$ by the trivial bound. In particular (6) has controlled dependence on $k$.

## 6. Averaging over the parameter interval

We first bound centered products in an interval of length $J$ with $J=M/6+O(1)$. This allows the substitutions $m=6t+r$ for $r=1,5$. For a set $S$ of primes in $[5,y]$ write

$$
D(S)=\mathbb E_{t\in I}\prod_{p\in S} Z_p(6t+r),\qquad
q_S=\prod_{p\in S}p
$$

where $I$ is any interval of $J$ consecutive integers. Let $Y_0=\log J$, $Y_1=\log\log J$, $Y_2=\log\log\log J$. In this section $y=O(Y_0 Y_2)$ and $s=\#\{5\le p\le y\}=O(Y_0Y_2/Y_1)$ by the prime number theorem. The constants in these estimates may depend on a fixed upper bound for $y/(Y_0Y_2)$.

**Interval estimate.** Fix $0<\lambda<1/\log 2$. Uniformly over nonempty $S$ with

$$
\log q_S\le \lambda Y_0Y_2 ,
\tag{7}
$$

we have $|D(S)|\le\exp(-E)$ for an $E=E(J)$ with $E/(1+s)\to\infty$. If $\log q_S\le C Y_0$ for a fixed $C$, the estimate holds with $E=\epsilon_C Y_0$ for some $\epsilon_C>0$.

For $\log q_S\le Y_0/2$ the average over a complete period is zero by CRT. The remainder contributes at most $B_0^s J^{-1/2}$. For larger products we prove the estimate by shifts.

Choose fixed $0<\eta<1/6$ and $a_0<1/\log 2$ such that $\lambda<(1-3\eta)a_0$. Take $k=\lceil a_0Y_2\rceil$ and $h=2^k$. For the fixed-$C$ version take any fixed $0<\eta<1/6$ and fixed integer $k\ge1$ with $C<(1-3\eta)k$, again with $h=2^k$. Factor

$$
q_S=R q_1\cdots q_k,\qquad
J^\eta\le R\le J^{2\eta},\qquad q_i\le J^{1-3\eta}.
\tag{8}
$$

Indeed multiply successive prime factors until the product $R$ first reaches $J^\eta$, with overshoot at most $y=J^{o(1)}$. Fill the remaining groups greedily up to $J^{1-3\eta}$. Each closed group before the last has log size at least $(1-3\eta)Y_0-\log y$. Needing more than $k$ groups would contradict (7) and the strict slack in $a_0$, or the fixed-$C$ bound, for large $J$. Allow empty groups with $q_i=1$. In particular $Rq_i\le J^{1-\eta}$ for every $i$.

### Shifts that leave one group fixed at a time

Define $G_j(t)$ as the product of $Z_p(6t+r)/B_0$ for $p\mid q_j$, and define $G_0$ in the same way for $R$. All are real of absolute value at most one. At step $j$ average over independent shifts $q_j u,q_j u'$ with $0\le u,u'<R$. The complete list of residues for each shift modulo $R$ costs a displacement at most $J^{1-\eta}$.

More explicitly, for the first $j$ pairs of shifts form the list $\mathcal H_j$ of $2^j$ sums obtained by choosing one shift in each pair, with repetitions retained and $\mathcal H_0=(0)$. Put

$$
A_j=\mathbb E_{\text{first }j\text{ pairs}}\mathbb E_{t\in I}
   \prod_{w\in\mathcal H_j}
   \left(G_0(t+w)\prod_{i>j}G_i(t+w)\right),
$$

where the inner group indices go up to $k$. Thus $D(S)=B_0^{|S|}A_0$. At step $j$ replace the preceding integrand by its average over $t+q_j u$ for $0\le u<R$. Translating an interval changes its normalized sum by at most $2J^{-\eta}$ for a function bounded by one. All factors $G_j$ are unchanged by this shift, so Cauchy–Schwarz in $t$ and the previous shifts bounds the square of the shifted average by $A_j$. Indeed the $G_j$ factors drop out by their absolute bound, and expanding the square of the $u$-average duplicates all remaining factors with independent $u,u'$. This also proves $A_j\ge0$ for $j\ge1$. Therefore

$$
|A_{j-1}|\le |A_j|^{1/2}+2J^{-\eta}.
$$

Iterating with subadditivity of square roots gives

$$
|A_0|\le |A_k|^{1/h}+k(2J^{-\eta})^{1/h}.
\tag{9}
$$

Only the $R$-periodic function $G_0$ remains. Replace the interval average by a complete average modulo $R$, with error at most $2R/J$. Modulo $R$ the first chosen shift in each pair and the difference of the two shifts are independent uniform residues since $(q_j,R)=1$. Absorb the sum of the first choices into the uniform $t$. The resulting average is a product over $p\mid R$ of (6) divided locally by $B_0^h$, by CRT. Thus with $s_R$ the number of primes in $R$,

$$
|A_k|\le 2R/J+C_1^{h s_R}R^{-1/2}.
$$

Here $h\ll Y_1^{a_0\log 2}$ with $a_0\log 2<1$, or $h$ is fixed. In both cases $h s=o(Y_0)$ since $Y_2=\log Y_1$. Consequently $|A_k|\le J^{-\eta/3}$ for large $J$, by (8). From (9),

$$
|D(S)|\le B_0^s(1+2k)\exp\left(-\frac{\eta Y_0}{3h}\right)
          \le \exp\left(-\frac{\eta Y_0}{4h}\right)
$$

for large $J$, since $h(s+\log(1+2k))=o(Y_0)$. This proves both interval estimates.

### From products to the event that all primes pass

Let $I_p(t)=\mathbf 1_{\Omega_p}(6t+r)$, $A_{\star}=\prod_{5\le p\le y}\alpha_p$ and $W=\prod_p I_p$ with the same prime range. Compare the interval average with an independent model, denoted $\mathbb E_{\star}$, in which the $I_p$ are independent Bernoulli variables of means $\alpha_p$. In the remaining formulas abbreviate $Z_p(6t+r)$ to $Z_p$ in the interval model and use the same expression $Z_p=I_p/\alpha_p-1$ in the independent model.

If $y\le c\log X$, we have $\log q_S\le\vartheta(y)=O_c(Y_0)$ for every subset. Expanding $W=A_{\star}\prod_p(1+Z_p)$ gives

$$
\mathbb E_I W=A_{\star}(1+O(2^s e^{-\epsilon_C Y_0}))
             =A_{\star}(1+O_c(J^{-\epsilon_C/2})).
\tag{10}
$$

For the longer range we use a polynomial of lower degree. Applying (7) to every subset would require room for the full log primorial $\vartheta(y)\sim y$, giving the range $\beta<1/(6\log 2)$. We can truncate the expansion at a degree just above $(8/9)s$. This improves the cutoff constant by a factor $9/8$. Assume $\log X\le y\le\beta\log X\,\ell_3 X$ with $\beta<3/(16\log 2)$. Fix numbers $\tau,\rho$ such that

$$
\frac49<\tau,\qquad 2\tau<\rho<1,\qquad 6\beta\rho<1/\log 2 .
$$

For $|S|\le \rho s$, the prime number theorem gives

$$
\log q_S\le \rho s\log y\le(\rho+o(1))y
 \le(6\rho\beta+o(1))Y_0Y_2 .
$$

Here $Y_0=(\log X)/6+O(1)$ and $Y_2=\ell_3 X+o(1)$. Thus (7) holds for some fixed admissible $\lambda$ for all these subsets.

Let $l=\lfloor\tau s\rfloor$ and set

$$
P=A_{\star}\sum_{|S|\le l}\prod_{p\in S}Z_p,\qquad
b_{\star}=\Pr_{\star}\left(\sum_p(1-I_p)\le l\right).
$$

On the all-success event $W=1$ we have $P=b_{\star}$, by expanding the probability according to the set of failures and using $Z_p=(1-\alpha_p)/\alpha_p$ on success. Also

$$
\mathbb E_{\star} P^2=A_{\star} b_{\star} .
$$

Indeed distinct subsets are orthogonal by centering and independence, and $\mathbb E_{\star} Z_p^2=(1-\alpha_p)/\alpha_p$. The mean failure count is $(4/9+o(1))s$ by Section 5. For some $\xi>0$ one has $1-b_{\star}\le e^{-\xi s}$ for large $X$. To check this, multiply the exponential moments for a fixed small $z>0$ and use $1+x\le e^x$. The probability of more than $l$ failures is at most

$$
\exp\left(-z\tau s+(e^z-1)\sum_p(1-\alpha_p)\right),
$$

whose exponent is negative by a fixed multiple of $s$ for sufficiently small $z$.

Write $V=P/b_{\star}$. Pointwise on the Boolean cube,

$$
\left(1-\sum_p(1-I_p)\right)V^2\ \le\ W\ \le\ V^2.
\tag{11}
$$

Both bounds equal one on success. On failure the lower bound is nonpositive. The independent-model upper mean is $A_{\star}/b_{\star}$ and the mass of $V^2$ on failure is $A_{\star}(1/b_{\star}-1)$. Hence the lower mean is at least $A_{\star}-s A_{\star}(1/b_{\star}-1)$.

Both means transfer to the interval with additive error $\exp(O(s)-E)$. Here are details to track all coefficients. The two bounding polynomials have degree at most $2l+1\le\rho s$ for large $s$. Expand them in $Z_p$, using

$$
1-I_p=1-\alpha_p-\alpha_p Z_p,\qquad
Z_p^2=(\alpha_p^{-1}-2)Z_p+(\alpha_p^{-1}-1).
$$

Each repeated factor can be reduced by the second identity on both probability spaces. The coefficient absolute sum before reduction is $O((s+1)4^s)$ since $A_{\star}\le1$ and $b_{\star}\ge1/2$. Each monomial needs at most $2l+1$ reductions along each branch, each increasing the absolute sum by at most a fixed factor by $\inf\alpha_p>0$. The resulting multilinear coefficient absolute sum is $\exp(O(s))$. The constant terms have identical averages, and every other monomial has independent mean zero and interval mean bounded by $e^{-E}$. This proves the transfer claim. Since $A_{\star}\ge\exp(-O(s))$ and $E/(1+s)\to\infty$, (11) proves

$$
\mathbb E_I W=A_{\star}(1+o(1)).
\tag{12}
$$

All estimates are uniform in the indicated ranges. In the longer range the relative error is even $O(e^{-\xi' s})$ for some $\xi'>0$ depending on the fixed slack in $\beta$.

## 7. The field count and the first distinguishing norm

Adding the two parameter intervals for $r=1,5$ in (10) and (12) counts $(1+o(1))M A_{\star}/3$ eligible parameters. Their lengths sum to $M/3+O(1)$. The lower bound $A_{\star}\ge\exp(-O(s))=M^{-o(1)}$ shows that the loss (4) is at most a fraction $M^{-1/7+o(1)}$ of this count. This proves (1), including the power saving for $y\le c\log X$, since $M\asymp X^{1/6}$.

For the explicit exponent in the introduction, take $k=k_c$, $\eta=1/(4k)$ and $C=6c+1/8$. Then $k\ge2$ and $C<k-3/4=(1-3\eta)k$. For $y\le c\log X$ the prime number theorem at $c\log X$ gives $\log q_S\le(6c+o(1))Y_0$ for every subset. The interval estimate gives $\epsilon_C=\eta/(4\cdot2^k)$, so the error in (10) is $O_c(X^{-\epsilon_C/12})$ in relative terms. This is the claimed $\kappa_c=\epsilon_C/12$, and the relative collision loss $X^{-1/42+o(1)}$ is smaller.

As $y\to\infty$ in the stated range,

$$
\log |\mathcal F(X,y)|
=\tfrac16\log X-(\log(9/5)+o(1))\,\frac{y}{\log y}.
\tag{13}
$$

Indeed $\log\alpha_p\to\log(5/9)$, so averaging over the primes and applying the prime number theorem gives the displayed secondary term. It is $o(\log X)$ even at the upper cutoff. Thus $|\mathcal F(X,y)|=X^{1/6-o(1)}$. At most $\lfloor X^\delta\rfloor$ of the fields can have discriminant magnitude at most $X^\delta$, since each positive label specifies one field. The remaining count still exceeds $X^\delta$ for sufficiently large $X$. Every fixed $c\log X$ is eventually covered by the longer cutoff. This proves the theorem.

Every mismatch lies over $p>y$, hence $Nv=p^{f_v}>y$. The absolute arithmetic conductor convention here is the finite conductor in the completed standard $L$-function over $\mathbf Q$,

$$
\mathcal Q=|\operatorname{disc}K|^{14}\,N_{K/\mathbf Q}\mathfrak f(\pi_i)
         =d^{14}.
$$

Equivalently this is the Artin conductor of induction to $\mathbf Q$ by the conductor–discriminant formula. The relative conductor norm alone is one. For the numerical assertion take $\delta=4/25$ and $\beta=27/100<3/(16\log 2)$, using for example $\log 2<0.694$ from the exponential series. Since $X^\delta<d\le X$, monotonicity gives $N_{\rm dist}>(27/100)\log d\,\ell_3 d$. Also $\ell_3(d^{14})/\ell_3 d\to1$ as $d\to\infty$, and $14/52<27/100$. This proves both numerical inequalities for all sufficiently large $X$.

## 8. What Lean checks

[DelayedMismatch.lean](DelayedMismatch.lean) uses Lean 4.34.1 core in namespace `DelayedMismatch`. It has no project imports. From this directory in PowerShell run

```powershell
lake build DelayedMismatch
```

| Statements in the module | Scope |
|---|---|
| `conic_gap`, `sextic_gap`, `interval_gap` | Integral determinant inequalities, including (3) for arbitrary positive parameters represented with a common label |
| `label_rep`, `label_squarefree`, `squarefree_unique`, `same_class_iff` | Construction of the squarefree part by maximal square divisor, its uniqueness, and an equivalence with rational square-class equality expressed using positive integer multipliers |
| `Rep.mod_four`, `Rep.not_seven`, `Rep.no_square` | Congruence and nonsquare statements, including the coefficient $7d$ |
| `distinct_multiples`, `det_lower`, `fourfold_gap`, `fourfold_nodup` | Common-divisor spacing, the lower bound from the second norm identity and distinct labels on every duplicate-free list of eligible integers in $[T,4T]$ |
| `tail_count`, `separated_nodup`, `separated_count`, `global_count` | The finite selection argument of Section 3, with $M\le B^7$ supplied and loss at most $B^6$ |
| `progression_up_to` | For an arbitrary list of moduli congruent to $\pm1\bmod6$, the two complete progressions of Section 4 with $Q$ their product, length $2(H-L)$ using truncated natural subtraction, divisibility, cutoff, label bounds and pairwise distinct labels |
| `primorial_bound`, `forced_bound`, `delayed_labels` | Elementary bound for arbitrary subcollections of primes, then at least $N$ distinct labels below $7^7 M^6$ if $y\ge7$ and $4^y(N+2)\le M$, with divisibility by every prime from $5$ through $y$ |

The module treats square classes as arithmetic labels. The passage to fields, the local and representation theory, the prime number theorem and its use in Section 4, the estimates in Sections 5–7, and the automorphic conclusions are written proofs. The parameter search in Lean specifies a maximal square divisor by bounded search. No large search is needed to check the theorems.

## References and inputs

* The [README](README.md) gives the rank-fourteen construction and the pinned correspondence used above. The [finite calculations](SubsetPairs.lean) also check the subset character data.
* J.-P. Serre, *Linear Representations of Finite Groups*, for permutation characters and orthogonality, and *Local Fields*, for inertia and Artin conductors.
* J. Neukirch, *Algebraic Number Theory*, for quadratic fields and decomposition of primes. For the natural density form of Chebotarev see J. C. Lagarias and A. M. Odlyzko, “Effective versions of the Chebotarev density theorem,” in *Algebraic Number Fields* (1977).
* H. Davenport, *Multiplicative Number Theory*, for the prime number theorem in the forms $\vartheta(t)\sim t$ and $\pi(t)\sim t/\log t$.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, for tame ramification, the Hurwitz genus formula and the Hasse–Weil bound. For Galois descent see A. Weil, “The field of definition of a variety,” *American Journal of Mathematics* **78** (1956), 509–524. Section 5 derives the required class-function estimate and its dependence on the number of polynomials.
