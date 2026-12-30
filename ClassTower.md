# One imaginary quadratic field, growing ranks and a fixed matching set

## Theorem

Let $S$ be any finite set of rational primes, $s=|S|$, and fix an integer $b\ge\max(64,6+4s)$. Assume the forward Artin statements specified below for the automorphic conclusions. We can choose a single imaginary quadratic field $K$ and a single set $\mathcal A$ of its finite places, of natural and Dirichlet density $7/9$, containing every place over $S$, as follows.

For every $n=2^a$, $a\ge1$, we can select

$$
M_n=2^{(b-1)n}
$$

pairs $(\pi_{x,2},\pi_{x,3})$ of cuspidal representations of $\mathrm{GL}_{14n}(\mathbf A_K)$.

* All $2M_n$ representations have finite conductor ideal $\mathcal O_K$, trivial central character and complex Weil parameter $1^{\oplus 14n}$. No two distinct selections at this rank are equivalent up to any Hecke character twist.
* In every pair the full Euler polynomials agree **exactly** on $\mathcal A$. At each $v$ above $S$ all $2M_n$ local parameters agree with each other.
* At every $v\notin\mathcal A$, even across indices, the two labels have different absolute traces at the $2n$-th power of Frobenius. No local character twist identifies opposite labels there.
* In each pair the polynomials belong to $\mathbf Z[T]$ and are congruent modulo $3$ everywhere at finite places. Off $\mathcal A$ the spectra have exactly $12n$ entries in common with multiplicity and the polynomials are incongruent modulo $9$. Cubing Frobenius gives equality everywhere. For distinct indices the everywhere congruence fails, even if the labels are the same.
* At rank $14n$ the density of places where **all ordinary traces** agree is at least $1-13/(28n)$. The choices can be made so that on a single set of density one, at each place all selected traces eventually vanish as $a$ increases, simultaneously for every positive Frobenius power $k$ with $4\nmid k$.

The finite-image Galois assertions and density calculations are unconditional. The polynomial convention is $P_v(T)=\det(1-T\rho(\mathrm{Frob}_v))$ with geometric Frobenius. We use the same convention for normalized Satake parameters. A power trace is the sum of the corresponding powers of the eigenvalues. Densities count prime ideals by norm, with both meanings of density throughout. We work inside one algebraic closure of $\mathbf Q$ and write $\Gamma_C$ for the absolute Galois group of $C$.

### Precise conditional input

The source links are the pinned [Artin clauses](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/GaloisRepresentations/Artin/Statement.lean#L33-L51) and [entry point](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/GaloisRepresentations/Artin/Main.lean#L11) at `9924a353b78b2920c20fdf585ae0e302d6206451`. We take as hypotheses only the following parts of [`MainClauses.ArithmeticGeometry.Artin.Correspondence`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22653-L22724). This proposition occurs as a conjunct in [`Results.artin_type_implies_artin`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37684).

1. From `Bijection`, a unitary finite-image Artin representation has a corresponding unitary isobaric multiset of the correct rank. Its cardinality is one for an irreducible input. At a spherical finite place its Satake multiset is the multiset of roots of the characteristic polynomial of the local Frobenius matrix.
2. `Corresponds` gives the finite Weil–Deligne parameters by restriction with zero monodromy and gives $d$ copies of $(0,0)$ at each complex place for rank $d$. There are no real places here.
3. `Unramified` gives the equivalence at **each** finite place between sphericity and triviality on local inertia, with the spherical parameter realized by `HeckeM`. `Components` identifies the chosen local components and archimedean parameters.

Section 7 explains the passage from these statements to the theorem. In particular we need no additional global twist or determinant hypothesis from that project. Standard theorems used in the proof are listed at the end.

### Fields and counts

| Field | Role | Choice |
|---|---|---|
| $B$ | Imaginary quadratic field ramified at the $b$ primes of $U$ | Fixed |
| $B_\infty/B$ | Maximal unramified pro-$2$ extension | Fixed |
| $E_\infty/B$ | Subextension with all primes above the $4b$ primes of $R$ split | Fixed |
| $K$ | Imaginary quadratic field ramified in particular at $U$, $R$ and $\ell$ | Fixed |
| $L/K$ | Unramified $A_7$-extension determining $\mathcal A$ | Fixed |
| $E=E_n$ | Level of $E_\infty$ of degree $n$ over $\mathbf Q$ | Nested |
| $F=KE$ | Unramified extension of degree $n$ over $K$ | Nested |

The splitting conditions on $R$ cost at most $8b$ relations once. They give $4bn$ parity coordinates at level $n$. The ray class obstruction and the local requirements over $S$ together cost at most $bn$ dimensions. We select patterns with trivial translation stabilizer and separate them even up to addition of row constants to exclude twists. We impose no splitting of $S$ in the tower.

## 1. Choosing the fields

### Prime sets and the discriminant

Choose distinct primes $u_1,\ldots,u_b>7$ outside $S$ by Dirichlet's theorem and the Chinese remainder theorem, with

$$
\begin{aligned}
u_1&\equiv11\pmod{12}, &u_1&\equiv3\pmod7,\\
u_i&\equiv5\pmod{12}, &u_i&\equiv1\pmod7\qquad(2\le i\le b).
\end{aligned}
$$

Set $U=\{u_1,\ldots,u_b\}$, $u^*=(-1)^{(u-1)/2}u$ and

$$
\Delta_B=\prod_{u\in U}u^*=-\prod_{u\in U}u,\qquad B=\mathbf Q(\sqrt{\Delta_B}).
$$

The signed factors are all $1\bmod 4$, so $\Delta_B$ is an odd negative fundamental discriminant. Choose $4b$ further distinct primes $q>7$ outside $U\cup S$ for $R$, satisfying

$$
q\equiv5\pmod{12},\qquad q\equiv1\pmod7,\qquad q\equiv1\pmod u\quad(u\in U).
$$

All these moduli are pairwise coprime and the specified classes are units. Reciprocity gives $(u^*/q)=(q/u)=1$. Thus $q$ splits completely even in the compositum $B_0$ of all $\mathbf Q(\sqrt{u^*})$. Choose one more prime $\ell>7$ outside $S\cup U\cup R$ with $\ell\equiv5\bmod12$ and $\ell\equiv1\bmod7$. Ramification at $\ell$ will give disjointness in §2 and injectivity in §4.

For $f_m(X)=X^7-X-m$, its polynomial discriminant is

$$
D(m)=6^6-7^7m^6.
$$

Indeed the six roots $z$ of the derivative satisfy $z^6=1/7$ and $f_m(z)=-6z/7-m$. The resultant is $7^7\prod_z f_m(z)=7^7m^6-6^6$ and the discriminant sign is $(-1)^{21}$.

For every $p\in U\cup R\cup\{\ell\}$ we have $p\equiv2\bmod3$ and $(7/p)=1$. At $u_1$ the reciprocity sign and $(3/7)$ are both $-1$. Elsewhere both factors are $1$. Cubing permutes $\mathbf F_p^\times$, so the sixth powers are the squares and $6^6/7^7$ is a sixth power. At any solution $x$ of $D(x)\equiv0\bmod p$, $x\ne0\bmod p$ and $D'(x)=-6\cdot7^7x^5\ne0\bmod p$. Since

$$
D(x+p)\equiv D(x)+pD'(x)\pmod{p^2},
$$

at least one of $x,x+p$ gives valuation one. Retain such a residue modulo $p^2$. Impose all these residues and also

$$
m\equiv1\pmod6,\qquad m\equiv0\pmod p\quad(p\in S,\ p>3).
$$

The moduli are pairwise coprime. Fix a positive solution $m$ and set $D=D(m)$, $K=\mathbf Q(\sqrt D)$, and $L$ equal to the splitting field of $f_m$ over $\mathbf Q$. Since $7^7>6^6$ we have $D<0$. Modulo $2,3,7$ the value $D$ is nonzero, and any prime dividing $m$ and $D$ would divide $6$ against $m\equiv1\bmod6$. Thus $\gcd(D,42m)=1$ and $v_p(D)=1$ for every $p\in U\cup R\cup\{\ell\}$. Thus $K$ is imaginary quadratic and ramified at each such $p$. None of the arguments requires $D$ squarefree.

### The simple factor and the prescribed primes

Modulo $2$, $X^7+X+1$ has no root in $\mathbf F_2,\mathbf F_4,\mathbf F_8$. Indeed zero fails, and $X^7=X$ on $\mathbf F_4^\times$ while $X^7=1$ on $\mathbf F_8^\times$. This excludes every possible factor of degree at most three and proves irreducibility. Modulo $3$ there is no linear root. On $\mathbf F_9^\times$ the equation becomes $X^2+X-1=0$, since $X^7=X^{-1}$. This quadratic is irreducible modulo $3$. Separability follows from $3\nmid D$. There is just one quadratic factor, so the remaining quintic is irreducible.

Frobenius therefore supplies a $7$-cycle and a permutation of type $(2,5)$ whose fifth power is a transposition. Conjugating by the powers of the $7$-cycle translates its edge by every element of $\mathbf Z/7$. The nonzero step generates that group, so the graph is connected. Edge transpositions along a path generate the transposition of its endpoints by conjugation. Hence $\operatorname{Gal}(L/\mathbf Q)=S_7$. The Vandermonde square root of $D$ transforms by the sign and $\operatorname{Gal}(L/K)=A_7$.

Fix any finite prime of $L$ above $p$. All roots are integral. If $p\nmid D$, their distinct reductions force inertia to act trivially. If $p\mid D$, then $p\nmid42m$, and the equations for a repeated root give $z=-7m/6$. Such a root exists since the discriminant vanishes, and $f_m''(z)=42z^5\ne0$. There is exactly one double root. Since reduction of the split polynomial preserves multiplicities, the only possible nontrivial inertia permutation exchanges its two lifts. Relative inertia is the intersection with $A_7$, hence trivial. This proves unramifiedness of $L/K$ even at primes dividing square factors of $D$.

Let $\mathcal A$ consist of places whose Frobenius in $L/K$ has order prime to $3$. At $2$ and $3$ the rational orders are $7$ and $10$. At $p\in S$ with $p>3$, $f_m$ reduces to $X(X^6-1)$, separable and split over $\mathbf F_{p^2}$ since $6\mid p^2-1$. In each case $p$ is unramified in $L/\mathbf Q$ and Frobenius over a place $v$ of $K$ is the rational Frobenius raised to the residue degree $f(v/p)$. Every $v$ above $S$ therefore belongs to $\mathcal A$.

## 2. The unramified tower with prescribed splitting

### Generators and the elementary quotient

Let $B_\infty$ be the compositum of all finite Galois $2$-extensions of $B$ unramified at every finite prime. A finite compositum still has these properties by restriction to a product and stability of unramified extensions under compositum. Put $X=\operatorname{Gal}(B_\infty/B)$. For a pro-$2$ group $P$ let

$$
\Phi(P)=\overline{P^2[P,P]},\qquad d(P)=\dim_{\mathbf F_2}H^1(P,\mathbf F_2)
$$

with continuous cohomology and trivial coefficients. For finite $d(P)$ this is the minimal number of topological generators, by the pro-$2$ Burnside basis theorem. The dual of $H^1$ is $P/\Phi(P)$. Write $r(P)$ for the minimum number of closed normal defining relations on a minimal set of generators. For a finite abelian group $C$ put $d_2(C)=\dim_{\mathbf F_2} C/C^2$.

The classes $[u^*]$ in $\mathbf Q^\times/\mathbf Q^{\times2}$ are independent by their valuations. Thus $[B_0:\mathbf Q]=2^b$ and $B\subset B_0$. At $u\in U$ inertia in $B_0/\mathbf Q$ acts trivially on all but one quadratic factor, so has order at most two. It surjects onto the inertia of $B/\mathbf Q$ of order two. At all other finite primes, including $2$, every factor is unramified by its fundamental discriminant. Hence $B_0/B$ is unramified elementary abelian of degree $2^{b-1}$.

By class field theory $d(X)=d_2(\mathrm{Cl}(B))\ge b-1$. For the upper bound we give the genus argument. Conjugation on ideal classes is inversion since $I\bar I$ is principal. For a class of order dividing two take $\bar I=(\alpha)I$. Conjugating again gives $(\alpha\bar\alpha)I=I$, so $\alpha\bar\alpha\in\mathbf Q_{>0}\cap\mathcal O_B^\times=\{1\}$. Write $\alpha=\beta/\bar\beta$ with $\beta=1+\alpha$ unless $\alpha=-1$, when $\beta=\sqrt{\Delta_B}$ works. Thus $(\beta)I$ is invariant. Invariant split prime factors occur in pairs with equal exponents and inert prime ideals are principal. The remaining classes come from the $b$ ramified primes, each of square principal, with product $(\sqrt{\Delta_B})$. This gives at most $b-1$ dimensions in $\mathrm{Cl}(B)[2]$. Kernel and cokernel of squaring have the same size by finiteness. Consequently

$$
d(X)=b-1,\qquad B_\infty^{\Phi(X)}=B_0.
$$

### The relation bound at two

We use the totally imaginary case of the unramified Shafarevich bound. Here is a derivation that keeps track of the prime $2$. For a totally imaginary number field $C$, let $P$ be its maximal everywhere unramified pro-$2$ group and $\mathscr X=\operatorname{Spec}\mathcal O_C$. As above $d(P)=d_2(\mathrm{Cl}(C))$ is finite. Dimensions here are over $\mathbf F_2$. We claim

$$
r(P)=\dim H^2(P,\mathbf F_2)
\ \le\ d_2(\mathrm{Cl}(C))+
\dim_{\mathbf F_2}\left(\mathcal O_C^\times/(\mathcal O_C^\times)^2\right).
$$

First, comparison gives an injection

$$
H^2(P,\mathbf F_2)\longrightarrow H^2_{\mathrm{\acute{e}t}}(\mathscr X,\mathbf Z/2).
$$

Continuous cochains with finite coefficients factor through finite quotients by compactness, and the cover edge maps are compatible with inflation. Represent a class at a finite Galois quotient $D_T=\operatorname{Gal}(T/C)$ in the tower. The cover $\mathscr T=\operatorname{Spec}\mathcal O_T\to\mathscr X$ is finite étale with group $D_T$. If the class maps to zero, the five-term sequence for this cover makes it a transgression of an element of $H^1_{\mathrm{\acute{e}t}}(\mathscr T,\mathbf Z/2)^{D_T}$. The zero element needs no refinement. A nonzero element is a quadratic étale torsor, trivialized on its own cover. Take the compositum of all its $C$-conjugate fields over $T$. This is still unramified, elementary abelian over $T$ and Galois of $2$-power degree over $C$. On this refinement the degree-one class restricts to zero. Naturality of transgression kills the inflated degree-two class, proving the injection.

For the finite constant étale sheaf $\mathbf Z/2$, Artin–Verdier duality gives a perfect pairing of this étale $H^2$ with $\operatorname{Ext}^1_{\mathscr X}(\mathbf Z/2,\mathbf G_m)$. This is the number ring version for constructible sheaves, including residue characteristics dividing their order. Here $H_c^2$ identifies with $H^2$ since the only omitted places are complex and their groups in degrees one and two vanish. In particular there is no real-place correction at $2$. Apply étale $\operatorname{Ext}$ into $\mathbf G_m$ to

$$
0\longrightarrow\mathbf Z\xrightarrow{2}\mathbf Z\longrightarrow\mathbf Z/2\longrightarrow0.
$$

Since $\operatorname{Ext}^i(\mathbf Z,\mathbf G_m)=H^i_{\mathrm{\acute{e}t}}(\mathscr X,\mathbf G_m)$, with degrees zero and one giving the units and the ideal class group, the resulting exact sequence is

$$
0\longrightarrow \mathcal O_C^\times/(\mathcal O_C^\times)^2
\longrightarrow\operatorname{Ext}^1_{\mathscr X}(\mathbf Z/2,\mathbf G_m)
\longrightarrow\mathrm{Cl}(C)[2]\longrightarrow0.
$$

This proves the dimension bound for cohomology without assuming that squaring on $\mathbf G_m$ is étale locally surjective at $2$.

To see the relation interpretation, take a free pro-$2$ presentation $\mathcal F\twoheadrightarrow P$ on $d(P)$ generators with kernel $N$. Minimality gives an isomorphism on $H^1$, and $H^2(\mathcal F,\mathbf F_2)=0$ by freeness. The five-term sequence identifies $H^2(P,\mathbf F_2)$ with the continuous dual of $N/\overline{N^2[N,\mathcal F]}$. Lifts of a basis of this finite vector space normally generate $N$. Indeed, if their closed normal closure were smaller, a finite $2$-quotient killing them would have nontrivial image $M$ of $N$. The nonzero space $M/\Phi(M)$ has nonzero coinvariants under that quotient, since its dual has a nonzero fixed vector by the orbit count modulo two. This contradicts spanning. The reverse inequality follows by mapping any relators into the same vector space.

By the unit theorem the dimension from units is $(r_2(C)-1)+1=r_2(C)$, where $r_2$ counts complex pairs. The last $1$ comes from $\mu(C)/\mu(C)^2$, since the finite group of roots of unity is cyclic of even order. Hence $r(X)\le(b-1)+1=b$. This calculation uses the unrestricted tower, with **empty allowed finite ramification set**, also at the dyadic primes.

### Killing decomposition groups

For each prime $\mathfrak q$ of $B$ above $R$ choose one prolongation to $B_\infty$ and its Frobenius $\phi_{\mathfrak q}\in X$. There are $8b$ primes of $B$ since every $q\in R$ splits in $B$. The decomposition group at a chosen prolongation is procyclic, topologically generated by $\phi_{\mathfrak q}$, as seen in every finite Galois quotient. Define

$$
N_R=\overline{\langle x\phi_{\mathfrak q}x^{-1}\mid x\in X,\ \mathfrak q\mid R\rangle},
\qquad Y=X/N_R,\qquad E_\infty=B_\infty^{N_R}.
$$

Thus we kill exactly the closed normal subgroup required for complete splitting over $B$, independently of the prolongations. Each $\phi_{\mathfrak q}$ acts trivially on $B_0$, so $N_R\subseteq\Phi(X)$. Since $\Phi(Y)$ is the image of $\Phi(X)$, the elementary quotient is unchanged. Lift each of the $8b$ elements to the free pro-$2$ group of a minimal presentation of $X$. The old relators and those lifts present $Y$ on a still minimal generating set. In particular

$$
d(Y)=b-1,\qquad r(Y)\le b+8b=9b,\qquad
d(Y)^2-4r(Y)\ge b^2-38b+1>0
$$

for $b\ge64$. A nontrivial finite $2$-group must satisfy $r>d^2/4$ by Golod–Shafarevich. Thus $Y$ is infinite. We have paid for both primes above each $q$ without assuming their two relations are independent.

### Normality over the rationals and the finite levels

Every $\mathbf Q$-automorphism of the algebraic closure preserves $B$ and permutes the defining finite extensions of $B_\infty$. Conjugation transports a Frobenius to the Frobenius at the transported prolongation, since it preserves residue sizes. It permutes all primes over $R$ and preserves $N_R$. Hence $E_\infty/\mathbf Q$ is Galois and there is an exact sequence

$$
1\longrightarrow Y\longrightarrow P_\infty=\operatorname{Gal}(E_\infty/\mathbf Q)
\longrightarrow\operatorname{Gal}(B/\mathbf Q)\simeq C_2\longrightarrow1.
$$

Every finite continuous quotient is a $2$-group since the image of $Y$ is a $2$-group of index at most two. Ramification at finite primes is confined to $U$, and every $q\in R$ splits completely at all levels by transitivity of complete splitting.

We choose the levels normal in **the whole group**. Enumerate the open normal subgroups of $P_\infty$, possible since their fixed fields are number fields in a countable algebraic closure. Start with $Y$ of index two. Given a current open normal $N$, intersect it with the next subgroup on the list to obtain $N'$. If $N'\ne N$, work in the finite $2$-group $P_\infty/N'$. In $N/N'$ choose a maximal proper subgroup among those normal in $P_\infty/N'$. After quotienting by it, the image of $N$ is minimal nontrivial normal and has order two. Indeed the class equation forces a nontrivial normal subgroup of a finite $2$-group to meet the center nontrivially, hence to contain a central subgroup of order two. Pull back and repeat until reaching $N'$. Omit repetitions. The intersection is trivial, so infinitude gives infinitely many steps. Fixed fields give a cofinal chain

$$
B=E_2\subset E_4\subset E_8\subset\cdots,\qquad
[E_n:\mathbf Q]=n,\qquad \bigcup_a E_{2^a}=E_\infty .
$$

Each chosen field is Galois over $\mathbf Q$. No assertion about normality of arbitrary intermediate fields is needed.

### Base change to the fixed field

The prime $\ell$ ramifies in $K$ and is unramified in every level of $E_\infty$. Since $K$ is quadratic this proves $K\cap E_\infty=\mathbf Q$. At a chosen level we have

$$
E=E_n,\qquad F=KE,\qquad H=\operatorname{Gal}(E/\mathbf Q)
\simeq\operatorname{Gal}(F/K),\qquad |H|=n,\qquad [F:E]=2.
$$

Here and below unramified base change follows locally by tensoring the finite étale ring of integers of an unramified extension with the new valuation ring. The result is finite étale and decomposes into unramified local factors. Complete splitting persists since a product of copies of the base field stays such a product under scalar extension.

Away from $U$, $KB/K$ is therefore unramified, including at $2$. At $u\in U$ both $D$ and $\Delta_B$ have valuation one in $\mathbf Q_u$. Over $K_v$ we need only adjoin $\sqrt{\Delta_B/D}$, the square root of a unit in odd residue characteristic. The defining polynomial has separable reduction, so this is unramified or split. Since $E/B$ is unramified, so is $F/KB$ by base change, hence $F/K$ by transitivity. In particular $KE_\infty/K$ is an infinite unramified pro-$2$ extension of this single $K$.

At $q\in R$ the completions of $E$ are all $\mathbf Q_q$ and $K$ has a unique place $v$ with $K_v/\mathbf Q_q$ ramified quadratic. Thus $F\otimes_K K_v\simeq K_v^n$. The prime $v$ splits completely in $F/K$, while each prime over $q$ in $E$ has ramification index two in $F/E$. These two different directions of base change will both matter.

## 3. Which group to use

An unramified Galois extension of a totally imaginary number field has Galois group with **FAb**, meaning that every open subgroup has finite topological abelianization. Indeed, for an open subgroup $V$, the fixed field $C$ is a totally imaginary number field, also when $V$ is not normal. All finite abelian subextensions over $C$ are unramified, hence contained in the finite Hilbert class field of $C$. Thus $V/\overline{[V,V]}$ is a quotient of $\mathrm{Cl}(C)$. In particular every finite quotient in which $V$ has abelian image has order at most $[G:V]|V^{\mathrm{ab}}|$, where $G$ is the whole group.

**Degree lemma.** In an infinite topologically finitely generated FAb profinite group, continuous complex irreducibles of finite image have unbounded degree.

Indeed, suppose the degrees were bounded by $d_0$. Jordan's theorem, taking the maximum of its constants through degree $d_0$, gives for each such representation an open normal subgroup of index at most $J_0$ with abelian image. There are only finitely many possibilities for the subgroup. Its coset action is determined, after numbering the cosets, by the permutations assigned to a finite set of topological generators, and normality makes the subgroup the kernel. Intersect all these subgroups to get an open subgroup $V$. All its commutators die in every such irreducible. The irreducibles separate points by residual finiteness and decomposition of the regular representation of a finite quotient. Thus $V$ is abelian and FAb makes it finite, contradicting infinitude.

This applies to the maximal unramified pro-$2$ group of $K$, infinite by §2 and finitely generated by class field theory. It also applies to $\operatorname{Gal}(KE_\infty/K)$. It explains unboundedness but gives no prescribed degrees, multiplicities or local agreement. We obtain those directly in §§4–5. In particular the fields cut out by the induced characters need not lie in $KE_\infty$.

**Independence.** Every finite Galois $2$-extension $T/K$ is linearly disjoint from $L/K$. Their intersection is Galois over $K$ with group a common quotient of a $2$-group and the nonabelian simple group $A_7$, hence trivial. Since both extensions are Galois, restriction gives the full product for $LT/K$. We will apply this once to a joint field of many characters. We require no mutual disjointness among those characters.

## 4. Quadratic characters and the dimension budget

Fix $E,F,H$ as in §2. For each $q\in R$ choose one prime of $E$ over $q$. Translating it by $H$ labels all $n$ primes without repetition since its decomposition group is trivial. Thus the parity space is

$$
P=\bigoplus_{q\in R}\mathbf F_2^H,\qquad \dim P=4bn,
$$

with simultaneous left translation of the columns in every row. Let $V\subset E^\times/E^{\times2}$ consist of squareclasses $[\alpha]$ for which $E(\sqrt\alpha)/E$ is unramified at all finite primes outside $R$, allowing the trivial extension. Quadratic Kummer theory identifies these with characters trivial on the indicated inertia groups, so $V$ is an $H$-stable vector space. At an odd prime this condition is exactly even valuation. After removing an even power of a uniformizer one adjoins a square root of a unit, whereas odd valuation forces ramification by the value group. We do not use that criterion at $2$.

The map $p:V\to P$ of valuation parities at $R$ is linear and equivariant, since $v_{h\mathfrak p}(h\alpha)=v_{\mathfrak p}(\alpha)$. Its kernel is the finite space of everywhere unramified quadratic characters by class field theory, so $V$ is finite dimensional.

### How many patterns lift

Let $X_E=\operatorname{Gal}(B_\infty/E)$, open in $X$ of index $[E:B]=n/2$. All unramified quadratic extensions of $E$ are in $B_\infty$. In fact $E/B$ is Galois of $2$-power degree, and the compositum over $E$ of all $B$-conjugates of the quadratic extension is unramified elementary abelian over $E$ and Galois of $2$-power degree over $B$. Thus $H^1(X_E,\mathbf F_2)$ counts all unramified quadratic characters of $E$. The pro-$2$ Schreier bound gives

$$
d_2(\mathrm{Cl}(E))=d(X_E)\le 1+[X:X_E]\,(d(X)-1)=1+\frac n2(b-2).
$$

It is essential here to use $X$. Computing in the quotient $Y$ would only see characters satisfying the additional splitting conditions.

Write $C_4(E)$ for the ray class group of the finite modulus $4\mathcal O_E$. There is no real component. In the exact sequence

$$
(\mathcal O_E/4\mathcal O_E)^\times\longrightarrow C_4(E)
\longrightarrow \mathrm{Cl}(E)\longrightarrow1
$$

the first group has order at most $4^n$. After passing to quotients by squares, the new kernel is the image of the old kernel. Indeed a class mapping to a square can be divided by the square of a lift of its square root. Hence

$$
d_2(C_4(E))\le 1+\frac n2(b-2)+2n.
$$

Map a pattern $z$ to the class of $I_z=\prod_{\mathfrak p\mid R}\mathfrak p^{z_{\mathfrak p}}$ in $C_4(E)/C_4(E)^2$. Addition of bits differs from multiplication of the ideals only by squares. For $z$ in the kernel, the ray class definition gives

$$
I_z=\mathfrak a^2(\alpha),\qquad
\alpha\in 1+4\mathcal O_{E_{\mathfrak d}}\quad(\mathfrak d\mid2)
$$

for a fractional ideal $\mathfrak a$ prime to $2$. Thus $\alpha$ has pattern $z$ and even valuation at all odd primes away from $R$. At any dyadic completion the polynomial

$$
X^2-X+(1-\alpha)/4
$$

is integral and its derivative reduces to $-1$. It defines a finite étale algebra, with a root $(1+\sqrt\alpha)/2$. Hence the quadratic extension splits or is unramified there. This proves that the kernel of this map to the ray group modulo squares is contained in $p(V)$. In particular the codimension of $p(V)$ in $P$ is at most $d_2(C_4(E))$. No split prime was required to be principal.

### Restriction to $F$ and the two local conditions

The kernel of $E^\times/E^{\times2}\to F^\times/F^{\times2}$ is $\{1,[D]\}$. If $(x+y\sqrt D)^2\in E$ then $2xy=0$, which gives the two possibilities. At every prime of $E$ over $\ell$ the valuation of $D$ is one, since $E/\mathbf Q$ is unramified there. As $\ell\notin R$ is odd, $[D]\notin V$. Thus restriction on $V$ is injective. Under Kummer theory it gives an equivariant injection

$$
V\longrightarrow\operatorname{Hom}_{\mathrm{cont}}(\Gamma_F,\{\pm1\}),
\qquad [\alpha]\longmapsto\lambda_\alpha.
$$

Explicitly $\lambda_\alpha(g)=g(\sqrt\alpha)/\sqrt\alpha$. If $h\in H$ has lift $t\in\Gamma_K$, the action on characters is $(h\lambda)(g)=\lambda(t^{-1}gt)$. It is independent of the lift since characters kill commutators, and gives $h\lambda_\alpha=\lambda_{h\alpha}$.

Every $\lambda_\alpha$ is unramified at every finite place. Outside $R$ this is base change. Above $q\in R$ the valuation from $E$ doubles by §2, sufficient because $q$ is odd. More explicitly, in each copy of $\mathbf Q_q$ write $\alpha=q^e u$ and $D=q d$ with $u,d$ units. In $K_v$ the class of $\alpha$ equals the class of the unit $u d^{-e}$ since $D$ is square there. The sign of Frobenius is its quadratic residue symbol. The unit need not have square residue, as illustrated in §9. The patterns are read **before** restriction, since all these parities become zero afterwards. Injectivity is global.

For $S$ we require more. Impose

$$
\lambda_\alpha(\mathrm{Frob}_w)=1
\quad\text{for every finite place }w\text{ of }F\text{ above }S .
$$

These equations make sense also at dyadic places. They are linear after identifying signs with $\mathbf F_2$. They define an $H$-stable space $V_S$ because conjugation permutes the places and transports Frobenius modulo inertia. There are at most $[F:\mathbf Q]s=2sn$ equations. For $W=p(V_S)$ the surjection $V/V_S\twoheadrightarrow p(V)/W$ proves

$$
\begin{aligned}
\dim W&\ge 4bn-\left(1+\frac n2(b-2)+2n+2sn\right)\\
&\ge 3bn.
\end{aligned}
$$

Indeed $1+n(b-2)/2\le bn/2$ and $(2+2s)n\le bn/2$. The excess of the first lower bound over $3bn$ is $n(b/2-1-2s)-1\ge2n-1$. No independence of the equations is used.

## 5. Packing and induction

### Free and separated patterns

Call a pattern free if its $H$-stabilizer is trivial. For $h\ne1$ each orbit of $\langle h\rangle$ on $H$ has even length. A fixed pattern has at most $n/2$ independent bits in each row, so at most $(n-1)2^{2bn}$ patterns in all of $P$ are nonfree. Put $C=P^H$, the $4b$-dimensional space of row constants, and identify patterns related by $y=h x+c$ with $h\in H$, $c\in C$. These transformations form a group since translations preserve $C$. Its orbits have size at most $n2^{4b}$, also as a bound on the intersection with $W$. Freeness is required for the action of $H$ alone.

The two costs fit even at $n=2$. Since $4b\le2bn$ and $2n\le2^n$,

$$
n2^{2bn}+M_n\, n2^{4b}
\le 2n\,2^{(b-1)n+2bn}
\le 2^{3bn}\le |W|.
$$

Discard the nonfree patterns in $W$ and greedily remove one orbit at a time, retaining one member of each removed orbit. We can keep $M_n$ free patterns with $y-hx\notin C$ for distinct choices and every $h$. We never need $C\subset W$.

### The representations

Choose one lift of each selected $x$ to $V_S$, denote its character by $\lambda_x$ and form

$$
\tau_x=\operatorname{Ind}_{\Gamma_F}^{\Gamma_K}\lambda_x.
$$

In a coset basis indexed by $H$ these are continuous signed permutation representations. Indeed for lifts $t_h$ the action of $g$ sends the basis vector at $h$ to the one at $\bar g h$ times $\lambda_x(t_{\bar g h}^{-1}g t_h)$, where $\bar g$ is the image in $H$. The kernel contains the intersection of the finitely many conjugates of the open kernel of $\lambda_x$. The degree is $n$, the image is in $\{\pm1\}^n\rtimes H$, a finite $2$-group, and the determinant is a sign. Every $n$-th power is diagonal with entries $\pm1$, so the exponent divides $2n$. When $\bar g\ne1$ there are no fixed basis indices and every $\operatorname{tr}\tau_x(g)$ is zero.

For any finite place of $K$, its absolute inertia subgroup lies in $\Gamma_F$ by unramifiedness of $F/K$. Inside $\Gamma_F$ it is inertia at the chosen prolongation over $F$. All conjugate characters are trivial on it by §4. Thus each induction is unramified everywhere at finite places.

The restriction to $\Gamma_F$ is $\bigoplus_{h\in H} h\lambda_x$. These characters are distinct by equivariance, injectivity on $V$ and freeness of $x$. Frobenius reciprocity gives endomorphism dimension one and finite image gives complete reducibility. Thus $\tau_x$ is irreducible.

Suppose $\tau_y\simeq\tau_x\otimes\xi$ for a character of $\Gamma_K$. Comparing constituents on $\Gamma_F$ gives $\lambda_y=(h\lambda_x)\xi|_{\Gamma_F}$ for some $h$. The quotient $\lambda_y/(h\lambda_x)$ is $H$-invariant because it extends to $\Gamma_K$. It comes from the difference of the two corresponding squareclasses. Equivariant injectivity forces that difference itself to be invariant. Applying $p$ gives $y-hx\in C$, impossible for distinct indices. This implication needs no converse about extending invariant characters.

### What happens at $S$ and $R$

Take a Frobenius lift $g$ at $v$ over $S$ in its decomposition group. Write $f=\operatorname{ord}(\bar g)$, the residue degree of any $w\mid v$ in the unramified Galois extension $F/K$. Then $g^f\in\Gamma_F$ represents Frobenius at the chosen $w$, since $Nw=(Nv)^f$. Its conjugates by the coset representatives represent Frobenius at places over the same $v$. By the conditions on **all** those places, $\tau_x(g)^f=1$. The permutation has $n/f$ cycles of length $f$. On each cycle the product of signs is $1$, so rescaling successive basis vectors by their cumulative signs makes it an ordinary cycle. Therefore for all $x$,

$$
\det(1-T\tau_x(g))=(1-T^f)^{n/f}.
$$

This is a common semisimple local parameter even when $f>1$. At $v$ above $R$ the permutation is the identity, since $v$ splits completely in $F/K$. The diagonal signs are the values of $\lambda_x$ at the $n$ primes above $v$. The argument gives unramifiedness there and imposes no common choice of these signs.

## 6. The fixed factor and the local calculation

Let $P_j$ be the permutation character of $A_7$ on $j$-subsets, $0\le j\le3$. The inner product $\langle P_i,P_j\rangle$ counts orbits on ordered pairs of subsets. All intersection sizes from $0$ to $\min(i,j)$ occur since $i+j\le6$, and determine the $S_7$-orbits. Of the four regions cut out by the two sets, one contains at least two letters. A transposition in that region fixes the pair, so the orbit remains one $A_7$-orbit. Thus the inner product is $\min(i,j)+1$.

It follows that $\chi_2=P_2-P_1$ and $\chi_3=P_3-P_2$ are orthogonal virtual characters of norm one, each of degree $14$. The integral multiplicities in each have squares summing to one, and positivity of the degree fixes the sign. Hence they are irreducible characters, of representations denoted by $\sigma_2,\sigma_3$. Their determinants are trivial since $A_7$ is perfect.

For cycle lengths $d_i$ the coefficient of $z^j$ in $\prod_i(1+z^{d_i})$ counts invariant $j$-subsets. The number of permutations with $m_d$ cycles of length $d$ is $7!/\prod_d(d^{m_d}m_d!)$, dividing out rotations and reordering. These rules give the following table, suppressing fixed points and grouping the two classes of $7$-cycles.

| Type | Count | $\chi_2$ | $\chi_3$ |
|---|---:|---:|---:|
| Identity | 1 | 14 | 14 |
| $2^2$ | 105 | 2 | 2 |
| $4\,2$ | 630 | 0 | 0 |
| $5$ | 504 | $-1$ | $-1$ |
| $7$ | 720 | 0 | 0 |
| $3$ | 70 | 2 | $-1$ |
| $3\,2^2$ | 210 | 2 | $-1$ |
| $3^2$ | 280 | $-1$ | 2 |

Every power of an element in the first five rows stays there. In the last three rows, for $3\nmid k$ the ordered trace values at $g^k$ are those at $g$. In the mixed type the transpositions may disappear, leaving the same values. For $3\mid k$ the $3$-cycles disappear and the traces agree. By Chebotarev for $L/K$,

$$
\delta(\mathcal A)=\frac{1+105+630+504+720}{2520}=\frac79.
$$

### Tensoring and the power test

For an element $h$ of a finite $2$-group and a representation $\tau$ of degree $m'>0$, the traces of the $k$-th powers of $\sigma_j(g)\otimes\tau(h)$ are

$$
\chi_j(g^k)\operatorname{tr}\tau(h^k).
$$

On the first five rows these agree for a fixed $\tau$ at all powers, hence the polynomials agree by Newton's identities. On the last three rows take a power of two killing the auxiliary image of $h$. The absolute traces at this power are $2m'$ and $m'$ in some order. Even two different auxiliary representations of the same degree work for this obstruction, by using a common killing power. For §5 take $2n$ everywhere. Thus an ordinary trace of zero on both sides need not imply polynomial equality.

At a mismatch order the two original spectra by traces $2,-1$. For a primitive cube root $\zeta$ they have the form

$$
C\sqcup\{1,1\},\qquad C\sqcup\{\zeta,\zeta^{-1}\},\qquad |C|=12.
$$

Indeed their power-sum difference is $3$ when $3\nmid k$ and zero otherwise, just as for the two exceptional pairs. Appending the opposite exceptional pair to each side makes all power sums equal, hence the enlarged multisets equal. Comparing multiplicities gives the formula because the two exceptional pairs are disjoint.

For the **same** auxiliary spectrum $\{\beta_i\}_{i=1}^{m'}$ the multiset intersection after tensoring is exactly $\bigsqcup_i\beta_i C$. After subtracting these common multiplicities the residual entries on one side have $2$-power order, those on the other order divisible by $3$. For each $i$ the residual polynomial factors are

$$
(1-\beta_iT)^2,\qquad 1+\beta_iT+\beta_i^2T^2.
$$

The difference is $-3\beta_i T$. Multiplying gives congruence modulo the ideal $(3)$ in the ring of integers of a common cyclotomic field. Cubing eliminates the discrepancy altogether.

For $\tau=\tau_x$ all power traces are integers by the table and signed permutation matrices. Newton's identities give rational coefficients, integral because the eigenvalues are roots of unity. The congruence descends to $\mathbf Z[T]$ since the difference of corresponding coefficients divided by three is a rational algebraic integer. Off $\mathcal A$, congruence modulo $9$ would imply congruence of all power sums modulo $9$ by the integral Newton recursion from coefficients to power sums. At $2n$ their difference is $\pm3n$ and $3\nmid n$, a contradiction.

## 7. From Artin representations to cusp forms

At a fixed level let $J$ be the joint image of all $\tau_x$ on $\Gamma_K$, a finite $2$-group. The extension fixed by the joint kernel is unramified. By §3 the joint image including restriction to $L$ is $A_7\times J$. Inflate from it

$$
\rho_{x,j}=\sigma_j\boxtimes\tau_x,\qquad j=2,3.
$$

Each $\tau_x$ remains irreducible viewed on $J$ by surjectivity. On the product the character norm squared is the product of the two norms squared, hence one. Thus $\rho_{x,j}$ is irreducible, unramified at all finite places, and

$$
\det\rho_{x,j}=(\det\sigma_j)^n(\det\tau_x)^{14}=1.
$$

### Exactly what the hypothesis supplies

Embed the fields in $\overline{\mathbf Q}$. Averaging a positive Hermitian form over the finite image and choosing an orthonormal basis gives unitary matrices. The joint field is finite over $\mathbf Q$ and its absolute Galois group acts trivially. These are the two requirements of `LocalLanglandsTheory.IsArtin`. The irreducibility just proved is the positive-dimensional invariant-subspace criterion `Irred`.

Apply `Bijection` and `Corresponds`. The corresponding multiset is a singleton because of irreducibility. Its one positive-rank cuspidal member $\pi_{x,j}$ has rank $d=14n$ and is unitary. At the complex place the parameter is $d$ copies of $(0,0)$, the trivial characters of $\mathbf C^\times$. This describes a Weil parameter, without asserting triviality of the representation of $\mathrm{GL}_d(\mathbf C)$.

For every finite $v$, including every place above $S\cup R$ or dividing $6D$, inertia is trivial on $\rho_{x,j}$. By `Unramified` the component is spherical, so its conductor exponent is zero. The Satake clause of `Bijection` now applies at that $v$. In the local restriction the monodromy is zero and the matrix `Fr` is evaluated at `Phi`, the inverse of a lift acting by the residue cardinality power. It is geometric Frobenius. Such lifts exist by the unramified local quotient and differ by inertia for a fixed prolongation, hence give the same matrix. Changing the prolongation conjugates the matrix. Thus for every finite $v$ the normalized Satake multiset is exactly the spectrum used in §6.

`Components` and `Unramified` identify the local component as a spherical constituent of normalized Borel induction with unramified characters $|\cdot|_v^{z_i}$, where $|\varpi_v|_v=(Nv)^{-1}$ and the Satake numbers are $\alpha_i=(Nv)^{-z_i}$ by `HeckeM`. The central scalar $aI_d$ acts by $\prod_i |a|_v^{z_i}$, since the normalizing modulus on the center is one. This scalar passes to subquotients. It is trivial on units, and on a uniformizer it is $\prod_i\alpha_i=\det\rho_{x,j}(\mathrm{Frob}_v)=1$. Thus every finite component of the central character is trivial. The remaining continuous character on $\mathbf C^\times$ is trivial on $K^\times$ by automorphy, hence trivial by density of $K^\times$ there. Indeed, for $K=\mathbf Q(\sqrt D)$ both rational coordinates vary densely. Thus no independent compatibility theorem for global central characters is required.

Section 6 therefore gives all assertions on partner polynomials. At $v\mid S$, the common auxiliary spectrum in §5 and the equality for the fixed factor on $\mathcal A$ make all tensor spectra equal. They determine the unramified parameters since the matrices are semisimple and monodromy is zero. At $v\mid R$ one still has conductor exponent zero and all the within-pair conclusions according to membership in $\mathcal A$. The definition of $\mathcal A$ refers only to $L/K$.

### Twists

At an unramified place, twisting by an unramified character multiplies all Satake numbers by its value $z$ on a uniformizer. This follows by twisting the inducing characters. A ramified twist cannot be spherical. Indeed a principal series induced from characters all ramified by the same character of the units has no vectors fixed by $\mathrm{GL}_d(\mathcal O_v)$. Such a vector would be determined by its value at the identity by Iwasawa decomposition, and a diagonal matrix with one suitably chosen unit forces that value to vanish. Taking compact invariants is exact over $\mathbf C$ by averaging, so this holds for subquotients. For the corresponding assertion about polynomials one can also use the standard local theory of principal series. The original inducing characters are unitary since their Satake numbers are roots of unity. Neither before nor after a common twist can a ratio equal $|\cdot|_v^{\pm1}$. The principal series is therefore irreducible, and its standard local factor is the product of the character factors. After a ramified twist every character factor is $1$, giving polynomial $1$, in agreement with the scalar inertia calculation on the Weil side.

For an unramified twist identifying the two polynomials the determinants require $z^d=1$. Hence it preserves absolute power traces. At $v\notin\mathcal A$ the $2n$-th power test rules this out for opposite labels, including across pairs. Thus no twist can enlarge the set of agreement of a pair.

Suppose a global twist by $\eta$ identifies two selections. On the center it acts by $\eta^d$, so $\eta^d=1$. By global class field theory it corresponds to a finite-order character $\xi$ of $\Gamma_K$, using the convention matching values on uniformizers with geometric Frobenius. At all places outside a finite set, the Satake rule for unramified twists gives equality of traces for $\rho_{y,j'}$ and $\rho_{x,j}\otimes\xi$. Chebotarev in their joint finite quotient gives equality on every conjugacy class, hence equivalence by semisimplicity. On the kernel of $\Gamma_K\to A_7\times J$ both untwisted representations are trivial, forcing $\xi$ to be trivial there too. It factors through the product and is trivial on the perfect group $A_7$. Restriction to $A_7$ gives $n\chi_j=n\chi_{j'}$, so $j=j'$. On $J$ we can cancel multiplicity $14$ in the characters, giving $\tau_y\simeq\tau_x\otimes\xi$, impossible for $x\ne y$ by §5.

### Simultaneous traces and the limits of the congruence

The permutation underlying any one $\tau_x$ determines the element of $H$ by its faithful regular action. Hence $J\twoheadrightarrow H$ is well defined and its identity fiber has proportion $1/n$. Off this fiber all auxiliary traces are zero. In addition both fixed traces are zero on $630+720=1350$ elements. All these tests are invariant under conjugation. The product distribution on $A_7\times J$ and Chebotarev bound the density of failure of simultaneous trace agreement by

$$
\frac1n\left(1-\frac{1350}{2520}\right)=\frac{13}{28n}.
$$

More precisely let $h$ be uniform in $J$ and $t_x=t_x(h)=\operatorname{tr}\tau_x(h)$. The failure density equals

$$
\frac{560}{2520}\Pr(\exists x,\ t_x\ne0)
+\frac{610}{2520}\Pr(\exists x,y,\ t_x\ne t_y).
$$

The first term uses the mismatch rows and the second the rows with common nonzero value. Both probabilities are at most $1/n$. Within a single pair only the first term occurs and $\Pr(t_x\ne0)\ge1/n^2$ by irreducibility, $\mathbf E|t_x|^2=1$ and $|t_x|\le n$. Thus ordinary trace agreement within each pair has density between $1-2/(9n)$ and $1-2/(9n^2)$.

For distinct indices $x,y$, suppose the polynomials of two members were congruent modulo $3$ everywhere. Chebotarev on classes $(1,h)$ would give $14t_x(h)\equiv14t_y(h)\bmod3$ for every $h$, independently of labels. Cancel $14$, multiply by $t_x(h^{-1})$ and sum over $J$. Character orthogonality for distinct irreducibles gives $|J|\equiv0\bmod3$, impossible. Thus even inside $\mathcal A$ some positive-density set distinguishes those indices. Opposite labels with different indices have matching density strictly below $7/9$, since they also differ everywhere outside $\mathcal A$.

## 8. One set of density one for the whole sequence

Use the nested levels in §2. The sets $D_a$ of places splitting completely in $KE_{2^a}/K$ decrease and each has density $2^{-a}$. Their intersection has upper density zero for either density. Outside $D_a$ the regular permutation is nontrivial and fixed-point-free at every later level. For a fixed cutoff $a$ the only possible exceptions to vanishing of all ordinary traces in the whole tail lie in $D_a$ intersected with the condition that the two fixed traces are not both zero. By independence this exceptional set has density $13/(28\cdot2^a)$. No one cutoff works on a density-one set, since complete splitting in the finite joint field at the cutoff has positive density.

For simultaneous powers put $G=\operatorname{Gal}(KE_\infty/K)$. This is an infinite FAb pro-$2$ group by §§2–3. For normalized Haar measure $\mu$ put

$$
Z=\{g\in G:g^2=1\},\qquad Z_a=\{g\in G:g^2|_{KE_{2^a}}=1\}.
$$

The $Z_a$ are clopen and decrease to $Z$ by cofinality. If $\mu(Z)>0$, continuity from above gives $\mu(Z)>(3/4)\mu(Z_a)$ for some $a$. Thus in some coset of the open normal level kernel $N$ the relative measure of $Z$ exceeds $3/4$. For arbitrary $u,v\in N$ right translations by $u,v,uv$ preserve the coset and Haar measure. The four bad sets have total relative measure less than one. There exists $x$ in the coset with $x,xu,xv,xuv\in Z$. Then conjugation by $x$ inverts $u,v,uv$, implying $u^{-1}v^{-1}=v^{-1}u^{-1}$. Hence $N$ is abelian and by FAb finite, contradicting infinitude. So $\mu(Z_a)\downarrow0$.

The condition defining $Z_a$ is conjugacy invariant in a finite quotient. Chebotarev gives its set of places density $\mu(Z_a)$, so the intersection of these sets has upper density zero in both senses. Outside it the order of Frobenius eventually exceeds two and can only increase by divisibility. It is then divisible by four. For every $k>0$ with $4\nmid k$ the $k$-th power of its regular permutation still has no fixed points. This kills every selected trace at every sufficiently high level, with the cutoff depending only on the place. The detecting power $2n$ is divisible by four at each level, consistent with the fixed mismatch density $2/9$.

<a id="a-reproducible-instance"></a>

## 9. A reproducible instance and a test at $R$

Take $S$ to be the fourteen primes through $43$ and $b=64$. The following finite computations illustrate the construction. The general existence proof is independent of them.

1. Use $u_1=59$, then the first $63$ primes above $43$ which are $5\bmod24$ and $1\bmod7$ in increasing order. Use the next prime of that progression for $\ell$. Trial division gives $u_{64}=27749$ and $\ell=27917$.
2. Put $A=\prod_{u\in U}u$. For $i=0,1,\ldots$ set $q_i=1+(4+24i)7A$. Take as $R$ the first $256$ candidates $q=q_i$ satisfying

   $$
   q<A^2,\qquad 2^{q-1}\equiv1\pmod q,\qquad
   \gcd(2^{(q-1)/u}-1,q)=1\quad(u\in U).
   $$

   These tests certify primality. For any prime divisor $r$ of $q$, the order of $2$ modulo $r$ divides $q-1$ but divides none of $(q-1)/u$. Thus every $u$ divides the order and $A\mid r-1$. Consequently $r\ge A+1>\sqrt q$. Also $7A\equiv1\bmod24$, so $q\equiv5\bmod24$ and all congruences in §1 hold.
3. For each $p\in U\cup R\cup\{\ell\}$ take either square root $w$ of $7$ modulo $p$. Using least positive residues, set

   $$
   y=\left(\frac{216}{343w}\right)^{(2p-1)/3}\bmod p,\qquad x=\min(y,p-y).
   $$

   Cubing is inverted by this exponent since $2p-1=1+2(p-1)$. The square of the base is $6^6/7^7$, and changing $w$ to $-w$ negates $y$. Use $x$ modulo $p^2$ unless $p^2\mid D(x)$, when we use $x+p$.
4. Combine the congruences as in §1 starting at $(a,c)=(1,6)$. To add $m\equiv y\bmod r$ replace $a$ by $a+c((y-a)c^{-1}\bmod r)$ and $c$ by $cr$, using least nonnegative residues in the update. This preserves $0<a<c$ for the updated pair and gives the least positive solution $m$.

The first and last retained indices are $89$ and $40062$. All $321$ selected primes have $v_p(D(m))=1$. The value of $m$ has $132680$ decimal digits and

$$
m\equiv713357465\pmod{1000000007},\qquad
m\equiv77989880\pmod{1000000009}.
$$

### Complete splitting in the auxiliary levels does not imply matching

Take the retained prime $q=q_{30127}$. At this prime the double root $z=-7m/6$ modulo $q$ satisfies $7z^6=1$. Changing variables gives

$$
\frac7z f_m(zX)=X^7-7X+6=(X-1)^2 h(X),\qquad
h(X)=X^5+2X^4+3X^3+4X^2+5X+6
$$

in $\mathbf F_q[X]$. The quintic is separable and $h(1)=21\ne0$. A finite check by repeated squaring modulo $h$ and Euclidean division gives

$$
\left(\deg\gcd(h,X^{q^j}-X)\right)_{j=1,2,3}=(0,2,3).
$$

Since $X^{q^j}-X$ collects the irreducible factors of degrees dividing $j$ without repetition, the five simple roots have orbits of lengths $2,3$. The unique $v$ of $K$ over $q$ has residue degree one. Its relative Frobenius in $L/K$ acts on the five simple lifts with these lengths, also for inverse Frobenius. It must exchange the other two lifts to be even. Its type is $3\,2^2$, so $v\notin\mathcal A$ although $v$ splits completely in every $F/K$. This uses relative Frobenius at a rationally ramified prime.

### The signs really can vary

Let $c$ be the product of the six retained primes $q_i$ for $i\in\{89,230,488,529,847,1484\}$. We have $c\equiv1\bmod8$ and, at the odd primes of $S$ in increasing order, the residues are

$$
1,\ 4,\ 1,\ 5,\ 12,\ 8,\ 16,\ 9,\ 25,\ 8,\ 21,\ 1,\ 38.
$$

Each is a nonzero square in its residue field. Moreover $c^{(q-1)/2}\equiv-1\bmod q$. By Hensel's lemma at the odd primes and the unit square criterion modulo eight at $2$, $c$ is a local square at every prime in $S$ and a nonsquare unit at $q$. Its rational squareclass belongs to $V_S$ at every level, since the only possible odd ramification is in $R$ and $2\in S$. The pattern of $c$ is row constant. Its character at each place of $F$ over $q$ has sign $-1$, since those completions are ramified quadratic over $\mathbf Q_q$ with unchanged residue field.

At each level first impose sign $+1$ at all $n$ places over this $q$ on $V_S$. This costs at most $n$ further dimensions in the pattern image, leaving at least $3bn$ by the surplus in §4. Apply §5 to that space. Multiply the lifts for any nonempty proper subset of the selected indices by $c$, updating their pattern labels. Adding row constants preserves both freeness and separation. The resulting auxiliary Frobenius matrices at $v$ are $I_n$ and $-I_n$ in the two groups of indices. Even the ordinary traces for a fixed label now differ at $v$, since the fixed traces there are $2,-1$. All the theorem's conclusions persist. This gives an explicit obstruction to reading the common-parameter assertion over $S$ as an assertion over $S\cup R$.

Run `node verify-tower.mjs` to reproduce the field in this section. The [integer checks](verify-tower.mjs) certify the $256$ primes of $R$, the $321$ prescribed valuations, the digit count and both residues of $m$. The calculations of the Frobenius type at $q_{30127}$ and the local signs of $c$ are separate from that script.

## References and scope

* The [conditional input](#precise-conditional-input) specifies the forward clauses used in §7. See [`Corresponds` and `Bijection`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22682-L22698) for the parameters, rank, singleton and Satake assertions, and [`Unramified` and `Components`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22700-L22704) for the local identifications.
* For local ramification and unramified extensions see J.-P. Serre, *Local Fields*, especially the chapters on extensions of complete fields and ramification groups. For Dirichlet's theorem, class field theory, ray groups and Chebotarev see J. Neukirch, *Algebraic Number Theory*. We use the finite Galois Chebotarev theorem for unions of conjugacy classes, in its prime-ideal counting form and hence also for Dirichlet density. Inverting Frobenius does not change the counts.
* For the general genus calculation see D. A. Cox, *Primes of the Form $x^2+ny^2$*, on genera of primitive forms. Section 2 gives the argument for this discriminant.
* For pro-$p$ presentations, the five-term sequence and relation ranks see J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, on profinite cohomology and the structure of pro-$p$ groups. For Burnside and Schreier see J. D. Dixon, M. P. F. du Sautoy, A. Mann and D. Segal, *Analytic Pro-$p$ Groups*, Chapter 1.
* For the relation estimate see I. R. Shafarevich, *Extensions with prescribed ramification points*, and H. Koch, *Galois Theory of $p$-Extensions*. Section 2 derives the needed case via Artin–Verdier duality for constructible étale sheaves on number rings, as in J. S. Milne, *Arithmetic Duality Theorems*, second edition, Part II, and the Hochschild–Serre sequence for finite étale Galois covers, as in his *Étale Cohomology*, Chapter III.
* For the strict finite-group inequality see E. S. Golod and I. R. Shafarevich, *On the class field tower*, and the survey of Golod–Shafarevich groups by M. Ershov.
* For Jordan's normal abelian subgroup theorem see M. J. Collins, *On Jordan's theorem for complex linear groups*. For character theory and induction see J.-P. Serre, *Linear Representations of Finite Groups*. For normalized spherical induction and the Satake classification see the lectures on automorphic $L$-functions by A. Borel in *Automorphic Forms, Representations and $L$-Functions*. For the principal series criterion and local factors see I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive $p$-adic groups I*, and H. Jacquet, *Principal $L$-functions of the linear group*, in the same proceedings as Borel.
* The optional [MarkedTower.lean](MathlibProofs/MarkedTower.lean) proves infinitude of the marked quotient and constructs nested open normal levels under explicit group and presentation hypotheses. The arithmetic realization, cofinality and automorphic conclusions remain on paper. See the [hypotheses and build instructions](MathlibProofs/README.md#marked-tower).
* The companion [ClassTower.lean](ClassTower.lean) records abstract quotient and finite combinatorial arguments. To interpret the word model, take all finite quotients by open normal subgroups with right multiplication by topological generators starting at the identity. Positive words reach every state by finiteness, and intersections give common refinements and separate any finite list of distinct elements. For fixed open normal $V$ use words representing $V^{\mathrm{ab}}$ inside the finite quotient $G/\overline{[V,V]}$. They work simultaneously in every quotient abelian on $V$. Use irreducibles of all finite quotients for separation and Jordan's theorem as in §3. For the finite pattern count, consecutive pairs in each even cycle supply the required column pairings. For the power calculation, if $U_0$ is a primitive $2^{e+1}$-th root, then $U_0^{2^e}=-1$ and $1,U_0,\ldots,U_0^{2^e-1}$ form a rational basis of its cyclotomic field. In §6 the common polynomial from $C$ is integral by exact division by $(1-T)^2$ on the trace-two side. Substitution of $U_0^iT$ in it handles each auxiliary exponent $i$. The arithmetic realization, representation theory, densities and automorphic deduction here are mathematical arguments in the text.
