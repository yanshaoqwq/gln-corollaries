# One imaginary quadratic field, growing ranks and a fixed matching set

## Statement

Let $S$ be any finite set of rational primes, put $s=|S|$, and choose **one** integer $b\ge\max(64,6+4s)$. Under the finite-image Artin correspondence specified below, there exist **one imaginary quadratic field $K$** and a set $\mathcal A$ of its finite places of natural and Dirichlet density $7/9$ with the following properties.

For **every** $n=2^a$ with $a\ge 1$, there are at least

$$
M_n=2^{(b-1)n}
$$

pairs $(\pi_{x,2},\pi_{x,3})$ of cuspidal representations of $\mathrm{GL}_{14n}(\mathbf A_K)$. At any such rank the following hold.

* All $2M_n$ representations selected have conductor one, trivial central character and parameter $1^{\oplus 14n}$ at the complex place. No two are equivalent up to any Hecke character twist.
* **Within every pair**, the full Euler polynomials agree exactly on $\mathcal A$. This is the same set even as the rank changes. It contains every place over $S$. Over $S$ all $2M_n$ local parameters at this rank agree with one another.
* Off $\mathcal A$ the two members cannot be made locally equivalent by twisting. Even across different pairs, any member with label $2$ and any with label $3$ have different absolute traces at the $2n$-th power of Frobenius there.
* Within every pair the polynomials lie in $\mathbf Z[T]$ and are congruent modulo $3$ at **every** finite place. Off $\mathcal A$ they share exactly $12n$ eigenvalues with multiplicity and are **not** congruent modulo $9$. Cubing Frobenius restores equality.
* The set on which **all $2M_n$ ordinary traces** agree has density at least

  $$
  1-\frac{13}{28n}.
  $$

  In particular this simultaneous trace density tends to one. Section 8 proves a stronger conclusion. On one set of density one, all selected traces eventually vanish, even simultaneously for every positive power of Frobenius not divisible by four.

The fields in the auxiliary tower will vary. The ground field, the unramified $A_7$-extension defining $\mathcal A$, and the splitting conditions used to produce the tower are fixed before $n$ is chosen. The pairs are indexed by different auxiliary representations. We will also explain why the congruence at every place does not extend across those indices.

### How the two factors work

There are two useful ways to get high degrees. Section 3 gives a short general argument from FAb and Jordan once one has an infinite tower. For the quantitative statement, Sections 4 and 5 instead produce characters induced from an unramified extension of degree $n$. Their ordinary traces vanish simultaneously away from the primes splitting completely in that extension. Raising Frobenius to $2n$ makes every induced matrix the identity while preserving the discrepancies in the $A_7$ factor. Thus sparse ordinary traces coexist with a fixed positive density of different Euler factors.

| Field | Role | Dependence on the rank |
|---|---|---|
| $K$ | Imaginary quadratic ground field | Fixed |
| $L/K$ | Unramified $A_7$-extension determining the matching places | Fixed |
| $B$ and $E_\infty/B$ | Auxiliary imaginary quadratic field and its infinite tower with prescribed splitting | Fixed |
| $E_n$ | Level of $E_\infty$ of degree $n$ over $\mathbf Q$ | Varies |
| $F=KE_n$ | Unramified extension of $K$ from which the auxiliary characters are induced | Varies |

### Input and conventions

We use the [Artin clauses](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/GaloisRepresentations/Artin/Statement.lean#L33-L51) and [entry point](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/GaloisRepresentations/Artin/Main.lean#L11) pinned in the [README](README.md) as a hypothesis. We use cuspidality for irreducible complex Artin representations with local compatibility at all places, including the usual compatibilities with determinants, unramifiedness and character twists. Only the passage to automorphic representations uses this hypothesis.

Write $\Gamma_C$ for the absolute Galois group of a number field $C$, using a common algebraic closure. The normalization is $P_v(T)=\det(1-T\rho(\mathrm{Frob}_v))$ for an unramified parameter. A power trace uses $\mathrm{Frob}_v^k$. Densities count prime ideals of $K$ by norm. All the sets whose densities we compute at a given rank are specified by conjugacy-invariant conditions in finite Galois groups, so Chebotarev gives both kinds of density.

## 1. Choosing the ramification and the field

The extra ingredient for many pairs is a second quadratic field $B$. We will make many primes ramify in $K$ while splitting completely in an infinite extension of $B$. This gives a large space of valuation parities at each finite level. After base change to $K$ the corresponding quadratic characters will be unramified.

### Three sets of primes

Choose $b$ distinct primes $u_i>7$ outside $S$ by Dirichlet's theorem in progressions. Take

$$
\begin{aligned}
u_1&\equiv 11\pmod{12}, & u_1&\equiv 3\pmod 7,\\
u_i&\equiv 5\pmod{12}, & u_i&\equiv 1\pmod 7 \qquad (2\le i\le b).
\end{aligned}
$$

Put $U=\{u_1,\ldots,u_b\}$, $u^*=(-1)^{(u-1)/2}u$, and

$$
\Delta_B=\prod_{u\in U}u^*=-\prod_{u\in U}u,\qquad B=\mathbf Q(\sqrt{\Delta_B}).
$$

This is an odd fundamental discriminant since it is squarefree and $1$ modulo $4$. Choose a set $R$ of $4b$ more distinct primes $q>7$, disjoint from $U\cup S$, satisfying

$$
q\equiv5\pmod{12},\qquad q\equiv1\pmod 7,\qquad q\equiv1\pmod u\quad(u\in U).
$$

Again the moduli are pairwise coprime and the classes are units. Quadratic reciprocity gives $(u^*/q)=(q/u)=1$. Thus each $q$ splits completely in the compositum of the $\mathbf Q(\sqrt{u^*})$.

Consider the polynomial discriminant in the README family,

$$
f_m(X)=X^7-X-m,\qquad D(m)=6^6-7^7m^6.
$$

Indeed at each root $z$ of the derivative one has $z^6=1/7$ and $f_m(z)=-6z/7-m$. The resultant with the derivative is $7^7\prod_z f_m(z)=7^7m^6-6^6$, and the discriminant is $(-1)^{21}$ times this resultant.

Every $p\in U\cup R$ admits a root of $D$ modulo $p$. Indeed $p\equiv2\pmod3$ and $(7/p)=1$. For $u_1$ the reciprocity sign and $(3/7)$ are both $-1$, and for the others the sign and the symbol are both $1$. Cubing permutes $\mathbf F_p^\times$ since $3\nmid p-1$. Hence sixth powers are exactly squares, so $6^6/7^7$ is a sixth power. Such a root $x$ is nonzero and simple since $D'(x)=-6\cdot 7^7x^5$. Of the two lifts $x,x+p$, at least one has valuation exactly one for $D$, by

$$
D(x+p)\equiv D(x)+pD'(x)\pmod{p^2}.
$$

Keep a class modulo $p^2$ giving this valuation. Indeed if the first term $D(x)$ vanishes modulo $p^2$, the added term has valuation one.

Impose these classes simultaneously with

$$
m\equiv1\pmod6,\qquad m\equiv0\pmod p\quad(p\in S,\ p>3).
$$

The Chinese remainder theorem gives a progression $m=m_0+ct$, $c>0$. We choose a final prime $\ell$ to ensure injectivity of a squareclass restriction later. Schur's theorem on prime divisors of values of the nonconstant $D(m_0+ct)$ gives a prime $\ell>7$ outside $S\cup U\cup R$ and not dividing $c$, with a root on the progression modulo $\ell$. It is simple by the derivative formula since a root cannot vanish modulo $\ell$. Use the same lift for $D$ modulo $\ell^2$ and CRT once more. Take **one positive** $m$ satisfying everything. Thus

$$
v_p(D(m))=1\qquad(p\in U\cup R\cup\{\ell\}).
$$

Now fix $D=D(m)$, $K=\mathbf Q(\sqrt D)$ and the splitting field $L$ of $f_m$ over $\mathbf Q$. We have $D<0$ and $\gcd(D,42m)=1$ by the formula and $m\equiv1\pmod6$. In particular $K$ is imaginary quadratic and ramifies at all the selected valuation-one primes. Extra prime divisors and square factors cause no problem.

### The unramified simple factor

Modulo $2$, $X^7+X+1$ has no root in $\mathbf F_2,\mathbf F_4,\mathbf F_8$. On nonzero elements of $\mathbf F_4$ we have $X^7=X$, and on those of $\mathbf F_8$ we have $X^7=1$. Thus there is no factor of degree at most three, proving irreducibility. Modulo $3$ there is no linear root, and a nonzero root in $\mathbf F_9$ satisfies exactly $X^2+X-1=0$ since $X^7=X^{-1}$. This quadratic is irreducible and the reduction is separable. The remaining degree five is irreducible as there is no further factor of degree one or two.

The Frobenius cycle types give a $7$-cycle and a permutation of type $(2,5)$ whose fifth power is a transposition. Conjugating the transposition by the powers of the cycle gives the edges of a connected graph on seven letters (the nonzero step generates $\mathbf Z/7$). The edge transpositions generate $S_7$. The Vandermonde square root of $D$ transforms by the sign, hence $\operatorname{Gal}(L/K)=A_7$.

At $p\mid D$, a common root of $f_m$ and $f_m'$ must be $-7m/6$, and $42X^5$ is nonzero there. There is exactly one double root and all others are simple. Inertia preserves each residue root, so it lies in the subgroup permuting the two lifts of that double root. Its intersection with $A_7$ is trivial. At $p\nmid D$ all roots have distinct reductions and inertia is trivial. Thus $L/K$ is unramified at every finite place.

Define $\mathcal A$ by requiring that the Frobenius in $L/K$ have order prime to $3$. It contains all places over $S$. The types at $2$ and $3$ already have order prime to $3$. At $p>3$ in $S$ the reduction is $X(X^6-1)$, separable with Frobenius order dividing two since $p^2\equiv1\pmod6$. Restriction to a prime of $K$ takes a power of rational Frobenius at these unramified primes.

## 2. An infinite tower with prescribed splitting

Let $B_\infty/B$ be the maximal unramified pro-$2$ extension and $X=\operatorname{Gal}(B_\infty/B)$. For a pro-$2$ group use $d$ for the minimal number of topological generators and $r$ for the minimal number of relations on $d$ generators in a pro-$2$ presentation. We recall the precise versions of the class tower inputs used here.

1. Gauss genus theory for an imaginary quadratic field with $b$ distinct prime discriminants gives $\dim_{\mathbf F_2}(\mathrm{Cl}(B)/\mathrm{Cl}(B)^2)=b-1$. By class field theory and the pro-$2$ Burnside basis theorem, $d(X)=b-1$.
2. The Shafarevich relation bound for the maximal unramified pro-$2$ group of a totally imaginary number field $C$ gives a finite presentation with

   $$
   r-d\le \dim_{\mathbf F_2}\left(\mathcal O_C^\times/(\mathcal O_C^\times)^2\right)=r_2(C),
   $$

   where $r_2$ counts pairs of complex embeddings. We include the contribution from roots of unity. In particular $r(X)\le b$.
3. The Golod–Shafarevich inequality for a nontrivial **finite** $2$-group on a minimal generating set requires $r>d^2/4$. We use a strict margin in the other direction.

The field $B_0=\prod_{u\in U}\mathbf Q(\sqrt{u^*})$ (compositum) has degree $2^b$ over $\mathbf Q$ by the independent prime valuations. It contains $B$. At each $u$ only one quadratic factor ramifies, so inertia has order at most two and maps onto the inertia of $B/\mathbf Q$. Elsewhere all factors are unramified at finite primes. Hence $B_0/B$ is elementary abelian and unramified of degree $2^{b-1}$. By item 1 this is the entire elementary abelian subextension, fixed by the Frattini subgroup $\Phi(X)=\overline{X^2[X,X]}$.

One can check the genus count here directly. The field $B_0$ already gives the lower bound. For the upper bound, conjugation on ideal classes is inversion, since an ideal times its conjugate is principal. For any class of order dividing two, an ideal $I$ in the class satisfies $\overline I=(\alpha)I$. Then $\alpha\bar\alpha$ generates the unit ideal and is a positive rational number, so equals $1$. Write $\alpha=\beta/\bar\beta$, taking $\beta=1+\alpha$ unless $\alpha=-1$, in which case take $\beta=\sqrt{\Delta_B}$. Thus $(\beta)I$ is invariant. Split prime factors of an invariant ideal come in conjugate pairs and inert prime ideals are principal. The class is generated by ramified prime ideals, each of square principal, and their product is $(\sqrt{\Delta_B})$. This bounds the dimension of the two-torsion by $b-1$, and the quotient by squares has the same size as the two-torsion by finiteness.

Form $Y$ by dividing $X$ by the **closed normal subgroup generated by** a Frobenius for each prime of $B$ above $R$. There are $8b$ such primes. The Frobenius elements lie in $\Phi(X)$ since every $q\in R$ splits completely in $B_0$. Thus the elementary abelian quotient is unchanged. Lifting each new relator to the original free pro-$2$ group gives

$$
d(Y)=b-1,\qquad r(Y)\le b+8b=9b,\qquad 4(9b)<(b-1)^2
$$

for every $b\ge64$. Consequently $Y$ is infinite. This check on the generator count is essential when adding splitting relations.

Write $E_\infty$ for the resulting extension of $B$. Both the unramified tower and the imposed splitting conditions are stable under $\operatorname{Gal}(B/\mathbf Q)$, so $E_\infty/\mathbf Q$ is Galois with pro-$2$ group, infinite and unramified outside $U$ at finite primes. Every $q\in R$ splits completely in it, since unramified decomposition groups over $B$ are topologically generated by their Frobenius elements.

### Levels of every degree $2^a$

We can take nested fields $B=E_2\subset E_4\subset E_8\subset\cdots$ inside $E_\infty$, Galois over $\mathbf Q$ with $[E_n:\mathbf Q]=n$. Indeed, in the infinite pro-$2$ group over $\mathbf Q$, any open normal subgroup $N$ contains a strictly smaller open subgroup normal in the whole group, by residual finiteness. In the resulting finite quotient, choose a maximal proper subgroup of the image of $N$ among those normal in the whole quotient. Modulo this subgroup the image is minimal nontrivial normal, of order two. This last fact follows because a nontrivial normal subgroup of a finite $2$-group meets the center nontrivially by the class equation, and then contains a central subgroup of order two. Pulling back gives the desired step.

Fix a level and abbreviate

$$
E=E_n,\qquad F=KE,\qquad H=\operatorname{Gal}(E/\mathbf Q)\simeq\operatorname{Gal}(F/K).
$$

Indeed $K\cap E_\infty=\mathbf Q$ since $\ell$ ramifies in $K$ and is unramified in $E_\infty$. In particular $|H|=n$. The extension $KB/K$ is unramified. Away from $U$ this follows by unramified base change. At $u\in U$ the two quadratic radicands have odd valuation, so their ratio is a unit up to a square. Over $K$ it suffices to adjoin the square root of that unit, unramified or split in odd residue characteristic. Now $E/B$ is unramified, so $F/K$ is unramified by base change and transitivity. These arguments give an infinite unramified pro-$2$ extension of the **fixed** $K$.

## 3. Why degrees grow even without the splitting construction

Here is a general route to the unbounded degrees assertion. It also explains the abstract quotient argument in [ClassTower.lean](ClassTower.lean). Let $G$ be the Galois group of the maximal unramified pro-$2$ extension of $K$. It is infinite by Section 2 and finitely generated by the finiteness of the class group and the Burnside basis theorem. Every open subgroup $V$ has finite topological abelianization. Indeed, over its finite fixed field the extension is still unramified, so $V^{\mathrm{ab}}$ is a quotient of a finite ideal class group by class field theory. This property is called FAb.

**Degree lemma.** In any infinite topologically finitely generated FAb profinite group, continuous complex irreducibles of finite image have unbounded degree.

Suppose the degrees were bounded by $D_0$. Jordan's theorem on finite subgroups of $\mathrm{GL}_j(\mathbf C)$ gives an abelian normal subgroup of index bounded in terms of $j$. Taking the maximum for $1\le j\le D_0$ and pulling back, we get an open normal subgroup of index at most $J$ with abelian image for each irreducible. There are only finitely many such subgroups of bounded index. The action on at most $J$ cosets after numbering the cosets is determined by the finitely many permutations assigned to a fixed finite generating set, and a normal subgroup is the kernel of its coset action. Their intersection $V$ is open. Its image is abelian under every such irreducible. These representations separate points, since every nonidentity element survives in a finite quotient and the regular representation there is faithful and a sum of irreducibles. Therefore $V$ is abelian, and FAb makes it finite. This contradicts infinitude.

All finite quotients in which a fixed open normal $V$ has abelian image have order at most $[G:V]\,|V^{\mathrm{ab}}|$, since they kill $\overline{[V,V]}$. Here is how to instantiate the word formulation in Lean.

* Use all open normal subgroups as indices and the elements of each quotient as states. Read generators by right multiplication from the identity. Intersections give common refinements. Indices are unbounded because any finite list of distinct elements can be separated in one finite quotient by intersecting finitely many open normal subgroups.
* Positive words on the generators reach every state by density and finiteness, since inverse powers in a finite group are positive powers as well. Equality of states is preserved under left multiplication. The quotient $G/\overline{[V,V]}$ is finite by FAb, so choose words representing the subgroup $V^{\mathrm{ab}}$ in it. Any word landing in $V$ can be replaced by one of them in every quotient abelian on $V$. Lean counts the resulting products of a representative and a coset word.
* Take the representation family over all finite quotients, recording matrix values on words in a disjoint union over the degrees. The Jordan and separation hypotheses then follow as in the degree lemma.

Any finite Galois $2$-extension of $K$ is disjoint from $L$ over $K$. The Galois intersection gives a common quotient of $A_7$ and a $2$-group, necessarily trivial by nonabelian simplicity. Thus any of the irreducibles just obtained can serve as an independent tensor factor. The next two sections give more control by constructing many such factors directly.

## 4. Quadratic characters with many independent parity patterns

Keep $E,F,H$ as in Section 2. Each $q\in R$ has $n$ primes in $E$, permuted regularly by $H$. The space of binary patterns on these primes is

$$
P=\bigoplus_{q\in R}\mathbf F_2^{H},\qquad \dim P=4bn.
$$

Choose a prime over each $q$ to identify its row with $H$. All translations act simultaneously on the rows.

Let $V\subset E^\times/E^{\times 2}$ consist of the squareclasses $[\alpha]$ such that $E(\sqrt\alpha)/E$ is unramified at every finite prime outside $R$, allowing the trivial extension. This is an $H$-stable vector space by quadratic Kummer theory, or by multiplying the associated quadratic characters. At odd primes outside $R$ the condition is precisely even valuation. Define the $H$-equivariant map $p:V\to P$ by recording the valuations modulo two at the primes over $R$. Its kernel consists of everywhere unramified quadratic characters, a finite space by class field theory.

### Cost of the global conditions

We bound the codimension of $p(V)$ using the ray class group $C_4(E)$ modulo $4\mathcal O_E$. Write $d_2(C)=\dim_{\mathbf F_2}(C/C^2)$ for a finite abelian group $C$.

* All unramified quadratic extensions of $E$ are inside $B_\infty$. Indeed $E/B$ is Galois of $2$-power degree, and the compositum of the $B$-conjugates of such an extension is elementary abelian over $E$, Galois of $2$-power degree over $B$ and still unramified. Thus class field theory and the pro-$2$ Schreier bound applied in the **unrestricted** group $X$ give

  $$
  d_2(\mathrm{Cl}(E))\le 1+[E:B](d(X)-1)=1+\frac n2(b-2).
  $$

* In the ray class exact sequence the kernel of $C_4(E)\to\mathrm{Cl}(E)$ is a quotient of $(\mathcal O_E/4\mathcal O_E)^\times$, of size at most $4^n$. On quotienting both class groups by squares, the new kernel is the image of the old one. Indeed, if a class maps to a square, divide it by the square of any lift of the square root. Thus the kernel contributes at most $2n$ dimensions. Hence

  $$
  d_2(C_4(E))\le 1+\frac n2(b-2)+2n.
  $$

* Send a pattern $z$ to the product $I_z$ of its indicated prime ideals, in $C_4(E)/C_4(E)^2$. This is linear. If $z$ is in the kernel, write $I_z=\mathfrak a^2(\alpha)$ with $\mathfrak a$ a fractional ideal prime to $2$ and $\alpha\equiv1\bmod 4$ locally at every dyadic prime. Then $\alpha$ has parity pattern $z$ and even valuation at all odd primes outside $R$. At the dyadic primes the integral polynomial

  $$
  X^2-X+(1-\alpha)/4
  $$

  has separable reduction and adjoins $(1+\sqrt\alpha)/2$. Thus the local extension is unramified or split. This proves that the kernel is contained in $p(V)$.

In particular the codimension lost is at most the displayed ray class bound. No assumption on principality of the individual split primes has been made.

### Restriction and the primes in $S$

The restriction $V\to F^\times/F^{\times 2}$ is injective. The only possible nontrivial kernel class on the full squareclass group of $E$ is $[D]$, as is seen by squaring $x+y\sqrt D$ with $x,y\in E$. But $\ell$ is unramified in $E/\mathbf Q$ and $v_\ell(D)=1$, so $[D]$ has odd valuation over $\ell\notin R$ and is outside $V$. The restriction is $H$-equivariant via the isomorphism of Section 2.

Each restricted class gives a quadratic character $\lambda_\alpha$ of $\Gamma_F$ unramified everywhere at finite primes. Outside $R$ this follows by base change. At $q\in R$, the extension $F/E$ has ramification index two since $q$ splits completely in $E$ and ramifies in $K$. Every valuation from $E$ therefore becomes even, sufficient at an odd prime.

Impose $\lambda_\alpha(\mathrm{Frob}_w)=1$ at every place $w$ of $F$ above $S$. These are at most $2sn$ linear conditions since $[F:\mathbf Q]=2n$. Write $V_S$ for the resulting $H$-stable subspace (the places are permuted by $H$) and $W=p(V_S)$. Since $V/V_S$ surjects onto $p(V)/W$, the dimension drop under the linear image cannot exceed the original codimension. Thus

$$
\begin{aligned}
\dim W
&\ge 4bn-\left(1+\frac n2(b-2)+2n+2sn\right)\\
&\ge 3bn.
\end{aligned}
$$

Indeed $1+\frac n2(b-2)\le bn/2$ for $n\ge2$, and $2+2s\le b/2$ for our choice of $b$. The squareclasses being counted belong to $E$, and their characters over $F$ retain the information in the patterns by injectivity.

## 5. Choosing many irreducibles at the same level

Call a pattern free if its stabilizer in $H$ is trivial. Every nonidentity translation has cycles of even length on $H$ because $H$ is a $2$-group acting regularly. A fixed pattern is constant on those cycles. It has at most $n/2$ independent bits per row, so at most $(n-1)2^{2bn}$ patterns in the entire space are nonfree, by a union bound.

We further separate patterns up to translation followed by adding a constant bit on each row, possibly different for the different rows. These changes form a group of operations, as translations preserve row constants. Each pattern rules out at most $n2^{4b}$ patterns, including itself. The available count suffices since

$$
n2^{2bn}+2^{(b-1)n}\, n2^{4b}
\le 2n\cdot 2^{(b-1)n+2bn}
\le 2^{3bn}.
$$

Here $4b\le 2bn$ and $2n\le 2^n$. Starting in $W$, discard nonfree patterns and greedily keep a pattern while excluding its entire class. This selects at least $M_n$ free patterns separated as claimed, even if some excluded patterns lie outside $W$.

For each selected $x$ choose a lift in $V_S$, write $\lambda_x$ for its character of $\Gamma_F$, and put

$$
\tau_x=\operatorname{Ind}_{\Gamma_F}^{\Gamma_K}\lambda_x.
$$

We record the properties needed below.

1. **Degree, image and ramification.** In the coset basis these are signed permutation matrices of degree $n$. The underlying action factors through the regular action of $H$ on itself. The image lies in $(\{\pm1\}^n)\rtimes H$, a finite $2$-group. Inertia in $\Gamma_K$ lies in $\Gamma_F$ because $F/K$ is unramified. All conjugate characters of $\lambda_x$ are unramified there, so the induced representation is unramified. Its determinant takes values in $\{\pm1\}$.
2. **Irreducibility.** Restriction to the normal subgroup $\Gamma_F$ is the direct sum of the $H$-conjugates of $\lambda_x$. They are distinct by equivariance, injectivity and freeness of $x$. Frobenius reciprocity gives endomorphism dimension one. Finite image implies semisimplicity, giving irreducibility.
3. **Exclusion of twists.** Suppose $\tau_y\simeq\tau_x\otimes\xi$ for a character of $\Gamma_K$. Restricting to $\Gamma_F$ gives $\lambda_y=\lambda_x^h\,\xi|_{\Gamma_F}$ for some $h\in H$. The quotient $\lambda_y/\lambda_x^h$ is $H$-invariant because it extends to $\Gamma_K$. This quotient comes from the difference of the lifted squareclasses in $V_S$. By injectivity that difference is itself $H$-invariant in $V$, hence $y-hx$ is invariant in $P$. In the regular action this means a constant in each row, which our selection excludes for distinct $x,y$.
4. **Trace support.** If $g\in\Gamma_K$ maps to a nonidentity element of $H$, the permutation of the cosets has no fixed points. Thus $\operatorname{tr}\tau_x(g)=0$ simultaneously for all $x$.
5. **Agreement above $S$.** Let $g$ be Frobenius at $v$ over $S$, and let $f$ be the order of its image in $H$. The permutation consists of $n/f$ cycles of length $f$. The element $g^f$ represents Frobenius at a place of $F$ over $v$ modulo inertia. All the conjugate characters are trivial there by the conditions on $V_S$. Hence $\tau_x(g)^f=1$. The signs have product $1$ around every cycle, so the polynomial is $(1-T^f)^{n/f}$ independently of $x$. Indeed a cyclic signed permutation is conjugate by a diagonal change of signs to the ordinary cycle when the sign product is $1$.

These are direct inductions from one normal subgroup at each level. The support estimate does not require any claim about the supports of arbitrary irreducible characters of $2$-groups.

## 6. The fixed factor and the local calculation

For $0\le j\le3$ let $P_j$ be the permutation character of $A_7$ on the $j$-subsets. The inner product $\langle P_i,P_j\rangle$ is the number of orbits on pairs, namely $\min(i,j)+1$. Every intersection size from zero to $\min(i,j)$ occurs since $i+j\le6$. It determines an $S_7$-orbit, and the four regions cut out by two subsets include one with at least two elements. A transposition there stabilizes the pair, so the orbit does not split under $A_7$.

Thus $\chi_2=P_2-P_1$ and $\chi_3=P_3-P_2$ are orthogonal virtual characters of norm one, each of positive degree $14$. Their expansions in irreducible characters have integer coefficients of squared sum one, so both are irreducible. Denote the representations by $\sigma_2,\sigma_3$. Their determinants are trivial since $A_7$ is perfect.

For cycle lengths $d_i$, the value of $P_j$ is the coefficient of $u^j$ in $\prod_i(1+u^{d_i})$, since a fixed subset is a union of cycles. With $m_d$ cycles of length $d$ the total count of such permutations is $7!/\prod_d(d^{m_d}m_d!)$ by ordering the cycles and removing rotational and ordering redundancies. This gives the table below, with fixed points suppressed and the two classes of $7$-cycles combined. The finite calculations are also in [SubsetPairs.lean](SubsetPairs.lean).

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

For $g\in A_7$ of order prime to three, all powers stay in the first five rows and their traces agree. For $g$ in the last three rows the ordered values at $g^k$ stay equal to the ordered values at $g$ when $3\nmid k$. Only the two transpositions in the mixed type can disappear, leaving the same values. When $3\mid k$, the $3$-cycles disappear and the two traces agree. In particular the matching set in $A_7$ has size $1+105+630+504+720=1960$ out of $2520$ and

$$
\delta(\mathcal A)=\frac{1960}{2520}=\frac79.
$$

### Propagation to arbitrary finite $2$-group factors

Let $h$ be an element of a finite $2$-group and let $\tau$ be a complex representation of positive degree $m'$ of that group. For $(g,h)$ the $k$-th power traces of the external tensor products are

$$
\chi_j(g^k)\operatorname{tr}\tau(h^k),\qquad j=2,3.
$$

On the first five rows all powers match, so the full polynomials agree by Newton's identities. On the last three rows take a power $N$ of two killing $h$. The absolute power traces are then $2m'$ and $m'$ in some order. This distinguishes the full polynomials even when the first tensor traces both vanish. The argument works for two different auxiliary factors of the same degree for the **obstruction**, using a common $N$. For the $\tau_x$ of Section 5, **$N=2n$ works at every place** since the $n$-th power of each matrix is diagonal with entries $\pm1$.

At a mismatch the original two multisets of $14$ eigenvalues, after ordering the two sides to have traces $2,-1$, have the form

$$
C\sqcup\{1,1\},\qquad C\sqcup\{\zeta_3,\zeta_3^{-1}\},\qquad |C|=12,
$$

with $\zeta_3$ a primitive cube root. Indeed the difference of their $k$-th power sums is $3$ for $3\nmid k$ and zero otherwise. This is the difference for the two displayed exceptional pairs. Appending the opposite pair to each multiset therefore gives identical power sums, hence identical enlarged multisets. Subtracting multiplicities gives the claimed decomposition since the two exceptional pairs are disjoint.

Write $\beta_1,\ldots,\beta_{m'}$ for the eigenvalues of $\tau(h)$. For the **same** auxiliary factor, the common multiset after tensoring is exactly the union with multiplicity of the $\beta_i C$. The residual multisets are disjoint because the $\beta_i$ have $2$-power order while the $\zeta_3^{\pm1}\beta_i$ have order divisible by three. The two residual factors for each $i$ are

$$
(1-\beta_iT)^2,\qquad 1+\beta_i T+\beta_i^2T^2.
$$

Their difference is $-3\beta_i T$. Thus the polynomials agree modulo the ideal $(3)$ of the ring of algebraic integers, simultaneously for all elements. They also agree exactly after cubing the group element, by the power computation.

With $\tau_x$ all power traces are integers since the matrices are signed permutations and the table is integral. Newton's identities give rational coefficients, and the eigenvalues are roots of unity, so these coefficients are in $\mathbf Z$. The congruence thus holds in $\mathbf Z[T]$ since a rational algebraic integer is an integer. It is sharp off $\mathcal A$. Congruence modulo $9$ would imply congruence of every power sum modulo $9$, by the integral Newton recursion expressing power sums in terms of coefficients. At $2n$ the difference is $\pm3n$ with $3\nmid n$.

## 7. Artin representations and the automorphic conclusions

At a given rank take the joint image $J$ of the $\tau_x$ on $\Gamma_K$. This is a finite $2$-group, a subgroup of a product of finite $2$-groups. By Section 3 the joint image including $L/K$ is $A_7\times J$. Define

$$
\rho_{x,j}=\sigma_j\boxtimes\tau_x,\qquad j\in\{2,3\},
$$

inflated to $\Gamma_K$. These are irreducible by the direct product character inner product, which is the product of the two norms squared. They are unramified at every finite prime, and

$$
\det\rho_{x,j}=(\det\sigma_j)^n(\det\tau_x)^{14}=1.
$$

The complex parameter is trivial of dimension $14n$ since the absolute Galois group of $\mathbf C$ is trivial. The correspondence in the statement gives the asserted cuspidal representations, conductors, central characters and complex parameters. Section 6 gives the exact Euler matching set and congruences, including places over $3$ and over primes dividing $D$. At $v$ over $S$, Section 5 gives a common auxiliary spectrum and $v\in\mathcal A$, so all the tensor spectra at this rank agree.

### Twists and simultaneous agreement

At a mismatch a ramified character twist gives nontrivial scalar inertia, so cannot identify the unramified parameters. Its inertia invariants are zero and its standard polynomial is $1$. An unramified twist identifying the polynomials would have a scalar $z$ satisfying $z^{14n}=1$ by determinants. Absolute traces at the $2n$-th power would have to agree, which is impossible for opposite labels by Section 6. In particular no twist can improve the density within any of the pairs.

Suppose a global Hecke character twist identified two representations at this rank. Its $14n$-th power would be trivial by central characters, so it corresponds by class field theory to a finite-order Galois character $\xi$. Local compatibility and Chebotarev give equivalence of the twisted Artin representations. Indeed their traces coincide on every conjugacy class in a joint finite quotient. The character $\xi$ is trivial on the kernel of the map to $A_7\times J$ since both untwisted representations are trivial there. It therefore factors through that product and is trivial on $A_7$. Restricting to $A_7$ forces the labels to agree. Restricting to $J$ and cancelling multiplicity $14$ in the characters gives $\tau_y\simeq\tau_x\otimes\xi$, excluded in Section 5 for distinct indices.

For ordinary traces, the projection $J\to H$ is well defined and surjective since one can read off the regular permutation from any one of the signed permutation matrices. Outside its kernel every auxiliary trace vanishes. Also both $A_7$ traces vanish on the $630+720$ elements of types $4\,2$ and $7$. By independence the only possible failure of simultaneous trace agreement lies in a set of density

$$
\frac{1}{n}\left(1-\frac{630+720}{2520}\right)=\frac{13}{28n}.
$$

This proves the simultaneous trace estimate. More precisely, for uniform $h\in J$ put $t_x=\operatorname{tr}\tau_x(h)$. The density of failure is exactly

$$
\frac{560}{2520}\Pr(\exists x,\ t_x\ne0)
+\frac{610}{2520}\Pr(\exists x,y,\ t_x\ne t_y).
$$

The first term comes from the three mismatch rows, where even one nonzero auxiliary trace distinguishes two partners. The second comes from the rows with common nonzero value, where only a difference of auxiliary traces matters. Both probabilities are at most $1/n$. For a single pair the second term is zero, and $\Pr(t_x\ne0)\ge1/n^2$ by $\mathbf E|t_x|^2=1$ and $|t_x|\le n$. Thus ordinary trace agreement within each pair has density between $1-2/(9n)$ and $1-2/(9n^2)$.

The quantifier on the congruence matters. For $x\ne y$ there cannot be polynomial congruence modulo $3$ at every place between a member with index $x$ and one with index $y$. Otherwise Chebotarev at classes $(1,h)$ would give $14\operatorname{tr}\tau_x(h)\equiv14\operatorname{tr}\tau_y(h)\pmod3$ for every $h\in J$. Cancel $14$, multiply by $\operatorname{tr}\tau_x(h^{-1})$, and sum over $J$. Character orthogonality for distinct irreducibles gives $|J|\equiv0\pmod3$, impossible. This argument finds a differing class with first coordinate $1$, hence a positive-density subset of $\mathcal A$. In particular, opposite labels from different pairs have matching density strictly below $7/9$ since they also differ everywhere off $\mathcal A$. The simultaneous $7/9$ and modulo $3$ statements compare the partners of each pair.

## 8. One density-one set for the whole sequence

We may use the nested levels from Section 2. On a **single set of places of natural and Dirichlet density one**, each place $v$ has a cutoff $a_0(v)$ such that for every $a\ge a_0(v)$, every selected representation at level $n=2^a$, and every positive $k$ with $4\nmid k$, the trace at $\mathrm{Frob}_v^k$ is zero. The choice of cutoff is simultaneous in both the representation and $k$.

First consider $k=1$. Let $D_a$ be the places splitting completely in $KE_{2^a}/K$. They decrease and have density $2^{-a}$. Their intersection therefore has upper density zero in either sense. Outside $D_a$ every later regular permutation has no fixed point. In fact, for a fixed cutoff $a$ the whole tail has zero ordinary trace outside a set of density $13/(28\cdot 2^a)$. Intersect $D_a$ with the condition that the fixed pair of characters is not simultaneously zero and use the independence from $L/K$ in Section 3. No single cutoff works on a density-one set, since complete splitting in the finite joint field at that cutoff has positive density.

For the simultaneous assertion let $G$ be the Galois group of the union of these levels over $K$. It is an infinite pro-$2$ group and every open subgroup has finite abelianization, by the unramified class field argument in Section 3. We claim that the closed set $Z=\{g\in G:g^2=1\}$ has Haar measure zero.

Indeed, let $Z_a$ be the preimage of the square-one set at level $a$. These clopen sets decrease to $Z$. If $Z$ had positive measure, then for some $a$ its relative measure in $Z_a$ would exceed $3/4$. Some coset of the corresponding open normal subgroup $N$ would have this property too. For any $u,v\in N$, right translation by $u,v,uv$ preserves the coset and its measure. The union bound gives an $x$ for which $x,xu,xv,xuv$ all belong to $Z$. Conjugation by $x$ then inverts $u,v,uv$, forcing $uv=vu$. Thus $N$ would be abelian and hence finite, contradicting the infinitude of $G$.

By Chebotarev, the densities of the places satisfying the square-one condition at level $a$ equal the measures of $Z_a$ and tend to zero. Outside their intersection the order of Frobenius is eventually divisible by four and stays so. No positive power with $4\nmid k$ can then fix a point in the regular action. The signed permutation trace and hence the tensor trace vanish. This conclusion concerns the sequence of power traces. The Euler polynomials of each pair still disagree at every level on the fixed set of density $2/9$.

## A reproducible instance

Here is one way to specify a particular $K$ with $S$ all fourteen primes through $43$ and $b=64$. This finite check is separate from the existence proof.

* Take $u_1=59$, then the first $63$ primes above $43$ which are $5$ modulo $24$ and $1$ modulo $7$, in increasing order. Use the next prime of this latter progression for $\ell$. Trial division gives $u_{64}=27749$ and $\ell=27917$.
* Put $A=\prod_{u\in U}u$. For $i=0,1,\ldots$ test $q=1+(4+24i)7A$. Keep the first $256$ candidates satisfying

  $$
  q<A^2,\qquad 2^{q-1}\equiv1\pmod q,\qquad
  \gcd(2^{(q-1)/u}-1,q)=1\quad(u\in U).
  $$

  All powers in these tests can be taken modulo $q$. These tests **prove** primality. For every prime divisor $r$ of $q$, the order of $2$ modulo $r$ divides $q-1$ but does not divide $(q-1)/u$ for any $u\in U$. It is therefore divisible by every $u$, so $r\ge A+1>\sqrt q$. The candidates meet the required progressions since $7A\equiv1\pmod{12}$. In fact $q\equiv5\pmod{24}$.
* For $p\in U\cup R\cup\{\ell\}$ choose the smaller positive root $x$ of $D$ modulo $p$. To compute it, take either square root $w$ of $7$ modulo $p$, set

  $$
  y=\left(\frac{216}{343w}\right)^{(2p-1)/3}\pmod p,\qquad x=\min(y,p-y)
  $$

  using the least positive residue for $y$. Since $3\cdot(2p-1)/3=1+2(p-1)$, the exponent inverts cubing on $\mathbf F_p^\times$, and $(216/(343w))^2=6^6/7^7$. Changing the square root negates $y$. Keep $x$ unless $p^2\mid D(x)$, in which case take $x+p$.
* Take the least positive simultaneous CRT solution $m$ for the selected lifts and the congruences over $S$ in Section 1. Explicitly, to add $m\equiv y\pmod r$ to a current residue $a$ modulo $c$, replace $a$ by $a+c((y-a)c^{-1}\bmod r)$ and $c$ by $cr$, starting with $(a,c)=(1,6)$. All moduli combined after the initial $6$ are mutually coprime and prime to $6$.

For comparison, an independent integer computation gave the following checks. The first and last retained indices were $89$ and $40062$. The least positive $m$ has $132680$ decimal digits, with

$$
m\equiv713357465\pmod{1000000007},\qquad m\equiv77989880\pmod{1000000009}.
$$

The computation checked the conditions over $S$ and evaluated $D(m\bmod p^2)$ modulo $p^2$ for all $321$ selected primes. Each residue was a nonzero multiple of $p$. Thus this prescription specifies a single $K=\mathbf Q(\sqrt{D(m)})$ without requiring the factorization of $D(m)$. Reproduce these numerical checks with `node verify-tower.mjs` using [the exact integer script](verify-tower.mjs). They are outside Lean.

## References and theorem forms

The [README](README.md) supplies the pinned correspondence hypothesis, the septic family and the subset pair. The following are the standard inputs used in the argument.

* Dirichlet's theorem gives infinitely many primes in each reduced residue class. For the prime-divisor theorem of Schur used in Section 1 one can also argue directly. For a nonconstant integral $f$ choose $a$ with $A=f(a)\ne0$. If all prime divisors of its nonzero values belonged to a finite set with product $P_0$, the nonconstant integral polynomial $f(a+AP_0t)/A$ would be $1$ modulo every prime in that set, yet attain absolute value greater than one.
* For genus theory see D. A. Cox, *Primes of the Form $x^2+ny^2$*, on genera of primitive forms. The version used here is the principal genus theorem for an odd negative fundamental discriminant with $b$ prime divisors, giving index $2^{b-1}$ for the squares in the class group. For local unramified extensions, the ray class sequence, Artin reciprocity and the Frobenius density theorem see J. Neukirch, *Algebraic Number Theory*, and J.-P. Serre, *Local Fields*. In particular the maximal unramified abelian extension of a totally imaginary field has group its ordinary ideal class group. Chebotarev gives density $|C|/|G|$ for a union $C$ of conjugacy classes in a finite Galois group $G$.
* For the pro-$p$ tools see J. D. Dixon, M. P. F. du Sautoy, A. Mann and D. Segal, *Analytic Pro-$p$ Groups*, on finitely generated pro-$p$ groups. The Burnside basis theorem identifies $d(X)$ with the dimension of $X/\Phi(X)$, and Schreier gives $d(V)\le 1+[X:V]\,(d(X)-1)$ for open $V$.
* For the unramified relation estimate see I. R. Shafarevich, *Extensions with prescribed ramification points*, and H. Koch, *Galois Theory of $p$-Extensions*, on generator and relation ranks with restricted ramification. Section 2 uses only the totally imaginary, empty ramification set case of the Shafarevich bound, with $p=2$ and $r-d\le r_2$. For the finite-group inequality see E. S. Golod and I. R. Shafarevich, *On the class field tower*, and M. Ershov, *Golod–Shafarevich groups: a survey*. The split quotient is treated by adding relations explicitly.
* For character orthogonality, induction, Frobenius reciprocity and the regular representation see J.-P. Serre, *Linear Representations of Finite Groups*. For Jordan's theorem in the normal abelian subgroup form see M. J. Collins, *On Jordan's theorem for complex linear groups*. No particular Jordan constant is needed.

## What Lean checks

[ClassTower.lean](ClassTower.lean) uses Lean 4.34.1 and the `TensorMatching` and `SubsetPairs` modules. All new declarations are in `ClassTower`. From this directory in PowerShell run

```powershell
lake build ClassTower
```

| Declarations | Scope |
|---|---|
| `Tower.common_refinement`, `Tower.index_bound`, `Tower.unbounded_degrees`, `Tower.from_finite_abelianizations` | A quotient is recorded by its initial state and generator transitions on a finite set of size its index. Lean enumerates bounded transition tables, obtains common refinement and derives the index bound from finite lists representing abelianizations. The degree theorem assumes directedness, unbounded indices, the word properties in Section 3, finite representatives, the Jordan conclusion and separation on words. |
| `Discriminant.lift`, `Discriminant.stable`, `Discriminant.progression`, `Discriminant.positive_solution` | A simple root has one of two lifts with divisibility by the modulus but not its square. This persists modulo the square. Any finite list of simple roots and ordinary congruences with positive moduli and pairwise Bézout identities for the final moduli yields a progression and a positive solution. |
| `Bounds.marked`, `Bounds.dimension`, `Bounds.packing` | The strict relation inequality, the lower bound on remaining dimension from the stated costs, and the exponential counting margin. |
| `Patterns.many` | From a duplicate-free list of sufficiently many binary grids, selects the asserted number of free, pairwise separated grids. The translation data include a pairing of columns for each nonidentity translation, supplied in the proof by taking consecutive pairs around each even cycle. Lean counts the possible fixed grids, accounts for translations and row flips, and proves the greedy selection. |
| `Patterns.excludes_twist` | The invariant-difference obstruction for separated grids, assuming transitivity, equivariance, injective restriction and the pattern formula for the quotient character. |
| `Powers.all_powers`, `Powers.abs_detector`, `Powers.cube`, `Powers.simultaneous_mass` | For every allowed cycle type and nonempty list of exponents of $2^{e+1}$-th roots, the all-power coefficient criterion, the absolute trace test at the clearing power, equality on cubes and the weighted count for a nonempty family of pair comparisons. The absolute test allows distinct spectra of the same length. |
| `Powers.trace_mod_three`, `Powers.sharp_at_probe`, `Euler.mod_three` | Divisibility of power-trace coefficient differences by three, failure of divisibility by nine at the detecting power for lengths $2^a$ on a mismatch, and a coefficient congruence for adjoining all exceptional factors to an arbitrary common part. |
| `Support.vanishes`, `Support.trace_bound` | Vanishing of signed permutation traces off the identity in a regular action, and the $13/(28n)$ failure bound for ordinary traces across all pairs. The input is a list of projected elements with arbitrary sign vectors and the identity fiber size given by the quotient index. |

For the trace interpretation take a primitive $2^{e+1}$-th root $U$. Its cyclotomic polynomial is $X^{2^e}+1$, so exponents from the upper half of a period contribute with a minus sign in the basis $1,U,\ldots,U^{2^e-1}$. At the clearing power only the constant coefficient remains. The polynomial check uses integer arrays for powers of $T,U$ before specialization. The common part can be encoded in these arrays because $\prod_{\gamma\in C}(1-\gamma T)$ has integral coefficients. Indeed it is the original integral polynomial divided exactly by $(1-T)^2$ on the trace-two side. Substitute $U^xT$ in it for each auxiliary exponent $x$ and multiply.

The field construction, theorems on profinite groups and class groups, realization of the grids by characters, representation theory, cyclotomic and polynomial interpretations, passage to densities, and automorphic application are written arguments. Lean does not construct the number fields or representations or verify the correspondence hypothesis.
