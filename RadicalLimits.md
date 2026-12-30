# Simultaneous radical limits at primitive integral points

**Abstract.** Assume the $abc$ inequality. For positive coprime integers $a,b$ with $a+b=c$, we obtain every point of the closed heptahedron proposed by Martin and Simpson for the logarithms of the three radicals divided by $\log c$. We give lower bounds for the number of realizations in short intervals with a prescribed range for $a/c$ and a fixed admissible residue class. For binary forms with squarefree product, the individual degree bounds and a total deficit of at most two characterize all simultaneous radical limits. The proof prescribes multiplicities in fibers of rational maps of the projective line. Both the least of the three prime factor counts with multiplicity and the least of the three largest prime exponents have limsup $2/\log 30$ after division by $\log c$. Ordinary $abc$ suffices for the limits and counts. A separate effective hypothesis gives computable thresholds for rational data.

## 1. Which triples of radicals occur?

Write $r(n)=\prod_{p\mid n}p$ for a nonzero integer $n$, with $r(\pm1)=1$. All logarithms are natural. An integral pair is primitive if its coordinates have gcd one. For positive integers $a,b,c$ with $a+b=c$ and $\gcd(a,b)=1$, put

$$
 \mathbf R(a,b,c)=\frac{1}{\log c}
 \big(\log r(a),\log r(b),\log r(c)\big).
$$

**Question.** As $c\to\infty$, is the set of limit points of $\mathbf R$ exactly

$$
 \mathcal P=\{x\in[0,1]^3\mid x_1+x_2+x_3\ge1\}?
$$

[Greg Martin and Reginald M. Simpson][MS] propose attainment of this heptahedron and report an unconditional explicit open set obtained by the circle method. Their author-hosted abstract describes a manuscript in preparation and leaves the coprimality condition implicit. We ask the question for primitive sums. Without primitivity, $(2^n,2^n,2^{n+1})$ gives the origin.

The outer bound concerns the product of the radicals. The converse asks for three separate two-sided approximations, in a specified order. We prove it even when the limiting ratio $a/c$ and a congruence class of $(a,b)$ are fixed in advance.

[Kane's Theorems 1 and 2][KaneThm] give unconditional estimates with three upper cutoffs. For $0<\beta_i\le1$ let $s_\beta=\beta_1+\beta_2+\beta_3$ and count relatively prime triples of nonzero signed integers with

$$
 A_1+A_2+A_3=0,\qquad \max_i |A_i|\le N,\qquad
 r(A_i)\le |A_i|^{\beta_i}\quad(1\le i\le3).
$$

For $s_\beta>1$ the count is $\gg N^{s_\beta-1}/(\log N)^2$. Throughout the stated range it is $\ll_\varepsilon N^{s_\beta-1+\varepsilon}+N^{1+\varepsilon}$ for each $\varepsilon>0$, with the exponents fixed. Omitting zero entries changes any count allowing them by at most six triples, since the remaining two integers must be $1,-1$ in some order. These cutoffs use the individual heights, following the definition on pp. 1–2. Kane's abstract uses $N^{\beta_i}$ and writes the equation as $A+B=C$. In Theorem 1 below the signed triple is $(a,b,-c)$ with $a,b>0$. Each coordinate must lie within a prescribed distance of its target on the common scale $\log c$.

### The arithmetic hypothesis

For each positive rational $e$ assume there is a constant $K(e)\ge1$ such that for positive integers $u,v,w$,

$$
 u+v=w,\qquad \gcd(u,v)=1
 \quad\Longrightarrow\quad
 w\le K(e)\,r(uvw)^{1+e}.
 \tag{A}
$$

We use the following statements as **conditional inputs** at revision [`0364b3e`][rev] of `openai/math`.

* The [ordinary $abc$ statement][ordinary], `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`, gives a strict inequality with an existential multiplier for every positive real increment. Coprime summands give the required pairwise coprimality on the set of the three entries. Restricting to rational increments and enlarging the multiplier gives (A).
* For **effectivity** we use two statements in `OAI.NumberTheory.ABC.Effective`. The inequality [`explicit_abc_bound`][effective] assumes coprime positive summands and their sum. For a positive real increment it gives a weak bound with the cutoff as multiplier. Take $K(e)=\max(1,\operatorname{cutoff}(e))$. The `limit` component of [`primrec_maximizers`][recursive] asserts the existence of a primitive recursive function of $p,q$ agreeing with $\operatorname{cutoff}(p/q)$ for positive integers $p,q$.

We take the cited statements as hypotheses. All the radical limits and counts proved here require only (A). For fixed data and accuracy our bounds use finitely many multipliers. Ordinary $abc$ leaves their values unspecified. The effective statements imply that a uniform procedure exists for computing sufficient constants and height thresholds for the indicated rational parameters. We give the dependence on the multipliers. We supply no implementation of the cutoff and use no growth estimate for $K$.

### Theorem 1. Quantitative attainment

Use the maximum norm and real height and width parameters. Call a class $(a_*,b_*)\bmod M$ **admissible** if $\gcd(a_*,b_*,M)=1$. Fix an odd integer $d\ge3$, an integer $M\ge1$ and an admissible class. Assume (A). There are positive $C,c_0,H_0$ depending only on these fixed data, with $H_0>\exp(d)$, such that whenever

$$
 H\ge H_0,\qquad T=H^{1/d},\qquad
 C\,\frac{\log T}{T\log\log T}\le\lambda\le1,
 \qquad 0\le\theta\le1,\qquad x\in\mathcal P,
$$

at least $c_0\lambda^2T^2$ distinct ordered triples of positive integers satisfy

$$
 \begin{gathered}
 a+b=c,\qquad \gcd(a,b)=1,\qquad
 (a,b)\equiv(a_*,b_*)\pmod M,\\
 H<c<H(1+\lambda),\qquad |a/c-\theta|<\lambda,\qquad
 \|\mathbf R(a,b,c)-x\|_\infty<4/d .
 \end{gathered}
 \tag{1}
$$

For every fixed $\theta\in[0,1]$ the limit set in this class along sequences with $c\to\infty$ and $a/c\to\theta$ is $\mathcal P$.

For the outer inclusion, each coordinate lies in $[0,1]$. The entries are pairwise coprime, so for rational $0<\varepsilon<1$ we have

$$
 \sum_{j=1}^3 R_j(a,b,c)\le1-\varepsilon
 \quad\Longrightarrow\quad
 c\le K(\varepsilon/2)^{1/[1-(1+\varepsilon/2)(1-\varepsilon)]}.
 \tag{2}
$$

This follows by substituting $r(abc)\le c^{1-\varepsilon}$ into (A). The exponent denominator is $\varepsilon(1+\varepsilon)/2>0$. To prove attainment we treat the three entries as the values of $X,Y,X+Y$.

### Theorem 2. A uniform estimate for binary forms

Let $s\ge1$. Let $F_1,\ldots,F_s\in\mathbb Z[X,Y]$ be nonzero homogeneous forms of positive degrees $h_1,\ldots,h_s$. Assume their product is squarefree over $\mathbb Q$. In particular, the forms may be reducible and may have nontrivial integer content. Put

$$
 \mathcal P_F=\left\{x\in\prod_{j=1}^s[0,h_j]\ \middle|\
                   \sum_{j=1}^s(h_j-x_j)\le2\right\}.
$$

Fix $d,M$ and an admissible class as in Theorem 1. Assume (A). There are positive $C,c_0,H_0$ depending only on these data and the forms. Take $H_0>\exp(d)$. Suppose

$$
 \begin{gathered}
 H\ge H_0,\quad T=H^{1/d},\quad
 C\frac{\log T}{\log\log T}\le L\le T/16,\\
 x\in\mathcal P_F,\qquad \xi\in\mathbb R^2,\qquad
 1/2\le\|\xi\|_\infty\le2.
 \end{gathered}
$$

Define

$$
 k_j=\left\lfloor\frac{(d-1)(h_j-x_j)}{h_j}\right\rfloor,\qquad
 w_j=h_j\big(d-\max(k_j-1,0)\big).
 \tag{3}
$$

There are at least $c_0 L^2$ distinct primitive pairs $(a,b)\in\mathbb Z^2$ in the fixed class such that

$$
 \|(a,b)-H\xi\|_\infty<HL/T,\qquad \prod_{j=1}^s F_j(a,b)\ne0
 \tag{4}
$$

and, simultaneously for all $j$ and all real $H/4\le Z\le4H$,

$$
 \frac{w_j-3}{d}
 <\frac{\log r(F_j(a,b))}{\log Z}
 <\frac{w_j+1/2}{d}.
 \tag{5}
$$

The error from $x_j$ is less than $(3h_j+1)/d$. In fact, writing $\delta_j=h_j-x_j$, the difference between $(d-1)\delta_j/h_j$ and $\max(k_j-1,0)$ lies in $[0,2)$. Thus $0\le w_j-dx_j<\delta_j+2h_j\le3h_j$.

With $Z=\|(a,b)\|_\infty\to\infty$, the set of limits of the normalized radical vectors over primitive pairs in the class with all values nonzero is exactly $\mathcal P_F$. The outer inclusion will follow in §2. For the inner inclusion, fix a center $\xi$ of norm one, let the odd degrees increase and take $L/T\to0$, choosing $H$ sufficiently large at each step. The output norm $\|(a,b)\|_\infty$ lies between $7H/16$ and $33H/16$, so (5) applies. No uniformity in $d$ is required.

### From binary forms to sums

Apply Theorem 2 to $X,Y,X+Y$. The condition on the sum of the three deficits is precisely $x\in\mathcal P$. Put

$$
 \theta'=(1-\lambda/2)\theta+\lambda/4,\qquad
 \xi=(1+\lambda/2)(\theta',1-\theta'),\qquad
 L=\lambda T/16.
$$

Both proportions are at least $\lambda/4$ and $1/2\le\|\xi\|_\infty\le3/2$. Thus both integers in (4) are positive, even at the two endpoint ratios. Their sum $c$ differs from $H(1+\lambda/2)$ by less than $\lambda H/8$. Moreover,

$$
 |a-\theta' c|
 \le (1-\theta')|a-H\xi_1|+\theta'|b-H\xi_2|<\lambda H/16.
$$

Since $|\theta'-\theta|\le\lambda/4$, we have $|a/c-\theta|<5\lambda/16$. Take $Z=c$ in (5). Multiplying the lower width constant by $16$ and dividing the counting constant by $256$ gives (1). Letting $d$ increase through odd integers and $\lambda$ decrease to zero, we can take $H$ arbitrarily large at each step. This and (2) prove Theorem 1 given Theorem 2.

## 2. A lower bound for the radical of a binary form

We need two different maps of the projective line. The first puts a given set of roots above three points and gives a lower bound by (A). The second, constructed in §3, puts repeated roots in specified fibers and thereby controls the upper bounds for individual radicals.

[Belyi's theorem][Belyi] gives covers of the projective line unramified outside a set of three points for smooth projective curves defined over the algebraic numbers. Here we need the classical polynomial construction on the line itself, with a prescribed finite set mapping into those three points. For the use of three branch values with $abc$, compare [Elkies][Elkies] on Mordell's conjecture and [Granville][Granville] on squarefree values. We give the reduction over $\mathbb Q$ to keep track of the degree loss, the exceptional inputs and the increment in (A).

### Two height estimates

Write $\|P\|_1$ for the sum of the absolute values of the coefficients of a form. If integral forms $P,Q$ of the same degree $m\ge1$ have no common projective zero over $\mathbb C$, there are a positive integer $B$ and integral forms $S_i,T_i$, each homogeneous of degree $m-1$ or identically zero, such that

$$
 B U^{2m-1}=P S_1+Q T_1,\qquad
 B V^{2m-1}=P S_2+Q T_2.
 \tag{6}
$$

Indeed the map $(S,T)\mapsto PS+QT$ in these degrees has trivial kernel over $\mathbb Q$, since $P,Q$ are coprime and $\deg T<m$ for $T\ne0$. Both spaces have dimension $2m$. Solve for the two monomials and clear denominators.

For a primitive integral pair $(u,v)$ it follows that $\gcd(P(u,v),Q(u,v))\mid B$. For a real pair of norm $W>0$, use the identity for the larger coordinate in absolute value and divide by $W^{m-1}$. Including the origin by direct evaluation, we obtain

$$
 b_1 W^m\le\|(P(u,v),Q(u,v))\|_\infty\le b_2 W^m,
 \qquad
 b_1=\frac{B}{\max_i(\|S_i\|_1+\|T_i\|_1)},\quad
 b_2=\max(\|P\|_1,\|Q\|_1).
 \tag{7}
$$

Also, every primitive integral zero of a nonzero integral form $D$ has norm at most $\max(1,\|D\|_1)$. For $uv\ne0$, remove the initial power of $t$ from $D(t,1)$ and apply the rational root test to $u/v$. The two coordinate directions have primitive representatives of norm one.

### Lemma 3. The loss of two degrees

Assume (A). For a nonzero integral binary form $G$ of degree $w>0$, squarefree over $\mathbb Q$, and any rational $\eta>0$, there is $b(G,\eta)>0$ such that

$$
 r(G(u,v))\ge b(G,\eta)\, W^{w-2-\eta},
 \qquad W=\|(u,v)\|_\infty,
 \tag{8}
$$

for every primitive integral pair with $G(u,v)\ne0$.

**Proof.** We first construct a nonconstant polynomial $f\in\mathbb Q[t]$ sending the roots of $G(t,1)$ into $\{0,1\}$ and having all finite critical values there. Start with the identity and the set $E$ of those roots. Each time we compose on the left by a polynomial $h$, replace $E$ by

$$
 h(E)\cup\{h(z)\mid h'(z)=0\}.
$$

By the chain rule this tracks both the original roots' images and all finite critical values of the composite. The set stays invariant under the Galois action over $\mathbb Q$. If it contains $k>0$ nonrational elements, use the monic polynomial with precisely those $k$ simple roots. Its coefficients are rational. It sends those roots to zero, and at most $k-1$ new nonrational elements can arise from its derivative.

Once the set is rational, send its extremes to $0,1$ by a rational affine change, translating a singleton to zero or leaving an empty set alone. Adjoin $0,1$. For any interior member $p/(p+q)$ with $p,q$ positive integers use

$$
 h(t)=\frac{(p+q)^{p+q}}{p^p q^q}\,t^p(1-t)^q .
$$

Differentiation shows that $h$ maps $[0,1]$ into itself, has maximum one at the chosen member and has no finite critical values outside $\{0,1\}$. The endpoints coalesce at zero and both $0,1$ occur in the image, so the size drops. This proves termination.

Put $m=\deg f$. Use integral forms $P,Q$ of degree $m$ with $P/Q=f(U/V)$, taking $Q$ to be a common denominator times $V^m$. At infinity $P$ is nonzero. The form

$$
 D=P Q(Q-P)
$$

has exactly $m+2$ distinct projective roots. The fibers of zero and one contain $2m$ points counted with multiplicity. A point of multiplicity $a$ contributes $a-1$ to the order of $f'$. These fibers account for the entire degree $m-1$ of the derivative. Infinity contributes one further distinct point.

This set contains every root of $G$, including infinity if present. Its remaining points define an integral form $J$ of degree $m+2-w$, possibly a nonzero constant. Indeed the reduced form of $D$ is, up to scaling, $V$ times the homogenization of $f(f-1)/f'$ of degree $m+1$. The quotient is a polynomial with simple roots by the same order calculation. Divide the reduced form by $G$ over $\mathbb Q$ and clear denominators. Every root of $D$ occurs in $GJ$ and has multiplicity at most $3m$ in $D$. Thus $D$ divides $(GJ)^{3m}$ over $\mathbb Q$. Clearing the quotient's denominators gives a positive integer $B_0$ with $D\mid B_0(GJ)^{3m}$ over $\mathbb Z$.

**Exceptional pairs.** If $D(u,v)=0$ and $G(u,v)\ne0$, then $W\le W_0=\max(1,\|D\|_1)$. Here $r(G(u,v))\ge1$, so (8) holds with constant $W_0^{-\max(0,w-2-\eta)}$.

Now assume $D(u,v)\ne0$. All of $G,J,P,Q,Q-P$ have nonzero values. The divisibility above gives

$$
 r(D(u,v))\le B_0\,r(G(u,v))\,\|J\|_1 W^{m+2-w}.
 \tag{9}
$$

Divide the two values of $P,Q$ by their positive gcd $g$ and denote the results by $p_0,q_0$. The distances between the three distinct real numbers $0,p_0,q_0$ are pairwise coprime positive integers, the largest equal to the sum of the other two. Their product is $|D(u,v)|/g^3$, so its radical is at most $r(D(u,v))$. By (6) and (7) their maximum is at least $b_1 W^m/B$. Applying (A) with $e=\eta/m$ and using (9) gives

$$
 r(G(u,v))\ge
 \frac{(b_1/(B K(e)))^{1/(1+e)}}{B_0\|J\|_1}
 W^{m/(1+e)-(m+2-w)}.
$$

The exponent is $w-2-\eta+\eta^2/(m+\eta)$. Take the smaller of this constant and the exceptional one. This proves (8). $\square$

### Excluding limits outside the polytope

Apply (8) to $G=\prod_j F_j$ at $(a,b)$ of norm $Z>1$, with all values nonzero. Use

$$
 r(G(a,b))\le\prod_j r(F_j(a,b)),\qquad
 1\le r(F_j(a,b))\le\|F_j\|_1 Z^{h_j}.
$$

Given a positive rational $\varepsilon$, take $\eta=\varepsilon/2$. Once

$$
 Z>\max\left(1,b(G,\eta)^{-2/\varepsilon},
                    \max_j\|F_j\|_1^{1/\varepsilon}\right),
$$

each normalized logarithm is at most $h_j+\varepsilon$ and their sum exceeds $\sum_j h_j-2-\varepsilon$. This proves the outer inclusion in Theorem 2. No coprimality of the evaluated forms was used.

## 3. Prescribing multiplicities in distinct fibers

Over $\mathbb C$ each $F_j$ has $h_j$ distinct projective roots, and the root sets are pairwise disjoint. Indeed the squarefree product stays squarefree in characteristic zero, with any factor $Y$ giving a single root at infinity. For each root choose its defining linear form $\ell_i$, either $X-\alpha_iY$ or $Y$ at infinity. Assign $m_i=k_j$ to each of the $h_j$ roots of $F_j$. By (3),

$$
 0\le m_i\le d-1,\qquad
 s_m=\sum_i m_i=\sum_j h_j k_j
 \le(d-1)\sum_j(h_j-x_j)\le2(d-1).
 \tag{10}
$$

Why prescribe these orders? For parameters of size $T$, a degree $d$ substitution gives values of $F_j$ of size at most a constant times $T^{d h_j}$. For radicals we can discard repetitions. A root of multiplicity $m_i>0$ in the fiber over $\ell_i=0$ saves $m_i-1$ degrees when that fiber is counted without repetition. Thus (3) will give exactly the desired degrees if all other roots in the marked fibers are simple.

### Lemma 4. A map with a fixed value

Let $(a_0,b_0)$ be a primitive integral pair with $\prod_j F_j(a_0,b_0)\ne0$. There are integral forms $P,Q$ of degree $d$ with no common projective zero and an integer $A\ge1$ such that

$$
 (P(0,1),Q(0,1))=A(a_0,b_0).
$$

For each $m_i>0$ the form $\ell_i(P,Q)$ has a root of order exactly $m_i$ at a finite nonzero point $(\tau_i:1)$. These points are distinct and respect the Galois action over $\mathbb Q$. All other roots of that form are simple. If $m_i=0$ the whole fiber is simple. The reduced form of $F_j(P,Q)$, obtained by retaining each distinct nonconstant irreducible factor once, has degree $w_j$.

**Proof.** We first choose the source points and then vary the map. We work over $\mathbb C$ for the rank calculations.

**Independence of the conditions.** Put $n=d-2$. On a pair $S=(S_1,S_2)$ of forms of degree $n$, prescribe the coefficients of orders $0,\ldots,m_i-1$ in the expansion of $\ell_i(S(t,1))$ at $\tau_i$. We claim that for suitable distinct finite nodes these $s_m$ linear functionals are independent. For this calculation skip indices with $m_i=0$.

Suppose the preceding nodes have imposed $s'$ independent conditions. Project their common kernel to polynomials of degree at most $n$ by the next functional $\ell_i$. A pair in the kernel of this projection is a fixed nonzero vector in $\ker\ell_i$ times a scalar polynomial. Since the directions are distinct, the polynomial must be divisible by the product of the preceding node factors to their prescribed orders. The kernel of this projection therefore has dimension $\max(n+1-s',0)$. The image has dimension

$$
 2(n+1)-s'-\max(n+1-s',0)
 =\min(n+1,2(n+1)-s')\ge m_i
$$

by (10). Choose $m_i$ independent polynomials in that image. By elimination give them distinct increasing degrees $e_j$ and leading coefficients $c_j$. In their determinant of derivatives of orders $0$ through $m_i-1$, the coefficient of $t^{\sum e_j-\binom{m_i}{2}}$ is

$$
 \left(\prod_j c_j\right)\prod_{j<k}(e_k-e_j)\ne0.
$$

The exponent is nonnegative since $e_j\ge j-1$. The falling factorials giving the derivative coefficients are monic of their respective degrees, so their determinant is Vandermonde. Dividing the rows by factorials converts derivatives to Taylor coefficients. A new node outside finitely many exceptions now increases the rank by $m_i$. Induction proves the claim. In particular some maximal minor is a nonzero polynomial in the nodes, with the empty minor interpreted as one.

**Rational parameters.** For the $q$ distinct finite roots $\alpha_i$ of a given $F_j(t,1)$ use

$$
 \tau_i=T_j(\alpha_i),\qquad
 T_j(t)=\sum_{\nu=0}^{q-1} t_{j,\nu}t^\nu .
$$

Use separate parameters for each $j$ with $q>0$ and one further parameter for the possible target at infinity. Include also the roots with zero assigned order. These changes of variables are invertible over $\mathbb C$ by the Vandermonde determinant. Thus the chosen minor times all node differences and all nodes remains a nonzero polynomial. It is nonzero at some rational parameter tuple. In fact a grid with more rational choices in each variable than the total degree suffices, by the univariate root bound and induction. We fix such a tuple. This gives full Galois compatibility, also for reducible $F_j$.

Now let $n$ vary and write $E_n$ for the space of pairs of forms of degree $n$ for which the prescribed coefficients all vanish. These spaces have rational equations. For example, if $g_j(t)=F_j(t,1)$ is nonconstant, work in $\mathbb Q[t]/(g_j)$ with $z$ the class of $t$. Set the first $k_j$ coefficients in $h$ of

$$
 S_1(T_j(z)+h,1)-zS_2(T_j(z)+h,1)
$$

equal to zero in a rational basis. After extending scalars, evaluation at the distinct roots of $g_j$ gives exactly the individual conditions. If $g_j$ is constant there are no finite targets for this form. For the target at infinity the equations concern $S_2$ at a rational node.

**Values and the next coefficient.** Multiplying both forms by $V$ preserves all the finite Taylor coefficients. The single rank calculation therefore gives

$$
 \dim E_n=2(n+1)-s_m\qquad(n=d-2,d-1,d).
$$

Call the nodes with $m_i>0$ active. At any point outside the active nodes, evaluation on $E_n$ has rank two for $n=d-1,d$. Its kernel is the linear factor of that point times $E_{n-1}$, since the factor is a unit at every active node. This includes infinity, with factor $V$.

At an active node $i$, the evaluation kernel on $E_{d-1}$ is $U-\tau_i V$ times the space at degree $d-2$ with order $m_i$ lowered by one. Deleting the last condition preserves independence, so that space has dimension $2(d-1)-s_m+1$. Evaluation thus has rank one and fills $\ker\ell_i$. Furthermore the coefficient of order $m_i$ in the $i$th projection can be nonzero on $E_{d-1}$. In degree $d-2$ prescribe all the original coefficients as zero except the one of order $m_i-1$ at $i$, which we set equal to one. Multiply this pair by $U-\tau_i V$. This argument still works when $s_m=2d-2$.

The point $O=(0:1)$ is outside the active nodes. The evaluation there has rank two over $\mathbb C$ and is defined over $\mathbb Q$, so rational elimination gives $S_0\in E_d$ with $S_0(0,1)=(a_0,b_0)$. All such pairs form the affine space

$$
 \mathcal A=S_0+\mathcal V,\qquad \mathcal V=U E_{d-1}.
$$

**Avoiding common zeros and extra multiplicities.** For each $i$ write

$$
 \mathcal R_i(S)=\frac{\ell_i(S)}{(U-\tau_i V)^{m_i}} .
$$

This residual form has degree $d-m_i\ge1$ and is nonzero at $O$ for every $S\in\mathcal A$. At any point other than $O$, some variation in $\mathcal V$ has nonzero residual value. Away from the active nodes this follows from rank two. At a different active node $j$ it follows because $\ell_i$ is nonzero on the line $\ker\ell_j$ away from its origin. At its own active node it follows from the next coefficient just constructed, multiplied by $\tau_i\ne0$.

First choose a rational $S\in\mathcal A$ nonzero as a pair at all active nodes and with all assigned orders exact. The rank-one evaluations and the residual values exclude only finitely many proper affine subspaces. Rational choices exist by the grid argument, applied in rational coordinates to a product of nontrivial affine functions. The coefficients of those functions may be complex.

Next choose a rational $D\in\mathcal V$ such that $\mathcal R_i(D)$ is nonzero at every root of $\mathcal R_i(S)$ for each $i$. Also require $D$ to be nonzero as a pair at every common zero of $S$, and $\det(S,D)$ to be nonzero at one point outside $O$ and the active nodes where $S$ is nonzero. The common zeros of $S$ are finite and avoid $O$ and the active nodes. At these points and at the chosen test point the variation has rank two. Together with the residual evaluations this makes every exclusion proper. As before, take one nontrivial linear condition for each excluded subspace and use the grid argument.

Consider $S+\mu D$. A common zero must lie among the finitely many roots of $\det(S,D)$. At each such point at most one scalar is forbidden since $S,D$ do not both vanish there. For each $i$ the forms $\mathcal R_i(S),\mathcal R_i(D)$ have no common root. They have equal positive degree, so their ratio is nonconstant. At a root of $\mathcal R_i(S)+\mu\mathcal R_i(D)$ the denominator $\mathcal R_i(D)$ is nonzero. A multiple root would therefore give a critical point of $-\mathcal R_i(S)/\mathcal R_i(D)$ with value $\mu$. There are only finitely many such values by differentiation in characteristic zero, using the chart $U=1$ at infinity. Finally, at each active node at most one scalar can cancel the prescribed leading coefficient.

Choose a rational $\mu$ outside all these finite sets and clear denominators of the pair by a positive integer $A$. The resulting forms $P,Q$ have the required value at $O$. Different fibers are disjoint because the pair has no common zero. Each of the $h_j$ fibers for $F_j$ has $d-\max(k_j-1,0)$ distinct points, proving (3). $\square$

## 4. Primitive points in short boxes

The map in Lemma 4 has two useful features. At one fixed parameter we know both its value and its common divisor. At the real place its odd degree lets us reach every direction, including a critical value. We use the first feature to impose congruences and the second to locate a square of parameters.

### Lemma 5. Counting primitive parameters

Fix an integer $R\ge1$, an admissible class modulo $R$ and a real $B'\ge1$. Let two intervals of length $S$ lie in $[-B'T,B'T]$. If

$$
 T\ge\max(B',\exp(64)),\qquad
 S\ge256R\,\frac{\log T}{\log\log T},
$$

their product contains at least $S^2/(8R^2)$ primitive integer pairs in the class.

**Proof.** Write $N=S/R$. Each interval contains between $N-2$ and $N+2$ candidates. A common prime divisor cannot divide $R$. For any other prime $p\le N$, the Chinese remainder theorem bounds the number of deletions by $(N/p+2)^2$. Summing costs at most

$$
 \frac34N^2+4N(1+\log N)+4N,
$$

since $\sum_{n\ge2}n^{-2}\le1/4+\int_2^\infty t^{-2}\,dt$. Delete the row $v=0$. For every remaining $v$, at most $\log(B'T)/\log N$ primes larger than $N$ divide $v$. Each leaves at most two candidates for $u$ divisible by that prime, by spacing in the progression. Thus the row and these primes cost at most

$$
 (N+2)\left(1+\frac{2\log(B'T)}{\log N}\right)
 \le (N+2)(1+N/32).
$$

Indeed $x=\log T\ge64$ gives $\log x\le\sqrt{x}$, so $N\ge256\sqrt{x}\ge1024$, $\log N\ge\frac12\log\log T$ and $\log(B'T)\le2\log T$. Subtracting both costs from $(N-2)^2$ leaves at least $N^2/8$, since $3N/32>13+1/16+4\log N$ at $1024$ and the difference increases thereafter. $\square$

### Proof of Theorem 2

**Fixing the gcd.** Choose a nonzero $b_0\equiv b_*\pmod M$. For each prime dividing $b_0$ but not $M$, require $a_0\equiv1$ modulo that prime as well as $a_0\equiv a_*\pmod M$. At primes dividing both $b_0$ and $M$ the class already makes $a_0$ a unit. By the Chinese remainder theorem the resulting progression gives primitive pairs, and we can avoid the finitely many zeros of the nonzero polynomials $F_j(X,b_0)$.

Use Lemma 4 and take $B$ from (6) for the resulting $P,Q$. The gcd at $(0,1)$ is $A$, so $A\mid B$. Restrict the parameters to primitive pairs

$$
 (u,v)\equiv(0,1)\pmod R,\qquad R=BM .
$$

Their value gcd divides $B$. Consequently

$$
 \gcd(P(u,v),Q(u,v))
 =\gcd(P(u,v),Q(u,v),B)=\gcd(Aa_0,Ab_0,B)=A.
$$

Dividing by $A$ gives a primitive integral pair $(a,b)$ congruent to $(a_0,b_0)$ modulo $(B/A)M$. This works also at primes dividing both $A$ and $M$.

**Locating the parameters.** Put $\Phi=(P,Q)/A$ over $\mathbb R$. For any allowed $\xi$, the odd form $\xi_2P-\xi_1Q$ has a real zero on the unit circle by the change of sign at antipodes. It is a nonzero form since proportional forms of positive degree would have a common projective zero. At a zero $z_0$ we have $\Phi(z_0)=s_0\xi$ with $s_0\ne0$. Using the real odd root, take $z=s_0^{-1/d}z_0$. Then $\Phi(z)=\xi$ and (7) gives

$$
 b_-=\left(\frac{A}{2b_2}\right)^{1/d}
 \le\|z\|_\infty\le
 \left(\frac{2A}{b_1}\right)^{1/d}=b_+ .
$$

Bound the maximum absolute row sum of the derivative of $\Phi$ on the box $\|z'\|_\infty\le b_++1$ by $D_0\ge1$, using the coefficients. Choose a positive rational $\kappa<\min(1,b_-/2,1/(2D_0))$. For $\|(u,v)-Tz\|_\infty<\kappa L$ we have

$$
 \frac{b_-T}{2}\le W=\|(u,v)\|_\infty\le(b_++1)T,\qquad
 \|\Phi(u,v)-H\xi\|_\infty\le H D_0\kappa L/T<HL/T.
$$

Indeed scale the segment from $Tz$ to $(u,v)$ by $1/T$ and use homogeneity. Only an upper derivative bound enters.

Lemma 5 with $S=2\kappa L$ and $B'=b_++1$ gives at least $\kappa^2L^2/(2R^2)$ primitive parameters once $C\ge128R/\kappa$ and $H$ is sufficiently large. An output direction has at most $d$ projective preimages, by the same nonzero direction equation. Each rational direction has just two primitive representatives. Thus the number of distinct outputs is at least $\kappa^2L^2/(4dR^2)$.

**Controlling the separate radicals.** Let $G_j$ be a primitive integral reduced form over $\mathbb Q$ of $F_j(P,Q)$, and let $c_j$ be the positive content of $F_j(P,Q)$. By Lemma 4, $\deg G_j=w_j$ and $G=\prod_j G_j$ is squarefree. Once $T$ is large, all our primitive parameters avoid the zeros of $G$ by the height estimate in §2. We then have (4). Since

$$
 A^{h_j} F_j(a,b)=F_j(P(u,v),Q(u,v)),
$$

the prime divisors of $F_j(a,b)$ and $G_j(u,v)$ coincide outside the primes dividing $D_j=A c_j$. Indeed, after removing the content, the pullback is up to sign a product of powers of the primitive factors of $G_j$ by Gauss's lemma. Therefore

$$
 D_j^{-1} r(G_j(u,v))\le r(F_j(a,b))\le D_j r(G_j(u,v)).
$$

Let $w=\sum_j w_j$. Apply Lemma 3 once to the reduced product with $\eta=1/4$. Using $r(G(u,v))\le\prod_j r(G_j(u,v))$ gives

$$
 \prod_j r(F_j(a,b))\ge
 \frac{b(G,1/4)}{\prod_j D_j}\,W^{w-9/4},\qquad
 r(F_j(a,b))\le D_j\|G_j\|_1 W^{w_j}.
 \tag{11}
$$

Divide the product bound by the upper bounds for all indices other than $j$. Since $\log W=\log T+O(1)$, we obtain

$$
 (w_j-9/4)\log T-O(1)
 \le\log r(F_j(a,b))\le w_j\log T+O(1).
$$

This comparison uses both bounds on $W/T$ and holds also when $w_j-9/4<0$. For every allowed $Z$ we have $|\log Z-d\log T|\le\log4$. After replacing $\log T$ by $(\log Z)/d$, take $H$ large enough that each absolute error is strictly less than $(\log Z)/(2d)$. The lower coefficient $w_j-11/4$ exceeds $w_j-3$, proving (5).

**Uniformity and effectivity.** For fixed forms and $d$ only finitely many lists in (3) occur. Use one map for each list obeying (10), take the largest upper constants and thresholds, and the smallest positive counting constant. Neither $\xi$ nor $x$ enters these choices. This completes the proof. $\square$

For the application, one can simply search over $A,P,Q$ by increasing integer bounds. Test the anchor identity, the absence of common zeros by (6) and the reduced degrees in (3). For a nonzero pullback of degree $d h_j$ put $g(t)=F_j(P(t,1),Q(t,1))$. Homogenize $g/\gcd(g,g')$ to its actual degree and restore a single factor $V$ if $\deg g<d h_j$. Clearing to primitive integral coefficients gives $G_j$, even when $g$ is constant. These tests use rational arithmetic and Lemma 4 guarantees termination.

In §2 a nonconstant rational polynomial $f$ can likewise be found by searching in increasing bounds on degree, numerators and denominators and testing the divisibilities $G(t,1)\mid f(f-1)$ and $f'\mid f(f-1)$. The only arithmetic multiplier in (8) for this $G,\eta$ is $K(\eta/\deg f)$. Upper and lower bounds on the remaining positive constants can be rounded outwards. If $E$ bounds the absolute logarithmic errors in the last step, $H>4\exp(2dE)$ suffices there. This explains how the effective input gives uniform thresholds without any need to compute floors of arbitrary real targets.

## 5. The sharp simultaneous order of three multiplicities

For $n\ge1$ let $\Omega(n)=\sum_p v_p(n)$ and $m(n)=\max_p v_p(n)$, both zero at $n=1$. How many prime factors, counted with multiplicity, can **each** entry of a primitive sum have?

For comparison, [Luca and Pollack][LP] study the maximal order of $\Omega$ on the values of a single integral polynomial. For a primitive sum the three entries have disjoint prime supports. The cost of giving all three many factors involves the product $2\cdot3\cdot5$.

### Theorem 6. The extremum and the counts

Assume (A). Write $(n_1,n_2,n_3)=(a,b,c)$ with $a,b$ positive integers, $\gcd(a,b)=1$ and $c=a+b$. Then

$$
 \limsup_{c\to\infty}\frac{\min_j\Omega(n_j)}{\log c}
 =\limsup_{c\to\infty}\frac{\min_j m(n_j)}{\log c}
 =\frac{2}{\log30},
 \tag{12}
$$

where both upper limits range over these primitive sums. Along any sequence with $c\to\infty$ and $\min_j\Omega(n_j)/\log c\to 2/\log30$, the distance from $\mathbf R(a,b,c)$ to the set of permutations of

$$
 \left(1-\frac{2\log2}{\log30},\
       1-\frac{2\log3}{\log30},\
       1-\frac{2\log5}{\log30}\right)
 \tag{13}
$$

tends to zero. Each permutation occurs as a limit along a sequence attaining both extrema.

Fix real parameters

$$
 0\le\alpha<1,\qquad 0<t<\frac{2(1-\alpha)}{\log30},\qquad
 \lambda_0=1-\alpha-\tfrac12 t\log30.
$$

For $H>1$ let $\mathcal B$ be any axis-parallel square of side $H^{1-\alpha}$ contained in $[H,4H]^2$, and put $k=\lceil t\log H\rceil$. Count primitive pairs $(a,b)\in\mathcal B$ once each, with no additional residue condition. For any ordering $(p_1,p_2,p_3)$ of $(2,3,5)$ let $N_{\mathbf p}$ count those with $p_j^k\mid n_j$ for all $j$. Let $N_m$ count those with $\min_j m(n_j)\ge k$ and $N_\Omega$ those with $\min_j\Omega(n_j)\ge k$. Uniformly in the square, as $H\to\infty$,

$$
 N_{\mathbf p}=
 \frac{5}{12\zeta(2)}\,\frac{H^{2-2\alpha}}{30^k}
 +O_{\alpha,t,\varepsilon}(H^{\lambda_0+\varepsilon})
 \qquad(\varepsilon>0),
 \tag{14}
$$

$$
 N_\Omega=H^{2\lambda_0+o(1)},
 \tag{15}
$$

$$
 N_m=\frac{5}{2\zeta(2)}\,\frac{H^{2-2\alpha}}{30^k}
 +O_{\alpha,t}(H^{2\lambda_0-\Delta_0})
 \qquad\text{for some }\Delta_0>0.
 \tag{16}
$$

Here $\zeta(2)=\sum_{l\ge1}l^{-2}$. The condition for $N_m$ is equivalent to requiring $b_j^k\mid n_j$ for some integers $b_j\ge2$, one base for each entry. The bases may be composite. For $N_\Omega$ the multiplicities can be spread over several primes. Equation (15) gives the exponent only. The ceiling in $k$ matters for both main terms.

The proof uses (A) directly and is independent of the maps in §§2–3. For fixed rational $\alpha,t$ in the stated range the effective input gives effective constants and thresholds, with any fixed positive rational error exponent $\varepsilon$ in (14) and any positive rational slack on either side of the exponent in (15).

### Size and parametrization of the congruence solutions

We will impose three divisibilities

$$
 D_1\mid a,\qquad D_2\mid b,\qquad D_3\mid a+b.
 \tag{17}
$$

Here $D_1,D_2,D_3$ are pairwise coprime positive integers supported on a fixed finite prime set $\mathcal S$. Suppose that for fixed $0<\sigma<2$,

$$
 Q=D_1D_2D_3\asymp H^\sigma,\qquad \max_j D_j\ll H^{\sigma/2}.
 \tag{18}
$$

The constants below may depend on $\mathcal S,\sigma$ and the constants in (18). At first allow all integral pairs of either sign, including pairs with a zero entry.

We claim that every nonzero solution pair has norm $\gg_\gamma H^{\sigma/2-\gamma}$ for any $\gamma>0$. When one of the three entries vanishes, the other two have equal absolute value divisible by the product of their two moduli. This gives the claim by (18).

Otherwise write $(a,b)=g(u,v)$ with $g>0$ and $(u,v)$ primitive of norm $W$. Set $N=|uv(u+v)|$ and $P_{\mathcal S}=\prod_{p\in\mathcal S}p$. If $p^f$ is the exact power of $p$ in $Q$, it divides a single designated entry before division by $g$. Hence $v_p(N)\ge\max(0,f-v_p(g))$. Removing the radical costs at most one further power of $p$. Multiplication over the primes of $Q$ gives

$$
 \frac{N}{r(N)}\ge \frac{Q}{gP_{\mathcal S}}.
$$

The distances between $0,u,-v$ give a primitive positive sum with largest entry at least $W$ and radical of the product equal to $r(N)$. Since $N\le2W^3$, (A) gives for rational $e>0$

$$
 Q\le 2P_{\mathcal S} K(e)^{1/(1+e)}\,g W^{3-1/(1+e)}
 \ll_{e,\mathcal S}(gW)^{2+e}.
$$

Here $3-1/(1+e)=2+e/(1+e)\le2+e$ and $g,W\ge1$. Choose a positive rational $e$ so small that $\sigma/(2+e)>\sigma/2-\gamma$. This proves the claim.

We next write all solutions of (17) uniquely as $B(m,n)^{\mathrm t}$ with $m,n\in\mathbb Z$, for an integral matrix satisfying

$$
 |\det B|=Q,\qquad
 \|B\|_\infty\ll_\gamma H^{\sigma/2+\gamma},\qquad
 \|B^{-1}\|_\infty\ll_\gamma H^{-\sigma/2+\gamma}.
 \tag{19}
$$

Matrix norms denote maximum absolute row sums. To start, set $a=D_1 x$, $b=D_2 y$. The remaining condition is $y\equiv r_0 x\pmod{D_3}$ for a fixed $r_0$, by coprimality, taking $r_0=0$ if $D_3=1$. Thus the columns $(D_1,D_2 r_0)^{\mathrm t},(0,D_2D_3)^{\mathrm t}$ give a parametrization of determinant $Q$.

Among the integer points of $[0,\lfloor\sqrt Q\rfloor]^2$ two have the same three residues in (17), since there are at most $Q$ residue triples. Their difference is a nonzero solution of norm at most $\sqrt Q$. Write this difference in the initial parametrization and divide the two coefficients by their gcd. Their new integral combination of the columns gives a solution $v_1$ with coprime coefficients and norm at most $\sqrt Q$, and the claim gives $\|v_1\|_\infty\gg_\gamma H^{\sigma/2-\gamma}$. Bézout's identity completes these coefficients to a two by two integral matrix of determinant one. This gives a second solution $v_2$ such that the two columns parametrize all solutions exactly once.

Subtracting an integral multiple of $v_1$ from $v_2$ preserves this property and makes the absolute length of its projection on $v_1$ at most $\|v_1\|_2/2$. Its perpendicular component has length $Q/\|v_1\|_2$ by the determinant. The bounds on $v_1$ give the first norm bound in (19) for $B=(v_1,v_2)$, and the inverse formula gives the second.

In particular the parallelogram $\mathcal D=B^{-1}\mathcal B$ has area $H^{2-2\alpha}/Q$, diameter $O_\gamma(H^{1-\alpha-\sigma/2+\gamma})$ and absolute coordinates $O_\gamma(H^{1-\sigma/2+\gamma})$. If $1-\alpha-\sigma/2>0$, enclosing the parallelogram in an axis-parallel square of side at most its diameter gives

$$
 \#(\mathcal D\cap\mathbb Z^2)\ll_\gamma H^{2-2\alpha-\sigma+2\gamma}.
 \tag{20}
$$

### Prescribed prime powers

Take $D_j=p_j^k$ and $\sigma=t\log30$. Then $H^\sigma\le Q=30^k<30H^\sigma$ and $5^k\le5H^{\sigma/2}$ since $25<30$. Thus (18) holds in every ordering without moving the square. Write

$$
 A_0=\operatorname{area}(\mathcal D)=H^{2-2\alpha}/30^k
       \asymp H^{2\lambda_0},\qquad S=H^{\lambda_0+\gamma},
$$

where $0<\gamma<1$. The diameter of $\mathcal D$ is $O(S)$.

At each $p\mid30$, the matrix $B$ has rank one modulo $p$. Its determinant is zero there, but some solution has nonzero image modulo $p$. Indeed for the condition on $a$, $b$ or $a+b$ one can use respectively $(0,1),(1,0),(1,-1)$ modulo $p^k$ and combine with the zero pair at the other two prime powers by the Chinese remainder theorem. Thus exactly $p$ of the $p^2$ coefficient pairs give the zero pair modulo $p$. The fraction of coefficient classes modulo $30$ allowed by all three tests is

$$
 D_*=\prod_{p\mid30}(1-1/p)=4/15.
$$

For every prime outside this set, $B$ is invertible modulo the prime. It remains to exclude common prime divisors of $m,n$ away from $30$.

First remove $n=0$. Only $m=\pm1$ can give primitive images on this row, since $m$ multiplies the first column. We add back at most two points at the end. For $n\ne0$ use the Möbius function $\mu$, zero on multiples of prime squares and $(-1)^j$ on products of $j$ distinct primes. The indicator that $m,n$ have no common prime divisor away from $30$ is

$$
 \sum_{\substack{l\mid m,\ l\mid n\\(l,30)=1}}\mu(l)
$$

by expansion over the common primes. For $l\le S$ coprime to $30$, the number of coefficient pairs satisfying the tests at $2,3,5$, with $n\ne0$ and $l\mid m,n$, is

$$
 D_* A_0/l^2+O(S/l+1).
$$

Indeed there are $30^2D_*=240$ classes modulo $30l$ by the Chinese remainder theorem. Tile the plane by half-open squares of side $30l$. Each tile contains one representative of each such class. Thus the density on whole tiles is $240/(30l)^2=D_*/l^2$. The tiles meeting the boundary lie within distance $O(l)$ of four segments of total length $O(S)$, hence have total area $O(Sl+l^2)$. Removing the row costs $O(S/l+1)$ as well. The estimate is independent of endpoint conventions. Summing the errors costs $O(S\log(2S))$, and extending the main series to infinity costs $O(A_0/S)$.

For $l>S$ fix a nonzero row $n$. There are at most $\tau(|n|)$ choices of $l$, where $\tau$ counts positive divisors, and $O(1)$ multiples $m$ per choice by the diameter bound. The number of rows is $O(S)$ even if the rows are far from zero. Their absolute indices are $O(H^{1-\sigma/2+\gamma})=O(H^2)$. For any $\beta>0$ we have $\tau(N)\ll_\beta N^\beta$. Indeed $j+1\le2^j\le p^{\beta j}$ for large primes and the ratio $(j+1)p^{-\beta j}$ for a smaller prime is bounded by the sum $(1-p^{-\beta})^{-2}$ of its series. Thus the large divisors cost $O_\beta(S H^{2\beta})$ in absolute value.

Take $0<\gamma,\beta<\min(1/4,\varepsilon/8)$. Then $A_0/S\ll H^{\lambda_0-\gamma}$ and $\gamma+2\beta<\varepsilon$, so all errors fit (14). By absolute convergence and unique prime decomposition the coefficient of $A_0$ is

$$
 D_*\sum_{(l,30)=1}\frac{\mu(l)}{l^2}
 =D_*\prod_{p\nmid30}(1-p^{-2})
 =\frac1{\zeta(2)}\prod_{p\mid30}\frac{p}{p+1}
 =\frac5{12\zeta(2)} .
$$

This proves (14).

### Counting all large multiplicities

For the lower bound in (15) use (14) with $0<\varepsilon<\lambda_0$. Its main term is at least a fixed positive multiple of $H^{2\lambda_0}$ since $30^k<30H^{t\log30}$. For the upper bound fix $0<t'<t$ and an integer $P_0\ge5$ with $\log P_0>2/(t-t')$. For $H\ge8$ the primes above $P_0$ contribute at most $\log(8H)/\log P_0<(t-t')\log H$ to each $\Omega(n_j)$. Thus each counted entry has at least $t'\log H$ prime factors up to $P_0$, counted with multiplicity.

Label the entries by their least such primes. The labels are distinct. In increasing order of labels the three small-prime parts are at least

$$
 H^{t'\log2},\qquad H^{t'\log3},\qquad H^{t'\log5},
$$

respectively. In each part retain prime factors one at a time up to the first product reaching the indicated size. Each overshoot is by a factor at most $P_0$. Attach the three retained divisors to their original entries in (17). They have disjoint prime supports, and there are at most

$$
 6\left(1+\left\lfloor\frac{\log(8H)}{\log2}\right\rfloor\right)^{3P_0}
$$

choices, by bounding the individual exponents. For each choice (18) holds with $\sigma=t'\log30$, again because $25<30$. Use (20) and sum over these choices. The exponent before summation is $2\lambda_0+(t-t')\log30+2\gamma$. Given any exponent slack $\varepsilon>0$, take $(t-t')\log30<\varepsilon/3$ and $2\gamma<\varepsilon/3$. The fixed power of $\log H$ costs less than the remaining slack for large $H$. This proves (15).

### Three unspecified power divisors

It suffices to consider prime bases, since every integer base at least two has a prime divisor. The six assignments of $2,3,5$ are disjoint for $k\ge1$. Two different assignments would put a common prime in two entries of a primitive sum. Their counts in (14) give the main term of (16).

We bound the union of all other assignments from above, allowing overlaps. Order the three distinct primes as $p<q<r$ and carry their entries along. Then $p\ge2$, $q\ge3$ and $r\ge7$. There are boundedly many choices since $r^k\le8H$ gives $r\le\exp(2/t)$ for $H\ge8$.

Fix a positive rational

$$
 \Delta<\min\{\lambda_0,\ t\log(6/5),\ t\log(7/5)\}.
$$

Retain from the respective powers the exponents

$$
 \left\lceil\frac{t\log2}{\log p}\log H\right\rceil,\qquad
 \left\lceil\frac{t\log3}{\log q}\log H\right\rceil,\qquad
 \left\lceil\frac{t\log5+\Delta}{\log r}\log H\right\rceil.
$$

All are at most $k$ because $t\log5+\Delta<t\log7$. Their product of moduli has size $\asymp H^\sigma$ for $\sigma=t\log30+\Delta$. The largest weight satisfies $2(t\log5+\Delta)<\sigma$ by the restriction involving $6/5$. Also $1-\alpha-\sigma/2=\lambda_0-\Delta/2>0$. Thus (20) with $\gamma=\Delta/8$ gives $O(H^{2\lambda_0-3\Delta/4})$ per assignment. In (14) take a rational $0<\varepsilon<\lambda_0/4$. Since $5\lambda_0/4<2\lambda_0-\Delta/2$, the two errors give (16) with $\Delta_0=\Delta/2$.

For rational $\alpha,t$ all the auxiliary choices of positive slack can be made rational, using strict inequalities. A finite prime set suffices in each estimate. For example, one can round the upper bound $\exp(2/t)$ upwards and take $P_0$ larger than $\exp(2/(t-t'))$. In the divisor bound it suffices to treat $p<2^{1/\beta}$ individually. Fixed logarithmic powers can be absorbed effectively using $\log H\le H^u/u$ for any rational $u>0$ small enough. With the effective multipliers in the size estimate, these steps give the effectivity asserted after (16).

### The extremal value and its radical vectors

Take $\alpha=0$ and $t$ increasing to $2/\log30$. At each step (14) with $0<\varepsilon<\lambda_0$ supplies primitive pairs at arbitrarily large heights in $[H,2H]^2$, with $\log c=\log H+O(1)$. Hence even $\min_j m(n_j)/\log c$ has limsup at least $2/\log30$.

For the upper bound consider any sequence with $c\to\infty$. The radical coordinates and $\Omega(n_j)/\log c$ are bounded since $n_j\le c$. Pass to a subsequence along which they converge to $x_j$ and $y_j$ respectively. Write $\delta_j=1-x_j$. By (2), $\sum_j\delta_j\le2$. By diagonal extraction we may assume $v_p(n_j)/\log c\to u_{j,p}$ for every $j,p$. The tail from $p>P$ in $\Omega(n_j)/\log c$ is at most $1/\log P$. It follows that

$$
 y_j=\sum_p u_{j,p},\qquad
 \sum_p u_{j,p}\log p\le\delta_j.
$$

For the inequality, first take a finite set of primes. Replacing $v_p(n_j)$ there by $\max(v_p(n_j)-1,0)$ costs at most the fixed sum of their logarithms before normalization. The resulting weighted sum is at most $\log(n_j/r(n_j))$. Pass to the limit first and then increase the finite set.

If $y=\min_j y_j>0$, let $p_j$ be the least prime with $u_{j,p_j}>0$. These primes are distinct by pairwise coprimality. Consequently

$$
 2\ge\sum_j\delta_j\ge\sum_j y_j\log p_j
   \ge y\log(p_1p_2p_3)\ge y\log30 .
$$

Together with $m(n)\le\Omega(n)$ this proves (12). Equality forces all three $y_j$ to equal $2/\log30$, all $\delta_j=y_j\log p_j$ and the primes to be $2,3,5$ in some order. Compactness gives the distance assertion even if the ordering varies along the sequence.

Conversely fix any one ordering in (14) throughout the lower-bound construction. Then

$$
 R_j(a,b,c)\le 1-\frac{(k-1)\log p_j}{\log c}.
$$

The three right sides tend to the corresponding coordinates in (13), whose sum is one. Equation (2) forces the lower limit of the sum on the left to be at least one. Each coordinate therefore tends to its designated value. The bound $\min_j m(n_j)\ge k$ on this sequence and (12) give both extremal limits. This proves Theorem 6. $\square$

### Explicit exclusions above the extremum

The effect of specifying the multiplier in (A) can be seen without any asymptotic notation. Put $L_{30}=\log30$. For positive rational $e$,

$$
 \min_j m(n_j)\le
 1+\frac{(2+e/(1+e))\log c+\log K(e)/(1+e)}{L_{30}}.
 \tag{21}
$$

In fact if the minimum is $k\ge1$, three distinct primes supply the $k$th powers, so $r(abc)\le c^3/30^{k-1}$. Taking logarithms in (A) gives (21), which is immediate for $k=0$.

For the total multiplicity take a rational $\nu>0$, put $P=3^{\lceil4/\nu\rceil}+5$ and set

$$
 D=1-(1+\nu)(1-3\nu L_{30}/4)
   =\nu\big(3(1+\nu)L_{30}/4-1\big)>0.
$$

Then

$$
 \min_j\Omega(n_j)\ge(2/L_{30}+\nu)\log c
 \quad\Longrightarrow\quad
 c\le\left[K(\nu)(P!)^{1+\nu}\right]^{1/D}.
 \tag{22}
$$

Indeed $\log P>4/\nu$, so primes above $P$ contribute at most $(\nu/4)\log c$ to each multiplicity. The least remaining primes in the three entries are distinct. The product of the parts supported on primes up to $P$ is therefore at least

$$
 30^{(2/L_{30}+3\nu/4)\log c}=c^{2+3\nu L_{30}/4}.
$$

Its radical is at most $P!$, while the remaining parts have product at most $c^{1-3\nu L_{30}/4}$. If that exponent is negative the hypothesis is impossible. Otherwise substitution in (A) proves (22). The ordinary input gives finiteness here. Computing an upper bound by this formula requires a value or upper bound for $K(\nu)$.

## Lean companion

[`RadicalLimits.lean`](RadicalLimits.lean) uses only `Init` in Lean 4.34.1. Run `lean RadicalLimits.lean` from the directory containing the file. The following declarations are in the namespace `RadicalLimits`.

* [`order_spec`](RadicalLimits.lean#L88), [`rounding_error`](RadicalLimits.lean#L101) and [`multiplicity_budget`](RadicalLimits.lean#L150) prove the floor inequalities and the bounds behind (3) and (10). [`uniform_constants`](RadicalLimits.lean#L735) takes common bounds over the feasible lists given data for each list and positive counting constants.
* [`Interpolates`](RadicalLimits.lean#L233) with width $n$ means surjectivity for coefficient lists of length at most $n$. Start with $n=d-1$ for degree $d-2$. Given this hypothesis, [`Interpolates.leading`](RadicalLimits.lean#L248) and [`Interpolates.raise`](RadicalLimits.lean#L291) give a unit next coefficient with the old conditions zero and surjectivity after raising one positive order, respectively, at width $n+1$. [`Interpolates.evaluate`](RadicalLimits.lean#L325) prescribes a compatible value at a finite point and [`Interpolates.atInfinity`](RadicalLimits.lean#L391) prescribes the top coefficient. [`Interpolates.raise_any`](RadicalLimits.lean#L354) also permits order zero with distinct nodes and a nonzero chosen direction.

* [`primitive_anchor`](RadicalLimits.lean#L1620) produces a primitive pair in any admissible class avoiding the zeros of a list of forms, given a nonzero integral evaluation of each. [`primitive_values`](RadicalLimits.lean#L460) uses the evaluated identities (6) at a primitive parameter and at the anchor, the prescribed positive scale and primitive anchor value, and the parameter congruences. It gives the exact gcd and the primitive output in the required class modulo $M$.
* For the grid $(u_0+Ri,v_0+Rj)$ with $0\le i,j<n$, [`primitive_count`](RadicalLimits.lean#L1322) gives at least $n^2/8$ primitive points if $n\ge1024$, $R\ne0$, $\gcd(u_0,v_0,R)=1$ and $|v_0+Rj|\le n^{\lfloor n/16\rfloor}$ for every row. With $R=BM$, the starting pair congruent to $(0,1)$, the prescribed anchor and scale, identities at the anchor and every primitive point of the grid, and coefficient lists of length $d+1$ satisfying [`Independent`](RadicalLimits.lean#L1548) (a nonzero determinant at two integral inputs), [`primitive_outputs`](RadicalLimits.lean#L1679) gives at least $n^2/(16d)$ distinct normalized outputs for $d>0$. It uses [`fiber_bound`](RadicalLimits.lean#L1574). The passage from real intervals to the count in Lemma 5 is a written proof.

* [`radical_transfer`](RadicalLimits.lean#L1753) proves a logarithmic form of the final estimate in Lemma 3 given the exceptional height bound at zeros of $D$ and three inequalities off those zeros. [`binary_outer`](RadicalLimits.lean#L1786) checks the finite outer estimate from supplied log bounds. [`binary_form_bounds`](RadicalLimits.lean#L631) gives the bands and errors from additive versions of (11), a scale comparison and sufficiently small errors. [`normalization_window`](RadicalLimits.lean#L1812) checks the change of scale. The logarithms enter these statements as variables in a linearly ordered field.
* [`three_targets`](RadicalLimits.lean#L768), [`triple_window`](RadicalLimits.lean#L837), [`triple_scale`](RadicalLimits.lean#L867) and [`three_radicals`](RadicalLimits.lean#L1833) check the target region, the windows, the change of constants and the radical errors in (1). [`triple_converse`](RadicalLimits.lean#L876) gives the algebra of (2) from the logarithmic hypotheses.

The arithmetic inputs, the construction of the maps, the initial interpolation rank, the number-theoretic estimates underlying the logarithmic hypotheses, the real analysis, the passage to limits and all of §5 remain outside this formalization.

## References

* G. V. Belyi, [*On Galois extensions of a maximal cyclotomic field*][Belyi], Mathematics of the USSR-Izvestiya **14** (1980), no. 2, 247–256. English translation of the 1979 paper.
* Noam D. Elkies, [*ABC implies Mordell*][Elkies], International Mathematics Research Notices (1991), no. 7, 99–109.
* Andrew Granville, [*ABC allows us to count squarefrees*][Granville], International Mathematics Research Notices (1998), no. 19, 991–1009.
* Daniel M. Kane, [*On the Number of ABC Solutions with Restricted Radical Sizes*][Kane], arXiv 1104.2635v2, 15 September 2014. See the definition in Conjecture 2 on pp. 1–2 and [Theorems 1–2 on p. 2][KaneThm].
* Florian Luca and Paul Pollack, [*How many primes can divide the values of a polynomial?*][LP], Acta Arithmetica **156** (2012), 19–27. [Author's copy][LPpdf].
* Greg Martin and Reginald M. Simpson, [*A three-dimensional set of limit points related to the abc conjecture*][MS]. Author-hosted abstract of a manuscript in preparation.
* [`openai/math`][rev], revision `0364b3e06d1c3b91010358658966a9ae79491f15`. The conditional inputs are the [ordinary inequality][ordinary], the [cutoff inequality][effective] and the [primitive recursive cutoff statement][recursive].

[MS]: https://personal.math.ubc.ca/~gerg/index.shtml?abstract=TDSLPRAC
[Belyi]: https://doi.org/10.1070/IM1980v014n02ABEH001096
[Elkies]: https://academic.oup.com/imrn/issue/1991/7
[Granville]: https://academic.oup.com/imrn/issue/1998/19
[Kane]: https://arxiv.org/abs/1104.2635v2
[KaneThm]: https://arxiv.org/pdf/1104.2635v2#page=2
[LP]: https://www.pollack-math.net/research.html#paper37
[LPpdf]: https://www.pollack-math.net/primenote.pdf
[rev]: https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15
[ordinary]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ABC/Main.lean#L46-L48
[effective]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ABC/Effective/Main.lean#L56-L58
[recursive]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ABC/Effective/Main.lean#L75-L80
