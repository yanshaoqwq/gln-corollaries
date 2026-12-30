# Critical erasure of prime traces and completion by automorphic induction

**Abstract.** We study the least squared singular value $\ell$ of a matrix of prime traces after row erasures. The columns come from distinct normalized unitary cuspidal representations over a number field. For degrees $d_i$ put $D=\sum_i d_i^2$. Assuming the arithmetic statements in §4, we show that a small minimum near the erasure threshold $1/D$ with error budget (H) forces the list to contain almost all of an induction of an invariant Hecke character, measured by squared degree. In that regime a finite minimization gives a score $Q_*=m+t$. Here $m$ is the missing fraction by squared degree and $t$ is the surviving weight of one allowed central Frobenius class multiplied by the extension degree. For smooth dyadic windows satisfying (H) we prove $\ell=Q_*+O_w(Q_*^2)$ even at fixed small tolerances. As both tolerances and the positive score tend to zero we obtain $\ell=m+t-mt+o(Q_*^2)$. We give an exact rank criterion and a separate relative estimate for each vector. Pair conductors of the observed list control both completion and the field discriminant.

## 1. Introduction and main results

How much prime weight can be erased before a complex linear combination of traces becomes undetectable? In an orthonormal family with row norms at most $\sqrt D$, erasing weight $p$ leaves energy at least $1-Dp$ on every unit vector. This argument gives no information at $p=1/D$. Our aim is to describe both the cause and the size of a small surviving energy at that threshold.

The proof has three steps. A fourth moment on a compact group locates a coset on which a nearly extremal trace is large. The characters supporting a function on that coset may include columns absent from the data. Completing the list allows a second-moment test on the component orthogonal to the supported line. This gives a relative estimate for arbitrary vectors. For the least energy, the arithmetic estimates give additional control of the missing coordinates. Testing them twice and using a spectral gap gives a quadratic error, even for scores much smaller than the error in the prime number theorem used here.

### Data and window

Let $F$ be a number field of degree $f$ over $\mathbb Q$ and absolute discriminant $\Delta_F>0$. Let $S$ be a nonempty finite list of pairwise inequivalent unitary cuspidal representations $\pi_i$ of $\mathrm{GL}_{d_i}(\mathbb A_F)$, $d_i\ge1$. Require trivial central action of simultaneous positive real scaling at infinity. This is a hypothesis on the data. It permits nontrivial central characters. If the given representations are obtained from such a list by a common unitary norm twist, remove it as in §4.4. Use the normalized list throughout the theorems. Independent changes of norm twist can change the energy, as §7.5 illustrates.

Fix one joint parameter model for this list as in §4. Write $G$ for the closure of the joint image in $\prod_i U(d_i)$, $\rho_i$ for its irreducible coordinates, $\chi_i=\operatorname{tr}\rho_i$, and $g_v\in G$ for the image of a common geometric Frobenius at a finite place $v$ unramified for the entire list. The observed number $\tau_i(v)=\chi_i(g_v)$ is the sum of the unitary Satake parameters. Haar measures on compact groups are probability measures. Identify $S$ with a subset of $\widehat G$. Put

$$
 D=\sum_{i\in S}d_i^2,\qquad A_a(x)=\sum_i a_i\chi_i(x).
$$

Here $\widehat G$ denotes equivalence classes of irreducible continuous unitary representations. We use the same notation for finite coefficient vectors on $\widehat G$, extending by zero. Inner products are linear in the first variable. We write $P_U$ for orthogonal projection onto the coordinates in a subset $U$ of $\widehat G$.

Fix $0\le w\in C_c^\infty((1,2))$ with $\int w=1$, extended by zero. For $X\ge2$ and $q_v=Nv$ use weights

$$
 p_v=X^{-1}\log q_v\,w(q_v/X).
$$

Among prime ideals with $X<q_v<2X$, exclude those ramified in any entry of $S$ and any additional specified primes. Call a prime common good if it is unramified for all original entries, irrespective of window, weight or additional exclusions. Let $b_X$ be the sum of $\log q_v$ over this union, each prime counted once. Let $\mathcal P$ consist of the remaining primes of **positive** weight. For $U\subseteq\mathcal P$ put $p(U)=\sum_{v\in U}p_v$. For a mask $E\subseteq\mathcal P$ and $\|a\|_2=1$ on $S$, put

$$
 R(a,E)=\sum_{v\in\mathcal P\setminus E}p_v|A_a(g_v)|^2,\qquad
 \ell(E)=\min_{\|a\|_2=1}R(a,E).
$$

Thus $\ell$ is the smallest eigenvalue of the Gram operator on the coefficient space. It is the square of the least singular value with the convention that a noninjective map has least singular value zero. The matrix before erasure has entries $\sqrt{p_v}\,\tau_i(v)$ with row index $v$.

For a continuous unitary representation $V$ of $G$ with finite dimension $r>0$, use the local parameters from §4. Let $\mathfrak f(V)$ be its finite Artin conductor ideal including monodromy. At each embedding $\tau:F\hookrightarrow\mathbb C$ list with multiplicity the characters $(z/|z|)^m|z|^{2it}$ on restriction to $\mathbb C^\times$, counting both embeddings at a complex place. Define

$$
 \begin{aligned}
 h(V)&= f+\log\Delta_F+
 \frac{\log N\mathfrak f(V)+
   \displaystyle\sum_\tau\sum_{(m,t)\text{ at }\tau}\log(2+|m|+|t|)}{r},\\
 h_{ij}&=h(\rho_i\otimes\rho_j^\vee),\qquad
 L_S=(d_i d_j h_{ij})_{i,j\in S},\qquad T=\|L_S\|_{2\to2},\\
 \epsilon&=T/\sqrt X+Db_X/X .
 \end{aligned} \tag{1}
$$

When indices come from a larger list of irreducibles of this same group, use the same definition of $h_{ij}$. Only pair heights enter $T$. Common scalar parameters cancel in the pairs. A common ramified character twist can still affect $b_X$, whereas a norm twist leaves the good set unchanged. We write $\ll_w$ and $O_w$ for bounds with constants depending only on $w$.

### The finite minimization

For each open normal $H\triangleleft G$ of index $M$ and continuous $G$-invariant unitary character $\lambda$ of $H$, take

$$
 \begin{aligned}
 B&=\{\beta\in\widehat G:\rho_\beta(h)=\lambda(h)I\text{ for every }h\in H\},\\
 I&=S\cap B,\qquad J=\sum_{i\in I}d_i^2 .
 \end{aligned}
$$

Here $d_\beta=\dim\rho_\beta$. We will have $\sum_{\beta\in B}d_\beta^2=M$. Retain the pair $(H,\lambda)$ if $J\ge9M/10$. For each retained pair allow exactly the cosets $C=gH$ satisfying

$$
 gH\in Z(G/H),\qquad \lambda(xgx^{-1}g^{-1})=1\quad(x\in G).
 \tag{2}
$$

These include $H$. On an allowed coset representative, $\rho_\beta(g)=\omega_\beta I$ for every $\beta\in B$. A triple means $(H,\lambda,C)$ so obtained. Set

$$
 \begin{aligned}
 e_\beta&=\overline{\omega_\beta}\,d_\beta/\sqrt M\quad(\beta\in B),
 &e_\beta&=0\quad(\beta\notin B),\\
 C_{\mathcal P}&=\{v\in\mathcal P:g_v\in C\},
 &t&=M p(C_{\mathcal P}\setminus E).
 \end{aligned}
$$

The line $\mathbb C e$ is independent of the representative. The unit vector $e$ lives on the completed list $S\cup B$ and need not be supported on $S$. Section 2 proves these facts. The group $G$ is a compact Lie group by the closed subgroup theorem. Every open subgroup contains the identity component $G^\circ$, and $G/G^\circ$ is finite. A retained $\lambda$ is specified on $H$ by any one member of $I$. Thus there are only finitely many triples.

For each triple put $m=1-J/M$ and $s=1-|\langle a,e\rangle|^2$. In particular $s\ge m$ by projection. The scores include the candidate $1$ even when there are no triples.

$$
 \begin{aligned}
 Q(a,E)&=\min\big(\{1\}\cup
  \{1-|\langle a,e\rangle|^2+t:\text{triples}\}\big),\\
 Q_*(E)&=\min\big(\{1\}\cup
  \{1-J/M+t:\text{triples}\}\big).
 \end{aligned} \tag{3}
$$

### Theorem 1. Critical erasures

Assume the arithmetic inputs of §4. For each fixed $w$ there exist $A_w,K_w\ge1$ and $c_w=10^{-8}/A_w$, independent of the field, datum, normalized list, window and exclusions, with the following properties. Put $e_0=A_w\epsilon$. The assertions hold simultaneously for every unit vector on $S$ and every pair $(E,\sigma)$ with $E\subseteq\mathcal P$ and $\sigma\in\mathbb R$ satisfying

$$
 \sigma\ge0,\qquad Dp(E)\le1+\sigma,\qquad \epsilon+\sigma\le c_w.
  \tag{H}
$$

**Least energy.** Write $Q_*=Q_*(E)$ and $\ell=\ell(E)$. Then

$$
  \boxed{\quad K_w^{-1}Q_*\le\ell\le K_w Q_*,
  \qquad |\ell-Q_*|\le K_w Q_*^2 .\quad} \tag{4a}
$$

If $Q_*\le10^{-3}$ there is a unique minimizing triple. For its $m,t$ we have $Q_*=m+t$. Put $d_*=e_0+\sigma+Q_*$. Then

$$
 \boxed{\quad |\ell-(m+t-mt)|\le 24d_*Q_*^2 .\quad} \tag{4b}
$$

In particular

$$
 |\ell-Q_*|\le(1/4+24d_*)Q_*^2\le\tfrac{11}{40}Q_*^2.
$$

Thus $\ell/Q_*\to1$ as $Q_*\to0^+$ with the tolerances merely bounded as in (H). If also $\epsilon+\sigma\to0$, the error after subtracting $m+t-mt$ is $o(Q_*^2)$. More precisely, for $0<Q_*\le10^{-3}$,

$$
 \left|\frac{Q_*-\ell}{Q_*^2}
 -\left(\frac14-\frac{(m-t)^2}{4Q_*^2}\right)\right|
 \le24d_* .
$$

Thus along sequences with $d_*\to0$ and positive scores, $(Q_*-\ell)/Q_*^2$ tends to $1/4$ exactly when $m-t=o(Q_*)$. Section 7.2 realizes this balance on prime windows.

For the same triple when $Q_*\le10^{-3}$, put $\eta=M p(E\setminus C_{\mathcal P})$ and $v_0=(D-J)/M$. The error $\ell-(m+t-mt)$ is bounded below by $-(9e_0+2\eta)m^2-8v_0t^2$ and above by $8e_0m^2$. In particular, if $S=B$ for this triple then $m=v_0=0$ and $\ell=t$.

**Individual vectors.** Write $R=R(a,E)$ and $Q=Q(a,E)$. Then

$$
 \boxed{\quad K_w^{-1}Q\le R\le K_w Q,
 \qquad |R-Q|\le K_w(\epsilon+\sigma+Q)Q .\quad} \tag{4c}
$$

Thus $R/Q\to1$ for positive scores when $\epsilon+\sigma+Q\to0$. With a fixed small upper bound on the tolerances, $Q\to0^+$ alone need not give this limit, even for a single prime window with $\sigma=0$.

**Structure and rank.** If $R\le10^{-8}$, the two minima in (3) select the same unique triple. It satisfies

$$
 \begin{aligned}
 1-|\langle a,e\rangle|^2+ (M-J)/M+t &\ll_w R,\\
 |M/D-1|+(D-J)/D+D p(E\triangle C_{\mathcal P})
    &\ll_w\epsilon+\sigma+R .
 \end{aligned} \tag{5}
$$

If $\ell\le10^{-8}$, take any minimizing vector in (5) and put $R=\ell$.
Under (H) alone the second smallest surviving Gram eigenvalue is at least $1/3$ whenever defined. Column rank drops exactly when some retained $B$ is contained in $S$ and $C_{\mathcal P}\subseteq E$ for an allowed $C$. The kernel is then $\mathbb C e$.

For a fixed normalized list and joint model, any two masks with $\ell\le10^{-8}$, even on different qualifying windows, select the same pair $(H,\lambda)$. The coset may vary. Distinct allowed cosets for that pair give orthogonal lines in the **completed** space.

### Theorem 2. Induction and conductor bounds

Assume the arithmetic inputs of §4. For every retained pair, independently of the window, $G/H$ identifies with $\operatorname{Gal}(K/F)$ for a Galois extension of degree $M$, unramified at every common good prime. The test $g_v\in C$ selects a single central element of $\operatorname{Gal}(K/F)$ as geometric Frobenius. There are a Galois-invariant unitary Hecke character $\xi$ of $K$ and distinct unitary cuspidals $\pi_\beta$ over $F$ agreeing with the original entries on $I$, with

$$
 \operatorname{AI}_{K/F}\xi=\boxplus_{\beta\in B}\pi_\beta^{\boxplus d_\beta},
 \qquad
 \operatorname{BC}_{K/F}\pi_\beta=\xi^{\boxplus d_\beta}.
 \tag{6}
$$

Here the exponent denotes isobaric multiplicity. The parameter of $\xi$ on $\mathcal L_K$ need not extend as a character to $\mathcal L_F$ (§§4.2 and 7.3).

Any subcollection of $B$ of squared degree strictly greater than $M/2$ recovers $H$ as the common kernel of all its ordered pair tensors with second factor dualized. Their constituents are exactly the inflated quotient irreducibles. Tensoring these with one fixed member of the subcollection recovers all of $B$. On the arithmetic side the pair constituents cut out $K$ and the resulting triple products supply the missing cuspidals. Recovery uses the joint representations, including their maps from the common group.

For $S'=S\cup B$ with parameters $D',T'$ as in (1) we have

$$
 D'\le\tfrac{10}{9}D,\qquad T'\le\tfrac{25}{16}T,\qquad
 \frac{\log|\operatorname{disc}K|}{M}
 \le\frac{J}{2J-M}\frac{T}{M}\le\frac98\frac{T}{M}.
 \tag{7}
$$

In particular the last quantity is at most $9T/(4D)$ when $M\ge D/2$, in particular under (H) if $\ell\le10^{-8}$. The right sides involve only the original pair heights and the indicated degrees.

If $h_{ij}\le L$ throughout, it suffices in Theorem 1 to take $\sigma\le c_w/2$ and $X\ge C_w(D^2 L^2+D b_X)$ with $C_w=16/c_w^2$ or larger. The size condition is implicit when the exclusions depend on $X$. For ramification alone one may replace $b_X$ by $\sum_{i\in S}\log N\mathfrak f(\rho_i)$. No optimality of this window length is asserted.

### Relation to harmonic analysis and density bounds

**Compact groups.** A useful comparison is with stability in the compact-group Hausdorff–Young inequality. For the normalization $\widehat A(\rho)=\int_G A(x)\rho(x)^*\,d\mu(x)$, Schur orthogonality gives $\widehat A_a(\rho_i)=(a_i/d_i)I$ and zero off $S$. Inverse Hausdorff–Young and Hölder yield

$$
 \|A_a\|_4\le
 B_a:=\left(\sum_i d_i^{2/3}|a_i|^{4/3}\right)^{3/4}
 \le D^{1/4}\|a\|_2 .
$$

The exponent of $d_i$ in the sum comes from $d_i\operatorname{tr}|\widehat A_a(\rho_i)|^{4/3}$. Kunze [1] treats the Fourier inequality on unimodular groups. Alagic and Russell [2] give a compact-group uncertainty principle involving the ranks of the Fourier transforms. Christ [3] gives a sharpened Hausdorff–Young inequality in Euclidean space.

Hausdorff–Young stability concerns the shape of functions for which the first inequality is nearly an equality. For $\|a\|_2=1$ the deficit $u$ in Lemma 3 satisfies

$$
 1-u=\frac{\|A_a\|_4^4}{B_a^4}\,\frac{B_a^4}{D}.
$$

Thus our assumption of small $u$ forces near equality in **both** inequalities. A single one-dimensional character attains equality in the first for arbitrarily large ambient $D$. The second factor compares the Fourier coefficients to the available squared degree. For $u\le10^{-6}$, Lemma 3 gives an allowed line with

$$
 \min_{|\zeta|=1}\|A_a-\zeta A_e\|_2^2\le2002u,\qquad
 B_e^4=\|A_e\|_4^4=M
$$

by orthogonality and (9), computing $B_e$ on the completion. Thus $A_e$ itself is an exact Hausdorff–Young extremizer. The compact stability argument is self-contained. Haar closeness alone gives neither the surviving prime mass of the coset nor the error in the least eigenvalue at a particular finite mask. Equations (21)–(25) address the latter question.

**Two forms.** For a fixed pair of degree $n$, $1/D=1/(2n^2)$. This is the familiar scale in comparisons of traces. For the Galois and density context see Serre [4]. Ramakrishnan's refinement of strong multiplicity one for $\mathrm{GL}_2$ [5] gives isomorphism for cuspidal representations locally isomorphic away from a set of upper Dirichlet density strictly below $1/8$. See also Walji [6] for further refinements. The complementary agreement threshold at $n=2$ is $7/8$. One must specify the local test as well as the density convention. Isomorphism of unramified local representations implies equality of traces, but in general a trace alone does not specify a Satake multiset.

For example, under our hypotheses take $a=(1,-1)/\sqrt2$ and let $U$ be the unramified primes of trace disagreement. With only ramification excluded, the full second moment is $1+o(1)$ for a fixed distinct pair, and $|A_a|^2\le2n^2$. Thus $p_X(U)\ge 1/(2n^2)-o(1)$, where $p_X(U)=p(U\cap\mathcal P)$ at scale $X$. This also gives a lower Dirichlet density of at least $1/(2n^2)$. Indeed for real $z\downarrow1$, integration against $X^{-z}\,dX$ on $[2,\infty)$ gives

$$
 \int_2^\infty p_X(U)X^{-z}\,dX
 = W(z)\sum_{v\in U}(\log q_v)q_v^{-z}+O(1),
 \qquad W(z)=\int_0^\infty w(u)u^{z-1}\,du .
$$

This follows by the substitution $u=q_v/X$, with only $q_v\le4$ requiring an endpoint correction. Since $W(1)=1$, the liminf of $(z-1)$ times the prime sum on the right is at least $1/(2n^2)$. Integrating a lower bound $(1/(2n^2)-\delta)/(z-1)$ for the sum from $z$ to a fixed point sufficiently near one, then letting $\delta\downarrow0$, gives

$$
 \liminf_{z\downarrow1}
 \frac{\sum_{v\in U}q_v^{-z}}{\log(1/(z-1))}\ge\frac1{2n^2}.
$$

Section 7.3 realizes this scale for trace disagreement. Theorem 1 concerns a finite moving window, a freely chosen mask and the minimum over **all** complex mixtures, including lists longer than two. It makes no inference from a density bound to a finite-window minimum.

## 2. The compact inverse argument

The next results use only compact group representation theory. We use Haar invariance, complete reducibility of finite-dimensional unitary representations, Schur orthogonality, Schur's lemma and Frobenius reciprocity for finite-index subgroups.

### 2.1. Supported lines and recovery by a majority

For any $H,\lambda$ as above, the $\lambda$-space of an irreducible of $G$ is $G$-stable by normality and invariance. It is thus zero or the entire space. Reciprocity and the coset model give

$$
 \mathcal R=\operatorname{Ind}_H^G\lambda
 \simeq\bigoplus_{\beta\in B} d_\beta\rho_\beta,\qquad
 \chi_{\mathcal R}(x)=
 \begin{cases}M\lambda(x)&x\in H,\\0&x\notin H.\end{cases} \tag{8}
$$

Indeed the multiplicity is the dimension of that space. An element outside $H$ fixes no coset, and an element of $H$ acts by $\lambda$ on every coset summand. Taking dimensions gives the size of $B$ in squared degree.

For central $gH$ we have $\rho_\beta(xgx^{-1})=\lambda([x,g])\rho_\beta(g)$ for $\beta\in B$, with $[x,g]=xgx^{-1}g^{-1}$. If (2) fails, taking traces forces every $\chi_\beta(g)$ to vanish. If (2) holds, Schur's lemma gives the scalars $\omega_\beta$. Replacing $g$ by $gh$ for $h\in H$ preserves (2) by invariance and multiplies all scalars by $\lambda(h)$. The coefficient vector in §1 is therefore a unit vector determined up to phase. Summing the characters in (8) gives

$$
 A_e(x)=M^{-1/2}\chi_{\mathcal R}(g^{-1}x)
 =\begin{cases}
 \sqrt M\,\lambda(g^{-1}x)&x\in C,\\
 0&x\notin C .
 \end{cases} \tag{9}
$$

In a full abelian character table with $H=1$, (9) is Fourier inversion at a point. The conjugated phases select that point, and omitting them selects the identity.

For **any** coefficient vector the part supported on $B$ evaluates on $C$ to $\langle a,e\rangle A_e$. In particular this holds on the enlarged space, including its missing coordinates.

Let $\mathcal D$ be the inflated regular representation of $G/H$. For $I_0\subseteq B$ with squared degree $J_0$, put $V=\bigoplus_{i\in I_0}d_i\rho_i$ and take $W$ complementary in $\mathcal R$. By (8),

$$
 \mathcal R\otimes\mathcal R^\vee\simeq M\mathcal D,\qquad
 W\otimes\mathcal R^\vee\simeq\mathcal R\otimes W^\vee
 \simeq(M-J_0)\mathcal D.
$$

Expanding $V=\mathcal R-W$ in the representation ring and using complete reducibility gives an actual isomorphism for $2J_0\ge M$,

$$
 V\otimes V^\vee\simeq (2J_0-M)\mathcal D\ \oplus\ (W\otimes W^\vee).
 \tag{10}
$$

All these pair tensors factor through the quotient since the scalar actions on $H$ cancel. For strict majority, the regular summand sees every quotient irreducible and has kernel $H$. Equivalently, $H$ consists of elements at which all members of $I_0$ act by **one common scalar**. The self-pairs force scalarity and the cross-pairs force equality. Restricting any one member then recovers $\lambda$.

For $i_0\in I_0$, characters give $\mathcal D\otimes\rho_{i_0}\simeq d_{i_0}\mathcal R$. Thus the tensors $\rho_i\otimes\rho_j^\vee\otimes\rho_{i_0}$ for $i,j\in I_0$ have union of constituents $B$, since $H$ acts throughout by $\lambda$ and the sum with pair weights $d_i d_j$ contains at least $(2J_0-M)d_{i_0}$ copies of $\mathcal R$.

At equality $2J_0=M$ the conclusion can fail. Take $H=1$ in a cyclic group of even order and take the index-two subgroup of its dual. All pair differences stay inside that subgroup.

### 2.2. Extraction from the fourth moment

**Lemma 3.** For a unit vector $a$ on $S$ write $A=A_a$ and

$$
 u=1-D^{-1}\int_G |A|^4\,d\mu .
$$

Then $0\le u\le1$. If $u\le10^{-6}$, a retained triple satisfies

$$
 \begin{gathered}
  1-1000u\le D/M\le1+u/0.95,\qquad J/D\ge1-3u,\\
  1-|\langle a,e\rangle|^2\le1001u,\qquad
  |A(x)|^2\ge M/2\quad(x\in C).
 \end{gathered} \tag{11}
$$

**Proof.** Orthogonality gives $\int|A|^2=1$ and Cauchy–Schwarz gives $|A|\le\sqrt D$, proving the assertion on $u$. In the direct sum of matrix spaces with inner products $\operatorname{tr}(XY^*)$, use the unit vectors

$$
 V_x=(\sqrt{d_i/D}\,\rho_i(x))_i,\qquad
 b=(\overline{a_i}I_{d_i}/\sqrt{d_i})_i.
$$

Put $P(x)=|\langle V_x,b\rangle|^2=|A(x)|^2/D$. Then $D\int P=1$ and $D\int P(1-P)=u$. For $\eta=10^{-3}$ set $U=\{P>1-\eta\}$. The deficit off $U$ gives $D\mu(U)\ge D\int_U P\ge1-u/\eta$.

The distance of unit vectors modulo phase is $\min_{|z|=1}\|v-zw\|$. Its square is $2(1-|\langle v,w\rangle|)$ and dominates $1-|\langle v,w\rangle|^2$. Composing phases gives the triangle inequality. Each $V_x$ for $x\in U$ is within $\sqrt{2\eta}$ of $b$ in this distance. Common right or left translation preserves distances among the $V_x$. For $h=xx'^{-1}$ with $x,x'\in U$, right translation by $y^{-1}x'$ takes $(V_{hy},V_y)$ to $(V_x,V_{x'})$, so the distance is at most $2\sqrt{2\eta}$ for every $y$. Two such steps from $y\in U$ give distance to $b$ at most $5\sqrt{2\eta}$. Therefore

$$
 U\cup hU\subseteq\{P\ge1-50\eta\}\qquad(h\in(UU^{-1})^2).
$$

The right side has measure at most $1/(0.95D)<2\mu(U)$. Hence $U\cap hU$ is nonempty and $h\in UU^{-1}$. The nonempty symmetric set $H=UU^{-1}$ contains the identity and is closed under multiplication. It is open and normal because $U$ is open and invariant under conjugation. It has finite index $M$ by compactness.

Take $g\in U$. By definition of $H$ and conjugation invariance of $U$, we have $U\subseteq Hg=gH=C$, all conjugates of $g$ are in $C$, and $P\ge0.95$ throughout $C$. Put $z=D/M$. The deficit yields

$$
 D\int_{G\setminus C}P\le1000u,\qquad D\int_C(1-P)\le u/0.95.
$$

Adding the integrals of $P$ and $1-P$ on $C$ gives the asserted bounds on $z$, hence $\mathbb E_C P\ge1-u/(0.95z)$. Also $0.95D\ge M/2$.

To find a single scalar character, average the rank-one projectors onto $V_x$ for $x$ uniform on $C$, calling the result $L$. For independent uniform $x,y\in C$, $y^{-1}x$ is Haar-uniform on $H$. Cyclicity of trace and Hilbert–Schmidt Cauchy–Schwarz against the projector onto $b$ give

$$
 \begin{aligned}
 \int_H\left|D^{-1}\sum_i d_i\chi_i(h)\right|^2\,dh
 &=\mathbb E_{x,y\in C}|\langle V_x,V_y\rangle|^2
 =\operatorname{tr}(L^2)\\
 &\ge\langle Lb,b\rangle^2=(\mathbb E_C P)^2\ge1-3u .
 \end{aligned}
$$

Here $dh$ has mass one. For the last inequality, $z\ge0.999$ gives $2/(0.95z)<3$. For multiplicities $n_\tau$ in $\bigoplus_i d_i\rho_i|_H$ let $s_\tau=n_\tau\dim\tau/D$. Orthogonality makes the integral

$$
 \sum_\tau(n_\tau/D)^2
 =\sum_\tau s_\tau\,\frac{s_\tau}{(\dim\tau)^2}
 \le\max_\tau\frac{s_\tau}{(\dim\tau)^2}
$$

since $\sum s_\tau=1$. A maximizer must have dimension one. Its mass is at least $1-3u>1/2$, so conjugation, preserving the masses, fixes this character $\lambda$. The all-or-zero assertion for the $\lambda$-spaces in §2.1 gives $J/D\ge1-3u$. In particular $J/M\ge(1-3u)(1-1000u)>0.9$.

If $C$ failed (2), all traces on $B$ would vanish at $g$, giving $P(g)\le(D-J)/D\le3u$ by Cauchy–Schwarz. This contradicts $g\in U$. For the allowed $C$, put $s=1-|\langle a,e\rangle|^2$. The squared norm outside $B$ is at most $s$. The cross integral of the $B$-part with the outside part on $C$ vanishes since $A_e$ is supported on $C$ and the outside characters are globally orthogonal to it. Thus

$$
 1-1000u\le\int_C|A|^2\le1-s+(D-J)s/M .
$$

As $(D-J)/M\le3uz$, this implies $s\le1001u$, including at $u=0$. $\square$

## 3. A deterministic theorem for weighted rows

**Theorem 4.** Keep the compact group, coordinates and scores of §1. Let $\mathcal P$ be any finite set of labels with points $g_v\in G$ and positive weights $p_v$. Assume the following estimates with the same $e_0\ge0$.

$$
 \begin{aligned}
 \left|\sum_{\mathcal P}p_v|A_b(g_v)|^2-\|b\|^2\right|&\le e_0\|b\|^2
 &&(b\text{ on } S\text{ or any retained }S\cup B),\\
 \left|\sum_{\mathcal P}p_v|A_a(g_v)|^4-\int_G |A_a|^4\right|
 &\le D e_0 &&(\|a\|=1\text{ on }S).
 \end{aligned} \tag{12}
$$

If $\sigma\ge0$, $Dp(E)\le1+\sigma$ and $h_0=e_0+\sigma\le10^{-8}$, (4c), (5) and the rank and uniqueness conclusions of Theorem 1 hold with $e_0$ replacing $\epsilon$ and with absolute constants. The comparison across samples requires these hypotheses on each sample with the same $G,S$. The minimum satisfies

$$
 K^{-1}Q_*\le\ell\le KQ_*,
 \qquad |\ell-Q_*|\le K(h_0+Q_*)Q_* \tag{12a}
$$

for an absolute $K$ (one may take $10^{40}$). A triple with $m+t\le10^{-3}$ is the unique minimizer for $Q_*$. The sharper estimates (4a)–(4b) use additional information from (19)–(20).

For **each** triple, writing $s=1-|\langle a,e\rangle|^2$ and $q=s+t$, we have

$$
 \boxed{\quad |R(a,E)-q|\le7(h_0+q)q\quad\text{if } h_0+q\le1/10 .\quad} \tag{13}
$$

### 3.1. Why the error is relative

Apply the first estimate in (12) to $e$ on $S'=S\cup B$. By (9), $|Mp(C_{\mathcal P})-1|\le e_0$. On this enlarged space decompose

$$
 a=c e+b,\qquad c=\langle a,e\rangle,\qquad b\perp e,\qquad \|b\|^2=s.
$$

Projection onto $S$ shows $1-s\le J/M$. Let $z=D/M$, $d_0=h_0+q\le1/10$. The mask pays for the erased part of $C_{\mathcal P}$, giving

$$
 1-s\le J/M\le z\le\frac{1+\sigma}{1-e_0-t}\le1+2d_0 .
$$

Indeed $Mp(E\cap C_{\mathcal P})\ge1-e_0-t$ and $1-e_0-t\ge0.9$. The last upper bound follows by subtracting one before estimating the quotient. In particular

$$
 \begin{aligned}
 v_0=(D-J)/M&\le3d_0,\qquad (D-J)/D\le4d_0,\\
 Dp(E\setminus C_{\mathcal P})
 &\le 1+\sigma-(1-s)(1-e_0-t)\le d_0.
 \end{aligned} \tag{14}
$$

The first line uses $z\ge1-s\ge0.9$. The second uses the exact disjoint splitting of the mask.

On $C$ the whole $B$-part of $b$ evaluates to zero by (9), even when $b$ has nonzero coefficients in $B\setminus S$. Thus

$$
 |A_b(x)|^2\le(D-J)s\quad(x\in C),\qquad
 |A_b(x)|^2\le D's\quad(x\in G),
 \qquad D'=D+M-J\le10D/9.
$$

The last inequality follows from $M-J\le J/9\le D/9$. The $b$-energy on $C_{\mathcal P}$ is at most $3d_0(1+e_0)s\le4d_0s$, and on $E\setminus C_{\mathcal P}$ it is at most $(10/9)d_0s\le2d_0s$. On the complement of their union $A_a=A_b$. Subtract both energies from the full $b$-energy in (12). The contribution from that complement differs from $s$ by at most $7d_0s$.

For $x\in C$ the two terms $cA_e(x)/\sqrt M$ and $A_b(x)/\sqrt M$ have squared moduli $1-s$ and at most $s v_0$. Consequently

$$
 \left|\frac{|A_a(x)|^2}{M}-1\right|
 \le s+2\sqrt{s v_0}+s v_0\le2s+(1+s)v_0\le6d_0.
$$

Summing on $C_{\mathcal P}\setminus E$ gives an error at most $6d_0t$ from $t$. This proves (13) without dividing by $s,t$ or $q$. Testing the full Gram estimate on $a$ alone would allow an error of size $e_0$ at zero.

### 3.2. Finding a small score and taking minima

For every mask, the row bound and (12) give $R\ge1-e_0-Dp(E)$. Put $v_i=|A_a(g_i)|^2/D$ and $w_i=Dp_i$ for the sample labels $i$. Summing $2v_i\le1+v_i^2$ on $E$ with weights $w_i$ gives

$$
 2(1-e_0-R)\le 2\sum_E w_i v_i
 \le Dp(E)+\sum_{\mathcal P}w_i v_i^2
 \le 1+\sigma+1-u+e_0.
$$

Thus $u\le3e_0+\sigma+2R$. This argument uses only the upper fourth-moment estimate in (12) and also covers an empty mask. For $R\le10^{-8}$ we have $u\le3(h_0+R)\le6\cdot10^{-8}$. Lemma 3 supplies a triple with $s\le1001u$ and $t\le2R$ by the pointwise lower bound on its coset. Hence $q\le3005(h_0+R)<10^{-3}$.

Whenever $Q(a,E)\le10^{-3}$ its minimizer is a triple, and (13) gives $Q/2\le R\le3Q/2$ as well as the relative bound. The preceding paragraph puts every $R\le10^{-8}$ in this case. In the remaining range, $R>10^{-8}$ and $Q>10^{-3}$, while $R\le1+e_0$ and $Q\le1$. The two-sided comparison holds globally with $10^8$. On $Q>10^{-3}$ we have $|R-Q|\le 1+e_0\le 2\cdot10^6 Q^2$. Thus $10^8$ also suffices in the vector error bound. This also handles an empty set of triples.

For each triple the normalized projection $a_e=P_S e/\sqrt{J/M}$ maximizes the squared overlap on $S$, attaining $J/M$. Compactness of the unit sphere and finiteness of the minimization give

$$
 \min_a Q(a,E)=Q_*(E).
$$

Let $K\ge1$ suffice in the vector version of (4c) with $e_0$ in place of $\epsilon$. Use $K=10^8$ here, reserving $K^5$ for the common constant in (12a). Constant comparison passes to minima with $K$. A minimizer of $Q$ gives the upper relative bound for $\ell$. For a minimizer $a_0$ of $R$, put $Q_0=Q(a_0,E)$. Then

$$
 \begin{aligned}
 Q_*&\le Q_0\le K\ell\le K^2 Q_*,\\
 \ell&\ge Q_*-K(h_0+Q_0)Q_0
 \ge Q_*-K^5(h_0+Q_*)Q_* .
 \end{aligned}
$$

This proves the lower relative bound without a monotonicity assumption on a quadratic expression. When $R\le10^{-8}$, at the minimizing triple $s,1-J/M,t\le Q\le2R$. Use (14), $|1/z-1|\ll d_0$ and

$$
 Dp(E\triangle C_{\mathcal P})=Dp(E\setminus C_{\mathcal P})+zt
$$

to obtain (5). In detail the first left side is $q+m\le2q\le4R$. The second is at most $(2/0.9+4+1+1.2)d_0\le9(h_0+2R)$ since $z\le1.2$ and $t\le d_0$.

### 3.3. Rank, uniqueness and simultaneous losses

For a set of rows $U$ let $\mathsf G_U$ be the Gram operator on $S$, so that

$$
 (\mathsf G_U)_{ij}=\sum_{v\in U}p_v\overline{\chi_i(g_v)}\chi_j(g_v),\qquad
 \langle \mathsf G_U x,y\rangle=\sum_{v\in U}p_v A_x(g_v)\overline{A_y(g_v)} .
$$

The deleted operator $\mathsf G_E$ is positive semidefinite and

$$
 \operatorname{tr}\mathsf G_E=\sum_{v\in E}p_v\sum_{i\in S}|\chi_i(g_v)|^2
 \le Dp(E)\le1+\sigma .
$$

With at least two columns its second largest eigenvalue is therefore at most $(1+\sigma)/2$. On the orthogonal complement of a top eigenvector of $\mathsf G_E$, (12) bounds the surviving form of $\mathsf G_{\mathcal P}-\mathsf G_E$ below by $1-e_0-(1+\sigma)/2\ge1/3$ on unit vectors. This subspace has codimension one, so min–max gives the claimed gap, allowing ties for the largest deleted eigenvalue. The argument uses the dimension of the original coefficient space, which is $|S|$, even when the completion has more columns.

By (12a), $\ell=0$ exactly for $Q_*=0$, hence exactly when $J=M$ and $t=0$ for some triple. Positivity of every included weight converts $t=0$ to literal inclusion $C_{\mathcal P}\subseteq E$. Now $e$ belongs to the original space and (9) kills all surviving rows. The gap, or dimension one, gives precisely the claimed kernel.

For distinct triples, the completed lines satisfy $|\langle e,e'\rangle|\le1/\sqrt2$. Indeed (9) and character orthogonality bound the modulus by

$$
 \frac{\mu(C\cap C')}{\sqrt{\mu(C)\mu(C')}} .
$$

A nonempty intersection is a coset of $H\cap H'$. If $C\ne C'$, at least one of the two relative indices is at least two. For equal cosets the subgroups agree and different characters of $H$ are orthogonal after translation.

For any triple with $q_*=1-J/M+t\le10^{-3}$, the distance of $a_e$ to $e$ is at most $\sqrt{2q_*}$ since $\langle a_e,e\rangle=\sqrt{J/M}$. By (13), $\ell\le R(a_e,E)\le3q_*/2<1/3$. The least eigenvalue is simple, and the squared norm of the component of $a_e$ off it is at most $3R(a_e,E)$. The squared distance modulo phase to a unit vector on that line is at most twice this squared norm. Thus the distance is at most $3\sqrt{q_*}$, and is zero for a single column.

For the same mask, two such triples would give distance at most $2(\sqrt2+3)\sqrt{10^{-3}}<\sqrt{2-\sqrt2}$ between their completed lines, impossible. Consequently any such triple uniquely minimizes the scalar score. If $Q\le10^{-3}$, its minimizing triple has $q_*\le q=Q$ and hence also uniquely minimizes $Q_*$. In particular the two choices agree whenever $R\le10^{-8}$. This argument does not require $a_e$ to be an exact least eigenvector.

For two masks or samples on the same $G,S$ satisfying the assumptions with $\ell\le10^{-8}$, (14) at least-energy vectors with $d_0\le h_0+2\ell\le3\cdot10^{-8}$ gives $J_j\ge0.9D$ and $M_j\le1.1D$ for both triples. The two observed subsets intersect in squared degree at least $0.8D$, strictly more than half either $M_j$. By (10) the same pair kernel gives both subgroups and one shared member gives both characters. For distinct cosets of that subgroup the functions in (9) have disjoint support, giving orthogonality in the completed space. This proves Theorem 4. $\square$

## 4. Arithmetic hypotheses and the joint model

### 4.1. Source and scope

All arithmetic assertions here are conditional. The links refer to declarations in [`constantterm/gln`, `Challenge.lean`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean) at `9924a353b78b2920c20fdf585ae0e302d6206451`. We use only the indicated conclusions of the following statements as arithmetic hypotheses. The arguments below are mathematical deductions from those conclusions. In particular a constant that is uniform as the parameter and field vary must be obtained in the deduction itself.

* [`Results.words`][L37621-L37625] supplies the [`Words`][L22784-L22786] conventions, in particular [`LocalFields` and `Parameters`][L22741-L22760], [`Components`][L22764-L22773], [`NormPowers`][L21810-L21820] and temperedness for unitary isobaric sums. To pass from the representation model over a number field we use [`LLC` for local correspondence data][L8289], [`Model.Extensions`][L23620-L23622] including [existence of field models][L9200-L9202], and [`Model.AutomorphicFormDictionary`][L23653-L23654] for [every field identification][L8929-L8930], specifically [`Forms`, `OneRepresentation` and `LocalFactors`][L23571-L23605]. The unitary cuspidal bound in [`Results.ramanujan_selberg`][L37630-L37632], [`Model.Ramanujan`][L23632], is also available. We use the temperedness and unitary parameters in the embedded model. The separate cuspidal bound is not needed to estimate ramified roots.
* [`Results.cusp_forms_equiv_irreducible_representations`][L37650-L37656] supplies [`WeilDeligneParameters`][L23206-L23218]. We use both the Weil–Deligne comparison and [`GlobalCorrespondence`][L23132-L23133], including [`LanglandsGroup`][L9894] and [`Param.OverField`][L23120-L23128] for the same datum over all fields.
* From [`Results.riemann_hypothesis_automorphic_and_sato_tate`][L37664-L37670] use [`Name.OverField`][L25541-L25545], specifically [`Joint.Sums`][L25450-L25455] and the existence of the [`Name.IsField`][L25526-L25531] quotient. Use [`Joint.Twists`][L25430-L25431] for normalization in the finite-image examples.
* From [`Results.riemann_hypothesis_standard_and_pairs`][L37634-L37637] use [`GrandRiemannIsobaric`][L22064-L22065] at shift zero. The shift-zero clause is applied to the actual isobaric sum in each test. Its [`Riemann`, `IsConductor` and `IsEntireCompletedLFunction`][L22042-L22060] assertions include the polar polynomial, order, functional equation, zero location, dual factors and conductor with [`IsArtinExponent`][L19613-L19617].
* From [`Results.base_change_induction_strong_artin`][L37639-L37641] use [`Transfers`][L23021-L23022], in particular [`Embeddings` and uniqueness for `BaseChange` and `Induction`][L22938-L22945] with the [all-place predicates][L22922-L22930]. The matching statements for representations, including conjugates, Artin objects, characters and extensions, are in [`Param`][L23095-L23113] under `GlobalCorrespondence`.

This route applies the isobaric assertion to pullbacks from the compact group. It needs neither a separate invocation of [`GrandRiemannPairs` or `GrandRiemannLifts`][L22069-L22079] nor functoriality for arbitrary holomorphic representations. In particular no extension of a representation of a closed subgroup to the ambient product on the same space is assumed. The classical ingredients beyond these hypotheses are specified where used.

### 4.2. One datum and all its pullbacks

Work in the [embedded field model][L1008] inside $\overline{\mathbb Q}$, transporting $F$ by a field identification. Fix local correspondence data using the existence clause of `LLC`, then specialize the dictionary at those data and this identification. In positive rank `Forms.bijection` and `Forms.cuspidal` give the corresponding cusp and preserve unitarity. `OneRepresentation` then compares finite local components, spherical eigenvalues and [parameter families at all places][L9098-L9102]. We use [positive-rank cuspidals and multisets][L6018-L6030], with unitarity imposed constituentwise. Normalization means [`Joint.IsNormalised`][L25400-L25402], namely [`Cen` at exponent zero][L675-L676] for [the diagonal scaling][L642-L643].

This condition is preserved in both directions by `Carries`. The [adelic comparison][L6221-L6224] and [field transport][L721-L727] respect these scalars by continuity from positive rationals. A cusp has a [single scaling exponent][L675-L679], so it suffices to test the action on the [space of finite vectors][L8974-L8978] in the comparison, since it lies in the cusp space by [definition][L859]. It is nonzero since the [representation model][L8634-L8648] has $W<V$ and $W=0$ for cuspidals. Evaluating a nonzero vector at a point where it does not vanish determines the scaling character for every real scaling parameter. In particular the condition concerns the whole diagonal one-parameter group, beyond the vanishing of the real part of the [central exponent][L689].

Fix a datum $\mathscr D$ satisfying `IsLanglands` once and use it over every field. Its [projection][L9809-L9811] to the absolute Galois group of $\mathbb Q$ is onto and continuous, since stabilizers of finitely many elements give a neighborhood basis. Write $\mathcal L_F$ for [`Transfer.Grp`][L22988], the inverse image of the absolute Galois group of $F$.

By [`Param.IsParameter`, `LocalMaps` and `Bijection`][L23055-L23089] choose continuous unitary representatives for the entries. Denote their joint map to its [image closure][L25404-L25413] by $\phi:\mathcal L_F\to G$. Invariant subspaces and intertwiners pass to the closure by continuity, so the coordinates are [irreducible][L1149-L1150] and inequivalent. The class comparison in `Bijection.classes` identifies [matrix isomorphism][L23045-L23046] with unitary conjugacy here. Coordinate changes by unitary conjugation transport all constructions.

Conversely an irreducible of $G$ pulls back irreducibly by density and gives a unitary cuspidal by the positive-rank bijection. For any continuous unitary representation $V$ of $G$ of dimension $r>0$, choose an orthonormal basis. Then the sum bijection in rank $r$ gives a unique unitary isobaric $Y$ with parameter $V\circ\phi$. Choose the isobaric objects of all partial direct sums by the same bijection. Applying the direct-sum equivalence of [`Param.Operations`][L23091-L23093] to the irreducible summands shows that multiplicities agree. In particular each constituent of $Y$ occurs on an actual subspace. A subspace stable under the pullback is $G$-stable, since its stabilizer is closed.

The tensor clause identifies a **weak** tensor product. To obtain parameters everywhere we take the actual tensor of group representations and apply `IsParameter` to its own isobaric object. Restriction along the common local maps then works at every place. This applies equally to duals and to all constituents introduced later.

Apply `Joint.Sums.joint` to the original parameters with their normalized singleton sums. It gives [`Untwisted`][L25415] for their family. By `NormPowers` the multiplicity of a height $\tau$ in the [multiset `poles`][L21810-L21820] of $Y$ is the number of constituents equal to the norm power of exponent $-i\tau$. Any such constituent gives a line stable under the dense image of $\mathcal L_F$, hence under $G$. The continuous character on that line pulled back by $\phi$ is a parameter of that very singleton, so `Untwisted` with $t=-\tau$ forces $\tau=0$.

This is the role of normalization in the analytic argument. It rules out nonzero norm frequencies in all finite-dimensional continuous unitary representations of the original image closure. Unitarity alone would allow such frequencies. We never impose a new normalization on a tensor constituent or a missing column, nor any bound on the individual archimedean parameters.

To compute the multiplicity at zero, choose representatives at all finite primes by [`Joint.Sums.frobenius`][L25450-L25452]. The joint `Chebotarev` clause applies to this choice, independently of the `Untwisted` implication. Use [`Distribution.primes`][L25417-L25425] with the representation $V$ of the image closure. The sum it supplies has rank $r$ and parameter $V\circ\phi$, so it equals $Y$ by uniqueness. The [fixed dimension][L19700] in that clause gives

$$
 \operatorname{mult}_0(\operatorname{poles}Y)=\dim V^G .
$$

One can also see this count directly. The trivial Hecke character maps to the trivial homomorphism by multiplicativity in [`Param.Characters`][L23109-L23113]. Its [cusp space][L1634] and that of `normPower` at exponent zero are both the line of constant functions. Hence its multiplicity in $Y$ is the dimension of the trivial summand of $V$, by the two bijections and density.

Thus even an added irreducible needs no separate normalization argument to control poles. The accompanying [`PrimeSum`][L19933-L19934] is an asymptotic with no stated uniformity in the representation. Section 5 derives the required uniform estimate.

### 4.3. The finite places, including the precise good set

For each finite $v$ start with the prolongation $\mathfrak P$ in [`ptV`][L1513-L1524]. By [`LocalMaps`][L23078-L23080] choose $p,x$ with $\mathscr D.\mathrm{prime}(p,x)=\mathfrak P$. The contraction of $\mathfrak P$ defines $v$, so `ptP` and `ptV` agree after transport of the underlying place. This identifies the point used in `IsParameter.finite` with the one used in `IsConductor`. Use the **same** homomorphism

$$
 l_v:W_{F_v}\times\mathrm{SU}(2)\longrightarrow\mathcal L_F
$$

for all coordinates, writing the local Weil group in the supplied prolongation model. The second group is the usual [special unitary group][L9797]. The map's Galois projection is the Weil element, and its restriction to inertia times $\mathrm{SU}(2)$ is continuous. These are the finite-place continuity properties used here.

By `Components.parameters` and [`ParOps`][L2535-L2541], sphericality is equivalent to [`Unr`][L348-L351] for each cuspidal, hence for a sum by the multiset and `SphI` definitions. In the [finite multiset][L9917] each summand of the bounded local model has the form $\tau\otimes\operatorname{Sym}^j$ with $\tau$ irreducible on the Weil group. The [block condition][L1467-L1470] requires $j=0$ and [Weil character one on inertia][L1189]. The [character][L1144] at the identity is the dimension, so this condition forces dimension one and trivial inertia.

Conversely, if inertia and $\mathrm{SU}(2)$ act trivially, then all $j=0$ and the irreducible Weil factors are characters of the cyclic quotient. Hence at every common good prime $\phi l_v$ kills both groups. Consequently any finite-dimensional continuous unitary representation of $G$ is unramified there after pullback, by the converse applied to its own local blocks. This proves the needed all-place assertion even for an enlargement chosen after observing the mask.

In the [degree convention][L1121-L1133], [`Phi` has degree $-1$][L2349-L2355] and is inverse to [arithmetic Frobenius][L1018-L1019]. Here the residue norm is $q_v$ and `Weil.mem` and `Weil.uniq` give [`Deg`][L9801-L9802] at $-1$, so $(\Phi x)^{q_v}=x$ on the residue field by cancellation of Frobenius powers. Thus $l_v(\Phi,1)$ satisfies the place, field and degree conditions of [`Weil`][L9850-L9851] and is a representative as in [`Joint.IsFrobenius`][L25400-L25402]. Put $g_v=\phi(l_v(\Phi,1))$.

[`Joint.Sums.satake`][L25450-L25452] identifies the [eigenvalue multiset][L19678] at **every** spherical place, in the [`HeckeM`][L4339-L4343] and [`satI`][L6036-L6040] normalization. No power $q_v^{(d_i-1)/2}$ is applied. The same identification on every irreducible pullback makes all irreducible character values independent of the permitted representative. They determine a conjugacy class by Peter–Weyl and averaging over conjugation. For the central Frobenius test alone, Galois conjugacy suffices. All comparisons are in the fixed datum.

The [inverse local factor][L1234-L1241] uses the determinant on $(\ker N)^{I_v}$, with geometric Frobenius. This subspace is stable since Frobenius normalizes inertia and [conjugates $N$ to $q_v^{-1}N$][L1191-L1196]. By [`IsWeilDeligneOf` and `WeilDeligneForm`][L23206-L23216], the inertia action agrees with the bounded model since the diagonal norm factor is trivial there. The nilpotent is the derived raising operator on the symmetric power. In the [polynomial coordinates][L2622-L2627] it kills constants and sends $X^a$ to $aX^{a-1}$ for $a\ge1$. At degree $-1$ the norm matrix is $\operatorname{diag}(q_v^{-1/2},q_v^{1/2})$ by [`nrm`][L1133]. Its action on the constant polynomial in $\operatorname{Sym}^j$ is multiplication by $q_v^{-j/2}$.

An irreducible $\tau$ with nonzero inertia invariants is entirely inertia-fixed by normality, hence a character of the cyclic quotient. The Weil factor is unitarizable as a subrepresentation of the bounded model restricted to the Weil group. Thus a contributing block has reciprocal root $\alpha q_v^{-j/2}$, $|\alpha|=1$, in agreement with [`Linv`][L1467-L1470] and [`localLFactorInv`][L9948]. A block with no inertia invariants contributes the factor one. In rank $r$ there are at most $r$ reciprocal roots, all of modulus at most one. At a common good prime all blocks have $j=0$ and their roots sum to $\operatorname{tr}V(g_v)$.

Intertwiners for the bounded models respect the complexified Lie algebra action of $\mathrm{SU}(2)$, hence both the raising operator and the exponential of the diagonal generator. Indeed the raising and traceless diagonal matrices belong to $\mathfrak{sl}_2(\mathbb C)=\mathfrak{su}(2)_{\mathbb C}$. In the given polynomial models one may differentiate an intertwining identity on $\mathrm{SU}(2)$ and extend it complex linearly. The norm matrix is the exponential of a multiple of the traceless diagonal matrix. The Weil action at $(w,1)$ is intertwined separately. Thus these constructions commute with change of decomposition, including on repeated blocks.

Derivation gives $N_{U\otimes V}=N_U\otimes1+1\otimes N_V$ and $N_{V^\vee}=-N_V^{\mathsf T}$. These agree with the [tensor][L2431-L2435] and [dual][L22756-L22759] conventions of `Words.Parameters`.

More precisely, `WeilDeligneForm` gives existence with some block description. The intertwining argument identifies it with the blocks of `IsParameter.finite` and gives compatibility with direct sums, tensors and duals. The equivalence in `WeilDeligneForm` gives Frobenius semisimplicity and the specified parameter multiset. The [isomorphism criterion][L2418-L2425] identifies them up to isomorphism, and the rank clause of `Bijection` supplies the exact rank in `IsConductor`. Its universal quantifier over realizations with the specified multiset gives both the conductor and the Euler factors for these models.

### 4.4. Infinity and common twisting

By the [continuous homomorphism from $\mathbb C^\times$][L9822-L9829], [archimedean restrictions][L23048-L23051] in `IsParameter`, [`chC`][L796], `Embeddings` and `TemperedInf`, the characters on $\mathbb C^\times$ have exactly the form in (1). The conjugate complex embedding replaces $m$ by $-m$ with $t$ unchanged. At a real place a one-dimensional character has $m=0$ and separate parity. An [induced two-dimensional block][L825-L828] has weights $m,-m$ at the same $t$. In particular there are exactly $r$ entries at every embedding for a rank-$r$ model. Each such $\mathbb C^\times$ image lies in $G^\circ$ by connectedness and continuity.

For a list obtained from normalized data by a common norm twist of exponent $it$, remove this twist before forming $G$. By the [norm-twist identity][L21816-L21820] the multiplier on forms is $|\det|_{\mathbb A_F}^{it}$. It preserves [finiteness under the maximal compact][L855-L859] and transports under the field identification, since the adelic norm does. On [diagonal scaling][L634-L643] by $e^u$ it contributes $e^{it d_i f u}$ in degree $d_i$, so the normalizing twist, when common, is unique.

At every finite $v$ the [local twisting and uniqueness clauses][L2464-L2467] identify the local component up to isomorphism with the [twist][L498-L523] by $\nu(g)=|\det g|_v^{it}$. This is trivial on the maximal compact, so the good set is unchanged.

Multiplication $(T_\nu\psi)(g)=\nu(g)\psi(g)$ takes the [inducing space][L218-L221] of [`HeckeM`][L4339-L4343] with exponents $z_a$ onto that with exponents $z_a+it$, by the triangular determinant formula. It preserves smoothness since $\nu$ is locally constant, and for [right translation][L127] it satisfies $R_h T_\nu=\nu(h)T_\nu R_h$. In fact, for a right-stable subspace and quotient map $A\to\pi_v$ via $T$, use the subspace $T_\nu A$ and quotient map $T T_\nu^{-1}$. This gives the twisted action since $\nu(h)$ is scalar. By [`Components.satake`][L22771-L22772] the new eigenvalues are $q_v^{-(z_a+it)}$ with [the same residue norm][L182]. Every good row acquires just the common phase $q_v^{-it}$ and all energies are preserved. The cofinite equality in `Joint.Twists` alone would not justify this on a given window.

For the parameter comparison let $\nu_t$ be the rank-one parameter of the unitary [norm power][L21805-L21810], using `NormPowers` at $\tau=-t$. By `Param.Characters` it comes from a unitary Hecke character. The sum bijection identifies that character's cusp with the norm power. The generators of its [rank-one space][L1634] and of the line in `NormPowers` both take value one at the identity, hence agree. By surjectivity of the rank-one determinant the character is the $it$ power of the [idelic norm][L587]. Thus `Components.twist` and `NormPowers` give the same [twist on sums][L6032].

Apply the sum bijection to the product of $\nu_t$ with each parameter. The twist equivalence in [`Param.Characters`][L23109-L23113] identifies its isobaric object with the twisted one. In each pair consisting of one factor and a dual factor the two scalar twists cancel already on $\mathcal L_F$, hence on every local restriction. At infinity the character is $|y|^{it}$ at real places and $|y|^{2it}$ at complex places. By `Components.infinite`, [`LocInf`][L2473-L2485] and the [real tensor rule][L388-L392], this shifts each $t'$ in (1) to $t'+t$, with $m$ unchanged. This gives the same cancellation in the pair heights. The exclusion set is unchanged for this unramified twist when the additional exclusions are kept fixed.

## 5. Uniform transfer from conductors to moments

### 5.1. Positive conductor terms

At a finite place, for all the original coordinates and the finitely many other representations under consideration take a common finite Galois level over $F$ through whose inertia quotient their inertia actions factor. One may take a compositum of the levels in [`IsLevel` and `IsArtinExponent`][L19613-L19617] and include any finite quotient field being used. Here [`Lev`][L7143] requires finite degree over $\mathbb Q$ and [`GalOver`][L1016], which for these fields says that the level contains $F$ and is Galois over $F$. Passing to the compositum preserves the kernel condition in `IsLevel`. The exponent identity holds at **every** such level.

The inertia quotient of [`artin`][L7133-L7143] identifies with inertia at the restricted prime of that level by restriction of absolute inertia. Indeed the reduction map on the absolute decomposition group over the level surjects onto the absolute Galois group of its residue field. A lift of a finite inertia element to the absolute decomposition group can therefore be adjusted over the level to have trivial residue action. The kernel on absolute inertia is exactly its intersection with the subgroup fixing the level.

The joint inertia image itself is finite. Indeed a continuous homomorphism from a profinite group to a Lie group kills an open subgroup by the no-small-subgroups theorem. No continuity in the full profinite topology on the Weil group is needed.

Write $I_0,I_1,\ldots$ for the **lower** ramification groups at this level, with $I_0$ inertia. The [`InRam`, `iOf` and `artin` formulas][L7133-L7143] use the congruence on integers modulo the $(i+1)$-st power of the prime, equivalently the local condition by density. Each nonidentity inertia element is counted once per group containing it. The congruence and the trace are constant on each inertia quotient class. For the identity class the character difference is zero, regardless of the convention for counting an infinite set in `iOf`. For each other class the count is finite since some integer is moved. Summing $r-\chi_V(x)$ over $I_i$ gives $|I_i|(r-\dim V^{I_i})$ by averaging. The correction $\dim V^{I_0}-\dim(\ker N_V)^{I_0}$ therefore gives

$$
 a_v(V)= r-\dim(\ker N_V)^{I_0}
 +\sum_{i\ge1}\frac{|I_i|}{|I_0|}\big(r-\dim V^{I_i}\big),
 \qquad \log N\mathfrak f(V)=\sum_v a_v(V)\log q_v .
 \tag{15}
$$

The first codimension is measured from the **full dimension**. In fact the $i=0$ term before the monodromy correction is $r-\dim V^{I_0}$, and the two occurrences of $\dim V^{I_0}$ cancel. For instance a single length-two block with unramified Weil character has exponent one. Use the weights of the common level even if a fixed dimension can be computed in a smaller image. All the terms are nonnegative. The exponents have finite support by `IsConductor`. Vanishing means exactly trivial inertia and zero monodromy by the first term, equivalently sphericality by §4.3. Since the exponents are integers, each ramified prime contributes at least $\log q_v$ in some original conductor. This proves the global ramification bound for $b_X$.

For each condition in (15), tensoring the two subspaces satisfying it gives a subspace satisfying it for the product, by the formula for $N_{U\otimes V}$. Relative codimensions $x,y$ thus give product codimension at most $1-(1-x)(1-y)\le x+y$ in relative units. Averaging identifies the invariants of the dual with the dual of the invariants. Since $N$ commutes with inertia, the dual nilpotent there is the negative transpose of the restriction of $N$, with the same rank. Thus duality preserves all these dimensions. The exponents are additive under direct sum since both the invariant spaces and the kernel on them split. At infinity the two weights add under tensor and negate under dual, and

$$
 2+|m+n|+|t+u|\le(2+|m|+|t|)(2+|n|+|u|).
$$

There are $rf$ summands at infinity, so in particular $h(V)\ge f+\log\Delta_F+f\log2$. Summing the tensor inequality over pairs of weights at each embedding and dividing by rank as in (1) gives, together with the finite-place estimates,

$$
 h(V^\vee)=h(V),\qquad h(U\otimes V)\le h(U)+h(V),\qquad h_{ij}=h_{ji}.
 \tag{16}
$$

In particular $(\dim V)h(V)$ is additive under direct sum. There is no corresponding assertion that a single constituent has height at most the normalized height of its parent. The comparison for missing columns in §6.1 uses additional structure.

### 5.2. Completion and a uniform zero bound

For $V$ as above let $m_0=\dim V^G$, $\mathcal C=\Delta_F^r N\mathfrak f(V)$ and $L(s,V)$ be the product of finite Euler factors on $\Re s>1$. It converges absolutely and is nonzero there by §4.3 and $\sum_{v\mid p}\log q_v\le f\log p$. Apply `GrandRiemannIsobaric` to $Y$ at shift zero. By §4.2 the multiset of pole heights consists of $m_0$ copies of zero, including the empty case. Write $G_\infty^{-1}$ for `inverseArchimedeanLFactor`. Here $m_0\le r$. The [product identity][L22042-L22060] gives an entire $\Xi$ of [order at most one][L21843] with

$$
 L(s,V)=\frac{\Xi(s)G_\infty^{-1}(s)}{[s(s-1)]^{m_0}}
 \qquad(\Re s>1).
$$

The inverse factor is nonzero there, so the pole-cleared completion on this half-plane is

$$
 \Xi(s)=[s(s-1)]^{m_0}\prod_{\nu=1}^{rf}\Gamma_{\mathbb R}(s+\mu_\nu)L(s,V).
$$

Put $\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)$ and split $\Gamma_{\mathbb C}(s)=2(2\pi)^{-s}\Gamma(s)=\Gamma_{\mathbb R}(s)\Gamma_{\mathbb R}(s+1)$ by duplication. The [parameter product][L344], [real factors][L398-L400] in the [real local model][L1499-L1511] and [shifts and inverse archimedean factor][L9935-L9944] give shifts $|m|/2+it$ and its translate by one for each complex character or real induced pair. A real one-dimensional factor has shift $it$ plus parity zero or one. This gives $r$ real factors per real place and $2r$ per complex place. Hence $\Re\mu_\nu\ge0$ and

$$
 rf+\log\mathcal C+\sum_\nu\log(2+|\mu_\nu|)\asymp r h(V)
 \tag{17}
$$

with absolute constants. Indeed for each shift of a block, $2+|\mu_\nu|\le 3+|m|+|t|$ while $|t|\le|\mu_\nu|$ and $|m|\le 2|\mu_\nu|$. The logarithms are bounded below by $\log 2$, and the counts agree with (1) block by block. In particular real parity costs at most an absolute constant per factor. The equality $\log\mathcal C=r\log\Delta_F+\log N\mathfrak f(V)$ is exactly the conductor normalization of `IsConductor`.

Let $\Xi^\vee$ be the second entire function in `Riemann.equation`. Its polar multiset is the negative of the first, hence unchanged. By `Riemann.dual`, [`dualP`][L335] and [`Parameters.inverse`][L22753], the [finite dual][L1462-L1470] replaces the bounded Weil character by $w\mapsto\chi_\tau(w^{-1})$ and keeps $j$. The inertia test is unchanged and the separate real exponents in the finite parameter multisets are zero. Hence a reciprocal root $\alpha q_v^{-j/2}$ becomes $\bar\alpha q_v^{-j/2}$ even at ramified places. The [real dual][L394-L400] preserves parity or the positive weight and negates $t$. The complex dual negates $m$ and $t$. Thus the shifts are conjugated.

The two product identities on $\Re s>1$ give $\Xi^\vee(s)=\overline{\Xi(\bar s)}$, hence this holds everywhere by continuation. With $\mathcal C\ge1$, the factor $\eta_V\mathcal C^{1/2-s}$ in `Riemann.conductor` now gives

$$
 Z(s)=\mathcal C^{s/2}\Xi(s),\qquad
 Z(s)=\eta_V\,\overline{Z(1-\bar s)},\qquad |\eta_\infty|=1 .
$$

Multiplication by this exponential preserves order at most one and all zeros, which the hypothesis places on $\Re s=1/2$. In particular $\Xi$ is nonzero at $0$ and $1$. The completed product before pole clearing therefore has poles there of exactly order $m_0$ if $m_0>0$. We need no uniform bound on the constants in the order estimate or uniform separation of noncentral zeros from the center.

Write $Z(1/2+z)=z^k H_1(z)$ with $H_1(0)\ne0$. Then $H_1(z)=(-1)^k\eta_V\overline{H_1(-\bar z)}$, so $B_1=H_1'(0)/H_1(0)$ is purely imaginary. The function is not identically zero by the right half-plane product. The order bound, applied for each fixed function, gives a Hadamard product with prefactor $\exp(A_1+B_1z)$ after removal of the central zero. Using genus-one factors $(1-z/(i\gamma))\exp(z/(i\gamma))$ is valid since $\sum_{\gamma\ne0}|\gamma|^{-2}<\infty$. Away from the zeros this gives the locally normally convergent expansion of $Z'/Z$ at $1/2+z$

$$
 \frac{k}{z}+B_1+
 \sum_{\gamma\ne0}\left(\frac1{z-i\gamma}+\frac1{i\gamma}\right),
$$

with zeros $1/2+i\gamma$ counted with multiplicity. Each canonical factor has derivative zero at the origin, accounting for the constant $B_1$. At $z=3/2$ the constant and the regularizing terms are purely imaginary. Taking real parts of the paired series gives

$$
 \Re\!\left(\frac{Z'(2)}{Z(2)}\right)=
 \sum_\gamma\frac{3/2}{(3/2)^2+\gamma^2}.
$$

This includes the central multiplicity and uses no symmetry of the ordinates. At $2$ the Euler logarithmic derivative is bounded in modulus by

$$
 r\sum_p\sum_{v\mid p}\frac{\log q_v}{q_v^2-1}
 \le rf\sum_p\frac{\log p}{p^2-1}\ll rf .
$$

The other terms are $O(rh(V))$ by $m_0\le r$, (17) and Stirling's bound for the gamma logarithmic derivative. The summand in the zero identity lies between $\tfrac23(1+\gamma^2)^{-1}$ and $\tfrac32(1+\gamma^2)^{-1}$. Thus

$$
 \sum_\gamma(1+\gamma^2)^{-1}\ll r h(V) . \tag{18}
$$

The implied constant here is absolute. The order hypothesis justified the product, while the real part at $2$ has removed the undetermined exponential constant. Even the number of zeros with $|\gamma|\le1$, with multiplicity, is now $O(rh(V))$.

### 5.3. A smooth first-prime estimate

Let $W(s)=\int_0^\infty w(u)u^{s-1}\,du$ and

$$
 \mathcal I(F_1)=\frac1{2\pi i}\int_{(2)} F_1(s)X^sW(s)\,ds .
$$

Here $W(1)=1$. Integration by parts in $\log u$ gives $|W(\sigma+iy)|\ll_{w,N}(1+|y|)^{-N}$ for $1/2\le\sigma\le2$ and every integer $N\ge0$. On the integration line $\Re s=2$, Mellin inversion gives $\mathcal I(1)=w(1/X)=0$ and $\mathcal I((s-a)^{-1})=X^aW(a)$ for $\Re a<2$. For the second formula insert $\int_1^\infty y^{a-s}dy/y$, interchange absolutely, and use $\int_1^\infty y^a w(y/X)dy/y=X^aW(a)$ by the support condition. Apply this to

$$
 -\frac{L'}{L}(s,V)=-\frac{Z'}{Z}(s)+\tfrac12\log\mathcal C+
 m_0\left(\frac1s+\frac1{s-1}\right)
 +\sum_\nu\frac{\Gamma_{\mathbb R}'(s+\mu_\nu)}{\Gamma_{\mathbb R}(s+\mu_\nu)} .
$$

The constant conductor term integrates to zero. The polar polynomial contributes $m_0(X+W(0))$, and the negative completed logarithmic derivative contributes $-\sum_\gamma X^{1/2+i\gamma}W(1/2+i\gamma)$. To justify that zero contribution, keep each canonical logarithmic derivative paired with its own regularizing constant until after integration. With $z=3/2+iy$ each pair for $|\gamma|\ge1$ is

$$
 \frac{z}{(i\gamma)(z-i\gamma)}
 \ll \frac{(1+|y|)^2}{1+\gamma^2}
$$

since $|z-i\gamma|\ge3/2$ and $|\gamma|\le |y|+|z-i\gamma|$. Thus (18) and rapid decay justify the interchange for this tail. The remaining noncentral terms are finite in number for each function. We do not estimate their $1/\gamma$ terms separately in absolute value. All regularizing constants, including $B_1$, integrate to zero, and $k/z$ accounts for the central zeros. Estimating only after integration, we obtain

$$
 \sum_\gamma \big|X^{1/2+i\gamma}W(1/2+i\gamma)\big|
 \ll_w \sqrt X\sum_\gamma (1+\gamma^2)^{-1}
 \ll_w \sqrt X\,r h(V).
$$

Move only the gamma integrals to $\Re s=1/2$. Throughout the strip $\Re(s+\mu_\nu)\ge1/2$, so there are no poles and Stirling's bound for each logarithmic derivative is $O(1+\log(2+|\mu_\nu|)+\log(2+|\Im s|))$. This and the decay of $W$ also make the horizontal integrals tend to zero for each fixed $X,V$. No integral of the completed logarithmic derivative is moved across a zero. On the new line summation and integration give $O_w(\sqrt X\,r h(V))$ by (17), absorbing also $m_0W(0)$.

On $\Re s=2$ the Euler expansion interchanges absolutely with the integral by the estimate at $2$ in §5.2. Thus, with $\alpha$ now ranging over the actual reciprocal roots at $v$ with multiplicity and with $j$ now the prime-power exponent,

$$
 \sum_v\sum_{j\ge1}(\log q_v)w(q_v^j/X)\sum_\alpha\alpha^j
 =m_0 X+O_w(\sqrt X\,r h(V)).
$$

Rational Chebyshev and $\sum_{v\mid p}\log q_v\le f\log p$ give $\sum_{q_v\le y}\log q_v\ll fy$. Since $|\alpha|\le1$, the squares cost $O_w(rf\sqrt X)$. There are at most $\log_2(2X)$ possible exponents $j\ge3$, each with $q_v\le(2X)^{1/3}$. They cost $O_w(rf X^{1/3}\log(2X))=O_w(rf\sqrt X)$ together because $X^{-1/6}\log(2X)$ is bounded on $[2,\infty)$. These bounds cover ramified primes too. Now remove omitted first powers at cost at most $\|w\|_\infty r b_X$, charging each omitted prime just once. Every remaining first power of positive weight gives $\operatorname{tr}V(g_v)$ by §4.3. Dividing by $X$ proves

$$
 \left|\sum_{v\in\mathcal P}p_v\operatorname{tr}V(g_v)-\dim V^G\right|
 \ll_w r\left(\frac{h(V)}{\sqrt X}+\frac{b_X}{X}\right).
 \tag{19}
$$

The implied constant in (19) is independent of $F$, the datum, $V$, the list, the exclusions and $X\ge2$. For a given $w$ fix one such constant $C_0=C_0(w)\ge1$, enlarged if necessary to cover the sup norm of $w$. The proof uses only absolute constants, the fixed support interval and finitely many bounds on $w$ and its derivatives. There is no threshold depending on $V$ and (H) has not been used. In particular (19) applies to every completion inside the same joint image, including one selected from the data.

### 5.4. Pair and fourth moments

Let $d=(d_i)$, $x=(|a_i|)$ for a unit vector, and $b_1=d^{\mathsf T}x\le\sqrt D$. Write $h(\mathbf1)=f+\log\Delta_F+f\log2$. Each $h_{ij}\ge h(\mathbf1)$, so testing on $d/\sqrt D$ gives $T\ge D h(\mathbf1)$. Entrywise comparison with $Ldd^{\mathsf T}$ gives $T\le LD$ if $h_{ij}\le L$. In particular (19) for the trivial representation gives $|p(\mathcal P)-1|\le C_0\epsilon/D$.

Use (19) first on $\rho_i\otimes\rho_j^\vee$ and then on $\rho_i\otimes\rho_j^\vee\otimes\rho_k\otimes\rho_l^\vee$. The fixed dimensions are precisely the Haar integrals of the respective characters by averaging to the fixed-space projector. The pair integral is $\delta_{ij}$ by character orthogonality. In the fourth moment the rank is $d_i d_j d_k d_l$ and (16) bounds the height by $h_{ij}+h_{kl}$. Multiplying by $x_i x_j x_k x_l$ and summing gives two equal height contributions. Thus the absolute sums of the second- and fourth-moment errors including coefficients are bounded, by $C_0$ times

$$
 \frac{x^{\mathsf T}L_Sx}{\sqrt X}+b_1^2 b_X/X,\qquad
 \frac{2b_1^2 x^{\mathsf T}L_Sx}{\sqrt X}+b_1^4 b_X/X
$$

respectively, including repeated indices. The errors are at most $C_0\epsilon$ and $2C_0 D\epsilon$ since $x^{\mathsf T}L_Sx\le T$ and $b_1^2\le D$. In particular the exclusions cost at most $C_0 D^2 b_X/X$ in the fourth moment. After dividing by $D$ to compare with $e_0$ in (12), the cost is at most $C_0 D b_X/X$. The second moment extends by homogeneity to an error $O_w(\epsilon)\|b\|^2$ on $S$. To use Theorem 4 we still need the same estimate on each enlargement.

## 6. Completing the list and identifying the induction

### 6.1. A termwise comparison of pair heights

Fix a retained pair. All pair heights below use the original local maps. We claim that for all $\beta\in B$ and every $j\in S'=S\cup B$,

$$
 h_{\beta j}\le\frac{c}{J}\sum_{i\in I}d_i^2 h_{ij},\qquad
 c=\frac{2J}{2J-M}\le\frac94 .
 \tag{20}
$$

At each embedding the image of $\mathbb C^\times$ lies in $G^\circ\subseteq H$. Thus all members of $B$ restrict to copies of the same character. Their normalized archimedean contributions after tensoring with $\rho_j^\vee$ agree. Real parities need not agree. Likewise the image of each local $\mathrm{SU}(2)$ lies in $H$. The character $\lambda$ is trivial on that image since $\mathrm{SU}(2)$ has no nontrivial continuous characters. The raising operator therefore acts by zero. Hence $N_\beta=0$ for every $\beta\in B$, including at primes where the first factor has nontrivial inertia.

For each term of (15) at a common level let $P_0$ be the image of the corresponding ramification group in $G$. This map is defined on the level's inertia group since the level works for every original coordinate and these jointly embed $G$. On absolute inertia the bounded model and the Weil–Deligne model coincide. For averaging one may use the image $P_0$, while the weights in (15) remain those of the level. Denote the codimension divided by $d_\beta d_j$ for $\rho_\beta\otimes\rho_j^\vee$ by $c_\beta$, imposing the monodromy kernel also in the inertia term.

If $P_0\subseteq H$, the first factor is scalar there and has zero monodromy. For the first term of (15) the tensor nilpotent is $1\otimes N_{j^\vee}$, even for $j\notin B$. The conditions then involve only $\lambda|_{P_0}$ and the second factor, repeated $d_\beta$ times. Thus the $c_\beta$ are identical. Otherwise the invariant proportion of $\mathcal R\otimes\rho_j^\vee$ is at most

$$
 \frac1{|P_0|}\sum_{x\in P_0}
 \frac{|\chi_{\mathcal R}(x)|}{M}\frac{|\chi_j(x)|}{d_j}
 \le\frac{|P_0\cap H|}{|P_0|}\le\frac12
$$

by (8). Imposing the kernel can only reduce this proportion. For the corresponding direct sum the mean relative codimension is $\sum_B d_\beta^2 c_\beta/M$, since $\mathcal R$ has multiplicities $d_\beta$. Discarding the missing members loses at most $M-J$ from the unnormalized sum since $0\le c_\beta\le1$. Thus

$$
 \frac1J\sum_{i\in I}d_i^2 c_i
 \ge\frac{M/2-(M-J)}J=1-\frac{M}{2J}\ge\frac49 .
$$

The reciprocal of $1-M/(2J)$ is $c$. Thus in both cases each $c_\beta$ is at most $c$ times the observed mean, also when that mean is zero. Summing with the nonnegative weights in (15) and $\log q_v$, then adding the archimedean and constant terms, proves (20). In particular the second index may itself be missing.

Define a matrix $P_c$ from $S$ to $S'$ with identity rows on $S$ and row $(c d_\beta d_i\mathbf1_I(i)/J)_{i\in S}$ on each new $\beta$. Apply (20) once for each new index, using dual symmetry for the second. For instance when both indices are new, (20) first gives a sum of $h_{i\gamma}$ and then bounds $h_{\gamma i}=h_{i\gamma}$. This yields

$$
 (L_{S'})_{\beta\gamma}
 \le \frac{c^2d_\beta d_\gamma}{J^2}
 \sum_{i,k\in I}d_i^2d_k^2 h_{ik}.
$$

In all cases

$$
 0\le L_{S'}\le P_c L_S P_c^{\mathsf T}
 \quad\text{entrywise}.
$$

Testing bilinear forms on absolute values bounds the operator norm under this domination. No positive semidefiniteness of $L_S$ is required. The new row block has rank at most one and squared norm $c^2(M-J)/J$. Since the old rows are the identity, $\|P_c\|^2=1+c^2(M-J)/J$. Using $c\le9/4$ and $(M-J)/J\le1/9$ gives $1+c^2(M-J)/J\le1+9/16$. Consequently

$$
 T'\le\left(1+c^2\frac{M-J}{J}\right)T\le\frac{25}{16}T,\qquad
 D'=D+M-J\le\frac{10}{9}D.
$$

Every prime good for the original list remains good by §4.3, and the enlarged list still contains every old entry. With the same additional exclusions both the prime set and $b_X$ are therefore unchanged. All tests use representations of the original $G$, so the pole computation of §4.2 applies without a new normalization condition on the added columns. Writing $\epsilon'=T'/\sqrt X+D'b_X/X$ for these tests gives $\epsilon'\le25\epsilon/16$. Apply §5.4 on each enlargement for the second moment, with homogeneity including $b=0$.

Since $25/16<2$, the choice $A_w=2C_0$ covers the enlarged Gram errors, the original fourth moment and (19) simultaneously. With $e_0=A_w\epsilon$ and $c_w=10^{-8}/A_w$, (H) gives $h_0=e_0+\sigma\le10^{-8}$. Theorem 4 now gives (4c), (5), the rank and uniqueness conclusions and (12a) for primes. We prove (4a)–(4b) in §6.4.

If $h_{ij}\le L$ on $S$ and $X\ge C_w(D^2L^2+Db_X)$, the two contributions to $\epsilon$ are at most $C_w^{-1/2}$ and $C_w^{-1}$ respectively, by $T\le DL$. For $C_w\ge16/c_w^2$ their sum is at most $c_w/2$. Together with $\sigma\le c_w/2$ this gives the stated sufficient size.

### 6.2. From the component quotient to a Hecke character

Apply `Name.OverField` to the unitary block sum of the original parameters. The block diagonal embedding of the product is faithful and a homeomorphism onto its image by compactness, so this image closure identifies with $G$. This is a single continuous unitary representation of rank $\sum_i d_i$. The existence of the field and quotient in [`Name.OverField`][L25541-L25545] precedes the conditions on any auxiliary Galois representation. By [`IsComponents`][L25502] and `IsField` there is a finite Galois extension $K_0/F$ and a surjection

$$
 q_0:G\longrightarrow\operatorname{Gal}(K_0/F),\qquad
 \ker q_0=G^\circ,\qquad q_0(\phi(z))=\mathscr D.\mathrm{gal}(z)|_{K_0}.
$$

The kernel is open by the compact Lie group property, so $q_0$ is continuous. Put $K=K_0^{q_0(H)}$. By Galois correspondence, $K/F$ is Galois with group $G/H$ and

$$
 \phi^{-1}(H)=\{z\in\mathcal L_F:\mathscr D.\mathrm{gal}(z)|_K=1\}
 =\mathcal L_K.
$$

For every inertia element $u$ at a common good prime, $l_v(u,1)$ lies in $\ker\phi\subseteq\mathcal L_K$ and projects to $u$. Hence inertia is trivial on $K$ there, independently of the window and exclusions. The image of $g_v$ is geometric Frobenius at the chosen prolongation. Centrality makes the element a singleton conjugacy class, independent of prolongation.

Openness gives density of $\phi(\mathcal L_K)$ in $H$ and a bijection $\mathcal L_F/\mathcal L_K\simeq G/H$. Pull back $\lambda$ to $\mathcal L_K$ and use [`Param.Characters`][L23109-L23113] over $K$ to obtain a unitary Hecke character $\xi$. Each $\sigma\in\operatorname{Gal}(K/F)$ extends to an absolute Galois element over $F$ and lifts by surjectivity to an element of $\mathcal L_F$. Conjugation by this lift fixes the pullback. The lift normalizes $\mathcal L_K$, so this equality also holds for the extensions of the matrices by zero.

By [`Param.Conjugates`][L23100-L23102] the rank-one cusp is invariant. Its space is the [span of the character function][L1634] by the [rank-one construction][L1651]. Under [adelic transport][L721-L727] equality of the lines gives equality of functions since both have value one at the identity. The transport agrees with the field action by weak approximation at infinity and density of the field in its finite adele ring. For the finite part this uses continuity of the ring map in `Along`, first on the ring and then on units. Hence $\xi$ is Galois-invariant.

Restricting $\rho_\beta\circ\phi$ to $\mathcal L_K$ gives $d_\beta$ copies of this character parameter. Inducing the parameter to $\mathcal L_F$ gives $\mathcal R\circ\phi$ by the coset bijection. More explicitly, with representatives $y_a$ indexed by [the embedding cosets][L9974], the $a,b$ block uses the character on $y_a^{-1}zy_b$ if that element is in $\mathcal L_K$, and is zero otherwise. This is the orientation of [`mat`][L23063] and [`Param.Extensions`][L23095-L23098]. The representatives lift elements of the absolute Galois group of $F$, so for $z$ outside $\mathcal L_F$ all these blocks vanish, as required by the zero extension in `mat`.

Apply the equivalences of `Param.Extensions` to the rank-one cusp over $K$ and the sum in (8) over $F$ for induction, and to each singleton over $F$ and the repeated rank-one sum over $K$ for restriction. Uniqueness in the all-place base change and induction predicates gives (6). The sum of the ranks with multiplicity is $M$. No extension of the character parameter to $\mathcal L_F$ enters this construction.

For the local comparison one can use a common prolongation over a place of $K$. The [Weil subgroup relation][L2357-L2365] then restricts the map for $F$ to the one for $K$ by [the same formula][L9846-L9848]. For a change of prolongation by $s$ over $F$, lift $s$ to $y\in\mathcal L_F$ and replace $x$ by $xy^{-1}$ in that formula. This sends $\mathfrak P$ to $s\mathfrak P$ and conjugates the image by $y$ when the Weil element is conjugated by $s$. At infinity an $x$ chosen for an embedding of $K$ also realizes its restriction to $F$.

Finally, for [compatible field identifications][L8932-L8935], `Forms.exist`, `Forms.sums` and `Forms.isobaric` realize the source and target of each transfer as automorphic parameter families with the indicated multiplicities. `Model.Extensions` identifies the two all-place predicates with [restriction and induction of those families][L8840-L8849], including the archimedean places.

By [`Param.Galois`][L23104-L23107] the quotient irreducibles in (10) are [Artin objects][L9989] for the indicated projection. Their common absolute Galois kernel fixes precisely $K$, since the regular representation of the quotient is faithful. The tensor and sum identifications of §4.2 now give the arithmetic majority assertion, including the triple products. An abstract list of dimensions or a numerical least singular value alone does not specify the joint representations.

### 6.3. Discriminant from the original pairs

The finite conductor of $\mathcal D$ is the relative discriminant ideal $\mathfrak d_{K/F}$. Indeed the regular action factors through $\operatorname{Gal}(K/F)$ by §6.2, so $K$ itself is an admissible level for $\mathcal D$, even if other representations in the proof need a larger level. The universal level clause in §5.1 permits this choice. Compute there with inertia order $e_v$ and residue degree $f_v$. The regular representation has $I_i$-codimension $M(1-1/|I_i|)$ and zero monodromy. Formula (15) gives

$$
 a_v(\mathcal D)=\frac{M}{e_v}\sum_{i\ge0}(|I_i|-1).
$$

This equals the discriminant exponent by the local different formula [7] and the $M/(e_v f_v)$ primes of residue degree $f_v$. Apply (10) to $I_0=I$. With $d_I$ the degree vector on $I$, zero elsewhere, expand $d_I^{\mathsf T}L_Sd_I=\sum_{i,j\in I}d_i^2d_j^2h_{ij}$. By (1) this includes $J^2\log\Delta_F$ and the log finite conductor of $V\otimes V^\vee$, since the pair $(i,j)$ occurs there with multiplicity $d_i d_j$. All remaining terms are nonnegative. The finite conductor contributes at least $(2J-M)\log N\mathfrak d_{K/F}$. Since $J^2-M(2J-M)=(M-J)^2\ge0$ and $|\operatorname{disc}K|=\Delta_F^M N\mathfrak d_{K/F}$,

$$
 (2J-M)\log|\operatorname{disc}K|
 \le d_I^{\mathsf T}L_Sd_I\le JT.
$$

Since $J/(2J-M)$ decreases for $J>M/2$ and equals $9/8$ at $J=9M/10$, this proves the last assertion of (7) and finishes Theorem 2. $\square$

### 6.4. The quadratic estimate for the prime minimum

We keep the entrywise information used in §6.1. Throughout this subsection assume (H). For $U\subseteq\mathcal P$ write

$$
 B_U(x,y)=\sum_{v\in U}p_v A_x(g_v)\overline{A_y(g_v)} .
$$

On $S'=S\cup B$ put $N_c(x)=\|P_c^{\mathsf T}|x|\|_2$, taking absolute values coordinatewise. Then

$$
 |B_{\mathcal P}(x,y)-\langle x,y\rangle|
 \le e_0 N_c(x)N_c(y). \tag{21}
$$

Indeed, apply (19) to each ordered pair and use orthogonality for its main term. Since $C_0\le A_w$, the absolute entry errors are bounded by $A_w$ times the left-hand side of

$$
 \frac{L_{S'}}{\sqrt X}+\frac{b_X}{X}d'd'^{\mathsf T}
 \ \le\ P_c\left(\frac{L_S}{\sqrt X}+\frac{b_X}{X}dd^{\mathsf T}\right)P_c^{\mathsf T}
 \quad\text{entrywise},
$$

where $d'$ is the enlarged degree vector. This works for arbitrary complex vectors, including vectors on disjoint supports. In fact $d'\le P_c d$ since on each new row $(P_c d)_\beta=c d_\beta$. The middle matrix on the right has norm at most $T/\sqrt X+Db_X/X=\epsilon$. Testing the entrywise majorant against $|x|,|y|$ and using Cauchy–Schwarz after applying $P_c^{\mathsf T}$ proves (21).

Suppose $Q_*\le10^{-3}$. Take its unique triple and put

$$
 r=P_{B\setminus S}e,\qquad a_e=\frac{e-r}{\sqrt{1-m}},\qquad
 U=E\setminus C_{\mathcal P},\quad \eta=Mp(U),\quad v_0=\frac{D-J}{M}.
$$

We have $Q_*=m+t$ and $s=m$ at $a_e$. Put $z=D/M$ and $d_*=e_0+\sigma+Q_*$. By (14) and its proof,

$$
 0.999\le 1-m\le z\le1+2d_*,\quad
 z\eta\le d_*,\quad v_0\le3d_*,\quad d_*\le0.00100001.
$$

In particular $\eta\le d_*/0.999$. The factor $z$ in the deletion budget is necessary since (14) bounds $Dp(U)$ and $\eta=Mp(U)$. The essential gain is that $\|r\|^2=m$ but

$$
 N_c(r)=\frac{c(M-J)}{\sqrt{MJ}}=cm\sqrt{M/J}\le \tfrac52 m.
$$

Indeed $P_c^{\mathsf T}|r|$ has entries $c(M-J)d_i/(J\sqrt M)$ on $I$ and zero elsewhere. For $y$ on $S$, $N_c(y)=\|y\|$. In particular

$$
 |B_{\mathcal P}(r,r)-m|\le\tfrac{25}4 e_0 m^2,
 \qquad |B_{\mathcal P}(r,y)|\le\tfrac52 e_0 m\|y\| . \tag{22}
$$

The second estimate uses disjoint coefficient supports. Thus the first test gains a factor $m$ for each occurrence of $r$, and the second gains one such factor. The Gram bound (12) by itself would give an error of size $e_0m$ in the first estimate.

**The projected line.** Everywhere $|A_r|\le\sum_{\beta\in B\setminus S}d_\beta^2/\sqrt M=m\sqrt M$ by the degree bound, and on $C$ we have $A_r=m A_e$ by (9). Thus $|B_{C_{\mathcal P}}(r,r)-m^2|\le e_0m^2$ by (12) on $e$ and $0\le B_U(r,r)\le\eta m^2$. The projected vector evaluates to $\sqrt{1-m}\,A_e$ on $C$ and to $-A_r/\sqrt{1-m}$ off $C$. Its Rayleigh quotient is therefore

$$
 \begin{aligned}
 \rho:=R(a_e,E)
 &=(1-m)t+
 \frac{B_{\mathcal P}(r,r)-B_{C_{\mathcal P}}(r,r)-B_U(r,r)}{1-m}\\
 &=m+(1-m)t-\frac{B_U(r,r)}{1-m}+\Delta,\qquad |\Delta|\le8e_0m^2.
 \end{aligned} \tag{23}
$$

Here the numerator of $\Delta$ is $(B_{\mathcal P}(r,r)-m)-(B_{C_{\mathcal P}}(r,r)-m^2)$ and $(25/4+1)/(1-m)<8$. The $m^2$ from the full coset cancels the effect of the normalization on the main term $m$.

**Passage to the least eigenvalue.** Let $L$ be the surviving Gram operator on $S$, so $\langle L x,y\rangle=B_{\mathcal P\setminus E}(x,y)$. Take any unit $y$ on $S$ perpendicular to $a_e$. Then $\langle y,e\rangle=\sqrt{1-m}\langle y,a_e\rangle=0$ and $|A_y|\le\sqrt{D-J}$ on $C$ by (9). Also $|B_{\mathcal P}(e,y)|\le(5/4)e_0$ by (21), since $N_c(e)\le\|P_c\|\le5/4$. Since $A_e$ is supported on $C$ and $A_r=m A_e$ there,

$$
 B_E(r,y)=m\big(B_{\mathcal P}(e,y)-B_{C_{\mathcal P}\setminus E}(e,y)\big)+B_U(r,y).
$$

It follows that

$$
 \begin{aligned}
 \sqrt{1-m}\,\langle L a_e,y\rangle
 &= B_{C_{\mathcal P}\setminus E}(e,y)-B_{\mathcal P}(r,y)+B_E(r,y)\\
 &= (1-m)B_{C_{\mathcal P}\setminus E}(e,y)+m B_{\mathcal P}(e,y)
    -B_{\mathcal P}(r,y)+B_U(r,y).
 \end{aligned}
$$

The first bilinear form in the last line has modulus at most $t\sqrt{v_0}$. The last has modulus at most $\eta m\sqrt{D/M}$, since $|A_y|\le\sqrt D$ everywhere. The residual $(L-\rho)a_e$ lies in $a_e^\perp$, and its inner product against $y$ equals $\langle La_e,y\rangle$. Applying (22) to the $r,y$ term on the full sample and taking the norm on that perpendicular space gives

$$
 \|(L-\rho)a_e\|
 \le \sqrt{1-m}\,t\sqrt{v_0}+
 \frac{m}{\sqrt{1-m}}\left(\tfrac{15}4 e_0+\eta\sqrt z\right)
 \le t\sqrt{v_0}+m(4e_0+2\eta).
$$

Indeed $(15/4)/\sqrt{0.999}<4$ and $\sqrt{z/(1-m)}\le\sqrt{(1+2d_*)/0.999}<2$. The residual is zero if the perpendicular space is zero. By (13) at $a_e$ we have $\ell\le\rho\le3Q_*/2<1/3$. Alternatively, (23) gives $\rho\le Q_*+8e_0m^2\le3Q_*/2$ directly, including at $Q_*=0$. With at least two columns §3.3 puts every other eigenvalue in $[1/3,\infty)$. The polynomial $(u-\ell)(u-1/3)$ therefore vanishes at the least eigenvalue and is nonnegative at all others. Thus $(L-\ell)(L-1/3)$ is positive semidefinite. Evaluating on $a_e$ gives

$$
 0\le \langle (L-\ell)(L-1/3)a_e,a_e\rangle
 =\|(L-\rho)a_e\|^2-(\rho-\ell)(1/3-\rho) .
$$

For one column $\rho=\ell$. Since $1/3-\rho\ge1/3-0.0015>1/4$ and $4e_0+2\eta\le4(e_0+\eta)$, squaring the residual bound using $(a+b)^2\le2a^2+2b^2$ gives in either case

$$
 0\le\rho-\ell\le 8v_0t^2+128(e_0+\eta)^2m^2. \tag{24}
$$

By (H) and $\eta\le d_*/0.999$ we have $128(e_0+\eta)\le128(10^{-8}+0.00100001/0.999)<1/4$. Thus the coefficient of $m^2$ in the possible downward error from (23) and (24) is at most

$$
 8e_0+\frac{\eta}{1-m}+128(e_0+\eta)^2
 \le 8e_0+\frac{10}{9}\eta+\frac14(e_0+\eta)\le9e_0+2\eta .
$$

Since $B_U(r,r)\ge0$ and $\ell\le\rho$, the upward error is at most $8e_0m^2$. We conclude that

$$
 -(9e_0+2\eta)m^2-8v_0t^2
 \le \ell-(m+t-mt)\le 8e_0 m^2 . \tag{25}
$$

Since $9e_0+2\eta\le12d_*$ and $8v_0\le24d_*$, (4b) follows from $m^2+t^2\le Q_*^2$. The balance identity in §1 follows from $4mt=Q_*^2-(m-t)^2$ for positive $Q_*$. Using $mt\le Q_*^2/4$ and $1/4+24(0.00100001)<11/40$ proves the numerical bound, including at zero. For $Q_*>10^{-3}$ we have $|\ell-Q_*|\le1+e_0\le2\cdot10^6 Q_*^2$. The two-sided comparison passed to minima in §3.2 with constant $10^8$. For (4c) at small score, $7(h_0+Q)\le7A_w(\epsilon+\sigma+Q)$, and the large-score estimate in §3.2 is unchanged. Thus $K_w=\max(10^8,7A_w)$ suffices simultaneously in (4a) and (4c). This proves Theorem 1. $\square$

## 7. Consequences and boundary cases

### 7.1. Excluding small singular values

Assume (H) here. If $G$ is connected, only $M=1$ is possible. For $D\ge2$, the bound on $D/M$ preceding (14) rules out $\ell\le10^{-8}$, giving $\ell\gg_w1$. More generally let $\theta$ be the fraction of $D$ contributed by entries with nonzero monodromy at some finite place or two distinct characters on $\mathbb C^\times$ at some embedding. Distinct real parities alone do not meet this test. By §6.1 none of these entries can lie in any $B$. Thus (5) gives

$$
 \theta\ll_w\epsilon+\sigma+\ell(E),
$$

using $\theta\le1$ when $\ell$ is bounded below. More explicitly, when $\ell\le10^{-8}$, (14) gives $\theta\le(D-J)/D\le4(e_0+\sigma+2\ell)$. Thus if $\theta\ge\theta_0>0$ and $e_0+\sigma\le\theta_0/8$, we have $\ell\ge\min(10^{-8},\theta_0/16)$.

If two coefficient vectors fit the same surviving observations with weighted residual norms at most $\eta$ and $\ell>0$, their distance is at most $2\eta/\sqrt\ell$ by the triangle inequality. For simultaneous sublists of a catalogue charge the entire common exclusion set to each $b_X$. Each sublist must meet its own conductor and budget conditions. For two fits with different supports and different masks, use the union of the supports and the union of the masks on the common rows. The comparison applies only when these unions meet the hypotheses.

### 7.2. What the two scores measure

**A complete list.** If $S=B$ then $R(e,E)=t$ exactly by (9). Erasing $C_{\mathcal P}$ kills this line at cost $(1+O_w(\epsilon))/D$. For this erasure the smallest nonnegative mask tolerance is $\max(0,Dp(C_{\mathcal P})-1)\le e_0$. It still has to satisfy (H) for Theorem 1 to apply. Even for partial deletion, $e$ is an eigenvector because every vector perpendicular to it vanishes on $C$ and $A_e$ vanishes off $C$. Under (H), $t<1/3$ therefore implies $\ell=t$ by the gap, also for a single column. The identity for $R(e,E)$ alone would give only the upper bound.

For all finite Galois examples in this section we pull the quotient back via $\mathscr D.\mathrm{gal}$, using surjectivity, §§4.2–4.3, `Param.Bijection` and `Param.Galois`. Distinct irreducibles give distinct unitary cuspidals. The spherical eigenvalues are roots of unity by `Joint.Sums.satake`. Sphericality holds cofinitely, so the cofinite algebraicity criterion of `Joint.Twists` gives normalization. For each fixed list, windows beyond ramification with no further exclusions have $\epsilon\to0$ and $\max_v p_v\le\|w\|_\infty\log(2X)/X\to0$. In families below we choose a window for each field after fixing the list and all required tolerances for that field.

**Missing columns and the mixed term.** For the restricted problem on any nonempty $I\subseteq B$ with Haar sampling and $J=\sum_{i\in I}d_i^2$, erasing $C$ removes the form $|\langle a,e\rangle|^2$ on $I$. Its top eigenvalue is $J/M$, so the surviving minimum is exactly $m$. For $0\le t\le1$, removing only the fraction $1-t$ of this form gives $1-(1-t)J/M=m+t-mt$.

For a prime-window test let $M\ge11$ run through primes. Take a cyclic extension of $\mathbb Q$ of degree $M$ inside the cyclotomic field of prime conductor $l\equiv1\bmod M$, using Dirichlet's theorem and the cyclotomic Galois group. Use all but one of the $M$ characters. A faithful character remains, $D=J=M-1$, and $H=1$ gives a retained pair with $m=1/M$.

Choose $X$ for each $M$ so large that $A_w\epsilon<1/(2M)$, $\max_v p_v\le M^{-3}$ and $\epsilon\le c_w$. Then (H) holds with $\sigma=0$ for erasure of one whole class, since

$$
 Dp(C_{\mathcal P})\le (1-1/M)(1+A_w\epsilon)\le1.
$$

The assumption $\epsilon=o(1)$ by itself would not make this upper bound sufficient to certify the budget. With the entire class erased, $Q_*=m$ for large $M$ by §3.3, and $\ell=m+O_w(\epsilon m^2)$ by (25). Instead, leave just enough rows of this class to reach weight $1/M^2$, stopping at the first crossing. This is possible because $Mp(C_{\mathcal P})\ge1-A_w\epsilon$. The overshoot in weight is at most $M^{-3}$, so $m\le t\le m+M^{-2}$. For sufficiently large $M$, §3.3 again gives $Q_*=m+t$, and (4b) gives

$$
 \frac{Q_*-\ell}{Q_*^2}\longrightarrow\frac14 .
$$

Thus both first-order coefficients and the quadratic scale occur on prime windows.

**Fixed tolerances in the second-order formula.** Start with the same whole-class erasure. For small fixed $\delta>0$, discard additional rows outside $C$ of weight $\delta/M+O(M^{-3})$. They may be chosen with $w(q_v/X)\ge\kappa$ for some fixed $\kappa>0$, since Chebyshev’s estimate for rational primes bounds the weight with $w<\kappa$ by $O(\kappa)$, the original total weight tends to one and $p(C_{\mathcal P})=O(1/M)$. Select rows greedily as above. There are two ways to account for these rows.

* Add them to the mask. Then $\sigma=2\delta$ suffices for large $M$ while $\epsilon\to0$.
* Treat them as initial exclusions. Then $\sigma=0$ still suffices and the increase in $\epsilon$ lies between $(\delta+o(1))/\|w\|_\infty$ and $(\delta+o(1))/\kappa$ by (1). Indeed the increase is $D\sum\log q_v/X$ over these rows and their weights lie between $\kappa\log q_v/X$ and $\|w\|_\infty\log q_v/X$.

Take $0<\delta<\min(c_w/4,\kappa c_w/2)$ for (H) in both cases on sufficiently large windows. In each case $t=0$ and §3.3 gives $Q_*=m$ for large $M$. Off $C$ the projected vector $a_e$ has constant squared value $m/(1-m)$ because exactly one character is missing. Before discarding the extra rows its energy is $m+o(m^2)$ by (23). Afterwards

$$
 \ell\le R(a_e,E)=m-\delta m^2+o(m^2).
$$

Thus a remainder $o(Q_*^2)$ after the mixed term cannot be guaranteed with just a fixed small upper bound on either tolerance. In the exclusion example $\epsilon$ stays bounded away from zero and may vary within the stated bounds. The quadratic estimate (4a) still applies.

We can also set $\delta=m/2$ in the mask construction, taking $X$ so large that $\epsilon=o(m)$ and $\max_v p_v\le m^4$. Use the first crossing of $m^2/2$, with overshoot at most $m^4$. The budget with $\sigma=0$ holds since $(1-m)(1+m/2+o(m))<1$ for large $M$. Here (23) gives $\rho=m-m^3/2+o(m^3)$, and (24) gives $\rho-\ell=O_w(m^4)$ because $v_0=0$ and $\eta=m/2+O(m^3)$. This realizes a cubic remainder in (4b) with no mask overshoot.

**A projected line that does not minimize.** Adjoin a fixed quadratic extension of $\mathbb Q$ to the cyclic extension above. They are disjoint by coprime degrees. For primes $M$ as above, use all $M$ cyclic characters and one additional column $y$ for the quadratic character, also writing $y$ for its unit coefficient vector. Take $H$ to be the order-two factor, $\lambda=1$ and $C=H$. Then $m=0$, $D=M+1$ and $v_0=1/M$. Keep all rows off $C$. On $C$ keep only rows with quadratic value $+1$, stopping at the first crossing of weight $2/M^2$. This is possible for large $M$ by taking $X$ sufficiently large for each $M$, since the weight of the identity in the full group tends to $1/(2M)$ by (19) on the regular representation. Require also $\epsilon\le M^{-3}$ and $\max_v p_v\le M^{-4}$. Now $t=2/M+O(M^{-3})$ and

$$
 Dp(E)=(1+1/M)(1-t+O_w(\epsilon))<1
$$

for large $M$. Thus (H) holds with $\sigma=0$ for sufficiently large $M$, and $Q_*=t$ by §3.3. In the orthonormal pair $e,y$ the restriction of the surviving form has matrix

$$
 \begin{pmatrix}t&t/\sqrt M\\t/\sqrt M&p(\mathcal P\setminus E)\end{pmatrix}.
$$

Indeed on the retained part of $C$ the evaluations are $\sqrt M$ and $1$ with the identity as representative. Off $C$ the first vanishes. The off-diagonal entry is nonzero, so $e=a_e$ does not minimize. In fact $p(\mathcal P\setminus E)\to1$ by §5.4, and testing $e-(t/\sqrt M)y$ after normalization gives

$$
 \ell\le t-\frac{(2-p(\mathcal P\setminus E)+t)t^2}{M(1+t^2/M)}
 =t-(1+o(1))\,v_0 t^2 .
$$

Together with (25) at $m=0$ this gives $(1+o(1))v_0t^2\le t-\ell\le8v_0t^2$. Thus the scale of the $v_0t^2$ term is attained.

**Vector bias.** On $\mathbb Z/M\mathbb Z$, $M\ge3$, take all characters. Give $0,1$ weights $(1-\delta)/M,(1+\delta)/M$ and all other points $1/M$, for $0<\delta\le10^{-8}$. The Fourier lines $e_x$ evaluate to $\sqrt M\,\mathbf1_{\{x\}}$. Thus the full Gram error is $\delta$ and the normalized fourth-moment error is at most $\delta$ by comparison with Haar. All enlargements equal the full list. Erase $0$ and let $a=\sqrt{1-s}\,e_0+\sqrt s\,e_1$ for $0<s<1/2$, where the subscripts now denote points. The budget used is $1-\delta$. Here the normalizing multiplier for a coset of size $k$ is $M/k$. Every nonsingleton coset has surviving normalized mass at least $1/2$ and the other singletons have at least one. Thus $Q(a,E)=s$ and $R(a,E)=(1+\delta)s$, even for $s\ll\delta$. This is a weighted group example only.

The vector bias can occur even on a fixed prime window with $\sigma=0$. Use both characters of a quadratic Galois group over $\mathbb Q$, initially excluding only ramification. Each class has weight tending to $1/2$ by (9) and (12). Choose $\kappa>0$ so small that primes with $w(q_v/X)<\kappa$ in the window have total weight below $1/8$, using Chebyshev. From each class make further exclusions of weight $\delta+o(1)$ where $w(q_v/X)\ge\kappa$, possible for small fixed $\delta>0$ since $\max_v p_v=o(1)$. This adds at most $(4\delta+o(1))/\kappa$ to $\epsilon$, so take $4\delta/\kappa<c_w$.

Fix any sufficiently large such window. Both remaining class weights are below $1/2$. Erase class zero, and use the mixture above with the two supported vectors $e_0,e_1$. The class-zero triple has scalar score zero and vector score $s$. For $s\le10^{-3}$, any minimizing triple for the vector must have scalar score at most $s$ and so coincide with it by §3.3. Thus $Q(a,E)=s$ for small positive $s$, and (9) gives $R(a,E)/s$ identically twice the remaining weight of class one, strictly below one.

The mask tolerance can cause vector bias even when $\epsilon\to0$. In the same quadratic example make no further exclusions and erase class zero together with weight $\delta+o(1)$ from class one. For fixed $0<3\delta<c_w$, $\sigma=3\delta$ suffices on large windows. For the same mixtures and $s\to0^+$ the same uniqueness argument gives $Q=s$ and $R/Q\to1-2\delta$.

**Only moment bounds.** The minimum under (12) can also have a linear error at fixed tolerance. On a cyclic group of order $M$ omit one character, scale all Haar weights by $1-\delta$ with fixed $0<\delta\le10^{-8}$ and erase one point. Every Gram test has error at most $\delta$ on unit vectors, and the fourth-moment error is at most $\delta D$ since $\int |A_a|^4\le D$. The budget holds with $\sigma=0$. For large $M$, §3.3 gives $Q_*=1/M$, whereas the Haar calculation gives $\ell=(1-\delta)/M$. This explains the need for more than (12) in §6.4.

**Endpoints.** At $D=1$ the lone character gives $R=\ell=p(\mathcal P\setminus E)$ and retention forces $M=1$ and $\lambda$ to be that character. Thus $Q=Q_*=\min(1,R)$. At the other extreme, no retained triple means $Q_*=1$. An empty good sample cannot satisfy (12) with small $e_0$.

### 7.3. A projective obstruction in every degree $n>1$

Take the group $P$ of upper unitriangular $3\times3$ matrices over $\mathbb Z/n\mathbb Z$, with coordinates $a,b,c$ in positions $(1,2),(2,3),(1,3)$ respectively. Multiplication adds the first two coordinates and gives $c+c'+ab'$ in the last. The commutator has last coordinate $ab'-a'b$ and the others zero. Testing against $(1,0,0)$ and $(0,1,0)$ shows that the center $Z$ consists just of the last coordinate, and all of it occurs as commutators. Let $A$ be any finite abelian group. The group $P\times A$ is solvable since its derived group is central. Use Shafarevich's solvable inverse Galois theorem [8] to realize $P\times A$ over $\mathbb Q$.

Take a faithful additive character $\lambda$ of $Z$ and extend it to the abelian normal subgroup $a=0$ by $(0,b,c)\mapsto\lambda(c)$. Evaluating this extension on $(a,0,0)(0,b,c)(a,0,0)^{-1}$ multiplies its value by $\lambda(ab)$. Taking $b=1$ distinguishes all $n$ conjugates. Restriction of the induction is their direct sum, so reciprocity gives endomorphism dimension one and hence irreducibility of degree $n$. Its squared degree exhausts $[P:Z]$ in (8). A noncentral kernel element would have a nonidentity central commutator in the kernel, contradicting faithfulness on $Z$. Thus the representation is faithful.

Tensor it with every character of $A$. The joint image is $P\times A$ since the trivial character detects the $P$-coordinate and the characters separate $A$. This is the full $B$ for $H=Z\times\{1\}$ with the indicated central character, since the $|A|$ inequivalent tensor products have total squared degree $D=n^2|A|=[P\times A:H]$. Erasing the split class for the quotient extension gives $\ell=0$ with the budget qualification in §7.2. Yet every nonzero $P/Z$-coordinate in the abelian quotient fails (2), and all block traces vanish there.

Also $\lambda$ cannot extend to $P\times A$ since it is nontrivial on the commutator subgroup. Any character of $\mathcal L_{\mathbb Q}$ extending the pullback from $\mathcal L_K$ would kill the kernel of the finite quotient, already in the preimage of $H$, hence would descend. In particular, choosing lifts of the quotient gives a projective representation. Rescaling the chosen matrices to obtain a genuine quotient representation would give a character extending $\lambda$ by taking the scalar ratios on $P\times A$, which is impossible.

For the two-form comparison take $A=C_2$. The two traces differ exactly when the $P$-coordinate is central and the $A$-coordinate is nonidentity. This is a single allowed class in the quotient, which has order $2n^2$. By (9) and (12) its weight tends to $1/(2n^2)$ as $X\to\infty$, with only ramification excluded. Its Dirichlet density is the same by the integral argument in §1 with equality in the limit. The difference of the traces divided by $\sqrt2$ is the function in (9) for this class, up to phase.

For $n=2$, away from ramification this is also the precise set of local disagreements. Multiplication by $-1$ preserves the determinant and, off the center, preserves the zero trace. Trace and determinant specify the degree-two Satake multiset, which determines the spherical representation by the classical Satake classification. For odd $n>1$ the determinant changes wherever the quadratic factor is nontrivial, so the set of local disagreements has density $1/2$ by the same calculation on the quadratic quotient, using (19) for its regular representation inflated to the full group.

### 7.4. Two conductor tests

**The weights in (20).** Take $n=p$ prime, $p\ge11$, and start with a $P$-extension as in §7.3. For arbitrarily large primes $l\equiv1\bmod p$ unramified there, the degree-$p$ subfield of $\mathbb Q(\zeta_l)$ is totally ramified at $l$, hence disjoint from the first extension. Map the product $P\times C_p$ onto $P$ by multiplying the first coordinate by the second identified with $Z$. In this quotient inertia at $l$ is exactly $Z$, tame. At other finite primes the added factor is unramified. At those other primes the new map on absolute inertia agrees with the old one, so (15) at a common level gives unchanged conductor exponents.

For $H=1$ the full $B$ consists of $p^2$ linear characters and one degree-$p$ representation for each nontrivial central character, by the abelianization and §7.3. Omit one degree-$p$ member $\beta$. A faithful member remains and $J/M=1-1/p$. For $j$ trivial, the conductor exponent at $l$ divided by dimension in $h_{ij}$ is zero for each linear character and one for each degree-$p$ member. For fixed $p$ all remaining contributions are bounded independently of $l$, including those at infinity since the representations have finite image. Thus as $l\to\infty$ the ratio of $h_{\beta j}$ to the unweighted mean on $I$ tends to $(p^2+p-2)/(p-2)$, unbounded as $p\to\infty$ after taking this limit for each fixed $p$. Uniform comparison with that mean fails.

**The factor $M$ in (7).** Use all $q-1$ characters of $\operatorname{Gal}(\mathbb Q(\zeta_q)/\mathbb Q)$ for a large prime $q$ and one quadratic character $\chi_l$ of prime conductor $l\equiv1\bmod4$, $l\ne q$. The extensions are disjoint by ramification. For $H$ the kernel of the quadratic coordinate and $\lambda=1$, the retained $B$ is $\{1,\chi_l\}$. Thus $D=q$, $J=M=2$ and $K=\mathbb Q(\sqrt l)$. A pair among the cyclotomic characters has finite conductor dividing $q$, the new self-pair is trivial, and a cross-pair has conductor dividing $ql$. The archimedean weights are all $(0,0)$. The old height block thus has norm $O(q\log q)$ by the entry bound, the new diagonal is bounded and the cross row has Euclidean norm $O(\sqrt q\log(ql))$. Hence

$$
 T/D\ll \log q+q^{-1/2}\log(ql),\qquad
 \frac{\log|\operatorname{disc} K|}{M}=\frac{\log l}{2}.
$$

Let $q\to\infty$ and choose $l$ with $\log l\ge q\log q$ by Dirichlet’s theorem. Then $(T/D)/\log l\ll q^{-1/2}$, which shows that a uniform $O(T/D)$ bound for $\log|\operatorname{disc}K|/M$ fails over arbitrary retained pairs. Both conductor tests permit arbitrarily large windows for each fixed list.

### 7.5. Limits of uniformity

**Separate norm twists.** Here we deliberately evaluate the score on a list outside the normalization hypothesis, using its actual joint image. Over $\mathbb Q$ take the two Hecke characters $1,|\cdot|^{it}$ with $0<|t|\le1$. On $X<p<2X$ the difference $|p^{-it}-X^{-it}|$ is at most $|t|\log 2$. The unit vector $(-X^{-it},1)/\sqrt2$ has energy $O_w(t^2)$ by Chebyshev with no erasures. Pair heights stay bounded. The character dictionary sends the trivial character to the identity by multiplicativity. The closure of the other image is the whole circle. Indeed finite image would make $p^{-it}$ a root of unity for every prime, impossible for two distinct primes by unique factorization. Thus $M=1$ and $Q_*=\min(1,p(\mathcal P))\to1$ by the ordinary prime number theorem. Letting $t\to0$ excludes an unrestricted theorem.

**Exclusion cost.** Take the faithful two-dimensional irreducible of the Galois group $S_3$ of the splitting field of $x^3-2$ over $\mathbb Q$ (Eisenstein and nonsquare discriminant $-108$). Its projective image has order six since scalar elements come from the center. For each large window beyond its ramified primes twist by a quadratic character ramified at every prime in the window, using the product of the quadratic characters of those odd prime moduli. Each factor is ramified only at its own modulus among finite primes, so the scalar inertia action there survives in the product.

The finite-image twist preserves irreducibility and the pair with its dual. Thus $D=4$ and $T$ stays fixed. There are no good rows, so $\ell=0$ for the empty mask. Any candidate containing this entry would have $H$ in the scalar kernel and $M\ge6$, contradicting retention. Hence $Q_*=1$. Dropping $b_X$ would give a false conclusion.

**Larger masks and projections.** In a complete cyclic character table with uniform weights, erasing two points costs $2/D$ and kills two orthogonal lines. Even with just one point erased and at least three characters, the whole table loses column rank although no two columns become proportional, since the remaining points contain consecutive residues. With one character omitted, unnormalized projections of different Fourier unit vectors have inner product of modulus $1/M$. The simultaneous orthogonality conclusion concerns the full lines.

## 8. Finite statements in the companion file

[PrimeErasure.lean](PrimeErasure.lean) imports only `Init`. Names here are relative to the namespace `PrimeErasure`. The general inequalities use ordered ring operations with the indicated instances. Complex coordinates are pairs, and `Within x y r` expresses $|x-y|\le r$.

**Weighted rows.** `CosetFrame.relative` states (13) for a specified line, coset and mask. Its inputs include the full Gram test on the completed list, the supported-line identity on rows in squared modulus, the row norm and projection bounds, retention, the budget and the smallness condition. Rows are conjugated and divided by $\sqrt M$, with weights $Mp_v$, $z=D/M$ and $j=J/M$. Related statements include `cauchy`, `norm_projection`, `orthogonal` and `orthogonal_row` for the perpendicular component, then `budget_bounds`, `union_loss`, `coset_row` and `relative_seven`. A separate `relative_four` gives error $4\delta(s+t)$ for $0\le s\le\delta\le1$ given the line values, a full remainder energy within $\delta s$ of $s$, discarded remainder energy at most $\delta s$ and squared remainder amplitude at most $\delta s$ on the coset.

**Minima.** Given the deficit and extraction bounds and the local relative estimate, `cap_entry` and `capped_inverse` treat the finite minimum over candidates with default value one, including the empty list. Given two minimizers and the vector estimates, `relative_minima` states the $K^5$ transfer in §3.2. The scalar implication `zero_iff` uses the small-score inequality.

**Finite inverse argument.** With weights $Dp_v$ and sample values $P(g_v)$, `erased_square` and `moment_deficit` give the deficit bound in counting normalization. For an enumerated finite group, `unit_orbit_inverse` assumes unit vectors with right-invariant squared overlaps, a class function $P$ of positive total, the two moment tests, the budget and $3e_0+\sigma+2R\le10^{-6}$. Its conclusion gives $UU^{-1}$ as a normal subgroup and a central coset covering $U$ on which $P\ge19/20$. Related declarations are `orbitOfUnit`, `extract_from_rows` and `extract_coset`. Here `Extracted` gives centrality in the quotient. The additional character condition in (2) requires the representation argument.

The estimates `coset_size`, `projector_average`, `scalar_type` and `restriction_scalar` cover the counting and concentration steps, with the restriction dimension and orthogonality identities supplied as inputs. In `captured_line` the variable $j$ denotes $J/D$ and the coset integral bounds are hypotheses.

**Majority and completion.** Under strict majority, `majority_character` states the pointwise character identity underlying (10) and the test for membership in $H$ from the observed sum. Given the local dichotomy in §6.1, `conductor_term` and `conductor_completion` state the weighted comparison and its finite sum. The matrix statements include `Completion.rank_one_size`, `Completion.transpose`, `Completion.compress_norm` and `Completion.dominate`. The conclusion of `Completion.matrix_bound` is the $25/16$ quadratic-form bound for nonnegative tests, assuming symmetry, the new-row comparison, the rank-one size condition and the original quadratic-form bound.

The tests `Test.missing_example`, `Test.missing_application` and `Test.exact_erasure` concern two rational complex rows with energies $49/625$ and zero in the two cases. The test `Test.klein_inverse` extracts the nonidentity coset of an index-two subgroup of the Klein four group. These are separate finite statements.

The representation-theoretic identifications, Haar arguments, assembly of the inverse theorem, arithmetic dictionary and analytic estimates remain on paper. In particular, the quadratic estimate for the prime minimum in §6.4 uses entrywise bounds for the missing pairs on the same rows. The moment tests (12) alone do not give this estimate, as the example in §7.2 shows. The default Lean file stops short of this step.

The optional [PrimeSpectral.lean](MathlibProofs/PrimeSpectral.lean) and [PrimeSpectralBounds.lean](MathlibProofs/PrimeSpectralBounds.lean) handle the finite spectral gap and the passage from a supplied projected line to the minimum, including (25) and the small-candidate inequality in (4b). The choice of a minimizing triple and the estimates on the arithmetic rows remain external. See the [hypotheses and build instructions](MathlibProofs/README.md#prime-windows).

## References

1. R. A. Kunze, *$L_p$ Fourier transforms on locally compact unimodular groups*, Transactions of the American Mathematical Society **89** (1958), 519–540.
2. G. Alagic and A. Russell, *Uncertainty principles for compact groups*, Illinois Journal of Mathematics **52** (2008).
3. M. Christ, *A sharpened Hausdorff–Young inequality*, arXiv 1406.1210.
4. J.-P. Serre, *Quelques applications du théorème de densité de Chebotarev*, Publications Mathématiques de l'IHÉS **54** (1981), 123–201.
5. D. Ramakrishnan, *A refinement of the strong multiplicity one theorem for GL(2)*, Inventiones Mathematicae **116** (1994).
6. N. Walji, *Further refinement of strong multiplicity one for GL(2)*, Transactions of the American Mathematical Society **366** (2014).
7. J.-P. Serre, *Local Fields*, Chapter IV, Springer, 1979.
8. J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, second edition, Chapter IX, Springer, 2008.

[L127]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L127
[L182]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L182
[L218-L221]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L218-L221
[L335]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L335
[L344]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L344
[L348-L351]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L348-L351
[L388-L392]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L388-L392
[L394-L400]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L394-L400
[L398-L400]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L398-L400
[L498-L523]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L498-L523
[L587]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L587
[L634-L643]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L634-L643
[L642-L643]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L642-L643
[L675-L676]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L675-L676
[L675-L679]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L675-L679
[L689]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L689
[L721-L727]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L721-L727
[L796]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L796
[L825-L828]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L825-L828
[L855-L859]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L855-L859
[L859]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L859
[L1008]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1008
[L1016]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1016
[L1018-L1019]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1018-L1019
[L1121-L1133]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1121-L1133
[L1133]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1133
[L1144]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1144
[L1149-L1150]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1149-L1150
[L1189]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1189
[L1191-L1196]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1191-L1196
[L1234-L1241]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1234-L1241
[L1462-L1470]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1462-L1470
[L1467-L1470]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1467-L1470
[L1499-L1511]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1499-L1511
[L1513-L1524]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1513-L1524
[L1634]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1634
[L1651]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1651
[L2349-L2355]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L2349-L2355
[L2357-L2365]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L2357-L2365
[L2418-L2425]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L2418-L2425
[L2431-L2435]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L2431-L2435
[L2464-L2467]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L2464-L2467
[L2473-L2485]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L2473-L2485
[L2535-L2541]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L2535-L2541
[L2622-L2627]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L2622-L2627
[L4339-L4343]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L4339-L4343
[L6018-L6030]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L6018-L6030
[L6032]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L6032
[L6036-L6040]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L6036-L6040
[L6221-L6224]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L6221-L6224
[L7133-L7143]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L7133-L7143
[L7143]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L7143
[L8289]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8289
[L8634-L8648]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8634-L8648
[L8840-L8849]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8840-L8849
[L8929-L8930]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8929-L8930
[L8932-L8935]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8932-L8935
[L8974-L8978]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8974-L8978
[L9098-L9102]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9098-L9102
[L9200-L9202]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9200-L9202
[L9797]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9797
[L9801-L9802]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9801-L9802
[L9809-L9811]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9809-L9811
[L9822-L9829]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9822-L9829
[L9846-L9848]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9846-L9848
[L9850-L9851]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9850-L9851
[L9894]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9894
[L9917]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9917
[L9935-L9944]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9935-L9944
[L9948]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9948
[L9974]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9974
[L9989]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9989
[L19613-L19617]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L19613-L19617
[L19678]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L19678
[L19700]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L19700
[L19933-L19934]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L19933-L19934
[L21805-L21810]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L21805-L21810
[L21810-L21820]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L21810-L21820
[L21816-L21820]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L21816-L21820
[L21843]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L21843
[L22042-L22060]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22042-L22060
[L22064-L22065]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22064-L22065
[L22069-L22079]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22069-L22079
[L22741-L22760]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22741-L22760
[L22753]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22753
[L22756-L22759]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22756-L22759
[L22764-L22773]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22764-L22773
[L22771-L22772]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22771-L22772
[L22784-L22786]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22784-L22786
[L22922-L22930]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22922-L22930
[L22938-L22945]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22938-L22945
[L22988]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22988
[L23021-L23022]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23021-L23022
[L23045-L23046]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23045-L23046
[L23048-L23051]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23048-L23051
[L23055-L23089]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23055-L23089
[L23063]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23063
[L23078-L23080]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23078-L23080
[L23091-L23093]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23091-L23093
[L23095-L23113]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23095-L23113
[L23095-L23098]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23095-L23098
[L23100-L23102]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23100-L23102
[L23104-L23107]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23104-L23107
[L23109-L23113]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23109-L23113
[L23120-L23128]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23120-L23128
[L23132-L23133]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23132-L23133
[L23206-L23218]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23206-L23218
[L23206-L23216]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23206-L23216
[L23571-L23605]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23571-L23605
[L23620-L23622]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23620-L23622
[L23632]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23632
[L23653-L23654]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23653-L23654
[L25400-L25402]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L25400-L25402
[L25404-L25413]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L25404-L25413
[L25415]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L25415
[L25417-L25425]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L25417-L25425
[L25430-L25431]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L25430-L25431
[L25450-L25455]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L25450-L25455
[L25450-L25452]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L25450-L25452
[L25502]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L25502
[L25526-L25531]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L25526-L25531
[L25541-L25545]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L25541-L25545
[L37621-L37625]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37621-L37625
[L37630-L37632]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37630-L37632
[L37634-L37637]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37634-L37637
[L37639-L37641]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37639-L37641
[L37650-L37656]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37650-L37656
[L37664-L37670]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37664-L37670
