# Zeros and poles in the same short interval after cancellation

## Abstract

Write $U=\log T$ and $\ell=\log U$. For distinct Dedekind zeta functions of equal degree $n\ge3$, we prove unconditionally that every sufficiently high block $[T,2T]$ contains at least $T\exp(-C U/\ell^2)$ disjoint intervals of length two in each of which the reduced quotient has at least $c(U/\ell)^{1/n}$ zeros and at least $c(U/\ell)^{1/n}$ poles in the open strip. All orders count after cancellation at identical complex points. A weighted maximum over bins converts a single oscillatory detection into two large opposite masses. Holomorphy of the surviving nontrivial Artin factors and their duals permits replacing $n$ by their maximum degree, with separate shrinking-window bounds in degrees one and two.

For two distinct quadratic fields we obtain, unconditionally, $\gg T U$ disjoint intervals of length $C/U$ with opposite net excesses in their outer thirds, each of magnitude at least any prescribed fixed threshold. The constants may depend on the threshold. For growing $H\le c\sqrt{U/\ell}$ we get both surviving masses $\gg H$ in length $O(H^2/U)$ in $\gg TU\exp(-CH^2)$ disjoint intervals.

Under specified critical-line and pair hypotheses we prescribe simultaneous deviations of sharp counts in translated boxes. Consequences include prescribed orders of the signs, common intervals for a continuum of relations, and an exact logarithmic probability in a moderate deviation range. We apply these results to unitary isobaric products, Rankin–Selberg functions and induction from number fields. All uses of `constantterm/gln` are conditional.

For comparison with results on distinct zeros and zero multiplicities, see the [literature notes](RELATED.md#zeros-and-poles-after-cancellation). [Section 10](#10-finite-statements-and-their-relation-to-the-analytic-proofs) specifies the scope of the Lean file.

## 1. Counts and ranges

All logarithms are natural, $U=\log T$ and $\ell=\log U$. All arithmetic data, dimensions and finite lists are fixed. In every uniform assertion below there are positive constants and a threshold $T_0$ depending only on the fixed data and stated fixed tolerances or shapes. For **every real** $T\ge T_0$ and **every** allowed choice of the remaining parameters the assertion holds. Different choices may give different intervals. The constants in $\ll,\gg,\asymp$ follow the same convention. Constants called $c,C$ can change between occurrences.

For a divisor with finitely many points in bounded height ranges in $0<\Re\rho<1$, write $\rho=\beta+i\gamma$ and use positive orders for zeros. Set

$$
 A_\rho=\sum_i m_i\,\operatorname{ord}_\rho L_i,\qquad
 E_\pm(I)=\sum_{\Im\rho\in I}(\pm A_\rho)_+,\qquad
 D(I)=E_+(I)-E_-(I).
 \tag{1}
$$

Here and below such sums run over **points** $\rho$, with $\gamma=\Im\rho$. The $m_i$ can be real. For integer coefficients $A_\rho$ is the order of the meromorphic product $\prod_i L_i^{m_i}$, and $E_-$ counts poles. For nonintegral coefficients we use only the real signed measure on divisor points. If the total positive and negative contributions at a point have magnitudes $u,v$, removing any $q$ with $0\le q\le\min(u,v)$ leaves the difference $u-v$. The remaining masses $u-q,v-q$ are at least $(u-v)_+,(v-u)_+$ respectively, with simultaneous equality at full cancellation. This is pointwise, even when several points have one ordinate. For factors holomorphic in the strip with zero counts $N_i$,

$$
 D(I)=\sum_i m_i N_i(I),\qquad E_\pm(I)\ge (\pm D(I))_+ .
 \tag{2}
$$

Intervals can be taken half open on the right. In Theorems 1 and 2 the translates in a packing have disjoint containing intervals, even with a positive gap if desired. A shorter interval can always be placed inside one of the stated length in our packings, by using the indicated extra spacing.

### Theorem 1. Field and degree bounds

Take fields $K,F$ of equal degree $n$ over $\mathbb Q$ with $\zeta_K\ne\zeta_F$, and use $A=\operatorname{div}(\zeta_K/\zeta_F)$ in the strip. Take $d=n$ unconditionally. Alternatively let $d$ be the largest dimension occurring with nonzero coefficient in the difference of the permutation characters in a common finite Galois overfield. For this choice require Artin holomorphy for the surviving nontrivial irreducibles and their duals. Section 2 gives the exact analytic requirements and further unconditional cases. Section 8 identifies a sufficient pinned hypothesis.

More generally $d$ may be any fixed positive integer upper bound for the degrees in the chosen factor list. In the field list use both fields. In the irreducible list use only surviving characters with the stated holomorphy, and the trivial character when present. The row of the theorem is chosen using this bound. We require no critical-line hypothesis in Theorem 1.

* For $d\ge3$, uniformly for $\ell\le x\le c_1 U$, there are
  $\gg T\exp(-C x/\log x)$ disjoint intervals of length two in $[T,2T]$ with **each** of $E_+,E_-$ at least $c x^{1/d}$. For all $x_0\le x\le c_1 U$ with $x_0$ sufficiently large and fixed, the same mass bound holds in $\gg (T/\ell)\exp(-C x/\log x)$ disjoint intervals of length two.
* For $d=1,2$, take

  $$
    (K_0\ell/U)^{1/d}\le b\le1/\ell,\qquad
    H_0\le H\le c_2\sqrt{U b^d}.
    \tag{3}
  $$

  Here $K_0,H_0$ are sufficiently large and $c_1,c_2$ sufficiently small fixed constants. There are $\gg (T/(b\ell))\exp(-C H^2)$ disjoint intervals of length $7b\ell$ with $E_+\ge cH$ in the first $3b\ell$ and $E_-\ge cH$ in the last $3b\ell$. Either order is possible, in separate assertions. Also there are

  $$
     \gg \frac{T}{b\ell}\exp(-C H^2)
     \tag{4}
  $$

  disjoint intervals of length $C_* b$ with both masses at least $cH$ in each interval, without prescribing the order. For $H\ge c_3\sqrt{\log\ell}$ with any fixed $c_3>0$, (4) implies $\gg (T/b)\exp(-C' H^2)$ with $C'$ depending also on $c_3$.

In each assertion the two lower bounds hold on the same containing interval. In the ordered assertion they hold in the indicated two separate pieces of it. There is no restriction on how much of the other part can be present in either of the ordered subintervals.

Here are useful specializations. The entries in the last column are lower bounds up to fixed positive factors on the number of disjoint intervals. In the low-degree rows the ordered version of Theorem 1 has length $7b\ell$.

| Data and choice | Length | Each sign at least a constant times | Number at least a constant times |
|---|---:|---:|---:|
| $d\ge3$, $x=U/\ell$ | $2$ | $(U/\ell)^{1/d}$ | $T e^{-C U/\ell^2}$ |
| $d\ge3$, $x=c_1 U$ | $2$ | $U^{1/d}$ | $T e^{-C U/\ell}$ |
| $d\le2$, $b=1/\ell$, $H=c_2\sqrt U/\ell$ | $C_*/\ell$ | $\sqrt U/\ell$ | $T e^{-C U/\ell^2}$ |
| $d=1$, $b=1/\ell$, maximal $H$ | $C_*/\ell$ | $\sqrt{U/\ell}$ | $T e^{-C U/\ell}$ |
| $d=1,2$, minimal $b$, maximal $H$ | $C_*(K_0\ell/U)^{1/d}$ | $\sqrt\ell$ | $T/U^C$ |

For $d\le2$ and $U^{-1/10}\le\delta\le 1/\ell$ use the degree-two bound also for degree one, $b=\delta/\sqrt\ell$ and $H=c_2\sqrt U\,b$. This gives both signs of size $\gg\sqrt U\,\delta/\sqrt\ell$ in length $7\delta\sqrt\ell$, in prescribed subintervals, in $\gg T\exp(-CU\delta^2/\ell)$ disjoint intervals. At $\delta=U^{-1/10}$ the size is $\gg U^{2/5}/\sqrt\ell$.

**Stronger degree-one bounds.** For a fixed list of **distinct** primitive Dirichlet characters, Theorem 3 and Section 7.4 give the following unconditional results. In the table $m$ is any real vector of norm one with $\sum m_i=0$. The constants are uniform in $m$, while the intervals in this table can depend on $m$. One may apply this to distinct quadratic fields after the fixed normalization of their difference.

| Size parameter | Length at most | Conclusion in each interval | Number at least a constant times |
|---|---:|---|---:|
| Any fixed $B_0>0$ | $C_{B_0}/U$ | Opposite net excesses $\ge B_0$ in magnitude in the outer thirds | $c_{B_0} T U$ |
| $H_0\le H\le c_5\sqrt{U/\ell}$ | $C H^2/U$ | Both masses $\ge cH$ | $T U e^{-C H^2}$ |
| Same range | $C H^2\log(2H)/U$ | Ordered masses $\ge cH$ in the outer thirds | $T U e^{-C H^2}$ |

### Theorem 2. Simultaneous sharp counts

Use either of the following coordinate lists over $\mathbb Q$.

1. Distinct irreducible complex characters of a fixed finite Galois group, including the trivial character if needed, under the Artin clause of Section 8.1 for the list and its pair tensors.
2. Pairwise inequivalent unitary cuspidals of positive, possibly different, ranks, under the standard and pair clauses of Sections 8.2–8.3, with the parameter, growth and pole information specified there.

In either case let $L_i$ denote the finite functions, with Euler products over all finite places. Write $d_i$ for their degrees, $1\le i\le r$. Use the individual open-strip counts $N_i$. Fix $q\ge1$ bounded intervals $[a_j,b_j]$, $a_j<b_j$. In the space with orthonormal basis indexed by their **distinct** endpoints put $u_j=e_{a_j}-e_{b_j}$ and assume the $u_j$ linearly independent. Write $\mathcal B=(u_j\cdot u_k)_{jk}$. This includes the case of $2q$ distinct endpoints, when $\mathcal B=2I$, and successive adjacent intervals. Fix $0<\epsilon<1$. Put

$$
 \begin{gathered}
  L_{\min}\le L\le U/M_0,\quad L_*=\max(L,\ell),\quad M=U/L,\quad M_*=U/L_*,\\
  C_0\sqrt{\log(2+M)}\le H\le c_0\sqrt{M_*},\qquad R=M_*/H^2 .
 \end{gathered}
 \tag{5}
$$

Here $L_{\min}\ge1$ is fixed as in Section 6.1, and can be 1 for the Artin list. In particular all $\ell\le L\le U/M_0$ are covered. Choose $C_0,M_0$ sufficiently large and $c_0>0$ sufficiently small, so the range is nonempty throughout for large $T$ and $R\ge3$. For each real array $v$ with $|v_{ij}|\le1$, there is a set of $t\in J=[5T/4,7T/4]$ of measure $\gg T\exp(-C H^2/\log R)$ on which, **simultaneously**,

$$
 \left|Z_{ij}(t)-Hv_{ij}\right|\le\epsilon H,\qquad
 Z_{ij}(t)=N_i(t+[a_j,b_j]/L)-\frac{d_i(b_j-a_j)}{2\pi}M .
 \tag{6}
$$

One can pack $\gg TL\exp(-C H^2/\log R)$ disjoint translates of the containing interval $[\min a_j,\max b_j]/L$ in $[T,2T]$ with this property. Endpoints meeting ordinates can be discarded from the set of centers. For dependent intervals one may prescribe on a basis and take the resulting linear combinations, with their induced errors. For instance the count on a union of two adjacent intervals is the sum of the counts when their common endpoint is avoided. Counts and main terms satisfy the same relations as the incidence vectors by taking differences of cumulative counts.

For any nonzero real vector $m$ with $\sum m_i d_i=0$, take boxes $[0,1],[2,3]$, targets $m/\|m\|_2,-m/\|m\|_2$ and $\epsilon<1/(4\sqrt r)$. By (2) and Cauchy–Schwarz the two **net** counts are respectively $\ge 3H\|m\|_2/4$ and $\le-3H\|m\|_2/4$. This proves both surviving lower bounds in the same interval of length $3/L$. Section 7 gives the exact moderate deviation rate. Section 9 gives more consequences and arithmetic examples.

For primitive Dirichlet coordinates a smaller range is unconditional, including the microscopic application with any fixed requested excess. See Theorem 3.

## 2. Arithmetic reduction and analytic inputs

### 2.1. Field coordinates

Let $G$ be the group of a finite Galois extension of $\mathbb Q$ containing the fields, and $P_K$ the character of its action on embeddings of $K$, equivalently on cosets of the subgroup fixing $K$. Put $\chi=P_K-P_F$. We use the classical Artin formalism of direct sums and induction, including the identification of $L(s,P_K)$ with $\zeta_K(s)$ at **all** primes. In the determinant on inertia invariants, a permutation representation has a basis of inertia-orbit sums there. The decomposition-group orbits correspond to primes above $p$.

On each such orbit the cyclic quotient by inertia permutes its inertia orbits transitively, with orbit length the residue degree. Either Frobenius convention gives the same lengths. We use inverse arithmetic Frobenius for the finite-image traces throughout. Thus the inverse factors are products of $1-p^{-fs}$, also at ramified primes. Character equality implies equality of representations and of all these factors. Conversely equality of zetas gives equality of the coefficients at primes of the absolutely convergent logarithmic derivatives. At good primes these give the first traces, and Chebotarev gives character equality.

Each transitive action contains the trivial representation once. Thus for a nonzero difference of equal degrees the largest surviving degree is at most $n-1$, unchanged by inflation. Artin multiplication and meromorphic continuation give exactly (1) for the irreducible coefficients. A constituent absent from the difference requires no holomorphy. In particular distinct quadratic fields have distinct nontrivial quadratic characters by Galois correspondence. Their two surviving Dirichlet functions give $d=1$ unconditionally.

The same degree bound holds for distinct zetas of equal-degree abelian Galois fields by the classical identification of abelian Artin functions with primitive Dirichlet functions. More generally monomial irreducibles induced from linear characters have the holomorphy needed here by induction and abelian class field theory, using that a nontrivial irreducible cannot be induced from a trivial character. For example the two-dimensional standard representation of $S_3$ is induced from either nontrivial character of $A_3$, so $d\le2$ suffices for cubic field pairs.

Theorem 1 also holds uniformly for a fixed finite list of fields with real weights $\lambda_K$ such that

$$
 \chi=\sum_K\lambda_K P_K,\quad
 \chi(1)=0,\quad |G|^{-1}\sum_{g\in G}|\chi(g)|^2=1 .
 \tag{7}
$$

Use (1) for their weighted orders. One can use the maximum field degree of the list, or a bound on the degrees of the surviving irreducibles with the indicated holomorphy. The trivial character may remain. To see uniformity, project the weights off the kernel of the character map inside the constraint space $\chi(1)=0$. For a kernel vector the weighted sum of logarithmic derivatives vanishes first on the right, by linearity of traces on inertia invariants. At a ramified prime that trace is obtained by inserting the inertia averaging projector before each Frobenius power.

Continuation and residues give zero weighted order at every point. Norm equivalence bounds the projected weights. Irreducible coefficients have Euclidean norm one by character orthogonality. Some conjugacy class has $|\chi|\ge1$, and only finitely many classes and supports occur. All constants below can therefore be chosen uniformly, even if the weights depend on $T$. If the density estimate uses irreducibles, use the unit vector of irreducible coefficients directly for that estimate, regardless of the projected field support. The same proof works for a real-valued class function with real irreducible coefficients satisfying (7) and the stated factor hypotheses. In this case apply the formula directly to the irreducibles. For a single unnormalized difference rescale the masses by its norm.

### 2.2. Precisely used classical inputs

We specify the external results in the forms used here. No density conjecture or independence of zeros is assumed.

* For a fixed number field we use the classical Dedekind zeta theorem. Its Euler product converges absolutely for $\Re s>1$, the sole finite-part pole is simple at $1$, and there are no zeros on $\Re s=1$. With $\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)$ the archimedean shifts are $0,1$ with the multiplicities of the two eigenvalues of conjugation on the permutation representation. The completion with $|\operatorname{disc} K|^{s/2}$ has the reflection equation, and after multiplication by $s(s-1)$ is entire of order at most one. The finite part has polynomial bounds on fixed vertical strips away from the pole.
* For finite-image complex representations use the classical Artin Euler determinants on inertia invariants, conductor, signature rule and functional equation with the contragredient and root number of modulus one. Brauer induction expresses each character as an integral combination of inductions of linear characters of subgroups. Thus one has meromorphic continuation by a quotient of products of finite-order Hecke functions. We use the classical abelian Artin–Hecke identification at every place, including the Dirichlet description over $\mathbb Q$. For a finite-order Hecke character over a number field the absolute degree is the base degree, the same completion and functional equation rules hold, and there are no zeros on $\Re s=1$. The finite part is entire for a nontrivial character, with only a simple pole at 1 in the trivial case. After clearing the poles the completions have order at most one. These statements also give nonvanishing of any Artin factor on $\Re s=1$ away from 1 and pole order at 1 equal to the trivial multiplicity by Frobenius reciprocity.
* For a nontrivial irreducible used as a holomorphic factor in Theorem 1, require entireness of the finite part, also for its dual. Gamma poles in the completion are then removable by the functional equation on the opposite side. The entire completion has order at most one by the finite-order quotient theorem (an entire quotient of two entire functions of order at most one has order at most one). Stirling on an exterior left line and absolute convergence on an exterior right line give polynomial bounds for the finite part by Phragmén–Lindelöf in between, dividing by a sufficiently high power of $s+s_0$ with its zero outside the strip. For (7) obtained from fields we can apply the explicit formula to whole field functions even when we estimate exceptional zeros via the surviving irreducibles.
* For any fixed extension and conjugacy class $\mathcal C$ of proportion $\alpha$ we use the fixed-field consequence of effective Chebotarev (Lagarias–Odlyzko)

  $$
  \sum_{\substack{p\le z\ \mathrm{unramified}\\\mathrm{Frob}_p\in\mathcal C}}\log p
       =\alpha z+O_N(z(\log z)^{-N})
       \quad(z\ge3)
  \tag{8}
  $$

  for every fixed $N>0$. Any fixed exceptional real zero is absorbed. Only the usual asymptotic is needed in the higher-degree proof. We also use Chebyshev's $\sum_{p\le z}\log p\ll z$.
* The Montgomery–Vaughan mean value inequality used below is
  $\int_I|\sum_{n\le N}c_n n^{-it}|^2\,dt\ll\sum_{n\le N}(|I|+n)|c_n|^2$
  for every finite complex sequence and interval $I$. Equivalently one can apply the separated-frequency Hilbert inequality with local gaps $\asymp1/n$ for $\log n$.
* For Theorem 2 the required analytic properties are given in Sections 2.3 and 6.1 and obtained conditionally in Section 8. The extra classical input for the example of modular forms is specified in Section 9. The probability arguments use ordinary finite product measures, moment determinacy of the Gaussian and the Cramér–Wold criterion.

### 2.3. The explicit formula with our conventions

Use a finite part $L$ with inverse Euler factors $\prod_\nu(1-\alpha_\nu(p)p^{-s})$, at most $m$ roots and $|\alpha_\nu(p)|\le1$. Write $a(p^k)=\sum_\nu\alpha_\nu(p)^k$. Its meromorphic completion is

$$
 \Lambda(s)=C^{s/2}\prod_{\nu=1}^m\Gamma_{\mathbb R}(s+\mu_\nu)L(s),
 \qquad C>0,\quad \Re\mu_\nu\ge0 .
$$

We use $\Lambda(s)=\eta\overline{\Lambda(1-\bar s)}$ with $|\eta|=1$. After multiplying by $\prod_\tau(s-i\tau)(s-1-i\tau)$ for a fixed finite real multiset, require an entire function of order at most one, nonzero at the cleared poles, with zeros in the open strip. The finite part is polynomially bounded in each fixed vertical strip at large heights. These are the conditions used for the individual explicit formulas. The sum in (9) below is over zeros of the cleared completion with multiplicities. These are exactly the open-strip zeros of the finite part.

The local number of zeros, with multiplicities, in any unit height interval beginning at $v$ is $O(\log(2+|v|))$. Indeed apply Jensen to the finite part about $2+i(v+1/2)$ with radii 3 and 4 at large height. The absolutely convergent inverse bounds the center from below. Compact heights cost a fixed constant. For density estimates the same argument counts zeros up to the edges.

For a real-on-real analytic $g$, regular on $|\Im z|\le1/2+\eta_0$ for some $\eta_0>0$, with decay $O_g((1+|\Re z|)^{-2})$ there, put $\widehat g(\xi)=\int_{\mathbb R}g(u)e^{-iu\xi}\,du$. The explicit formula we use is

$$
\begin{aligned}
 \sum_\rho g(\gamma-t-i(\beta-1/2))
 &=\sum_\tau [g(\tau-t+i/2)+g(\tau-t-i/2)]\\
 &\quad+\frac1{2\pi}\int_{\mathbb R} g(u)
 \left(\log C+2\Re\sum_\nu
 \frac{\Gamma_{\mathbb R}'}{\Gamma_{\mathbb R}}
 (1/2+\mu_\nu+i(t+u))\right)du+Q_g(t),\\
 Q_g(t)&=\Re\sum_{p,k\ge1}
 \frac{-a(p^k)\log p}{\pi p^{k/2}}\widehat g(k\log p)\,p^{-ikt}.
\end{aligned}
\tag{9}
$$

For clarity, integrate $(\Lambda'/\Lambda)(s)g((s-1/2)/i-t)$ up the line $1+\eta'$ and subtract the upward integral on $-\eta'$ with $0<\eta'<\eta_0$, normalizing by $2\pi i$. Residues count zeros minus poles. Horizontal sides vanish along heights avoiding zero ordinates by $\gg1/\log |v|$ in consecutive unit intervals. Such choices follow by the local bound. The order-one logarithmic derivative expansion for the cleared function gives $O(\log^2|v|)$ there in this strip, by subtracting its value at $2+iv$, bounding nearby terms by the gap and the remaining differences by a sum of inverse squared distances with logarithmic unit counts.

At $2+iv$ use Stirling and absolute convergence. At $s$ and $1-\bar s$ the two test arguments are conjugate, and the logarithmic derivatives are negative conjugates. Thus subtracting the left integral yields twice the real part of the right integral. Move the gamma and conductor terms to the center, which crosses no gamma poles, and evaluate the absolutely convergent Euler derivative on the right. The shift in the Fourier integral supplies $p^{k(1/2+\eta')}$, giving (9). This argument also justifies non-even tests and non-self-dual coordinates. All groupings converge absolutely for each of our tests, by the local bound and the Fourier decay from a line beyond $1/2$.

For a field combination of degree zero, the archimedean integrand after combination is bounded on the entire real line by Stirling and regularity. The contribution is $O(\|g\|_1)$. Common poles cancel for a pair. In (7) any remaining pole terms are bounded or negligible by the test estimates below. Good-prime traces for the combination are $\chi({\rm Frob}_p^k)$ and the other traces are bounded uniformly. We denote the combined left side of (9) by $B_g(t)$. It is real by reflection, since $A_{\rho}=A_{1-\bar\rho}$ and the arguments at these points are conjugate. Thus it equals the sum with the real part of the kernel. The unit-interval bound applies to total variation as well, by the triangle inequality and the bounded choice of coefficients. The explicit formula itself is used for the signed sum.

## 3. A density estimate with a margin for weighting

For each factor of degree $m\le d$ in the chosen list of Theorem 1 take the following parameters. The letter $q$ in this section denotes a saving parameter, independent of the number of boxes in Theorem 2.

| $d$ | $\beta_0$ | $\delta$ | $q$ | $Y$ | $Z_0$ | $X$ |
|---|---:|---:|---:|---:|---:|---:|
| $\ge3$ | $1-1/d$ | $1/\ell$ | $\delta$ | $T^{m/2+\delta/16}$ | $YT^{\delta/16}$ | $T^{\delta/1000}$ |
| $2$ | $1/2$ | $b$ | $b^2$ | $T^{m/2+b/16}$ | $YT^{b/16}$ | $T^{b/1000}$ |
| $1$ | $1/2$ | $b$ | $b$ | $T^{3/4}$ | $T^{4/5}$ | $T^{1/10}$ |

The number of open-strip zeros of these factors with ordinates in $[T/2,3T]$, counted with multiplicities, outside

$$
 |\beta-1/2|\le w,\qquad w=\beta_0-1/2+\delta
$$

is $\ll T\exp(-c U q)$. This applies to the union of the factors, hence covers the support of (1) there. In particular the high-degree saving is exponential in $U/\ell$. A saving only exponential in $U/\ell^2$ with an unspecified constant would not justify ignoring the exceptional set against weights of exponential size in $U/\ell^2$.

**Proof.** Write $s=\sigma+it$ with $\beta_0+\delta/2\le\sigma\le1+\delta/4$. The Dirichlet coefficients of $L$ and $1/L$ are majorized in modulus by $\tau_m$, the $m$-fold divisor function, by the local complete and elementary symmetric polynomials. We use $\sum_{n\le y}\tau_j(n)^2\ll_j y\log^{j^2-1}(2y)$. Indeed two weak compositions of a prime exponent into $j$ parts are the margins of at least one nonnegative integer $j\times j$ matrix, so $\tau_j^2\le\tau_{j^2}$, and summing the latter by convolution proves the estimate.

Use the weight and polynomial

$$
 V(v)=\frac1{2\pi i}\int_{(2)}e^{z^2}v^{-z}\frac{dz}{z},
 \qquad S(s)=\sum_{n\le Z_0}a_L(n)n^{-s}V(n/Y).
$$

Shifting to $-1$ gives $V(v)=1+O(v)$ for $v\le1$, and shifting to $(\log v)/2$ gives $V(v)\ll e^{-(\log v)^2/4}$ for $v\ge e^2$. In between it is bounded. Truncation costs $O(T^{-100})$ by unit shells in $\log(n/Y)$ starting at $\log(Z_0/Y)$. A shell starting at $j$ costs at most $\exp(-j^2/4+O_d(U+j+1))$ even using the divisor bound and omitting $n^{-\sigma}$. The negative quadratic beats $O_d(U)$ and the linear shell cost since for $d\ge2$ we have $(\delta U)^2/U\to\infty$, and for $d=1$ the starting point is $U/20$.

For $I\subset[T/4,4T]$ let $\|\cdot\|_{p,I}$ be the unnormalized vertical norm and enlarge $I$ by $U$ at both ends to $I^+$. In the Mellin integral of $L(s+z)Y^z e^{z^2}/z$ shift from 2 to $1-2\sigma$ **only between heights $\pm U$**. The discarded tails on the initial line and the two horizontal pieces are $O(T^{-100})$ by Gaussian decay and the strip bounds. The only possible pole crossed is at $z=0$, even for a Dedekind zeta, since $|\Im(1-s)|=t>U$. On the new line $z=1-2\sigma+iv$ the denominator has modulus at least $2\sigma-1\ge\delta$. Stirling and the functional equation bound the reflected value at $1-\sigma+i(t+v)$ by $O(T^{m(\sigma-1/2)})|L(\sigma+i(t+v))|$ for $|v|\le U$. Thus by the integral triangle inequality

$$
 \|L-S\|_{2,I}\le
 C\delta^{-1}(T^{m/2}/Y)^{2\sigma-1}
 \|L\|_{2,I^+}+O(T^{-90}).
 \tag{10}
$$

Put $Q_0=Uq$. The three multipliers in (10), apart from $C\delta^{-1}$, are bounded respectively by $e^{-Q_0/48}$, $e^{-Q_0/16}$ and $e^{-Q_0/4}$. Indeed $2\sigma-1\ge1/3$ in the first row and $2\sigma-1\ge b$ in the other two. In all rows $\delta^{-1}\le U$ and $Q_0\ge K_0\ell$ eventually. In the first row this last inequality holds for any fixed $K_0$.

The length bound is $(XZ_0)^{(2-2\sigma)_+}\le T^{1-\delta/2}$. For $d\ge2$ and $\sigma<1$ its exponent is at most

$$
 (d/2+0.126\delta)(2/d-\delta)
 =1-(d/2-0.252/d)\delta-0.126\delta^2\le 1-\delta/2 .
$$

For $d=1$ use $XZ_0=T^{9/10}$ and $2-2\sigma\le1-b$. In particular a polynomial of length $N\le XZ_0$ with coefficients before $n^{-s}$ bounded by $C\tau_{2m}(n)$ has squared norm $\ll U^{O_d(1)}(T+N^{(2-2\sigma)_+})$ on $I$, by the mean value inequality and dyadic summation. This gives $\|S\|_{2,I}\ll\sqrt T\,U^{O_d(1)}$.

For clarity, fix $K_0$ large enough that the full multiplier in (10) is at most $e^{-Q_0/100}$. Starting with $I_0=[T/3,7T/2]$, iterate (10) using $\|L\|_2\le\|S\|_2+\|L-S\|_2$ for $\lceil U\rceil$ enlargements. They use $O(U^2)$ extra height. The last norm is polynomial in $T$, multiplied by at most $e^{-U Q_0/100}$. The intermediate bounds form a geometric sum. Thus $\|L-S\|_{2,I_0}\ll \sqrt T\,U^{O_d(1)} e^{-Q_0/100}$ including the negligible contour errors.

Let $P_X$ be the reciprocal series cut at $X$. We have $\|P_X\|_{2,I_0}\ll\sqrt T\,U^{O(1)}$. The coefficients of $SP_X-1$ before $n^{-s}$ are $\ll\tau_{2m}(n)$, improved by a factor $n/Y$ for $n\le X$. Indeed subtract the exact inverse convolution there, including at $n=1$. The same mean value estimate gives

$$
 \|SP_X-1\|_{2,I_0}^2
 \ll T U^{O(1)}\left((X/Y)^2+X^{1-2\sigma}+T^{-\delta/2}\right).
$$

The $T$-part for $n>X$ uses the dyadic sum with exponent $1-2\sigma$, losing at most powers of $U$ since $\delta^{-1}\le U$. The $n$-part uses the length bound. The three rows give $X^{1-2\sigma}\le e^{-Q_0/3000},e^{-Q_0/1000},e^{-Q_0/10}$ respectively. Both $(X/Y)^2$ and $T^{-\delta/2}$ are at most $e^{-Q_0/2}$. Use **first** absolute moments for the product,

$$
 \|LP_X-1\|_{1,I_0}
 \le\|L-S\|_{2,I_0}\|P_X\|_{2,I_0}
   +|I_0|^{1/2}\|SP_X-1\|_{2,I_0}
 \ll T U^{O_d(1)} e^{-Q_0/6000}.
 \tag{11}
$$

This avoids a supremum loss from the long reciprocal in the thin strip.

Integrate (11) over $\sigma$. At every zero to the right of $\beta_0+\delta$ in the stated height block, $|LP_X-1|=1$. Its disk of radius $\delta/8$ lies in the rectangle since $\beta\le1$. Submean gives an integral at least $\pi\delta^2/64$. Even with multiplicity the disk overlap is $O(U)$ by Jensen as in Section 2.3. Integration is over a bounded width. The loss from overlap and inverse area is $O(U\delta^{-2})\ll U^3$. Reflection gives the same estimate on the left. Thus the total count is $\ll T U^{A} e^{-Q_0/6000}$ for a fixed $A$. Increasing $K_0$ to make $A\ell\le Q_0/12000$ gives the assertion with, for example, $c=1/12000$. We may further increase $K_0$ in Section 5.

## 4. Resonance and localization in a strip of fixed width

### 4.1. A finite product comparison

Write $\langle\cdot\rangle_J$ for the uniform average on $J$. For a polynomial in $z_p,\bar z_p$ substitute $z_p=p^{-it}$. If every monomial has frequency $\log(a/b)$ with positive integers $a,b\le Y_1$, its average differs from the expectation under independent uniform circles by at most $O(Y_1/T)$ times the sum of the absolute coefficients. Indeed nonzero frequencies have modulus $\ge 1/Y_1$ by integration of $1/u$, and the zero frequencies are exactly the constant monomials on the torus by unique factorization. The same bound holds uniformly for translations chosen independently of the averaging variable $t$, since they only change phases.

Take $d\ge3$, $x$ as in Theorem 1, $\lambda=\log x$, and use

$$
 g(z)=e^{-z^2}\cos(\lambda z),\qquad
 \widehat g(\xi)=\tfrac{\sqrt\pi}2
  (e^{-(\xi-\lambda)^2/4}+e^{-(\xi+\lambda)^2/4}).
$$

Take all good primes of a class with $|\chi(\mathcal C)|\ge1$ in $[x,ex]$, denoted by $\mathcal P$. For a fixed non-normalized difference the same lower bound follows from integrality. Weight height by

$$
 W(t)=\prod_{p\in\mathcal P}(1-\operatorname{sgn}(\chi(\mathcal C))\cos(t\log p)).
$$

It is nonnegative, with supremum and coefficient norm at most $\exp(O(x/\log x))$, and $\prod_{p\in\mathcal P}p\le e^{O(x)}$. Cut the prime polynomial in (9) at $k\log p\le100\ell$. The tail is $O(e^{-c\ell^2})$ by grouping prime powers in shells $j\le k\log p<j+1$, with cost $O((j+1)e^{j/2})$ before the Fourier factor. The truncated coefficient norm is $e^{O(\ell)}$. For $W$ times up to two copies of the cut polynomial we may take $Y_1\le\exp(Cx+200\ell)$, with coefficient norm $\le\exp(Cx/\log x+O(\ell))$. For $c_1$ sufficiently small this gives absolute error $O(T^{-1/2})$. In particular $\langle W\rangle_J=1+o(1)$. Restore a uniform tail under this normalized nonnegative weight or use the cut polynomial throughout.

Under the corresponding product probability each chosen prime has mean $-\operatorname{sgn}(\chi(\mathcal C))/2$ for $z_p$ and zero for higher positive powers. The mean of the cut prime polynomial is therefore

$$
 \frac{|\chi(\mathcal C)|}{2\pi}\sum_{p\in\mathcal P}
 \frac{\log p}{\sqrt p}\widehat g(\log p)\gg\sqrt x
$$

by (8) and the uniform positive lower bound for $\widehat g$ on $[\lambda,\lambda+1]$. The variance of the cut polynomial is $O(1+\lambda)$, since each prime density is at most 2 and the uniform second moment of a prime block is bounded by the sum of squares of its coefficients. For $k=1$ sum $(\log p)^2|\widehat g(\log p)|^2/p$ in unit log shells by Chebyshev, giving $\ll\sum_{j\ge0}(j+1)e^{-c(j-\lambda)^2}$. For $k\ge2$ the unweighted square sum already converges. The $O(1)$ deterministic terms of (9) are harmless, including the remote poles whose tests are $\ll e^{\lambda/2-(t-\tau)^2}$.

The first two moment comparisons also give the centered second moment up to $o(1)$ since the mean is $e^{O(\ell)}$. Chebyshev's inequality gives $B_g(t)\gg\sqrt x$ with height weight probability at least $1-O((1+\lambda)/x)-o(1)$. Choose $x_0$ large enough for the uniform supply of primes from (8), for domination of the deterministic terms and for this probability to be bounded away from zero throughout the extended range.

Exclude centers within $2U^4$ of the exceptional ordinates of Section 3. The weighted cost is
$\ll U^4\exp(C x/\log x-c U/\ell)=o(1)$ by taking $2C c_1<c/2$. Indeed $x/\log x\le c_1 U/\log(c_1 U)$ by monotonicity, and $\log(c_1 U)\sim\ell$. This choice is in addition to the length restriction on $c_1$. Consequently the remaining successful centers have Lebesgue measure $\gg T\exp(-C x/\log x)$.

### 4.2. One detection suffices

At any such center form unit bins $I_j=t+[j-1/2,j+1/2)$, $j\in\mathbb Z$, with masses $M_j=E_+(I_j)+E_-(I_j)$. Put $\delta_j=1+|j|/20$ and $P=\max_j M_j/\delta_j$, attained because of logarithmic local growth. At distance at most $U^4$ from $t$ the test is bounded by $e^{1/4+w\lambda}e^{-(\gamma-t)^2}$. Beyond this use $1/2$ for $w$ and the unit count, giving $o(1)$ even after the factor $e^{\lambda/2}$. As $\sum_j\delta_j e^{-((|j|-1/2)_+)^2}<\infty$,

$$
 P\gg \sqrt x\, e^{-w\lambda}\gg x^{1/d}.
 \tag{12}
$$

Here $w=1/2-1/d+1/\ell$ and $x^{-1/\ell}\ge e^{-1}$ for $c_1\le1$. The lower bound is for total variation in a bin. We next force both signs.

Choose a maximizing index $j$. Then $M_{j+k}\le\delta_k M_j$ since $\delta_{j+k}\le\delta_j\delta_k$. Also $|j|\ll U/P$ since $P\delta_j\ll U+\log(2+|j|)$ and $P$ is large (choose $x_0$ large in the extended range). This choice absorbs the tails without requiring detections at a sequence of adjacent samples.

Use $a=12/5$ and $h(z)=\operatorname{sech}(az)$ at $v=t+j$. Its transform is $(\pi/a)\operatorname{sech}(\pi\xi/(2a))$, obtained by shifting the Fourier contour by $i\pi/a$ and taking the residue at $i\pi/(2a)$. Since $\pi/(2a)>1/2$, the test is regular beyond the half strip and the prime series converges absolutely even with the crude trace bound. Equation (9) and degree cancellation give $|B_h(v)|\ll1$. For $|y|\le1/2$,

$$
 \Re h(u+iy)=\frac{\cosh(au)\cos(ay)}{\sinh^2(au)+\cos^2(ay)}
 \ge\frac{\cos(6/5)}{\cosh(au)},\qquad
 |h(u+iy)|\le\frac{1}{\cos(6/5)}<3.
$$

On $I_j$ the lower bound exceeds $23/120$, using $\cos(6/5)>0.36$ and $\cosh(6/5)<1.82$. Outside the three bins $I_{j-1},I_j,I_{j+1}$ we have $|u|\ge3/2$, so $|h(u+iy)|\le1/|\sinh(au)|\le 2.01e^{-a|u|}$ since $2/(1-e^{-36/5})<2.01$. The absolute exterior contribution is at most

$$
   4.02M_j\sum_{k\ge2}(1+k/20)e^{-a(k-1/2)}
   <\frac{4.02}{36}\left(\frac{11}{10}\frac{11}{10}+\frac{11}{2000}\right)M_j < \frac{17}{120}M_j .
$$

Indeed put $r=e^{-12/5}<1/11$. The sum after factoring out $e^{-18/5}<1/36$ is $(11/10)/(1-r)+r/(20(1-r)^2)$. Both exponential bounds follow from the positive Taylor terms through degree 12. For $\cos(6/5)$ take the alternating lower sum through degree 6. For $\cosh(6/5)$ take the sum through degree 6 and add the degree-8 term times $1/(1-(6/5)^2/90)$ to bound the tail. The **sum** of the two nonnegative weighted masses on the three bins is at least $23M_j/120$, and their **difference** in modulus is at most $17M_j/120+O(1)$. Use (12) to make the last $O(1)$ at most $M_j/120$.

For $x\ge\ell$ this follows for large $T$. In the extended range, take the fixed $x_0$ sufficiently large for this inequality, since $M_j\gg x_0^{1/d}$ there. Each weighted mass is at least $(23-18)M_j/240$, hence each unweighted mass is at least $M_j/144$ on the triple by the kernel bound 3. The central bin has at least $M_j/2$ of one sign. The two pairs consisting of the center and one neighbor cover the triple. At least one pair has $\ge M_j/288$ of the other sign. Both masses in that pair are at least $M_j/288$. Its length is two and its distance from $t$ is $O(U)$.

We use the following packing argument throughout. If successful centers have measure $V$ and the output lies within distance $D_0>0$ of its center, choose a maximal family at mutual distance at least $3D_0$. It is finite on $J$, and intervals of radius $3D_0$ cover the good set. Thus there are at least $V/(6D_0)$ disjoint outputs. We always have $D_0=o(T)$. Here the loss $O(U)$ is absorbed whenever $x/\log x\ge\ell$.

For the full range repeat the same argument with $\delta_j=e^{|j|/100}$. It is still submultiplicative and summable against the Gaussian bin majorant. The implied constant in (12) can change, so take $x_0$ large enough for both choices of penalty. In the exterior estimate the numerical coefficient is now bounded by
$4.02 e^{2/100}/(36(1-e^{1/100}/11))<17/120$, using $e^v\le1/(1-v)$ for $0<v<1$.
The maximizing index satisfies $P e^{|j|/100}\ll U+\log(2+|j|)$, hence $|j|\ll\ell$. Indeed $P\ge1$ for our choice of $x_0$, and a constant times $\log(2+|j|)$ is at most half the exponential plus a fixed constant. This proves the stated bound with the divisor $\ell$ for every $x_0\le x\le c_1 U$, and for $x\ge\ell$ the divisor is absorbed since $x/\log x\ge\ell/\log\ell\gg\log\ell$. This proves the first part of Theorem 1.

## 5. Thin strips

### 5.1. Transferring a truncated product

We give details of the comparison used here and for Theorem 2. Fix $\kappa=1/100$. The proof holds unchanged for any smaller fixed positive $\kappa$, as used in Section 7.3. In independent uniform circles let

$$
 P(z)=\prod_p(1+r_p z_p),\qquad S=\sum_p|r_p|^2,\qquad
 D_0=\mathbb E|P|^2=\prod_p(1+|r_p|^2)
$$

with only finitely many nonzero $r_p$. Under the full probability density $|P|^2/D_0$ the circles remain independent, the individual densities are $\le2$, and

$$
 \mathbb E_* z_p=\overline{r_p}/(1+|r_p|^2),\qquad
 \mathbb E_* z_p^k=0\quad(k\ge2).
 \tag{13}
$$

At height write $P_n$ for the sum of the terms of total degree at most an integer $n\ge0$, where $n\max_{r_p\ne0}\log p\le\kappa U$. If the set is empty use $P_n=1$. Direct expansion gives

$$
 \|P\|_4^4,\ \|P_n\|_4^4\le e^{4S},\qquad
 \|P-P_n\|_4^4\le e^{-4n+4e^2 S}.
$$

Indeed take absolute values in the constant term and for each of the four tail monomials of degree $m>n$ insert $e^{m-n}$, an upper bound for 1. The local fourth moment of $1+r z$ is $1+4|r|^2+|r|^4$. The resulting product uses $1+4x+x^2\le e^{4x}$ at $x=|r_p|^2$ or $e^2|r_p|^2$. Hence

$$
 \big\||P|^2-|P_n|^2\big\|_2\le 2 e^{-n+(1+e^2)S}.
 \tag{14}
$$

Take $S=o(U)$ and $(1+e^2)S\le n/2$. For any real prime polynomial $Q$ of the shape in (9) cut at $k\log p\le\kappa U$, and constant real target $m_0$, suppose $\|Q-m_0\|_4^2\ll V_0$ in uniform circles, $1\le V_0=U^{O(1)}$, and its coefficient norm is $\le T^{\kappa/2+o(1)}$. With $W(t)=|P_n((p^{-it})_p)|^2$,

$$
\begin{aligned}
 \langle W\rangle_J&=D_0+O(e^{-n/2})+o(1),&
 \langle W^2\rangle_J&\le e^{4S}+o(1),\\
 \langle W(Q-m_0)^2\rangle_J
 &=D_0\,\mathbb E_*(Q-m_0)^2+O(V_0e^{-n/2})+o(1).
\end{aligned}
\tag{15}
$$

For the product replacement use (14) and Cauchy–Schwarz. For the height comparison, $P_n$ has distinct squarefree integer frequencies at most $T^\kappa$ in integer size and coefficient norm $\le T^{\kappa/2}D_0^{1/2}=T^{\kappa/2+o(1)}$ by Cauchy–Schwarz. In Section 4.1 use $Y_1=T^{4\kappa}$ and coefficient norm at most $T^{2\kappa+o(1)}$ after expansion. The $o(1)$ here is an absolute $O(T^{-1+6\kappa+o(1)})$, uniform in test translations. Here $|m_0|\le\|Q-m_0\|_4$ since $Q$ has uniform mean zero. The proof also works for squared complex moduli with the same bounds on the positive and negative frequencies and coefficient norm.

For the polynomials below the coefficient norm follows from Cauchy–Schwarz on the prime powers. If the individual prime blocks are uniformly bounded and the sum of their uniform second moments is $V$, their centered uniform sum has fourth moment $O(V+V^2)$, by expanding and observing that a singleton index has mean zero. The full tilted variance is $\le2V$ by (13) and independence.

In our uses $n$ is sufficiently large that $\langle W\rangle_J\ge1/2$ by (14)–(15) and $D_0\ge1$. Write $\mathbb P_W(E)=\langle W\mathbf1_E\rangle_J/\langle W\rangle_J$. Thus an excluded set of relative length $p_0$ has weight probability $\ll e^{2S}\sqrt{p_0}$. Conversely probability $\gg1$ implies ordinary measure $\gg T e^{-4S}$. These two applications of Cauchy–Schwarz avoid any comparison with the supremum of the full product.

### 5.2. A detector with controlled sign off the line

Let $F$ have transform $\widehat F(v)=\sqrt\pi\,e^{-v^2/4}/\cosh v$, with inverse convention $1/(2\pi)$. It is real even and entire. Then

$$
 \Re F(u\pm i)=e^{-u^2},\qquad
 |F(u+iy)|\ll e^{-|u|},\qquad
 \Re F(u+iy)\ge0 \quad (|y|\le1)
$$

where the middle estimate is on the same strip. The first follows by inserting $\cosh v$ for the real part. For decay shift the Fourier contour to $\Im v=\operatorname{sgn}(u)$, inside the first poles. The minimum principle on rectangles tending to the strip proves the sign.

Put $P_0=40\sqrt\ell$, $A_0=U^2$ and

$$
 f(z)=e^{-(z/A_0)^2}\frac1{2\pi}
       \int_{-P_0}^{P_0}\widehat F(v)e^{ivz/b}\,dv .
 \tag{16}
$$

On $z=u+iy$, $|y|\le b$, the omitted integral before damping is $O(U^{-300})$ since $e^{|v|}/\cosh v\le2$ and $e^{-P_0^2/4}=U^{-400}$. Taking account of the damping phase $-2uy/A_0^2$ gives

$$
 |f(z)|\ll e^{-|u|/b}+U^{-300},\qquad
 \Re f(z)\ge-C(U^{-4}|u|e^{-|u|/b}+U^{-300}).
 \tag{17}
$$

Retaining the damping on the error gives $\|f\|_1\ll b+A_0 U^{-300}$. On the full half strip use
$|f(u+iy)|\ll\exp(P_0/(2b)-u^2/U^4)$, where $P_0/b=o(U)$ uniformly in (3). Even the degree-one lower endpoint gives $P_0/(bU)\le40/(K_0\sqrt\ell)$. For each fixed choice of parameters, damping also gives the required decay on a slightly larger strip for (9).

Exclude $t$ within $2U^4$ of any exceptional ordinate of Section 3. For $v=t,t+4b\ell$ and $I(v)=v+[-3b\ell/2,3b\ell/2)$ one obtains

$$
 \pm B_f(v)\le C E_\pm(I(v))+o(1).
 \tag{18}
$$

Indeed out to distance $U^4$ from $v$ the negative part of the real kernel costs $O(U^{-3}+U^5 U^{-300})$ in total by unit shells and $b\le1$. For example the suprema of $|u|e^{-|u|/b}$ on successive unit shells have bounded sum. The absolute cost outside $I(v)$ there is $O(Ue^{-3\ell/2}+U^5 U^{-300})$. Beyond $U^4$ the full-strip estimate gives $o(1)$ even with logarithmically growing unit counts. These estimates include all multiplicities.

The Fourier transform of (16) is the convolution of $b\widehat F(b\xi)\mathbf1_{|b\xi|\le P_0}$ with the probability density $A_0 e^{-A_0^2\xi^2/4}/(2\sqrt\pi)$. Consequently

$$
 0\le\widehat f(\xi)\ll b e^{-c(b\xi)^2},\qquad
 \widehat f(\xi)=b(\widehat F(b\xi)+O(b/A_0))\quad(2\le b\xi\le3).
$$

For the approximation use the bounded derivative and the distance from the cutoff. Beyond $P_0/b+2$ in absolute frequency there is also the bound $O(b\exp(-c A_0^2(|\xi|-P_0/b)^2))$ by the Gaussian tail. Thus (9) may be cut at $k\log p\le P_0/b+2=o(U)$ with pointwise $o(1)$ error. Use shells of width one **starting at the cutoff**, so that the shell at distance $j\ge0$ above it costs $\ll b(P_0/b+j+3)\exp((P_0/b+2+j)/2-cA_0^2(2+j)^2)$ by Section 4.1. The resulting $Q$ has bounded prime blocks and sum of squared coefficients $\ll1$. Indeed first powers cost at most $C b^2\sum_{j\ge0}(j+1)e^{-c(bj)^2}$ and higher powers cost $O(1)$ by absolute square summation. The deterministic terms of (9) are $O(1)$.

### 5.3. Two means and their exceptional set

For the bias take just the good primes in the chosen class with $2\le b\log p\le3$. Write $c_p=-\chi(\mathcal C)(\log p)\widehat f(\log p)/(\pi\sqrt p)$ and use

$$
 r_p=H c_p(1-e^{-4i b\ell\log p})
 \tag{19}
$$

on these primes and zero elsewhere. The real Gram matrix of the two vectors $(c_p)_p,(c_p e^{-4i b\ell\log p})_p$ has diagonal $g_0+o(1)$ and off-diagonal $o(1)$, with

$$
 g_0=\frac{\alpha\chi(\mathcal C)^2}{\pi^2}\int_2^3 z\widehat F(z)^2\,dz
 \gg1 .
$$

In fact, after the uniform transform approximation the weights against the measure in (8) have the form $b\,h(b\log p)/p$ where $h,h'/(1+\ell)$ are bounded. In detail let $y$ vary from $e^{2/b}$ to $e^{3/b}$. The derivative of $b\,h(b\log y)/y$ is $b(b h'-h)/y^2$ with the functions evaluated at $b\log y$. Integrating it against the error in (8) and including the boundary terms gives $O_N((1+\ell)b^N)$, which is $o(1)$ for $N>1$. The error from replacing $\widehat f$ by $b\widehat F$ on this band is $O(b/A_0)$ by the bounded diagonal sum. The main integral is as displayed, with an additional factor $\cos(4\ell z)$ off the diagonal, costing $O(1/\ell)$ by integration by parts. All errors are uniform for (7).

We have $\max|r_p|\ll\sqrt U e^{-1/b}=o(1)$ and $S\ll H^2$. By (13) the two means are $(g_0+o(1))H$ and $-(g_0+o(1))H$, since the denominators cost $O(H\max|r_p|^2)$ by Cauchy–Schwarz. The variances are bounded. Take $n=\lfloor\kappa U b/3\rfloor$. Since $b^d\le b$, choose $c_2$ small enough for (14)–(15), with $n\gg H^2$ and $n\to\infty$ uniformly, since $Ub\ge K_0\ell$ and $n\ge\kappa Ub/4$ eventually. Also $S=o(U)$ by $b\le1/\ell$, and $n(3/b)\le\kappa U$. Both test cutoffs here and in Section 5.4 are $o(U)$. The fourth moment condition holds with $V_0\ll1+H^2$. Under the normalized height weight, by (15) with the exact model means and Chebyshev, both prescribed signs of size at least $g_0H/2$ hold except with probability $O(H^{-2})+o(1)$, increasing $H_0$ for bounded deterministic errors. Negating all biases reverses the signs.

Section 3 and (15) bound the weight probability of the excluded centers by

$$
 \ll e^{2S}(U^4 e^{-cU b^d})^{1/2}=o(1)
$$

since $S\le C_s H^2$ for fixed $C_s$. Choose $c_2$ so that $2C_s c_2^2\le c/4$ as well as satisfying the truncation restriction, and take $K_0$ so large that $U^2e^{-cK_0\ell/4}=o(1)$. Thus (18) holds with the required signs on a set of measure $\gg T e^{-C H^2}$. The two intervals begin at $t-3b\ell/2$ and $t+5b\ell/2$. Their lengths are $3b\ell$ with a gap of $b\ell$. Packing with radius $6b\ell$ proves the ordered assertion.

### 5.4. Removing the logarithm from the length

Use a second test under the **same** bias. For a large fixed $D\ge2$ take $h$ equal to (16) with $b$ replaced by $Db$ and all other parameters unchanged. Section 5.2 applies with this fixed dilation. In particular for $|y|\le b$,

$$
 |h(u+iy)|\ll e^{-|u|/(Db)}+U^{-300},\qquad
 \Re h(u+iy)\ge-C(U^{-4}|u|e^{-|u|/(Db)}+U^{-300}).
 \tag{20}
$$

For $|u|\le b/2$ and $|y|\le b$ the real weight is $\ge a>0$ uniformly for large $D$, since $F(0)>0$ by Fourier inversion and $|(u+iy)/(Db)|\le2/D$. The full-strip bound with $P_0/(2Db)$ in the exponent controls remote zeros. Cut at $P_0/(Db)+2$ as in Section 5.2. The prime square sum is $O_D(1)$, with the same fourth moment control. Although $Db$ may exceed $1/\ell$, the estimates for the test use only $Db=o(1)$ and $P_0/(Db)=o(U)$. Keep the original bias and its original truncation degree. On the bias band $2\le b\log p\le3$, the transform of $h$ is bounded by $C Db e^{-c D^2}$ by the convolution estimate with absolute constants. Consequently the prime mean under (13) is at most $C H D e^{-cD^2}$ in absolute value at **every** translate. Indeed $|r_p|\ll H/\sqrt p$ there and $b\sum_{\log p\le3/b}(\log p)/p\ll1$.

Denote $v_j=t+jb$, $I_j=v_j+[-b/2,b/2)$ and $\delta_j=e^{|j|/(2D)}$. Fix small $\eta>0$, then $D$ large enough that the prime mean is bounded by $\eta H/4$. Equations (15), (9) and Chebyshev give

$$
 |B_h(v_j)|\le \eta H\delta_j\qquad (|j|\le U^2)
 \tag{21}
$$

simultaneously except for weight probability $\ll_D1/(\eta H)^2+o(1)$ by summing $\delta_j^{-2}$. In (15) use the exact translated prime mean as target. The replacement error is $O_D((1+H^2)e^{-n/2})+o(1)$, uniformly bounded since $n\gg H^2$. The second moment about this target is bounded uniformly in the shifts and the deterministic terms are bounded. After increasing $H_0$, the deterministic terms and model mean together cost at most $\eta H/2$. The sum of the failure probabilities uses $\sum_{j\in\mathbb Z}e^{-|j|/D}<\infty$. Take $H_0$ large enough and keep the good centers from Section 5.3 satisfying (21).

Maximize $P=\max_j M_j/\delta_j$ with $M_j=E_+(I_j)+E_-(I_j)$. The detection at $t$ in (17)–(19) implies $P\ge c_*H$, with $c_*>0$ independent of $D\ge2$, since the main bound costs $\ll P\sum_j\delta_j e^{-|j|}\ll P$ and the summed errors are $o(1)$. A maximizing $j$ satisfies $c_*H e^{|j|/(2D)}\le M_j\ll U+\log(2+|j|)$ by the unit count, so $|j|\ll_D\ell$ as in Section 4.2. In particular (21) applies there. Also $M_{j+k}\le\delta_k M_j$ by submultiplicativity. At distances $\le U^4$ from $v_j$ all divisor points are still in the thinner strip. By (20) the total cost there of the negative part of the real kernel is $o(1)$ by the unit count. The absolute contribution from $|k|>N$ there costs at most

$$
 C M_j \sum_{|k|>N} e^{-|k|/(2D)}+o(1).
$$

Farther points contribute $o(1)$ by full-strip damping. Choose $\eta\le ac_*/8$ first, then $D$ as above and $N$ fixed so this displayed main term is at most $aM_j/8$. On the $2N+1$ retained bins use the positive part of the real weight. The weighted masses sum to at least $aM_j$ and their difference has modulus at most $aM_j/2$ since (21) costs $\eta H\delta_j\le\eta M_j/c_*$ and the exterior and negative-part costs are at most $aM_j/8+o(1)$. Each unweighted mass there is therefore $\gg M_j\gg H$. The span is $(2N+1)b$ and the displacement from $t$ is $O(b\ell)$. The good measure remains $\gg T e^{-C H^2}$. Packing proves (4) with $C_*=2N+1$ by Section 4.2. For $H\ge c_3\sqrt{\log\ell}$ we have $\log\ell\le H^2/c_3^2$, so $\ell^{-1}$ can be absorbed in the exponential. This completes Theorem 1.

## 6. Proof of the sharp pattern theorem

### 6.1. Obtaining the logarithmic covariance

In addition to (9) and the line condition for the individual coordinates, use the following pair input. On good primes the tensor with the dual of coordinate $h$ has first trace $a_i(p)\overline{a_h(p)}$, all inverse roots are bounded by one in modulus, and the finite part of the tensor $L$-function continued to a neighborhood of 1 has order $-\mathbf1_{i=h}$ there. The latter means a simple pole on the diagonal and holomorphic nonvanishing off it. Section 8 explains exactly why this holds. It permits other singularities at a fixed nonzero vertical displacement. In particular the list can include different imaginary twists of one representation.

Taking the Euler logarithm on the right gives

$$
 \sum_{p\ {\rm good}}\frac{a_i(p)\overline{a_h(p)}}{p^s}
   =\mathbf1_{i=h}\log\frac1{s-1}+G_{ih}(s)
 \tag{22}
$$

with $G_{ih}$ holomorphic in a disk about 1. Powers $k\ge2$ converge normally there in a sufficiently small disk, the finitely many bad factors are regular and nonzero in $\Re s>0$, and one chooses the branch of the remaining logarithm matching on the right.

Write $x_p=\log p/L$. For fixed $\omega\in\mathbb R$, $1\le A<B$, $LA$ sufficiently large, we have uniformly

$$
 \sum_{A\le x_p\le B}^{\rm good}
 \frac{a_i(p)\overline{a_h(p)}}p e^{i\omega x_p}
 =\mathbf1_{i=h}\mathbf1_{\omega=0}\log(B/A)+O_\omega(1)
 \tag{23}
$$

provided $|\omega|/L$ is sufficiently small for the disk. Indeed replace the cutoff by $e^{-x_p/B}-e^{-x_p/A}$. Chebyshev gives $\sum_{x_p\le y} x_p/p\ll y$ and $\sum_{y<x_p\le2y}1/p\ll1$ by partial summation or the first bound. Below $A$ the error is $O(x_p/A)$, inside it is $O(x_p/B+e^{-x_p/A})$, and above $B$ it is $O(e^{-x_p/B})$. The total with weight $1/p$ is $O(1)$ by dyadic shells. Apply (22) at $1+(1/B-i\omega)/L$ and $1+(1/A-i\omega)/L$. The difference of the singular logarithms has the claimed form.

For $\omega\ne0$ the singular difference on the diagonal is

$$
 \log(1/A-i\omega)-\log(1/B-i\omega)
$$

using the branch in the right half-plane. Its modulus is bounded in terms of $\omega$ since $1/A,1/B\in(0,1]$. The bound need not be uniform as $\omega\to0$. All frequencies $\omega$ used below are differences of fixed endpoints.

There is a qualification for **bounded** $L$ with nonzero $\omega$. A twist can give a pole at $1-i\omega/L$, so (23) cannot simply be continued to arbitrary such $L$. We use (5) only with $L$ above a fixed threshold $L_{\min}\ge1$ chosen so that $|\omega|/L_{\min}$ lies in the inner half of every required disk for every endpoint difference. For the Artin family the threshold may be 1 by the absence of any other singularity or zero on the compact piece of the line in question, using small disks there for nonzero shifts bounded away from zero. For general cuspidals this threshold must be part of the range. It is independent of $T$ and of the target array.

For example take the two unitary rank-one functions $\zeta(s)$ and $\zeta(s+i)$ with the usual norm twist, and boxes $[0,1]$ and $[1,2]$. At $L=1$ the second function in the first box counts exactly the first function in the second box. Their main terms also agree. Despite independence of the two incidence vectors, targets $+1$ and $-1$ for these two entries would be impossible for $\epsilon<1$. Section 8.2 specifies the normalization for this example.

### 6.2. Resolving the endpoints

Let $\operatorname{sinc} z=\sin z/z$ with its removable value at zero. Use bandwidth $B=\kappa U$ for now. Let

$$
 K_1(z)=c\,\operatorname{sinc}^4(z/4),\qquad
 E(z)=C_1\big(\operatorname{sinc}^2(z/2)+\operatorname{sinc}^2((z-\pi)/2)\big)
$$

with $\int K_1=1$ and $C_1$ large. These entire functions are nonnegative on the real axis with Fourier support in $[-1,1]$ by interval convolution. Also $\widehat K_1(w)=1+O(|w|)$ by the finite first absolute moment, and $E(u)\gg C_1/(1+u^2)$ for real $u$. Use the tests

$$
 f_j=\mathbf1_{[a_j/L,b_j/L]}*(B K_1(B\,\cdot)),\qquad
 e_c(u)=E(B(u-c/L)).
$$

For real $u$ the mass of the smoothing kernel crossing an endpoint $c/L$ is $O((1+B|u-c/L|)^{-3})$ by integrating the quartic tail. At the endpoint itself the discrepancy is at most one. Hence

$$
 |\mathbf1_{[a_j/L,b_j/L]}(u)-f_j(u)|\le e_{a_j}(u)+e_{b_j}(u).
 \tag{24}
$$

This use of real ordinates in the test is essential. By the line condition we can sum (24) at the actual zero arguments in (9).

For $g=f_j$ or $e_c$, uniformly also for $1\le B\le\kappa U$ with $B/L\ge1$, (9) gives

$$
 \sum_{\gamma_i}g(\gamma_i-t)=\frac{d_i U}{2\pi}\widehat g(0)+Q_{i,g}(t)+O(1),
 \qquad t\in J,
 \tag{25}
$$

where $Q$ stops at $k\log p\le B$. In fact the gamma and conductor density differs from $d_i U$ inside the integral of (9) by $O(1)$ for $|u|\le T/2$. On the complement use $O(U+\log(2+|u|))$ against the uniform quadratic tails. Both tests have bounded real $L^1$ norm since $L,B\ge1$. The conductor and the variation of $\log((t+u)/(2\pi))$ on the central range therefore cost only $O(1)$. The poles contribute $O(e^{B/2}T^{-2})$ from the sinc formulas, and the test integrals are $(b_j-a_j)/L$ and $O(1/B)$ respectively. In particular endpoint main terms cost $O(U/B)$.

Use $\mathrm i=\sqrt{-1}$. The first coefficient inside the real part of $Q_{i,f_j}$ is

$$
 C_{ij,p}=-\frac{a_i(p)}{\mathrm i\pi\sqrt p}
 (e^{-\mathrm i a_j x_p}-e^{-\mathrm i b_j x_p})\widehat K_1(\log p/B).
 \tag{26}
$$

The coefficients of the $k$th positive powers for boxes and endpoints respectively are bounded by

$$
 C p^{-k/2}\min(\log p/L,1/k),\qquad C p^{-k/2}\log p/B.
 \tag{27}
$$

The uniform sums of second moments of the real prime blocks are $O(\log(2+B/L))$ and $O(1)$. Indeed $k\ge2$ is summable in squares. For the first box powers split at $\log p=L$ and use the estimates in the proof of (23), summing dyadically above $L$. The first endpoint powers cost $\ll B^{-2}\sum_{\log p\le B}(\log p)^2/p\ll1$. Each block is uniformly bounded by geometric summation. The fourth moments and coefficient norms needed for (15) follow.

### 6.3. Prescribing all entries

Put $\mathcal D=I_r\otimes\mathcal B$ on arrays. Bias just the good primes

$$
 2L_*\le\log p\le R L_*=U/H^2 .
$$

Keep $B=\kappa U$ and take $H$ large enough that these lie inside the cutoff. For $\alpha=(i,j)$ define the real matrix
$G_{\alpha\beta}=\Re\sum_{p\in\mathcal P} C_{\alpha p}\overline{C_{\beta p}}$ on this set. Then

$$
 G=\pi^{-2}\mathcal D\log R+O(1)
 \tag{28}
$$

in operator norm. Replace $|\widehat K_1|^2$ by 1 at a cost $\ll\sum_{\log p\le U/H^2}\log p/(Bp)\ll1/(\kappa H^2)$. Use (23) with endpoints $2L_*/L,R L_*/L$. Their ratio is $R/2$, and the lower logarithmic prime cutoff $2L_*\ge2\ell$ tends to infinity. Equal-endpoint terms contribute their signed incidence products on the coordinate diagonal, and all others cost $O(1)$. For the bounded-$L$ Artin extension, on any remaining compact set of nonzero shifts the two evaluations in the smoothed proof differ by a bounded amount by regularity of the logarithmic derivative there. Here $\mathcal D$ is positive definite since $y^{\mathsf T}\mathcal B y=\|\sum_j y_j u_j\|_2^2$ is positive for $y\ne0$. Take $c_0$ so small that $R\ge c_0^{-2}$ ensures $G$ invertible with inverse norm $\ll1/\log R$ by positive definiteness of $\mathcal D$.

Take the real vector $w=G^{-1}Hv$ and $r_p=\sum_\alpha w_\alpha C_{\alpha p}$ on the chosen primes, zero otherwise. Then

$$
 S=H^2 v^{\mathsf T}G^{-1}v\ll H^2/\log R,\qquad
 |r_p|\ll H/(\sqrt p\log R),\qquad \max |r_p|=o(1).
 \tag{29}
$$

Indeed $\sqrt p\ge e^{L_*}\ge U$ and $H\ll\sqrt{U/\ell}$. Only first powers on the selected primes contribute to the means by (13). The leading box mean is $\Re\sum_{p\in\mathcal P} C_{\alpha p}\overline{r_p}=(Gw)_\alpha$. Thus the model mean for a box is $Hv_\alpha+o(H)$ since the denominator error is $\le(\max|r_p|^2)(G_{\alpha\alpha}S)^{1/2}$. The absolute mean for an endpoint is

$$
 \ll\frac{H}{B\log R}\sum_{\log p\le U/H^2}\frac{\log p}p
 \ll\frac1{\kappa H\log R}.
$$

Individual tilted variances are $O(\log(2+M))$ for boxes and $O(1)$ for endpoints.

Use (15) with $n=\lfloor\kappa H^2\rfloor$. Its length restriction holds by the upper prime cutoff. Decrease $c_0$ first so $(1+e^2)S\le\kappa H^2/4$, and take the minimum $H$ large. Then $S=o(U)$ and the truncation error with targets $Hv_\alpha$ and 0 is $O(e^{-n/2}(1+\log(2+M)+H^2))$. This is uniformly small, also when $H$ is a sufficiently large constant. In particular $e^{-n/2}H^2=O(1)$ even when $H$ does not tend to infinity. The normalized height second moments about the targets are $O(\log(2+M))+o(H^2)$ and $O(1)$ respectively.

The little-oh here comes from the mean approximation in (29) and vanishing height-comparison errors. Make $C_0$ large and then $M_0$ large enough that $\kappa M_0\ge1$ and $C_0^2\log(2+M)\le c_0^2 M$ for $M\ge M_0$. For $L<\ell$, $M_*=U/\ell$ eventually dominates $\log(2+M)$ too. Chebyshev and a union bound put each polynomial within $\epsilon H/6$ of its target with simultaneous weight probability at least $1/2$. Writing $Q_{ij}$ for the box polynomial, (24)–(25) give

$$
 |Z_{ij}-Q_{ij}|\le |Q_{i,e_{a_j}}|+|Q_{i,e_{b_j}}|+O(1+U/B).
$$

Here $U/B=1/\kappa$, so all three polynomial errors plus the deterministic error are within $\epsilon H$ once $C_0$ is sufficiently large. The last assertion of Section 5.1 gives the claimed measure by (29), and Section 4.2 gives the packing with radius a fixed multiple of $1/L$. This proves Theorem 2.

## 7. Fluctuations and a logarithmically exact range

Let $T\to\infty$ with $L_{\min}\le L\le U/M_0$ as in (5) and $M\to\infty$. Keep the hypotheses and independent intervals of Theorem 2, and let $\mathbb P_J$ denote uniform height probability. For fixed $v\ne0$ put
$Q_v=v^{\mathsf T}\mathcal D v$ and $I_v=v^{\mathsf T}\mathcal D^{-1}v$ with Euclidean array inner product. We have

$$
 \frac{\pi\sqrt2\,Z}{\sqrt{\log M}}
 \ \Longrightarrow\ \mathcal N(0,\mathcal D).
 \tag{30}
$$

For positive $H$ with $\sqrt{\log M}=o(H)$ and $H=o(\log M)$, and fixed $a>0$,

$$
 \log\mathbb P_J\{\langle v,Z\rangle\ge aH\}
 =-(1+o(1))\frac{\pi^2 a^2 H^2}{Q_v\log M}.
 \tag{31}
$$

In this same range, for the event $\|Z-Hv\|_\infty\le\epsilon H$ the negative log probability divided by $H^2/\log M$ has iterated lower and upper limits both $\pi^2 I_v$ as $\epsilon\downarrow0$ after $T\to\infty$. For distinct endpoints this constant is $\pi^2\|v\|_2^2/2$.

**Lower estimate.** In fact if $\sqrt{\log M}=o(H)$ and $H=o(\sqrt{M_*})$, the probability of that array event for every fixed $\epsilon>0$ is at least

$$
 \exp\left(-(1+o(1))\,\pi^2 I_v H^2/\log R\right).
 \tag{32}
$$

Use (28)–(29) for any fixed bounded target by changing the constants. Then $S\sim\pi^2 I_v H^2/\log R\to\infty$ and $S=o(n)$ since $R\to\infty$ and $n=\lfloor\kappa H^2\rfloor$. To keep the leading constant when removing the weight, put $A_j=\sum r_p^j z_p^j$ for $j=1,2$. In the tilted model $\mathbb E_*A_1=S+o(S)$ and $\mathbb E_*A_2=0$, with centered second moments at most $\sum|r_p|^{2j}$. These estimates about the exact model centers transfer with additive $o(1)$ in the normalized second moments by (14)–(15).

In detail, the uniform fourth moments about those centers are $O((1+S)^4)$ by expansion, the integer frequencies are at most $T^{2/H^2}\le T^\kappa$, and Cauchy–Schwarz bounds the coefficient norms as before. Indeed $S=o(n)$ makes any fixed power of $1+S$ times $e^{-n/2}$ tend to zero, and $S=O(U)$ suffices for the power saving in the height comparison. Thus the normalization error times any such polynomial in $S$ tends to zero. Thus on a set of weight probability $1-o(1)$,

$$
 A_1=S+o(S),\quad A_2=o(S),\quad Z=Hv+o(H).
$$

Here the final estimate follows from the proof of (6) since $\log M=o(H^2)$, and all little-oh tolerances can be chosen deterministic by Chebyshev. On that set

$$
 \log |P|=\Re(A_1-A_2/2)+O(S\max|r_p|)=S+o(S).
$$

Although the full product was too long to transfer, on $|w|=2$ the modulus of $\prod(1+w r_p z_p)$ is at most $\exp(2|A_1|+O(S))$ by expanding the logarithm. Summing Cauchy's coefficient estimates in $w$ for the terms of degree $>n$ now gives $|P-P_n|\le 2^{-n}\exp(O(S))=o(1)$ at $w=1$ at these heights. Since $\log D_0=S+o(S)$ and $\langle W\rangle_J=D_0+o(1)$, the normalized weight is at most $\exp(S+o(S))$ on the set. Integrating this upper bound there against uniform height probability gives $1-o(1)\le\exp(S+o(S))\mathbb P_J\{\|Z-Hv\|_\infty\le\epsilon H\}$.

This proves (32). In the range of (31), $\log R\sim\log M$ because $\log H=O(\log\log M)$ and $\log(M/M_*)=o(\log M)$, also when $L<\ell$. For $u=(1+\theta)a\mathcal D v/Q_v$ we have $\langle v,u\rangle=(1+\theta)a$ and $I_u=(1+\theta)^2a^2/Q_v$. Use this target in (32) with accuracy $<\theta a/\|v\|_1$ and then let $\theta\downarrow0$ for the lower probability bound in (31).

**Upper estimate.** For $B\le\kappa U$, $B/L\to\infty$, combine the box polynomials with coefficients $v_{ij}$ and add each of their two endpoint polynomials with coefficient $|v_{ij}|$. By (24)–(25) the resulting real polynomial $Q$ satisfies $\langle v,Z\rangle\le Q+O_v(1+U/B)$. Its uniform-circle variance is

$$
 V=\frac{Q_v}{2\pi^2}\log(B/L)+O_v(1).
 \tag{33}
$$

In (23) take the lower cutoff to be a sufficiently large **fixed** constant and the upper cutoff to be $B/L$. This also covers bounded $L$ since $LA$ can be made large uniformly, with the Artin extension of Section 6.1 if needed. Smaller frequencies cost $O(1)$ by (27), as do higher powers. The cutoff-factor error and endpoint cross terms are $O(1)$ by $\sum_{\log p\le B}\log p/(Bp)\ll1$. The factor $1/2$ comes from taking real parts of the positive circle powers. This proof works without the endpoint polynomials too.

Take $k=\lfloor\pi^2a^2H^2/(Q_v\log M)\rfloor$ and $B=\kappa U/k$. Then $k\to\infty$, $k=o(H)$, $\log(B/L)\sim\log M$ and for a sufficiently large fixed constant $C_v$ the threshold $b'=aH-C_v k$ is positive and has $(b')^2\sim 2kV$. The $2k$th height moment differs from the uniform-circle moment by $o(1)$ by Section 4.1. Both frequency integers are $\le e^{2kB}$ and the coefficient norm after powering is $\le(e^{B/2}U^{O_v(1)})^{2k}$, giving error $T^{-1+3\kappa+o(1)}$ since $k\log U=o(U)$. For $s=\sqrt{2k/V}=o(1)$, Taylor expansion of each centered bounded independent block gives
$\mathbb E\cosh(sQ)\le\exp(s^2 V/2+O_v(|s|^3 V))$ since each third absolute moment is bounded by a constant times its second. The nonnegative terms of cosh and Stirling give

$$
 \mathbb P_J(Q\ge b')\le
 (b')^{-2k}\big((2k)!\,s^{-2k}e^{k+o(k)}+o(1)\big)
 \le e^{-k+o(k)}.
$$

For the last inequality, $(b')^2 s^2\sim4k^2$ and $\log((2k)!)=2k\log(2k)-2k+O(\log k)$. The additive transfer error divided by $(b')^{2k}$ is negligible. This proves (31). Project the array event on $\mathcal D^{-1}v$ with threshold $(I_v-\epsilon\|\mathcal D^{-1}v\|_1)H$ and use (32) for the other direction to obtain the iterated limits.

**Normal limit.** Use $B=\kappa U/(\log M)^{1/4}$ and just the signed box combination. Nonnegative endpoint zero sums have height means $O(1+U/B)$ by (25) and first-moment comparison. Markov's inequality makes their effect after division by $\sqrt{\log M}$ vanish in probability, since $U/B=(\log M)^{1/4}/\kappa$. By (33) and the bounded independent blocks, the circle sum divided by $\sqrt V$ has limiting moment generating function $e^{s^2/2}$ for fixed real $s$ by the same Taylor bound, with uniform exponential integrability at each fixed argument. Hence all fixed moments converge. They transfer to height since $B=o(U)$. Normal moment determinacy and Cramér–Wold give (30). No matching upper rate at $H\asymp\sqrt{M_*}$ is used.

**Exact rate for opposite excesses.** In particular take fixed boxes with all endpoints distinct, a fixed real $m\ne0$ with $\sum m_i d_i=0$, signs $\sigma_j\in\{-1,1\}$ and fixed thresholds $b'_j>0$. In the range of (31),

$$
 \log\mathbb P_J\left\{
   \sigma_j D(t+[a_j,b_j]/L)\ge b'_j H\quad\text{for every }j
 \right\}
 =-(1+o(1))\frac{\pi^2 H^2}{2\|m\|_2^2\log M}
       \sum_j(b'_j)^2 .
$$

Indeed put $v_{ij}=\sigma_j b'_j m_i$. By (2) the event implies $\langle v,Z\rangle\ge H\sum_j(b'_j)^2$. Apply (31) with $\mathcal D=2I$, so $Q_v=2\|m\|_2^2\sum_j(b'_j)^2$. For the other direction aim at $(1+\theta)v/\|m\|_2^2$ in (32), take fixed error $<\theta\min_j b'_j/\|m\|_1$ for each $\theta>0$, and then let $\theta\downarrow0$. Thus for $[0,1],[2,3]$ with opposite signs and unit thresholds the cost in the negative logarithm is asymptotic to $\pi^2 H^2/(\|m\|_2^2\log M)$. Packing gives at least $c TL$ times the displayed event probability in disjoint spans. This exact probability concerns the net inequalities, which imply the two surviving mass bounds even under full pointwise cancellation.

### 7.1. Unconditional extension for degree one

**Theorem 3.** Use distinct primitive Dirichlet characters of fixed conductors, allowing the principal character of conductor one. Keep the independent endpoint vectors, notation and uniformity of Theorem 2 and the beginning of Section 7, with all $d_i=1$. No line hypothesis is required for the following assertions.

* Take $L_{\min}=1$ in (5). Equations (5)–(6), including their measure and packing bounds, hold with the additional restriction

  $$
     H^2/\log R\le c_{\rm D}\log H
     \tag{34}
  $$

  for a sufficiently small fixed $c_{\rm D}>0$, increasing the other thresholds if necessary. In particular the lower end $H=C_0\sqrt{\log(2+M)}$ is available for every $M\ge M_0$ with $M_0$ sufficiently large.
* For $M\to\infty$ the normal limit (30) holds. The exact rate (31), its consequence for opposite net excesses and the iterated array limits hold in the subrange $\sqrt{\log M}=o(H)$, $H^2/\log M=o(\log\log M)$.
* For a fixed nonzero real degree-balanced combination of these functions and any fixed $B_0>0$ there are $\gg T U$ disjoint intervals of length $C/U$ in $[T,2T]$ with **net** excess at least $B_0$ in the first third and at most $-B_0$ in the last third. The reversed order holds separately. The constants may depend on the combination and $B_0$. This applies to two distinct quadratic fields and to degree-balanced field combinations with at least one surviving constituent and all surviving constituents of degree one. Common intervals for the corresponding unit sphere of relations also work with the larger fixed span of Section 9.2, with witnessing subintervals depending on the relation.

We give the density proof because a factor $(\log T)^C$ in the wrong place would cost the microscopic conclusion. The classical analytic facts about Dirichlet functions used here are those of Section 2.2, including the functional equation with $\Gamma_{\mathbb R}(s+\nu)$ for parity $\nu\in\{0,1\}$ and conductor $q$. We use the classical nonvanishing on $\Re s=1$ of all nonprincipal Dirichlet functions and the zero-free line there for zeta. For the prime coefficients use $a_i(p^k)=\chi_i(p)^k$. This gives (22) by the Euler logarithm for the pair character $\chi_i\overline{\chi_h}$ away from primes dividing the conductors.

It is principal precisely on the diagonal by uniqueness of the inducing primitive character. Passing to the primitive inducing character changes only finitely many factors, holomorphic and nonzero on $\Re s>0$. The compact-shift argument of Sections 6.1 and 6.3 therefore applies with $L_{\min}=1$.

### 7.2. A degree-one density bound with only one logarithm

For a fixed primitive $\chi$ of conductor $q$, uniformly in $0\le y\le1/2$,

$$
 \#\{\rho:T/2\le\gamma\le3T,\ |\beta-1/2|\ge y\}
   \ll T U e^{-c U y}
 \tag{35}
$$

with multiplicities. We first prove a mollified second moment on the line. Put $X=T^{1/20}$ and, using the Möbius function, let

$$
 \lambda_a=\frac{2\mu(a)}{\log X}
 \big(\log^+(X/a)-\log^+(\sqrt X/a)\big),\qquad
 P(s)=\sum_{a\le X}\lambda_a\chi(a)a^{-s},
$$

where $\log^+ v=\max(\log v,0)$. Thus $|\lambda_a|\le1$ and $\lambda_a=\mu(a)$ up to $\sqrt X$. For a fixed nonnegative smooth weight $W$ supported in $[1/10,6]$ and $\ge1$ on $[1/4,4]$, we claim

$$
 \int W(t/T)|L(1/2+it,\chi)P(1/2+it)|^2\,dt\ll T .
 \tag{36}
$$

**The diagonal calculation.** Write $s=1/2+it$ and set

$$
 G_t(z)=q^z\frac{\Gamma_{\mathbb R}(s+\nu+z)\Gamma_{\mathbb R}(\bar s+\nu+z)}
 {\Gamma_{\mathbb R}(s+\nu)\Gamma_{\mathbb R}(\bar s+\nu)},\qquad
 V_t(v)=\frac1{2\pi i}\int_{(2)}G_t(z)e^{z^2}v^{-z}\frac{dz}{z}.
$$

The product $G_t(z)L(s+z,\chi)L(\bar s+z,\bar\chi)$ is even in $z$ as a meromorphic function, since $1-s=\bar s$ and the two root numbers multiply to one. Integrate it against $e^{z^2}/z$ on the line 2 and shift to $-2$. For each fixed $t$ horizontal segments tend to zero by the Gaussian, Stirling and polynomial strip growth. The new vertical integral is the negative of the original. The residue at zero and the Euler series on the right give

$$
 |L(s,\chi)|^2
  =2\sum_{n,m\ge1}\frac{\chi(n)\overline{\chi(m)}}{\sqrt{nm}}
      (n/m)^{-it} V_t(nm)+O(T^{-100}).
$$

For zeta the other residues at $\pm1/2\pm it$ are $O(e^{-t^2+O(t)}T^{O(1)})$ by the Gaussian, the pole residues of the completion and Stirling. For every fixed $A>0$ and nonnegative integer $j$,

$$
 |\partial_t^j V_t(v)|\ll_{A,j} T^{-j}(T/v)^A
 \qquad (T/10\le t\le 6T).
$$

Indeed move the line to $A$. For $|\Im z|\le T/20$ the imaginary parts $t+\Im z,-t+\Im z$ have opposite signs and their absolute values add to $2t$. Thus the exponential factors in Stirling cancel, leaving a bound $O_A(T^A)$ for the gamma ratio. In its $j$th logarithmic derivative for $j\ge1$, differences of the digamma function or its derivatives at arguments separated by $z$ cost $O_{A,j}((1+|z|)^{O_j(1)}T^{-j})$ by differentiated Stirling. The remaining range is negligible by the Gaussian even with exponential loss $e^{O(T)}$ from the denominator. The shifted numerator arguments have fixed positive real parts on this line, so their gamma factors and fixed derivatives are bounded also near zero imaginary part.

On multiplying by $|P|^2$ the phase is $(an/(bm))^{-it}$. Cut at $nm\le T^{11/10}$. For $A>1$ the absolute tail before height integration is bounded by

$$
 \ll_A X T^A \sum_{u>T^{11/10}}\frac{\tau_2(u)}{u^{A+1/2}}
 \ll_A X T^{11/20-A/10}\log T
$$

by the ordinary divisor bound in mean. Taking $A$ large makes it negligible even after integration. For $an\ne bm$, either the ratio is outside $[1/2,2]$ or both integers are $O(T^{3/5})$ since $(an)(bm)\le X^2 T^{11/10}$. Thus $|\log(an/bm)|\gg T^{-3/5}$. Repeated integration by parts in $t$ using the derivative bound with $A=1$ gains a factor $\ll T^{-2/5}$ per integration against the polynomial number and sizes of terms. The derivatives of $W(t/T)$ also cost $O_j(T^{-j})$. In the remaining diagonal extend the $nm$ sum back to infinity with the same tail estimate.

For $(ab,q)=1$ write $a=g a'$, $b=g b'$ with $g=(a,b)$. The diagonal has $n=b'k,m=a'k$, $(k,q)=1$. The character factor is then $|\chi(an)|^2=1$ and $\sqrt{abnm}=[a,b]k$. With $[a,b]$ denoting the least common multiple its contribution before height integration is $\lambda_a\lambda_b/[a,b]$ times

$$
 2\sum_{(k,q)=1} V_t(a'b'k^2)/k
   =r_q\log(t/(a'b'))+C_q+O_q((a'b'/T)^{1/4}),
 \qquad r_q=\prod_{p\mid q}(1-1/p).
$$

To verify this, insert $\zeta(1+2z)\prod_{p\mid q}(1-p^{-1-2z})$ into the integral defining $2V_t(a'b')$ and move to $-1/4$. The first gamma poles are farther left. On the new line the numerator gamma arguments still have positive real parts, and the same two ranges as in the derivative estimate give the power $T^{-1/4}$ after Gaussian integration. The double pole at zero uses $G_t(0)=1$ and $G'_t(0)=\log(qt/(2\pi))+O(1/T)$ by Stirling. Indeed $2\zeta(1+2z)\prod_{p\mid q}(1-p^{-1-2z})=r_q/z+C'_q+O_q(z)$, and the derivative of $(a'b')^{-z}$ contributes $-\log(a'b')$. The integral on the new line has the displayed error by polynomial zeta growth. Its total after summation is $o(1)$ even using $X^2(X^2/T)^{1/4}=o(1)$.

**Bounds for the quadratic forms.** Suppress terms with $(a,q)>1$ by setting their $\lambda_a$ to zero in the following sums. Define $Y_d=\sum_{d\mid a}\lambda_a/a$. It vanishes unless $d\le X$ is squarefree and coprime to $q$. In that range

$$
 |Y_d|\ll_q\frac1{\varphi(d)\log X}.
 \tag{37}
$$

Indeed $\sum_{m\le z}\mu(m)/m=O(1)$ follows by expanding $\sum_{m\le z}\mu(m)\lfloor z/m\rfloor=1$. Expanding $\sum_{m\le z}\mu(m)H_{\lfloor z/m\rfloor}/m=1$ with $H_j=\sum_{k\le j}1/k$ gives $\sum_{m\le z}\mu(m)\log(z/m)/m=O(1)$, since the harmonic error costs $O(\sum_{m\le z}1/z)$. Imposing $(m,D)=1$ costs at most a factor $D/\varphi(D)$. Indeed $\mu(m)\mathbf1_{(m,D)=1}$ is the convolution of $\mu$ with the indicator of numbers supported on primes dividing $D$, by checking prime powers. The reciprocal sum of that indicator is $D/\varphi(D)$, and the logarithmic sum at cutoff $z$ inside the convolution becomes the same sum at $z/r$ for each such $r\le z$. Apply both logarithmic cutoffs with $a=dm$, $D=dq$ and use $d^{-1}dq/\varphi(dq)\ll_q1/\varphi(d)$ to obtain (37).

The identity $(a,b)=\sum_{d\mid a,b}\varphi(d)$ shows that the form with kernel $1/[a,b]$ equals $\sum_d\varphi(d)Y_d^2\ll1/\log X$. Here $\sum_{d\le X}1/\varphi(d)\ll\log(2X)$ follows by expanding $d/\varphi(d)=\sum_{r\mid d}\mu^2(r)/\varphi(r)$ and using convergence of $\prod_p(1+1/(p(p-1)))$. For the forms with extra factors $\log a$ and $\log(a,b)$ the expressions are respectively

$$
 \sum_d\varphi(d)Y_d\sum_{p\le X}(\log p)Y_{[p,d]},
 \qquad
 \sum_d\varphi(d)\sum_{p\le X}(\log p)Y_{[p,d]}^2 .
$$

This uses squarefree support. Terms $p\mid d$ cost at most $\log X\sum_d\varphi(d)Y_d^2$. For $p\nmid d$, use $\varphi(pd)=(p-1)\varphi(d)$ and $\sum_{p\le X}\log p/(p-1)\ll\log X$ in (37). More explicitly the two coprime contributions are bounded, for $j=1,2$ respectively, by

$$
 \frac{C_q}{\log^2 X}\sum_{d\le X}\frac1{\varphi(d)}
 \sum_{p\le X}\frac{\log p}{(p-1)^j}\ll_q1.
$$

Both forms are $O(1)$. The same holds with $\log b$. Since $\log(a'b')=\log a+\log b-2\log(a,b)$ and $\log t\ll\log X$, the diagonal is $O(1)$ uniformly. This proves (36).

**Moving to the right.** Write $F(s)=L(s,\chi)P(s)-1$. On $\Re s=2$ we have $F(s)\ll X^{-1/3}$ by exact inverse convolution through $\sqrt X$ and $\sum_{n>\sqrt X}\tau_2(n)n^{-2}\ll X^{-1/2}\log X$ beyond it. On $1/2\le\Re z\le2$, $|\Im z|\le T/20$, use the holomorphic function

$$
 e^{z^2} X^{(z-1/2)/3}
 \int_{T/3}^{7T/2} F(z+it)\overline{F(\bar z+it)}\,dt.
$$

Conjugating both the variable and the value makes the second factor holomorphic in $z$. There are no poles in the integration range. On the left boundary (36) and Cauchy–Schwarz give $O(T)$, since both translated height intervals are in $[T/4,4T]$. The right boundary is $O(T X^{1/2-2/3})$ by the pointwise bound just obtained and the horizontal ends are negligible by polynomial growth. Maximum modulus at real $z=\sigma$ proves

$$
 \int_{T/3}^{7T/2}|F(\sigma+it)|^2dt
 \ll T X^{-(\sigma-1/2)/3}.
 \tag{38}
$$

For $y\ge1/U$, apply the rectangular form of Littlewood's lemma to $1+F=LP$ with left edge $\sigma_0$ between $1/2+y/3$ and $1/2+y/2$, right edge 2, and lower and upper heights chosen in $[T/3,T/2)$ and $(3T,7T/2]$ to avoid boundary zeros, also choosing $\sigma_0$ off the zeros. The lemma states that $2\pi$ times the sum of horizontal distances from the left edge of all interior zeros, with multiplicity, equals the integral of $\log|LP|$ up the left edge minus that up the right, plus the upper minus lower integrals of $\arg(LP)$ from left to right, with branches continued horizontally from the right. This follows by integrating the logarithm on a rectangle slit horizontally to the left from the zeros, the jumps being $2\pi i$ times multiplicity.

Use the branch near 1 on the right, where $F(2+it)\ll X^{-1/3}$ and the integral of $\log |LP|$ costs $O(TX^{-1/3})$. On either horizontal side the argument is $O(U)$. Indeed at height $v$ apply Jensen about 2, with radii 2 and 3, to $(LP(z+iv)+\overline{LP(\bar z+iv)})/2$. Its value at 2 is bounded away from zero, and its maximum is polynomial by strip growth. Along the real segment each crossing of the imaginary axis by $LP(z+iv)$ is among the resulting $O(U)$ zeros of this auxiliary function. Between crossings the continuous argument varies by at most $\pi$. The integral on the left is bounded above by $\int|F|$, which by Cauchy–Schwarz and (38) is

$$
 \ll T X^{-(\sigma_0-1/2)/6}\le T e^{-Uy/360}.
$$

Each desired right-hand zero contributes at least $y/2$ in horizontal distance and zeros of the mollifier only increase the sum. The remaining errors $O(TX^{-1/3}+U)$ fit the same bound since $y\le1/2$. Thus $1/y\le U$ gives the right-hand half of (35), for example with $c=1/400$. Reflect, and use the local bound when $y<1/U$. This proves (35).

### 7.3. Transferring sharp counts without a line assumption

For each test of Section 6.2, uniformly in its bandwidth range with $\kappa$ now replaced throughout this degree-one proof by a fixed $0<\kappa<\min(1/100,c/2)$ for the $c$ of (35), we have

$$
 \mathbb E_J\sum_{\rho}
 |g(\gamma-t-i(\beta-1/2))-g(\gamma-t)|\ll1 .
 \tag{39}
$$

In fact $\int_{\mathbb R}|g'(u+iv)|\,du\ll e^{B|v|}$. For $f_j$ differentiate the interval convolution to get the difference of two translates of $BK_1(B\,\cdot)$. For $e_c$ use $|E'(z)|\ll e^{|\Im z|}/(1+|\Re z|^2)$ by the sinc formulas and removability on compact sets. The analogous fourth-power decay holds for $K_1$ itself. Integrate the derivative on a vertical segment of length $y_\rho=|\beta-1/2|$. For $\gamma\in[T/2,3T]$ the average is bounded by

$$
 \frac{C}{T}\sum_\rho y_\rho e^{B y_\rho}
 \ll U\int_0^{1/2}(1+Bv)e^{-(cU-B)v}\,dv\ll1
$$

by (35), where the sum is restricted to those heights. This follows by writing $y e^{By}=\int_0^y (1+Bv)e^{Bv}\,dv$ and interchanging nonnegative sums and integrals. For the remote zeros use the original tests on the two lines with the quadratic tails and the unit count, giving $O(e^{B/2}U/T)=o(1)$.

Use (9) with the complex arguments and (24) on the real ordinates. Write $\mathcal E_g(t)$ for the nonnegative sum inside the expectation in (39). We have

$$
 \begin{aligned}
 |Z_{ij}-Q_{ij}| \le{}&
 |Q_{i,e_{a_j}}|+|Q_{i,e_{b_j}}|+O(1+U/B)\\
 &+\mathcal E_{f_j}+\mathcal E_{e_{a_j}}+\mathcal E_{e_{b_j}},
 \end{aligned}
$$

with each error sum taken over coordinate $i$. The polynomial event of Section 6.3 with a smaller fixed tolerance has ordinary probability at least $c' e^{-C H^2/\log R}$, since its proof up through the polynomial estimates uses only (22)–(23) and the coefficient bounds. Here use $B=\kappa U$, $n=\lfloor\kappa H^2\rfloor$ and adjust $c_0,C_0,M_0$ for this fixed $\kappa$. Discarding the heights with total additional error larger than $\epsilon H/2$ costs $O_\epsilon(1/H)$ in **ordinary** probability by (39). Under (34) choose $C c_{\rm D}<1/2$, then make the minimum $H$ large enough that the cost is less than half the lower probability bound. This proves the measure and packing assertions. There is no need for a bound on (39) under the height weight.

For (30) use the same bandwidth as in its proof with the reduced $\kappa$. The endpoint polynomials have bounded second moments under ordinary height probability by the comparison in Section 4.1. Both the deterministic error $O(1+U/B)$ and the additional errors divided by $\sqrt{\log M}$ vanish in probability. The polynomial moment argument is unchanged.

For the rate assertion we have $\log R\sim\log M$ and $H=o(\log M)$. The proof of (32) applied to the box and endpoint **polynomials** gives ordinary probability at least $\exp(-(\pi^2 I_v+o(1))H^2/\log R)$ for prescribed box targets and vanishing endpoint targets within any fixed positive multiple of $H$. Indeed the estimates on $A_1,A_2$ and on $P_n$ in that proof are unchanged. The lower bound is $\exp(-o(\log\log M))$. For fixed accuracy the exceptional probability from (39) is $O(1/H)=o((\log M)^{-1/2})$, negligible on this scale.

In the upper estimate use $B=\kappa U/k$ as before, allow an extra $\eta H$ in the projection for fixed $0<\eta<a$, and add $O_{\eta,v}(1/H)$ to the upper probability. Apply the polynomial upper argument at $a-\eta$ with its corresponding $k$. Let $\eta\downarrow0$ after the height limit. Projection and the lower bound give both rate conclusions.

At $H=C_0\sqrt{\log(2+M)}$, $\log R\sim\log M$ as $M\to\infty$, also for $L<\ell$ since then $U/\ell\le M\le U$. Thus $H^2/\log R$ is bounded there whereas $\log H$ tends to infinity. Increase $M_0$ for (34) and (5). With $L=U/M_1$ for any sufficiently large fixed $M_1$, this choice of $H$ is an arbitrarily large fixed constant and the probability lower bound is positive uniformly in $T$. Now apply the net-count and common-interval arguments of Sections 1 and 9.2. For fields, expand in irreducible coordinates and identify the surviving one-dimensional Artin functions with primitive Dirichlet functions. This proves Theorem 3.

### 7.4. Growing excess down to mean spacing in degree one

There is also an unconditional interpolation for **surviving masses**. Here $H_0$ may be increased, and $\kappa$ is as in Section 7.3. For a fixed list as in Theorem 3, and any real $m$ with $\|m\|_2=1$ and $\sum m_i=0$, uniformly for

$$
 H_0\le H\le c_5\sqrt{U/\ell}
$$

there are $\gg TU e^{-C H^2}$ disjoint intervals of length at most $C H^2/U$ with both masses $\ge cH$. In a second assertion with the same number bound we may prescribe $E_+\ge cH$ in the first third and $E_-\ge cH$ in the last third of intervals of length at most $C H^2\log(2H)/U$. The reverse order is also possible. The constants are uniform on this sphere. The witnessing intervals can depend on $m$. In particular this covers the surviving quadratic characters. The cost here is for two masses, while Theorem 3 at a fixed large multiple of mean spacing controls the two net counts.

**A compact-frequency kernel.** Put

$$
 A(z)=\operatorname{sinc}^2 z+
 \tfrac12\big(\operatorname{sinc}^2(z-\pi/2)+\operatorname{sinc}^2(z+\pi/2)\big),
 \qquad K_{\rm low}(z)=A(z/D)^2 .
$$

Take a sufficiently large absolute $D>8$. On the real axis $A(u)\asymp(1+|u|)^{-2}$ by the sine and cosine numerators and continuity near the removable singularities. On $|\Im z|\le1$, both $A$ and $A'$ are $O((1+|\Re z|)^{-2})$. Thus for $|y|\le1$, by integrating the derivative of $A^2$ over distance at most $1/D$,

$$
 c(1+|u|)^{-4}\le\Re K_{\rm low}(u+iy)\le |K_{\rm low}(u+iy)|\le C(1+|u|)^{-4}.
$$

Indeed the variation is $\ll D^{-1}(1+|u|/D)^{-4}$ before fixing $D$. Also $\widehat K_{\rm low}$ is bounded and supported on $[-4/D,4/D]$ since sinc is the inverse transform of a constant times an interval indicator.

**Proof.** Put $b=K H^2/U\le1/\ell$ with $K$ a sufficiently large fixed constant and $c_5\le1/\sqrt K$. We shall use (35) in place of excluding every nearby off-strip zero. In this proof $F$ again denotes the function of Section 5.2, $K$ denotes the constant, and we write $K_{\rm low}$ for the kernel just constructed. Let $P=40\sqrt{\log(2H)}$, $J_0=\lceil 40\log(2H)\rceil$. To avoid confusion with the product of Section 5.1, $P$ here denotes only the cutoff parameter. Use the two tests

$$
 g(z)=\frac1{2\pi}\int \widehat F(v)\psi(v/P)e^{ivz/b}\,dv,\qquad
 h(z)=K_{\rm low}(z/b)
$$

where $\psi$ is fixed, smooth, real and even, equal to one on $[-1,1]$ and zero outside $[-2,2]$. Their bandwidths are at most $2P/b$ and $4/(Db)$ respectively, where $D$ is the fixed dilation defining $K_{\rm low}$. Take $K,H_0$ so large that $3P/b<\min(\kappa,c/2)U$ with $c$ from (35). This is possible since $3P/(bU)=120\sqrt{\log(2H)}/(K H^2)$. On $z=u+iy$, $|y|\le b$, we have

$$
 |g(z)-F(z/b)|\ll H^{-20}(1+|u|/b)^{-4}.
 \tag{40}
$$

For $|y|\le b$ the omitted integrand, with $e^{-vy/b}$ included, and its first four derivatives are bounded in absolute value by $C(1+|v|)^4 e^{-v^2/4}\mathbf1_{|v|\ge P}$. Their $L^1$ norms are $O(H^{-20})$. Both the direct estimate and four integrations by parts give (40). On $b<|y|\le1/2$ both tests are bounded by $C e^{3P|y|/b}(1+|u|/b)^{-4}$. For $g$ the four derivatives cost at most $C(1+|y|/b)^4 e^{2P|y|/b}$, absorbed in the bound. For $h$ use the sinc formulas. These real-on-real tests are entire with the decay required in (9) also on any fixed larger strip, allowing the implied constant there to depend on $T,H$. Thus the absolute contribution outside the thin strip for any individual factor at height $v$ is bounded by a constant times

$$
 R_0(v)=\sum_i\sum_{y_{\rho_i}>b}
 \frac{e^{3P y_{\rho_i}/b}}{(1+|\gamma_i-v|/b)^4}.
$$

Count all zeros with their multiplicities in $R_0$, where $y_{\rho_i}=|\Re\rho_i-1/2|$. For every integer $|j|\le U^2$, by (35) and integration first over height,

$$
 \mathbb E_J R_0(t+jb)\ll U b\,e^{-c U b/2}+O(T^{-1}).
 \tag{41}
$$

Indeed on the middle height block each integrated kernel costs $O(b)$ before the exponential. For $\lambda=3P/b<cU/2$, partial summation from $b$ and (35) bound the middle contribution by

$$
 \ll b U\left(e^{-(cU-\lambda)b}+
 \int_b^{1/2} \lambda e^{-(cU-\lambda)y}\,dy\right)
 \ll b U e^{-cUb/2}.
$$

Remote zeros give the stated error by fourth-power decay, the unit count and $3P/b<\kappa U$.

Use a common modulus for the primitive characters and view their restrictions to units as distinct characters. Orthogonality gives a unit class where the combined first trace has modulus $\ge1$. This is a fixed cyclotomic Chebotarev problem with finitely many choices. On primes in this class with $2\le b\log p\le3$ put

$$
 c_p=-\frac{(\sum_i m_i\chi_i(p))\log p}{\pi\sqrt p}\widehat g(\log p),
 \qquad r_p=H c_p(1-e^{-i J_0 b\log p}).
$$

Take $r_p=0$ elsewhere. No reality condition on $c_p$ is needed. The transform of $g$ there is exactly $b\widehat F(b\log p)$. The Gram calculation uses the squared **modulus** of the trace. Its off-diagonal is $O(1/J_0)+O_N((1+J_0)b^N)$, uniformly small since $J_0\ll\ell$. By (13) the leading means are $\Re\sum c_p\overline{r_p}$ and $\Re\sum c_p e^{-iJ_0 b\log p}\overline{r_p}$, exactly opposite and of magnitude $\gg H$. The denominators cost $o(H)$ uniformly since $\max |r_p|\ll H e^{-1/b}=o(1)$. This gives the two prescribed signs for the prime means at $v_0=t$ and $v_{J_0}=t+J_0 b$.

Negating the bias gives the other order. The transform of $h$ vanishes on the bias primes. The prime polynomials for both tests have bounded square sums and bounded individual blocks by the proof of Section 5.2 (for $h$ use bounded transform at scale $b$ and its compact support). For $h$ each individual coordinate thus has zero prime mean and bounded variance. In (15) use $n=\lfloor\kappa U b/3\rfloor$, $S\ll H^2$. Taking $K$ large ensures $(1+e^2)S\le n/2$ and $S=o(U)$ follows from the upper range of $H$. When $H$ is fixed the truncation error is bounded by $O((1+H^2)e^{-n/2})$, which suffices.

These comparisons use $n(3/b)\le\kappa U$, with both test bandwidths $\le\kappa U$. The pole terms are negligible uniformly by the full-strip bounds at distance $\asymp T$. The archimedean term for each individual $h$ test is $O(Ub)$ since it is bounded by a constant times $\int_{\mathbb R}(1+|u|/b)^{-4}(U+\log(2+|u|))\,du$, and the combined main terms for both tests are $O(1)$ by degree balance.

For any sufficiently small fixed $\eta>0$, on a set of ordinary measure $\gg T e^{-C_6 H^2}$ the two signed $g$ readings have the prescribed signs with magnitudes $\ge c_6H$. On this same set, with $v_j=t+jb$, we have $R_0(v_{J_0})\le\eta H$ and, for **all** integers $|j|\le U^2$,

$$
 |B_h(v_j)|\le \eta H(1+|j|)^2,\qquad
 |B_{i,h}(v_j)|\le C Ub+\eta H(1+|j|)^2,\qquad
 R_0(v_j)\le\eta H(1+|j|)^2 .
 \tag{42}
$$

Here $B_{i,h}$ is the individual zero sum. For the polynomial conditions use Chebyshev under the height weight and sum $(1+|j|)^{-4}$, then use (15) to pass to ordinary measure. The constants $c_6,C_6$ can be chosen independently of $K$ and $\eta$ by increasing $H_0$. For the last condition use ordinary Markov with (41) and sum $(1+|j|)^{-2}$. The extra restriction at $J_0$ costs one more copy of the same bound with no factor of $(1+J_0)^2$. The discarded relative measure is $\ll (K H^2 e^{-c K H^2/2}+T^{-1})/(\eta H)$, less than half the polynomial event's probability by taking $cK/2>C_6+1$ and then $H_0$ large. This is a fixed smallness choice when $H$ stays bounded. Here $H^2=o(U)$ uniformly.

Write $I_j=v_j+[-b/2,b/2)$ and $M_j=E_+(I_j)+E_-(I_j)$. Nonnegativity and the central lower bound for $K_{\rm low}$ on the thin strip, and (42) outside it, imply

$$
 M_j\ll K H^2+\eta H(1+|j|)^2
 \qquad (|j|\le U^2).
 \tag{43}
$$

In fact the same bound holds for the sum of all individual counts, since the central off-strip points themselves cost $O(R_0(v_j))$ and the thin-strip contributions to the individual $h$ sums are nonnegative. For the ordered assertion, near either $v_k$, $k=0,J_0$, use (40) and the positivity of $\Re F$. The off-strip terms at both samples cost $O(\eta H)$ by (42) and the extra restriction at $J_0$. The growing allowance $\eta H(1+J_0)^2$ alone would be too large. The thin-strip negative part from (40) costs $O(H^{-20}(K H^2+H(1+J_0)^2))$ by (43).

Outside distance $J_0 b/4$ from that center the $F$ contribution costs $O((K H^2+H(1+J_0)^2)e^{-J_0/4})$ by exponential decay and (43). In detail, the bin at relative index $l$ has exponential factor $\ll e^{-|l|}$ and $1+|k+l|\le 1+J_0+|l|$. Sum for $|l|\ge J_0/4-1$. For the error in (40) use the convergent sum of $(1+|l|)^{-4}(1+J_0+|l|)^2$ over all $l$, of order $O((1+J_0)^2)$. For these two estimates bins beyond $|j|>U^2$ contribute $o(1)$ separately using $M_j\ll U+\log(2+|j|)$ and the fourth-power or exponential tail. Since $e^{-J_0/4}\le(2H)^{-10}$, choose $\eta$ small and $H_0$ large so the combined costs are below $c_6H/2$. The kernel on the thin strip is bounded, so the two boxes of radius $J_0 b/4$ hold the required masses, as in (18). These are the outer thirds of a span of length $3J_0 b/2$.

For the shorter unordered assertion maximize $M_j/(1+|j|)^2$. The detection at $t$, the thin bound $|g(u+iy)|\ll(1+|u|/b)^{-4}$ there, and $R_0(t)\le\eta H$ force this maximum to be $\ge c_7 H$ by summability. The unit bound puts a maximizing index inside $|j|\le U^2$. In fact $c_7$ is fixed for all sufficiently small $\eta$, since the cost at $t$ is $O(\eta H)$ and $\sum_i(1+|i|)^{-2}<\infty$. By (43) we have $c_7H(1+|j|)^2\le C(K H^2+\eta H(1+|j|)^2)$. Taking $C\eta\le c_7/2$ gives $|j|\ll\sqrt{K H}$. At $v_j$ both the signed $h$ reading and the absolute off-strip error are $O(\eta M_j/c_7)$.

The central off-strip mass is bounded by the same quantity. Within the thin strip the central real weight has a positive lower bound, and exterior bins $|k|>N$ relative to $j$ cost $\ll M_j\sum_{|k|>N}(1+|k|)^{-2}$ because $M_{j+k}\le(1+|k|)^2 M_j$. Choose $N$ large and $\eta$ small relative to the central lower bound. The sum and difference argument of Section 5.4 then gives both masses $\gg H$ in the $2N+1$ bins. All the choices are consistent by fixing the detector and central constants first, then $\eta$ small, $K$ large and $H_0$ sufficiently large.

The displacements and lengths in both conclusions are bounded by $b$ times a fixed polynomial in $H$. Thus one can pack with radii $\ll b(1+\sqrt{KH})$ and $\ll bJ_0$ respectively. Since $b=K H^2/U$, both polynomial losses relative to $TU$ are absorbed by increasing the constant in the exponential as in Section 4.2. This finishes the proof.

## 8. Conditional inputs from the pinned statements

All source line numbers in this section refer to `Challenge.lean` in `constantterm/gln` at `9924a353b78b2920c20fdf585ae0e302d6206451`. Write `AG` for `MainClauses.ArithmeticGeometry`. We take the indicated propositions as hypotheses. No proof of them is assumed to have been verified here. The classical results in Section 2.2 are independent of these conditional inputs. We use the rational subfield of the fixed algebraic closure, and for induction we embed the fixed number fields there ([1002–1014][L1002-L1014]).

### 8.1. Finite image

Use the first Artin conjunct of `Results.artin_type_implies_artin` ([37684][L37684]), namely `AG.Artin.Correspondence` ([22724][L22724]). For the pure Artin analytic argument use its `ArtinConjectureAndRiemannHypothesis` ([22706–22714][L22706-L22714]). Inflate from a finite Galois quotient and average a positive definite inner product to obtain a unitary basis. This gives both parts of `IsArtin` ([9989][L9989]), including triviality on the subgroup fixing a finite extension.

In `ptV` ([1513–1518][L1513-L1518]) the chosen prime lies over the specified place, so `qq` ([1103][L1103]) is the residue cardinality. `IsFrob` ([1018–1019][L1018-L1019]) uses the residue-field power, and `Phi` ([1127–1133][L1127-L1133]) is the inverse of such a lift. Such lifts exist by the ordinary decomposition-group description, or by compactness applied to the Frobenius conditions in all finite Galois subextensions. Indeed each finite collection is realized in a common finite Galois extension and the conditions are closed. Inertia lies in the subgroup generated by the lifts since multiplying a lift by inertia gives another lift.

The lift normalizes inertia. Thus in `restriction` and `atPlace` ([22663–22670][L22663-L22670]), where monodromy is zero, `invN` is precisely the inertia-fixed space and `Fr` preserves it. By [1157–1158][L1157-L1158] and [1234–1241][L1234-L1241] the value of `InverseLFactor₂` is the ordinary inverse local determinant with inverse arithmetic Frobenius. Changing Frobenius convention amounts to dualizing the representations. Permutation traces are unchanged.

For $e=\dim V^{G_{\mathbb Q}}$ ([22632][L22632]), the last conjunct at [22713–22714][L22713-L22714] supplies an entire $f$, polynomially bounded in every fixed vertical strip by `Poly` ([5967][L5967]), nonzero for $\Re s>1/2$, with $f(s)=(s-1)^e L(s,V)$ on the right. For a nontrivial irreducible $e=0$, so just the entireness and product conclusion here suffice for the surviving-degree option in Theorem 1, applied also to the duals. The earlier conjunct at [22707–22712][L22707-L22712], using the signature ([22672–22676][L22672-L22676]) and `Completes` ([9833–9836][L9833-L9836]) at the specified positive conductor, identifies the entire function there first on the right and then by continuation with

$$
 [s(s-1)]^e C^{s/2}\Gamma_{\mathbb R}(s)^{n_+}
 \Gamma_{\mathbb R}(s+1)^{n_-} L(s,V)
$$

where $n_\pm$ are the conjugation eigendimensions. It has the reflected conjugate equation. The zero implication at [22710][L22710] puts **every zero on $\Re s=1/2$**. The order bound follows separately from Section 2.2. The gamma factors are regular and nonzero in the open strip. This supplies the individual line hypothesis, also for the trivial representation. At $1$ the finite part has exactly the pole order $e$ since $f(1)\ne0$. For $V_i\otimes V_h^*$ the invariant dimension equals $\dim\operatorname{Hom}_G(V_h,V_i)=\mathbf1_{i=h}$ by Schur's lemma. Unramified traces multiply and duality conjugates them. This proves the input to (22) and nonvanishing on the rest of $\Re s=1$ as used for $L_{\min}=1$.

If the two kinds of coordinates are combined, use additionally `Corresponds` and `Bijection` ([22682–22698][L22682-L22698]). They give a unitary multiset of the correct rank, singleton for an irreducible, with equality of all finite inverse factors. Collect coincidences in the automorphic list before applying the unitary result. The purely finite-image proof does not need this comparison.

### 8.2. Unitary coordinates and analytic continuation

Use `AG.Words` ([22785–22786][L22785-L22786]) from `Results.words` ([37621–37625][L37621-L37625]) and the direct multiset conjuncts of `Results.riemann_hypothesis_standard_and_pairs` ([37634–37637][L37634-L37637]). A cuspidal object is the submodule in [675–689][L675-L689], with unitarity given by a purely imaginary central exponent. The definitions `CF`, `Isob`, `rank`, `Unit` and `dualI` ([6018–6034][L6018-L6034]) use positive-rank cuspidals, their multisets, the sum of their ranks, componentwise unitarity and the multiset of duals. Inequivalence here means inequality in these coordinates.

For the alternative representation model, the implication to `AG.Model.AutomorphicFormDictionary` in [37621][L37621] requires local Langlands data, whose existence is included in `LocalCorrespondence.LLC` ([8289][L8289]). The dictionary ([8929–8930][L8929-L8930], [23571–23597][L23571-L23597], [23599–23611][L23599-L23611], [23653–23654][L23653-L23654]) gives the bijection for positive ranks and the stated translations of unitarity, Satake data, sums, factors and tensors for matched families. The direct multiset clauses used below need no choice of that data.

**Local parameters.** Use `Words.LocalFields` ([22741–22743][L22741-L22743]), `Words.Parameters` ([22745–22760][L22745-L22760]), `Words.Components` ([22764–22773][L22764-L22773]), `ParOps` ([2535–2539][L2535-L2539]) and both tempered conditions ([9935–9937][L9935-L9937]). For a place $v$ of the rational field, write $p$ for its residue cardinality. At `ptV` the selected prime contracts to $v$. Taking this prime in `ptP` gives the same place and point ([1285–1302][L1285-L1302], [1513–1524][L1513-L1524]), so the vanishing of all finite real exponents in `TemperedFin` applies there. Also `Weil` ([2349–2355][L2349-L2355]) gives membership of $\Phi$ in the Weil group and the residue cardinality identity.

By [330–351][L330-L351], [9917][L9917] and [9948–9950][L9948-L9950], the finite inverse factor multiplies the local block factors. The parameter has dimension equal to the rank and is unramified at all but finitely many places. For a block of index $j$ and character $\theta$ the local rule ([1458–1470][L1458-L1470]) gives either the constant 1 or

$$
 1-\theta(\Phi)p^{-j/2}p^{-s}.
$$

In the second case the bounded irreducible character ([1141–1152][L1141-L1152], [1162–1168][L1162-L1168], [1189][L1189]) equals 1 on inertia and hence has dimension one by its value at the identity. Boundedness on positive and negative powers gives $|\theta(\Phi)|=1$. Since block dimensions are positive and add to the rank, there are at most that many inverse roots. At spherical places $j=0$ and all blocks are unramified. The roots agree with the Satake multiset by [348–351][L348-L351], [4339–4343][L4339-L4343], [6036–6038][L6036-L6038] and [22770–22772][L22770-L22772].

At infinity use `LocInf` ([2473–2476][L2473-L2476]) with [203–209][L203-L209] and [816–819][L816-L819]. The fibers of the block map partition the rank indices, so their sizes sum to the rank. By [394–400][L394-L400], [1499–1511][L1499-L1511] and [9926–9944][L9926-L9944], a real one-dimensional block contributes one real gamma factor and a two-dimensional one contributes $\Gamma_{\mathbb C}(s+z)=\Gamma_{\mathbb R}(s+z)\Gamma_{\mathbb R}(s+z+1)$. Temperedness makes the real parts of all these shifts nonnegative. Hence the number of real gamma factors over $\mathbb Q$ is the rank. Duality conjugates these shifts and the finite Euler polynomials. Indeed the dual changes the sign of the imaginary parameter at infinity. At finite places inversion preserves the inertia condition and inverts $\theta(\Phi)$ in the contributing case ([335][L335], [1462][L1462], [22753][L22753]).

**Poles and equation.** `GrandRiemannIsobaric` ([22064–22065][L22064-L22065]) gives `Riemann A 0 (poles A)`, unitarity of the dual and the negated pole multiset for the dual. By `NormPowers` ([21805–21820][L21805-L21820]) the multiset counts one $\tau$ for each constituent $|\det|^{-i\tau}$. Put

$$
 P_A(s)=\prod_\tau(s-i\tau)(s-1-i\tau),\qquad
 \Gamma_A(s)=\prod_{\nu}\Gamma_{\mathbb R}(s+\mu_\nu).
$$

By [22044–22060][L22044-L22060] and [21843][L21843], the cleared function $\Xi_A$ is entire of order at most one, equals $P_A(s)\Gamma_A(s)L(s,A)$ on $\Re s>1$, and has all zeros on $\Re s=1/2$. At $x=0$ the equation reads

$$
 \Xi_A(s)=\eta C^{1/2-s}\Xi'(1-s),\qquad |\eta|=1 .
$$

Here $C>0$ by the formula in [22049–22053][L22049-L22053]. The dual function $\Xi'$ equals $\overline{\Xi_A(\bar s)}$ by the parameter identities in [22059–22060][L22059-L22060], the negated pole multiset and continuation from the right. Since $\overline{P_A(1-\bar s)}=P_A(s)$, division by $P_A$ and insertion of $C^{s/2}$ give exactly (9)'s convention for $\Lambda$. Its pole-cleared function $C^{s/2}\Xi_A(s)$ still has order at most one. The gamma and polar factors are nonvanishing and regular inside the strip, so the finite parts have exactly these zeros there, with their orders.

**Growth and multiplication.** `Growth.Exponents` and `Growth.AllSums` ([24048–24069][L24048-L24069]) give `IsContinuation`. For a unitary sum the exponents are contained in $\{0\}$. Thus the product clause holds on $\Re s>1$, and the finite function there equals an entire function satisfying `Poly` divided by the polynomial from `allPoles` ([24050–24055][L24050-L24055]). This identifies its meromorphic continuation and gives polynomial bounds on fixed vertical strips at large heights. Local finite products multiply by multiset union, so meromorphic identity and additivity of orders give (1). The corresponding order identities for completions are also in [33576–33596][L33576-L33596]. There is no simplicity assertion.

**Unitary character twists.** For use in Sections 6.1 and 9.4, let $\chi$ be a unitary Hecke character over $\mathbb Q$. By [580–583][L580-L583], [638–643][L638-L643], [675–689][L675-L689] and [22768–22769][L22768-L22769] the twist acts by multiplication by $\chi(\det g)$ and remains unitary. Indeed on the real central one-parameter subgroup this multiplier is a continuous character of $\mathbb R$ into the circle. At all primes where $\chi_p$ is unramified its parameter is the single index-zero block of the bounded one-dimensional character $\theta=\chi_p\circ\mathrm{rec}_W$, with exponent zero.

Here $\mathrm{rec}_W$ denotes `weilReciprocityMap` ([1336–1339][L1336-L1339]). By [2352–2355][L2352-L2355] and [2382–2384][L2382-L2384] it sends inertia into units and $\Phi$ to a uniformizer. In particular $\theta$ is smooth. The singleton decomposition follows from [1475–1477][L1475-L1477] and the existence and injectivity in [2367–2372][L2367-L2372], by comparing the character with this singleton. Thus [2535–2536][L2535-L2536] and the tensor rule of Section 8.3 multiply each unramified root by $\chi_p(p)$ at common good primes. A continuous Hecke character is unramified outside a finite set, since the circle has a neighborhood of 1 containing no nontrivial subgroup and the idele topology uses the full unit groups almost everywhere.

In particular the character $|\cdot|_{\mathbb A}^{i}$ has value $p^{-i}$ on a local uniformizer. For the meromorphic finite functions this gives $L(s,\pi\otimes|\cdot|_{\mathbb A}^{i})=L(s+i,\pi)$ up to finitely many factors regular and nonzero in $\Re s>0$, which suffice for the box identity. One may use any unitary rank-one $\pi$ in that example, since $p^{-i}$ differs from 1 at some common good prime and the first trace has modulus one there. In the usual scalar convention the norm characters give $\zeta(s)$ and $\zeta(s+i)$ directly by their Euler factors.

### 8.3. Pairs, all ranks and induction

For unitary multisets $A,B$ the clause `GrandRiemannPairs` ([22069–22073][L22069-L22073]) gives a **unitary isobaric** $Y$ of rank $\operatorname{rank}(A)\operatorname{rank}(B)$ with the specified finite and infinite tensor parameters, dual parameters, a counted polar multiset and the line assertion. At a common good prime use [21865–21878][L21865-L21878] and `tenP` ([332–335][L332-L335]). For two unramified index-zero characters the index rule in [1462–1470][L1462-L1470] leaves only zero. The bounded character product rule in [22745–22748][L22745-L22748] gives the product as a sum of irreducible characters. Evaluating at the identity shows there is precisely one summand and it is one-dimensional. Thus each pair gives the product eigenvalue and $a_Y(p)=a_A(p)a_B(p)$. This also proves the good-prime twist rule used above.

For cuspidal pairs at **every** prime, `RankinSelbergFactors` ([21884–21887][L21884-L21887]) supplies an admissible additive character and existence of local data. For every such choice the polynomial $P$ of `HasPairLAndEpsilonFactors` ([957–981][L957-L981]) satisfies

$$
 P(p^{-s})=\text{the inverse local factor of the tensor parameter}
$$

over $\mathbb Q$, with the residue cardinality in place of $p$ in general ([182][L182]). Thus the scalar pair factor is its reciprocal. Extend by multiplication over pairs of members, since the parameter tensor distributes over multiset sums. At ramified primes the separate inverse root lists need not multiply to give the tensor roots. `Growth.AllPairs` ([24071–24073][L24071-L24073]) also gives uniqueness from cofinite matching of the finite parameters.

For $A=\{\pi_i\}$ and $B=\{\widetilde\pi_h\}$ the count of $0$ in the polar multiset of $Y$ is exactly $\mathbf1_{i=h}$. Indeed `Du` ([5969][L5969]) requires equal ranks and the second member twisted by $it$ to be the first member's dual. At $t=0$ the twist is the identity by [21816–21820][L21816-L21820]. Duality is injective by the same lines, since the map on submodules is pullback by the involution in [711–715][L711-L715] and [104–105][L104-L105]. This proves the count via [22073][L22073], including for unequal ranks. As $\Xi_Y(1)\ne0$ by the line implication in [22056][L22056] and $\Gamma_Y(1)$ is finite and nonzero, the **finite part** has order exactly minus this count at $1$. Together with unitarity this proves the input of Section 6.1. When comparing two tensors, apply the pair input again to all their distinct cuspidal constituents.

For a change of base take additionally `Results.base_change_induction_strong_artin` ([37639–37641][L37639-L37641]), specifically `AG.Transfers` ([23020–23022][L23020-L23022]). By [22920–22930][L22920-L22930] and [22936–22945][L22936-L22945] induction from $K$ to $\mathbb Q$ multiplies rank by $[K:\mathbb Q]$ and preserves componentwise unitarity. `InductivityOfLAndEpsilon` ([22947–22950][L22947-L22950]) gives the product over precisely the primes whose ideals contract to the given rational prime ([2571–2572][L2571-L2572]) and equality of archimedean factors. It even supplies a common cleared completion for unitary data. Absolute convergence on the right permits grouping by rational prime, since the local bounds hold with residue cardinalities and each group has bounded size. Thus the scalar finite products coincide, also by continuation. Cuspidality after induction is unnecessary.

## 9. Consequences

### 9.1. Field tests and a surviving-degree example

For two fixed fields of the same degree $n\ge3$ and sufficiently large $T$ the quantity

$$
 \frac{\ell^{3/2}}{U^{1/n}}
 \sup_{\substack{I\subset[T,2T]\\ |I|=8}}\min(E_+(I),E_-(I))
$$

is identically zero for equal zetas and tends to infinity for distinct zetas, **unconditionally**. Use the first row of the table with $d=n$ and enlarge a successful interval. The resulting lower bound is $\gg\ell^{3/2-1/n}$. This distinguishes zeta functions. The permutation-character criterion in Section 2.1 is the precise arithmetic conclusion.

For an example assume two degree-$m$ fields have closures with group $S_m$ acting in the natural degree-$m$ actions, $m\ge6$. Let $B/\mathbb Q$ be abelian Galois of degree $q$, and assume the two closures and $B$ jointly linearly disjoint. The permutation characters of the composita with $B$ are the originals tensored with the regular character of $\operatorname{Gal}(B/\mathbb Q)$. The originals each split as $1$ plus the standard irreducible of dimension $m-1$ on its own factor of $S_m\times S_m$. The trivial summands cancel, and each character of the abelian factor has dimension one.

Thus the surviving maximum is $m-1$ and the difference is nonzero. The holomorphy consequence of Section 8.1 gives size $\gg (U/\ell)^{1/(m-1)}$ in the first row, compared with the unconditional whole-degree substitution $d=mq$. Neither the constants nor the starting height are uniform in $B$.

### 9.2. Patterns, microscopic partners and simultaneous relations

The following conclusions use Theorem 2. Fix a nonzero real $m$ with $\sum_i m_i d_i=0$. For any fixed nonempty word in $+,-$ use separated unit boxes in that order with the two target vectors of Section 1. For the two-box word the span is $3/L$. All the next bounds count **disjoint** spans in every sufficiently high dyadic block. The sizes below refer to $m/\|m\|_2$. Multiply them by $\|m\|_2$ for $m$ itself.

* Take $L=\ell$, $H=\sqrt{U\log\ell}/\ell$. Then $R=\ell/\log\ell$, giving $\gg T\exp(-CU/\ell^2)$ spans with each prescribed net excess $\gg\sqrt{U\log\ell}/\ell$. Taking $H=c_0\sqrt{U/\ell}$ gives $\gg\sqrt{U/\ell}$ with $\gg T\exp(-CU/\ell)$ spans.
* For fixed $0<\alpha<1$ take $L=U^\alpha$, $H=c_0\sqrt M$. This gives size $\gg U^{(1-\alpha)/2}$ and $\gg T U^\alpha\exp(-CU^{1-\alpha})$ spans. At $H=C_0\sqrt{\log(2+M)}$ with $M\to\infty$, $\log R\sim\log M$, so a positive proportion of centers and $\gg TL$ spans work.
* For **every** fixed requested excess $B_0>0$ choose a sufficiently large fixed $M_1$, $L=U/M_1$, $H=c_0\sqrt{M_1}$. We get $\gg_{B_0} T U$ spans of length $3M_1/U$ with both net excesses at least $B_0$ in magnitude, of opposite prescribed signs. For this use $3c_0\sqrt{M_1}/4\ge B_0$ and $C_0\sqrt{\log(2+M_1)}\le c_0\sqrt{M_1}$. To request absolute excess $B_0$ for an unnormalized $m$, impose the first inequality with $B_0/\|m\|_2$ instead. There are therefore $\gg_{B_0}T U$ distinct ordinates of each surviving sign with an opposite partner within that distance. This uses one ordinate in each of two separated boxes per span. It does not assert simplicity. Repeating the word forces any fixed number of distinct witnesses per sign by increasing the fixed span constant.

For coexistence, one set of longer spans works for **all** real $m\perp(d_i)_i$ of norm one, at fixed allowed $T,L,H$ with constants for the enlarged list of boxes. Prescribe $+e_i,-e_i$ for each $i$ in $2r$ separated unit boxes, say $[2j,2j+1]$, $0\le j<2r$. Choose $\epsilon<1/(4r)$. For any such $m$ there is $i$ with $|m_i|\ge1/\sqrt r$, and the projected error per box is $\le\sqrt r\,\epsilon H$. Its two boxes give opposite net excesses of size $\ge H/(2\sqrt r)$ in a common span of length $(4r-1)/L$. The choice and ordering of the witnessing boxes can depend on $m$.

A common strictly positive net excess in a fixed box for both $m$ and $-m$ is impossible. For a prescribed word of length $k$, use $k$ consecutive copies of the $2r$ targets in separated boxes and choose one witness per copy. This gives the word for every such $m$, possibly in different boxes, in a common span of length $(4rk-1)/L$ with constants for this fixed shape. This includes the entire normalized space (7) by character orthogonality. For combinations of a fixed list of products use the resulting constituent vector, with the size multiplied by its norm. If this vector vanishes there is no excess and no lower bound. A nonzero vector of original weights can be in this kernel.

### 9.3. Equal-rank products and a prime test

Assume Sections 8.2–8.3 for the unitary applications below. For any two unitary isobaric multisets $A,B$ of the same rank over $\mathbb Q$, let $m_i$ be their multiplicity differences on the union of their distinct constituents. Then $\sum m_i d_i=0$. Equality of the multisets gives equality of all factors. Conversely (22) yields for real $s\downarrow1$

$$
 \sum_{p\ {\rm good}}
 \frac{|a_A(p)-a_B(p)|^2}{p^s}
 =\|m\|_2^2\log(1/(s-1))+O(1).
 \tag{44}
$$

Thus equality of first traces off a finite set, equality of scalar finite functions, and equality of multisets are equivalent. For scalar equality, unique coefficients of the absolutely convergent logarithmic derivatives give equality of the traces at each prime. For cofinite equality the left side of (44) stays bounded as $s\downarrow1$, so $m=0$. If the multisets differ, every bound in Section 9.2 holds for $L(s,A)/L(s,B)$ after **all** common factors and any further common zeros are removed. A single unequal first trace at a common spherical prime suffices. For a finite collection of products the same spans can witness every unequal equal-rank pair by the simultaneous conclusion, even if their common factors differ.

There is a quantitative version of the prime test. Write $d_A,d_B$ for the ranks, possibly unequal in this prime assertion. Here $m_i=A_i-B_i$ and $\|m\|_2\le\|m\|_1\le d_A+d_B$ since all constituent ranks are positive. For $0<\delta<\|m\|_2$ the good primes with $|a_A(p)-a_B(p)|\ge\delta$ have lower Dirichlet density at least

$$
 \frac{\|m\|_2^2-\delta^2}{(d_A+d_B)^2-\delta^2}.
$$

Indeed split (44) on this set and its complement, use the pointwise bounds $d_A+d_B$ and $\delta$, respectively, and divide by $\sum_p p^{-s}\sim\log(1/(s-1))$ from the zeta Euler logarithm. Writing $p_\delta(s)$ for the fraction of this sum coming from the displayed set gives

$$
 \|m\|_2^2+o(1)\le\delta^2+\big((d_A+d_B)^2-\delta^2\big)p_\delta(s).
$$

The coefficient of $p_\delta$ is positive. Solving first and then taking the lower limit gives the result. Formula (44) itself uses no rank constraint.

For **different ranks**, compare $L(s,A)^{d_B}/L(s,B)^{d_A}$ for positive-rank $A,B$. Unless the two multisets have the same constituent proportions $A_i/d_A=B_i/d_B$ for every $i$, the new vector $m_i=d_B A_i-d_A B_i$ is nonzero and balanced. Thus all the sharp patterns apply. In particular, for any two distinct unitary cuspidals of ranks $a,b$, the vector has entries $b,-a$, so the two-box opposite net event with unit thresholds has logarithmic cost asymptotic to $\pi^2 H^2/((a^2+b^2)\log M)$ in (31). For a fixed list of cuspidals the shared spans of Section 9.2 apply at once to all these comparisons and to arbitrary balanced products built from the list with nonzero reduced vector. The witnessing boxes can depend on the product.

### 9.4. Rankin–Selberg comparisons

Take unitary isobaric pairs $(A,B)$ and $(C,D)$ with
$\operatorname{rank}(A)\operatorname{rank}(B)=\operatorname{rank}(C)\operatorname{rank}(D)$. Compare

$$
 \frac{L(s,A\times\widetilde B)}{L(s,C\times\widetilde D)}.
$$

Use the two unitary tensors of Section 8.3. If at any common good prime
$a_A(p)\overline{a_B(p)}\ne a_C(p)\overline{a_D(p)}$, all the pattern conclusions apply to this quotient. If these traces agree cofinitely the scalar functions coincide by (44) for the tensors. Equivalently the squared difference of these products of traces has divergence coefficient exactly the sum of squared multiplicity differences **after tensor decomposition**. Different input ranks are allowed. The multiplicity of the trivial constituent of $A\times\widetilde B$ is $\sum_i A_i B_i$ in multiplicity coordinates by the $t=0$ pole rule and the norm-power count.

In particular the self-products of two individual cuspidals each contain a common trivial constituent. A unitary character twist multiplies the good first trace by a unit scalar at almost all primes by Section 8.2. When one cuspidal is a unitary character twist of the other, the first traces of their self-products therefore agree cofinitely, and (44) gives equality of the tensor multisets, hence of their parameters at every place. In rank one the self-product is always the trivial singleton, by the rank and the multiplicity formula. Distinct imaginary norm powers therefore already show that self-products alone cannot recover the input.

For a concrete example use the classical newform theorem in the following form. A primitive normalized holomorphic cuspidal eigenform of weight $k$ gives a unitary cuspidal on $\mathrm{GL}_2/\mathbb Q$ with first trace $a_p p^{-(k-1)/2}$ at primes away from its level. Use also that $\Delta=q\prod_{n\ge1}(1-q^n)^{24}$ is the normalized weight-12 level-one eigenform, and the modularity theorem for elliptic curves over $\mathbb Q$, giving a weight-two newform of level the conductor with $a_p=p+1-\#E(\mathbb F_p)$ at good primes. Take the curve $E$ given by $y^2=x^3-x$.

Its discriminant is $64$, and at 3 it has three affine points and the point at infinity. Its trace is zero. The coefficient of $q^3$ of $\Delta$ is $\binom{24}2-24=252$, giving normalized trace $252/3^{11/2}$. Hence the rank-four self-products have first traces $0$ and $252^2/3^{11}$ at 3. Their quotient has the stated opposite excesses, including the microscopic conclusion, after cancelling the trivial factor and any other common divisor. This application uses the classical identifications just stated and the conditional unitary hypotheses.

The comparison also gives a family of conditional degree extensions with an explicit size factor. For each fixed $j\ge1$ form the $j$-fold tensor powers of each of the two rank-four self-products by repeated use of Section 8.3. They are unitary isobaric of rank $4^j$. At 3 the first traces for the $\Delta$ and elliptic curve products are $(252^2/3^{11})^j$ and zero, respectively. At each step the local parameters at 3 are unramified by the tensor rule. The resulting difference vector $m^{(j)}$ has norm at least $\sqrt2$, since it is a nonzero integral balanced vector with both signs.

In the two-box conclusion of Section 1 the guaranteed excess on each side is at least $3H\|m^{(j)}\|_2/4$. Both the prime density bound and the exact two-box rate use this same norm. For any fixed finite set of powers, taking the union of their constituent lists gives common spans for all these comparisons. No uniformity as $j$ tends to infinity is needed.

### 9.5. Other bases and shifted lines

For a fixed finite list of unitary products or pairs over possibly different number fields, form the tensors over their own fields first. Induce the results as in Section 8.3, and compare at equal **absolute** rank (rank times base degree). Collect equal constituents after induction. The criterion (44) and all the conclusions for a nonzero difference then apply. In particular different cuspidals over the original base need not separate scalar functions. A field automorphism can permute the local factors above the same rational prime. The proof never treats different primes of equal norm as independent circles.

For instance take $K=\mathbb Q(i)$ and the quadratic characters of $K$ cut out by adjoining $\sqrt{2+i}$ and $\sqrt{2-i}$. Their defining square classes differ, by the valuation at the prime $(2+i)$. Conjugation interchanges the two extensions and permutes the Euler factors with the same norms, including the ramified factors. Their scalar Artin functions are equal. If unitary cuspidal representatives are desired, the same `Artin.Bijection` (22691–22698) over $K$ gives distinct unitary singletons with those finite factors. This example additionally uses that Artin clause for the comparison to cuspidals.

Here is a further degree consequence allowing real translates. Take a fixed finite set $X\subset(-1/2,1/2)$ and consider the divisor of the real combination of orders of $L_i(s+x)$ with coefficients $m_{xi}$, $x\in X$, in Theorem 2. At sufficiently high heights the contributions for distinct $x$ are on disjoint lines $\Re s=1/2-x$. Indeed the equation and the line condition locate the completion zeros, and poles and gamma singularities have only finitely many fixed ordinates. The ordinate counts for each $x$ are the original $N_i$. This agrees for completed orders with the real-twist clause for unitary coordinates (33584–33591 of the pinned file). Let $d(x)=\sum_i m_{xi}d_i$.

* If some row is nonzero and $d(x)=0$ for that row, its opposite net counts alone give the two surviving masses of Section 9.2 for the whole combination, regardless of the other rows. The net signs are asserted only on that line. The other lines can change the total net count, but they cannot decrease either pointwise surviving mass.
* If there are rows with $d(x)>0$ and $d(y)<0$, there are $\gg TL$ disjoint intervals of length $1/L$ with both masses $\gg M$, for $L_{\min}\le L\le U/M_2$ with $M_2$ sufficiently large for the fixed data. Use the one-box zero target at the lower $H$ of (5). The signed counts of the two rows are $d(x)M/(2\pi)+O_m(\sqrt{\log(2+M)})$ and the corresponding expression for $y$. Choose $M_2$ depending also on the two fixed nonzero degrees and the coefficients so the errors are at most half the respective main magnitudes. The two lines cannot cancel. At this lower $H$ we have $\log R=\log M_*-\log(C_0^2\log(2+M))\gg\log(2+M)$ by enlarging $M_2$ and the starting height. For $L<\ell$ use $U/\ell\le M\le U$ and $M_*=U/\ell$. Thus $H^2/\log R$ is bounded throughout this range.

In particular these alternatives cover every nonzero array of total degree zero and some unequal-degree quotients. Without balance or a substitute condition there is a simple obstruction. For quadratic $E/\mathbb Q$, $\zeta_E/\zeta_{\mathbb Q}$ is a nonprincipal Dirichlet function and has no poles in the strip.

## 10. Finite statements and their relation to the analytic proofs

[ZetaSeparation.lean](ZetaSeparation.lean) contains finite results for Lean 4.34.1 with just the `Init` import. Its ticks, multiplicities, weights, costs and thresholds are natural numbers. Real-valued versions and reductions to integer data are justified below on paper. The names in parentheses belong to the `ZetaSeparation` namespace. Run `lake build ZetaSeparation` at the repository root. Work with finite lists of distinct points, each entered once with its full multiplicities. The height map takes values in integer ticks and need not be injective. If a continuous height is replaced by its cell index, retain the point as a separate identifier. All boxes below are half open on the right.

### 10.1. Sampling and projection

Let $\mathcal T$ be a finite strictly increasing list of **integer** starting ticks, with nonnegative integer weights $w_t$ of positive total $W_1$ and nonnegative integer costs $e_t$. For a positive integer threshold $D$ and a positive integer $s_0$ we have the sampling and packing implication (`sample_many`, `pack_good_samples`)

$$
 2\sum_{\mathcal T}w_t e_t\le D\sum_{\mathcal T}w_t
 \quad\Longrightarrow\quad
 \begin{gathered}
  \exists\ \mathcal U\subseteq\mathcal T,\qquad e_t\le D\ (t\in\mathcal U),\\
  t+s_0\le u\quad(t<u,\ t,u\in\mathcal U),\\
  \left(\sum_{\mathcal T}w_t\right)^2
  \le 4s_0|\mathcal U|\sum_{\mathcal T}w_t^2 .
 \end{gathered}
 \tag{45}
$$

Indeed, the starts with $e_t>D$ have total weight at most $W_1/2$. By Cauchy–Schwarz the number of remaining starts is at least $W_1^2/(4\sum w_t^2)$. Choose the least remaining start $t$ and remove all remaining starts in $[t,t+s_0)$. Each such step uses at most $s_0$ distinct integer ticks. Iteration proves (45). The spans of length $s_0$ are disjoint and retain any block inclusion imposed on the candidate spans. If $W_1^2>4s_0 k\sum w_t^2$ there are at least $k+1$ choices for integer $k\ge0$. The proof also works for real nonnegative weights and costs and a positive real threshold. The integer spacing hypothesis matters. Five distinct real starts in an interval of length less than one, with unit weights, zero costs and $s_0=1$, would require $25\le20$ in (45).

For the projection (`many_opposite`) take two lists $A,B$ of factors with nonnegative integer orders $n_f(x)$, positive integer degrees $d_f$ and nonnegative integer copy counts $p_f$. Index by list positions, so the signs below refer to occurrences. Require $\sum_A p_f d_f=\sum_B p_f d_f$ and $P=\sum_A p_f+\sum_B p_f>0$. Use integer parameters $0<\tau<h$, baseline $m\ge0$, width $0<w<d$ and shift $d$. Put $I=[t,t+w)$ and $I'=I+d$, so $s_0=d+w$. The cost `patternError` is the sum over the factors, once per list entry, of

$$
 (N_f(I)-d_fm-\sigma_f h)^2+
 (N_f(I')-d_fm+\sigma_f h)^2,\qquad
 \sigma_f=1\ (f\in A),\quad \sigma_f=-1\ (f\in B).
$$

Here $N_f$ sums $n_f$ over points in the box. Even when $d_fm-h$ is negative, the falling error can be written $(N_f+h-d_fm)^2$. Suppose the moment condition in (45) holds with $D=\tau^2$. For every chosen $t$ and every factor occurrence, each absolute error is at most $\tau$. Hence on $I$ we have

$$
 \sum_f \sigma_f p_f N_f(I)
 \ge m\sum_f\sigma_f p_f d_f+(h-\tau)\sum_f p_f
 =P(h-\tau).
$$

On $I'$ the same sum is at most $-P(h-\tau)$. Interchanging the finite sums identifies these quantities with the two signed masses. Adding any common nonnegative order function to the products and removing at each point any mass bounded by both new orders leaves their difference unchanged. Therefore, for all such choices,

$$
 E_+(I)\ge E_-(I)+P(h-\tau),\qquad
 E_-(I')\ge E_+(I')+P(h-\tau)
$$

for the reduced masses, and the same net inequalities hold for the two residual counts after partial removal. Each residual count dominates its fully reduced counterpart. Thus the span has both surviving masses at least $P(h-\tau)>0$. Selecting a positive point in $I$ and a negative point in $I'$ gives strictly ordered witnesses since $d>w$.

Here are explicit data realizing the numerical example. Use two copies of a degree-one factor $f$ against one copy of a degree-two factor $g$, with $m=5$, $h=3$, $\tau=1$, $w=1$ and $d=2$. For $t=0,3,\ldots,36$ put orders $(n_f,n_g)=(8,7)$ at tick $t$ and $(2,13)$ at tick $t+2$, with zero orders elsewhere. Give these thirteen starts weight 1000. Each has cost zero. Add start 1 with weight 1. Its first box is empty and its second box has counts $(8,7)$, so its cost is $8^2+7^2+6^2+6^2=185$. Hence $2\cdot185\le13001$ and

$$
 13001^2=169026001>4\cdot3\cdot13000001=156000012 .
$$

The bound certifies at least two disjoint spans in $[0,39)$, each with the two indicated net excesses at least six in magnitude. Arbitrary common multiplicities may be added to the products.

**Common spans.** `Simultaneous.many_common_spans` packs a single family of spans on a grid. Each of $r$ distinct factors has a designated pair of boxes inside the span of length $s_0$, with common width $w$ and shift $d>w$. For pair $j$ use targets $d_i m\pm h\mathbf1_{i=j}$ for factor $i$, taking the plus sign first. Use (45) with $D=\tau^2$ and cost equal to the sum of squared errors over all pairs, boxes and factors. Given this bound and $h\ge2r\tau$, every nonzero pair of disjoint nonnegative integer coefficient vectors of equal weighted degree has an opposite-sign witness in one of those pairs. The pair may depend on the relation. Both surviving masses in the span are at least half the largest coefficient times $h$. The bound allows arbitrary common multiplicities and any admissible pointwise cancellation. The real-weight statement in Section 9.2 uses the paper argument.

### 10.2. Signed tests and a finite maximum

For nonnegative orders $a_x,b_x$ define $E_\pm$ from their difference. Suppose $k_x=k_x^+-k_x^-$, both parts nonnegative, and $k_x^+\le C$ on $I$, with $C>0$. Termwise majorization gives the finite localization inequality (`localize`)

$$
  \sum_x (a_x-b_x)k_x\le C E_+(I)+
     \sum_x |a_x-b_x|\big(k_x^-+\mathbf1_{x\ {\rm outside}\ I}k_x^+\big).
$$

Write $Y$ for the signed reading on the left and $\mathcal L$ for the final sum on the right. For $H,\tau>0$ use the cost $(|Y-(CH+\tau)|+\mathcal L)^2$. Add the corresponding cost with roles reversed on $I'$. Use one kernel family indexed by box start, evaluated at $t$ and $t+d$, with the cap on the respective boxes for every candidate start and with $s_0=d+w$ as above. Under (45) with $D=\tau^2$ each selected start has $Y-\mathcal L\ge CH$ and the analogous reverse reading. Consequently $E_+(I),E_-(I')\ge H$ (`many_from_tests`). The two boxes and their span have the indicated witnesses, also after any partial removal. This conclusion concerns the two parts separately, as in (18).

For the maximum argument (`peak_detection`, `tail_budget`, `three_bins`, `fixed_width`), take finitely many consecutive bins, with total variation $M_i$ in bin $i$ and $\delta_i=1+|i-c|/20$ about a fixed bin $c$. Suppose $f_i\ge0$, $\sum_i f_i\delta_i>0$ and

$$
 \sum_i f_iM_i\ge 320H\sum_i f_i\delta_i,\qquad H>0.
$$

At a maximizer of $M_i/\delta_i$ we have $M_j\ge320H\delta_j$ and $M_i\le(1+|i-j|/20)M_j$. The use of the integer penalty $20\delta_i$ with threshold $16H$ is equivalent. Call every index passing the first inequality eligible. For every listed $j$ use nonnegative weights on all points, in units of $1/(120Q)$ for $Q>0$. Neighboring bins beyond the list may be taken empty.

* For every $j$ the weights are at least $23Q$ on the central bin and at most $360Q$ throughout the triple.
* For eligible $j$ the absolute signed reading over all bins is at most $320QH$. For **every** $j$ the sum of the two weighted reduced masses outside the triple is at most $\sum_i c_{ji}M_i$, with $c_{ji}\ge0$ and $\sum_i c_{ji}(1+|i-j|/20)\le17Q$.

At the maximizing $j$ the two weighted masses on the triple sum to at least $23QM_j$ and differ by at most $320QH+17QM_j\le18QM_j$. Each ordinary mass is therefore at least $5M_j/720\ge2H$. One sign contributes at least $M_j/2$ in the central bin. Include the neighbor with the larger mass of the other sign, if there is a neighbor. The selected union contains at least half the other sign's total on the triple, hence at least $H$. This proves both lower bounds on a union of at most two adjacent bins, uniformly over cancellations.

### 10.3. Passage to finite data

**Boxes.** Under the hypotheses of Theorem 2, for two distinct multisets of equal rank, remove common constituents first and take one entry per remaining constituent, with its multiplicity as $p_f$. In Section 6 choose columns $v_{f1}=\sigma_f$ and $v_{f2}=-\sigma_f$ for $[0,1]$ and $[2,3]$. Round $M/(2\pi)$ and $H$ to integers $m,h$, and put $\tau=\lfloor h/4\rfloor$. The absolute change in each target is $O(1)$ for the fixed data. By (15) and (24)–(29) with $B=\kappa U$, the normalized height mean of the **sum of the actual squared count errors** is

$$
 O(\log(2+M))+o(H^2).
$$

Indeed each nonnegative endpoint zero sum has bounded second moment under the height weight by (25), the bounded deterministic term and the endpoint estimate after (29). Apply the squared triangle inequality to the box and its two endpoint errors, then sum over the fixed list. By increasing $C_0$ and then $M_0$ in (5) the mean is strictly less than $\tau^2/2$ throughout the range for large $T$.

For fixed $T$ use a grid with step $\Delta=1/(Ln)$ and starts $t$ on the grid in $J$. The width and shift in ticks are $n,2n$, so $s_0\Delta=3/L$. Use the index of the cell containing each point for the height map. Only finitely many points are needed in the block, and grid membership in half-open intervals is exact. The weight is continuous and the counts have only finitely many jumps. Riemann sums preserve the strict moment inequality for large $n$, irrespective of the values at the jumps. At fixed grid size multiply all weights by a sufficiently large common number and round to nonnegative integers, preserving strictness and positive total weight. Taking this scale to infinity first and then $n\to\infty$ gives

$$
 \frac{(\sum w_t)^2}{4s_0\sum w_t^2}
 \ \longrightarrow\
 \frac{(\int_J W(t)\,dt)^2}{4(s_0\Delta)\int_J W(t)^2\,dt}
 \gg TL e^{-4S}
$$

by (15). Since $s_0\Delta$ is fixed in this limit, the grid density cancels exactly. Thus suitably fine finite samples recover the same order of lower bound. This reduction uses a second moment for the actual errors. The unconditional first-moment argument (39) alone would not justify it. For the common spans of Section 9.2 use its $2r$ boxes with offsets $4(j-1)n$ for pairs $1\le j\le r$, $s_0=(4r-1)n$ and $\tau=\lfloor h/(4r)\rfloor$. The same bound on the sum of squared errors gives the required strict inequality after enlarging $C_0,M_0$.

**Ordered tests.** For integer products in Section 5.3 set the height weight to zero at excluded centers. Its integral remains $\gg T$ by (15) and Section 5.3, and $\int W^2$ can only decrease. Omit the excluded starts from the finite list entirely, so that every sampled kernel satisfies the required bounds even at starts of zero weight. At each unexcluded center take the real kernel in (16) and its translate, reversing the signed orders for the second reading. Use the finite divisor points at heights in $[T/2,3T]$, retaining their true locations in evaluating the kernels.

Both omitted tails are uniformly $o(1)$ by full-strip damping. By (17)–(18) and their proof, the leakages for the actual positive and negative parts of the real kernels are $o(1)$ uniformly and the positive kernel parts in the boxes are bounded by a fixed $C>0$. By (15) and (19), the two readings about the common target $g_0H$ each have mean squared error $O(1)+o(H^2)$ under the restricted normalized weight. Indeed this bound holds for the cut prime polynomials under the original normalized weight, by their tilted means and bounded variances. Restriction costs a bounded factor in this upper bound, and the deterministic terms are bounded. This argument requires no formula for the mean after exclusion.

Take $h_1=\lfloor g_0H/(2C)\rfloor$ and $\tau=g_0H-Ch_1\ge g_0H/2$. The summed test cost of Section 10.2, with output $h_1$ in place of $H$, has mean strictly below $\tau^2/2$ once $H_0$ is large. Use starts $t-3b\ell/2$ on a grid of step $b\ell/n$, with widths $3n$, shift $4n$ and $s_0=7n$. Here $H_0$ is also large enough that $h_1\ge1$. The exclusion set is a finite union of intervals. The remaining integrands are piecewise continuous, so the same limiting argument gives $\gg T e^{-4S}/(b\ell)$ spans.

To obtain integer test data on a fixed finite grid, scale both kernel parts, $C$ and $\tau$ by the same large integer and round, rounding $C$ up. The costs divided by the square of the scale converge to the real costs by continuity of absolute values and finite sums. Strictness persists. This passage concerns the ordered result. Section 5.4 uses a further argument for (4).

**Fixed width.** For integer products, fix a successful unexcluded center in Section 4.2 and truncate to $|i|\le\lceil U^2\rceil$ about bin $c=0$. This uses the linear penalty of Section 4.2 for the length-two conclusion. The sharper displacement bound there uses the exponential variant. The high-frequency test beyond this range contributes $o(1)$ by Gaussian decay and unit counts. Throughout these bins the thinness condition of Section 3 holds. With $f_i=e^{-((|i|-1/2)_+)^2}$, the detection implies $\sum f_i M_i\gg x^{1/d}$, while $\sum f_i(1+|i|/20)$ is bounded.

Choose $H=\lfloor c' x^{1/d}\rfloor$ with a sufficiently small fixed $c'>0$ so the detector inequality in Section 10.2 has strict slack. An eligible center has $|j|\ll U/H$ by the unit count, so the omitted signed sech tail there is uniformly $o(1)$. Its retained signed reading is $O(1)$ before scaling, less than $320H/120$ for large $T$ when $x\ge\ell$. For the fixed-$x$ extension enlarge $x_0$ after choosing $c'$ so that $H\ge1$ and the same strict bound holds for the bounded signed reading. For every listed $j$ the real part of the kernel is positive everywhere on the retained points, exceeds $23/120$ on the center and is bounded by $1/\cos(6/5)<360/120$ on the triple.

For every listed $j$ the Section 4.2 exterior majorants bound the absolute contributions point by point, so they control the sum of both weighted reduced masses outside the triple. Their sum with penalties is strictly below $17/120$. With finitely many bins and points one can therefore approximate the detector coefficients by nonnegative rationals and scale the kernel weights by $120Q$ for a sufficiently large integer $Q$, rounding the point weights down and the exterior majorants up. The strict margins absorb the finite rounding errors. Clearing the detector denominators leaves its inequality unchanged. To use `fixed_width` put $m=\lceil U^2\rceil$, relabel bin $i$ by $i+m$, set $c=m$ and give its points height tick $i+m+1$ with offset zero and width one. Evaluate the kernels at the true locations. The general real weights of (7) are treated on paper.

The formal results apply to finite integer data. The grid limits and rounding arguments in this subsection, the arithmetic identifications, analytic continuation, zero locations and the asymptotic estimates are paper arguments. The module does not import the upstream project.

[L1002-L1014]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1002-L1014
[L37684]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37684
[L22724]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22724
[L22706-L22714]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22706-L22714
[L9989]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9989
[L1513-L1518]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1513-L1518
[L1103]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1103
[L1018-L1019]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1018-L1019
[L1127-L1133]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1127-L1133
[L22663-L22670]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22663-L22670
[L1157-L1158]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1157-L1158
[L1234-L1241]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1234-L1241
[L22632]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22632
[L22713-L22714]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22713-L22714
[L5967]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L5967
[L22707-L22712]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22707-L22712
[L22672-L22676]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22672-L22676
[L9833-L9836]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9833-L9836
[L22710]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22710
[L22682-L22698]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22682-L22698
[L22785-L22786]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22785-L22786
[L37621-L37625]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37621-L37625
[L37634-L37637]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37634-L37637
[L6018-L6034]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L6018-L6034
[L37621]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37621
[L8289]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8289
[L8929-L8930]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8929-L8930
[L23571-L23597]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23571-L23597
[L23599-L23611]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23599-L23611
[L23653-L23654]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23653-L23654
[L22741-L22743]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22741-L22743
[L22745-L22760]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22745-L22760
[L22764-L22773]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22764-L22773
[L2535-L2539]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L2535-L2539
[L9935-L9937]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9935-L9937
[L1285-L1302]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1285-L1302
[L1513-L1524]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1513-L1524
[L2349-L2355]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L2349-L2355
[L9917]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9917
[L9948-L9950]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9948-L9950
[L1458-L1470]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1458-L1470
[L1141-L1152]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1141-L1152
[L1162-L1168]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1162-L1168
[L1189]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1189
[L4339-L4343]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L4339-L4343
[L6036-L6038]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L6036-L6038
[L22770-L22772]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22770-L22772
[L2473-L2476]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L2473-L2476
[L1499-L1511]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1499-L1511
[L9926-L9944]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9926-L9944
[L1462]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1462
[L22753]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22753
[L22064-L22065]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22064-L22065
[L21805-L21820]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L21805-L21820
[L22044-L22060]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22044-L22060
[L21843]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L21843
[L22049-L22053]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22049-L22053
[L22059-L22060]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22059-L22060
[L24048-L24069]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L24048-L24069
[L24050-L24055]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L24050-L24055
[L33576-L33596]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L33576-L33596
[L22768-L22769]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22768-L22769
[L1336-L1339]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1336-L1339
[L2352-L2355]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L2352-L2355
[L2382-L2384]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L2382-L2384
[L1475-L1477]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1475-L1477
[L2367-L2372]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L2367-L2372
[L2535-L2536]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L2535-L2536
[L22069-L22073]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22069-L22073
[L21865-L21878]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L21865-L21878
[L1462-L1470]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1462-L1470
[L22745-L22748]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22745-L22748
[L21884-L21887]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L21884-L21887
[L24071-L24073]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L24071-L24073
[L5969]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L5969
[L21816-L21820]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L21816-L21820
[L22073]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22073
[L22056]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22056
[L37639-L37641]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37639-L37641
[L23020-L23022]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23020-L23022
[L22920-L22930]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22920-L22930
[L22936-L22945]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22936-L22945
[L22947-L22950]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22947-L22950
[L2571-L2572]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L2571-L2572
[L675-L689]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L675-L689
[L330-L351]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L330-L351
[L348-L351]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L348-L351
[L203-L209]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L203-L209
[L816-L819]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L816-L819
[L394-L400]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L394-L400
[L335]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L335
[L580-L583]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L580-L583
[L638-L643]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L638-L643
[L332-L335]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L332-L335
[L957-L981]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L957-L981
[L182]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L182
[L711-L715]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L711-L715
[L104-L105]: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L104-L105
