# Prescribing the three radicals of a primitive sum

**Abstract.** Let $a,b$ be coprime positive integers with $a+b=c$. For fixed $x\in[0,1]^3$ we require the radicals of $a,b,c$ to be within constant factors of $X^{x_1},X^{x_2},X^{x_3}$, respectively. Write $s=\sum_i x_i$ and $m=\max_i x_i$. If $s>1$ and $2(s-1)\ge m$, we obtain $\gg X^{s-1}$ ordered triples with $X<c<2X$ and $a/c$ in any fixed nonempty open subinterval of $(0,1)$, for every sufficiently large real $X$. Polynomial identities extend the count below this threshold. In particular the same lower bound holds for $x=(r,r,r)$ throughout $6/17\le r\le1$. The proofs are unconditional.

## 1. Which three sizes occur together?

Write $\operatorname{rad} n=\prod_{p\mid n}p$ for a nonzero integer $n$, with $\operatorname{rad}(\pm1)=1$. We count ordered triples

$$
 n=(a,b,c),\qquad a,b\in\mathbb Z_{>0},\qquad
 a+b=c,\qquad \gcd(a,b)=1.
$$

Fix a nonempty open interval $I\subseteq(0,1)$ and a point $x=(x_1,x_2,x_3)\in[0,1]^3$. Put

$$
 s=x_1+x_2+x_3,\qquad t=s-1,\qquad m=\max_i x_i.
$$

We assume $s>1$ in our lower bounds.

**Question.** For which $x$ can we find a constant $C\ge1$ such that for every sufficiently large real $X$ at least a constant times $X^t$ distinct triples satisfy

$$
 X<c<2X,\qquad a/c\in I,\qquad
 C^{-1}X^{x_i}\le\operatorname{rad} n_i\le C X^{x_i}
 \quad(1\le i\le3)?
 \tag{1}
$$

Write $N_x(X,I,C)$ for the number in (1). The constants and thresholds may depend on $x$ and $I$. In particular a zero exponent means a bounded radical. The order matters since $x_3$ always belongs to the sum. No ordering of the two summands is imposed.

### Theorem 1. Direct count

If $2t\ge m$, there exists $C=C(x,I)$ such that

$$
 N_x(X,I,C)\gg_{x,I} X^t
 \tag{2}
$$

for all sufficiently large real $X$. This includes equality and allows a zero coordinate.

Suppose first that all $x_i>0$. We impose divisibility of each $n_i$ by a number of size $X^{1-x_i}$ supported on fixed primes. The product of the three moduli has size $X^{2-t}$, leaving a count on the scale $X^t$ in a region of area comparable to $X^2$. A prime whose square divides one of the remaining quotients is $O(X^{m/2})$. When $2t\ge m$, the number of these primes is $o(X^t)$, so a bounded counting error per prime is affordable. The constructions below apply this argument before a polynomial substitution, where the relevant quotient sizes are different.

### Theorem 2. Further ranges

The conclusion (2) holds also in the following families. All $u,v,w,z_i$ in the table belong to $[0,1]$, and $Z=z_1+z_2+z_3$. The degree $D$ refers to the identity used in the proof. **Every permutation** is allowed in the table.

| $D$ | Coordinates | Condition |
|---|---|---|
| $3$ | $((1+u)/3,(1+v)/3,w/3)$ | $u+v+w\ge3/2$ |
| $4$ | $((1+z_i)/4)_{i=1}^3$ | $Z\ge3/2$ |
| $6$ | $(u/6,v/6,1)$ | $u+v\ge1$ |
| $10$ | $((3+z_i)/10)_{i=1}^3$ | $Z\ge2$ |
| $24$ | $(1/4,1/2,1/3)$ | no further condition |

There is a further family of degree $16$. Write $y_+=\max(y,0)$. In the indicated order take

$$
 \begin{gathered}
 x_i=(6-\delta_i)/16,\qquad
 \Delta=\delta_1+\delta_2+\delta_3<14/13,\\
 \delta_1,\delta_3\ge6(\Delta-1)_+,\qquad
 \delta_2\ge2(\Delta-1)_+ .
 \end{gathered}
 \tag{3}
$$

One may exchange the two summands. For $\Delta>1$ the sum still requires $\delta_3\ge6(\Delta-1)$. When $\Delta\le1$ the only restrictions on the individual losses are $\delta_i\ge0$.

For example, taking $u=v=3/4$ and $w=0$ in degree three gives $(0,7/12,7/12)$ in every order. Degree twenty-four gives $s=13/12$. In (3) we have $t=(2-\Delta)/16$.

### Corollary. Equal radical sizes

For every fixed $6/17\le r\le1$ the count in (1) with $x=(r,r,r)$ is $\gg_{r,I}X^{3r-1}$ for a suitable $C$. Here are the substitutions.

| Construction | Parameters | Interval obtained |
|---|---|---|
| Degree $16$ | $\delta_i=6-16r$ | $[6/17,3/8]$ |
| Degree $10$ | $z_i=10r-3$ | $[11/30,2/5]$ |
| Degree $4$ | $z_i=4r-1$ | $[3/8,1/2]$ |
| Theorem 1 | $2(3r-1)\ge r$ | $[2/5,1]$ |

Indeed, common losses $\delta$ in (3) must satisfy $\delta\ge6(3\delta-1)_+$. For $0\le\delta\le1/3$ this is automatic. Above $1/3$ it reduces to $17\delta\le6$. The middle inequality is then weaker, and $3\delta\le18/17<14/13$. In degrees ten and four the common parameters range over $[2/3,1]$ and $[1/2,1]$, respectively. The intervals overlap. At $r=6/17$ the count is $\gg X^{1/17}$. We check the divisibility and square estimates at that point in §7.

Theorems 1 and 2 give two-sided bounds for each radical and a lower bound for the number of triples. We do not determine the least possible diagonal exponent. In particular the argument does not reach $r=1/3$.

## 2. Limit points and upper cutoffs

On (1), taking logarithms gives

$$
 \frac{\log\operatorname{rad} n_i}{\log c}
  =x_i+O_{x,C}(1/\log X).
$$

All logarithms are natural. Thus each target above is a limit point, with realizations in every sufficiently large dyadic interval. [Greg Martin and Reginald M. Simpson][ms] propose attainment of the region in the unit cube with $s\ge1$ and report an explicit open set of limit points unconditionally by the circle method. Their public abstract gives no inequalities describing that open set, so we make no inclusion comparison. The abstract leaves coprimality implicit. We specify primitivity throughout, since $2^j+2^j=2^{j+1}$ would otherwise give the origin.

[Theorem 1 of *Simultaneous radical limits at primitive integral points*](RadicalLimits.md#theorem-1-quantitative-attainment) assumes the ordinary $abc$ inequality for the full limit region. For each fixed odd $d\ge3$ it gives coordinate errors below $4/d$, allowing an admissible residue class and shrinking height and ratio windows subject to a lower bound on their relative width. Here we fix the ratio interval and obtain constant factors in (1) on the specified ranges. Our counts use no conditional input.

For comparison let $0<x_i\le1$. Write $K_x(N)$ for the number of ordered triples of nonzero signed integers $A_1+A_2+A_3=0$ with $\gcd(A_1,A_2,A_3)=1$ and

$$
 \max_i|A_i|\le N,\qquad
 \operatorname{rad} A_i\le |A_i|^{x_i}\quad(1\le i\le3).
$$

This is the convention of [Kane's definition on pp. 1–2][kanedef] and the text following Conjecture 2. Omitting zero entries affects at most six triples, since the other two entries would be $1,-1$ in some order. The PDF abstract instead uses cutoffs $N^{x_i}$. With the individual cutoffs, [Theorems 1 and 2][kane] give

$$
 K_x(N)\gg_x N^t/(\log N)^2\quad(t>0),\qquad
 K_x(N)\ll_{x,\eta} N^{t+\eta}+N^{1+\eta}\quad(\eta>0).
$$

The upper estimate has no condition on $s$. Write $K_x^{<}(N)$ for the count with both the height bound and all three radical cutoffs strict.

When $s>2$, lower one exponent at a time by a fixed $0<\varepsilon<\min_i x_i$. The three smaller counts total $O_{x,\varepsilon,\eta}(N^{t-\varepsilon+\eta}+N^{1+\eta})$. This is negligible compared with the displayed lower bound if $0<\eta<\min(\varepsilon,t-1)$. Subtraction forces each radical into $(|A_i|^{x_i-\varepsilon},|A_i|^{x_i}]$. At $s=2$ the term $N^{1+\eta}$ already prevents this deduction. Even for $s>2$ the subtraction leaves a power of slack and does not select the height and ratio window of (1). Conversely, constant factors alone do not give the strict cutoffs. In §5 we adjust the moduli to obtain $K_x^{<}(N)\gg_x N^t$ whenever $0<x_i\le1$ and $t>0$.

There is also a direct upper comparison for (1). If $\overline I\subset(0,1)$ and $0<x_i<1$, all three entries are comparable to $X$. Thus $C X^{x_i}\le n_i^{x_i+\gamma}$ for any fixed $\gamma>0$ and sufficiently large $X$. Choose $\gamma$ with $x_i+\gamma\le1$ and apply Kane's upper estimate to $(a,b,-c)$ with $N=2X$. Taking $3\gamma$ and the error exponent together below $\eta$ gives, for every $\eta>0$,

$$
 N_x(X,I,C)\ll_{x,I,C,\eta} X^{\max(t,1)+\eta}.
$$

If $m=1$, allow $0\le x_i\le1$. Omit a coordinate of exponent one and count the other two independently. For any $\varepsilon>0$,

$$
 \sum_{n\ge1}\frac{n^{-\varepsilon}}{\operatorname{rad} n}
 =\prod_p\left(1+\frac{1}{p(p^\varepsilon-1)}\right)<\infty.
$$

Each retained entry has $\ll_{C,\varepsilon} X^{x_i+\varepsilon}$ choices, since $1\le C X^{x_i}(2X)^\varepsilon n_i^{-\varepsilon}/\operatorname{rad} n_i$ for every candidate. The two determine the third. Taking $\varepsilon=\eta/2$ gives $O_{C,\eta}(X^{t+\eta})$ on this face even with a zero coordinate and without restricting $\overline I$.

## 3. Counting pairs subject to congruences

We first work at a scale $T$ in a fixed open rectangle $\mathcal R$ whose closure is compact in the positive quadrant. In the direct count $T=X$. For a substitution of degree $D$ we will use $T=X^{1/D}$.

Take a finite family of pairwise coprime positive integers $q_j$ and linear forms $L_j(h,k)=a_j h+b_j k$ with coprime integer coefficients. The forms and the moduli may depend on $T$. Impose

$$
 q_j\mid L_j(h,k)\quad\text{for every }j,\qquad
 Q=\prod_j q_j\le T^2,\qquad E=T^2/Q.
 \tag{4}
$$

The key hypothesis is that for some fixed $\kappa>0$ every nonzero **signed** integer solution of (4) satisfies

$$
 \|(h,k)\|_\infty\ge (Q/T)T^\kappa .
 \tag{5}
$$

This includes pairs on the axes and on any of the lines $L_j=0$.

### Local conditions

Let $d$ be a positive integer with $d=T^{o(1)}$. Allow extra tests modulo $d$ on $h,k$ and the integers $L_j(h,k)/q_j$. Let $\rho$ be the fraction passing the tests among solutions of (4) modulo $dQ$ in both variables. Take a smooth weight $0\le f\le1$ of compact support in $\mathcal R$ with $\int f>0$.

**Lemma 3.** Under (5) the sum of $f(h/T,k/T)$ over the tested solutions is

$$
 E\left(\rho\int f+o(1)\right).
 \tag{6}
$$

The error is uniform for fixed $\kappa,f$ and a common subpower bound on $d$.

**Proof.** Each primitive row takes all residues modulo its modulus equally often. The Chinese remainder theorem gives density $1/Q$ for (4). The tested indicator is periodic modulo $dQ$. In its finite Fourier expansion all normalized coefficients have absolute value at most $1/Q$, and the constant coefficient is $\rho/Q$.

Represent a frequency $(r,v)$ with both coordinates of absolute value at most $dQ/2$. Translation by $d$ times any solution $(h_0,k_0)$ of (4) preserves the indicator. A nonzero coefficient therefore forces

$$
 rh_0+vk_0\equiv0\pmod Q.
$$

For row $j$ take $(h_0,k_0)=(Q/q_j)(-b_j,a_j)$. Its $j$th form vanishes and every other modulus divides both coordinates. Thus $q_j\mid a_jv-b_jr$, so $(v,-r)$ solves (4). For a nonconstant frequency with nonzero coefficient, $M_0=\max(|r|,|v|)$ satisfies (5).

For any fixed positive integer $N$ the weighted exponential sum at this frequency is

$$
 \ll_{f,N} T^2(1+TM_0/(dQ))^{-N}.
$$

Indeed the trivial bound is $O_f(T^2)$. Taking $N$ finite differences in the coordinate of larger frequency bounds the sum after multiplication by $|1-\exp(2\pi i M_0/(dQ))|^N$ by $O_{f,N}(T^{2-N})$. The base of the multiplier is at least $4M_0/(dQ)$. Summing over at most $(dQ)^2$ frequencies, the error divided by $E$ is

$$
 \ll_{f,N} (dQ)^2(1+T^\kappa/d)^{-N}=o(1)
$$

for $N>5/\kappa$, since $Q\le T^2$ and $d=T^{o(1)}$. The constant coefficient gives (6) by Riemann summation. $\square$

### Removing common divisors

Two solutions of (4) have determinant divisible by $Q$. Indeed each primitive row can be completed to an integer matrix of determinant one. In those coordinates the corresponding first entries are both divisible by $q_j$.

More generally, if positive primitive pairs of height $h+k\le Y$ have pairwise determinants divisible by $M_1\ge1$, their number is

$$
 \le 1+Y^2/M_1 .
 \tag{7}
$$

The fractions $h/(h+k)$ lie in $(0,1)$, are distinct by primitivity and differ by at least $M_1/Y^2$. This proves (7).

Fix a large cutoff $B$. Include tests for primitivity at all primes dividing $Q$ and at all primes up to $B$. Suppose the density in (6) is bounded below independently of $B$ for all sufficiently large $T$ depending on $B$. A remaining nonprimitive pair has exact common divisor $g>B$ coprime to $Q$. Division by $g$ gives a primitive solution of (4) of height $O_{\mathcal R}(T/g)$. By (5),

$$
 g\ll_{\mathcal R} E T^{-\kappa}.
$$

For a suitable constant $A$ depending only on the rectangle, (7) with $M_1=Q$ bounds the loss by a constant times

$$
 \sum_{B<g\le A E T^{-\kappa}} (1+E/g^2)
 \ll_{\mathcal R} E T^{-\kappa}+E/B .
 \tag{8}
$$

We now have primitive pairs. For the lower bound we may deduct the full number of exclusions from the weighted sum, since each weight is at most one.

### Square divisors of form values

We use a fixed finite list of distinct, nonproportional, primitive integral homogeneous polynomials $G(h,k)$, each irreducible over $\mathbb Q$ and of positive degree. We avoid their real zeros on $\overline{\mathcal R}$. For each $G$ let $q(G)$ be a divisor of $Q$ forced to divide $G(h,k)$ by (4), possibly $1$.

Two facts explain the local tests. First, at primitive arguments the gcd of the values of two different forms divides a fixed integer. On the chart $k=1$ their univariate polynomials are coprime. Clear denominators in a Bézout identity and homogenize to see that the gcd divides $A_1 k^{e_1}$ for fixed nonzero $A_1$ and some $e_1\ge0$. The other chart shows that it also divides $A_2 h^{e_2}$ with fixed $A_2\ne0$. Since $\gcd(h,k)=1$, the gcd divides $A_1 A_2$.

Second, outside a fixed finite set of primes, a form of degree $e$ has at most $e$ projective roots modulo $p$, all simple. This follows from separability in characteristic zero by excluding primes dividing the discriminant and using both charts. At a simple root $a$ in either chart, the substitution $a+pj$ gives a unique lift modulo $p^2$ by the linear term of the expansion. The same argument lifts one power at a time to any $p^\nu$.

At $p\nmid Q$ outside the fixed set, the loss from nonprimitivity and from squares dividing any of the values is $O(1/p^2)$ in density. Indeed nonprimitivity costs $1/p^2$, and each lifted direction contains at most $p^2$ pairs of residues modulo $p^2$ with a unit coordinate. Enlarge the fixed set so that each such loss is at most $1/2$. The finite products of the surviving densities up to $B$ are bounded below uniformly, since $\sum_p p^{-2}<\infty$.

For $p>B$ with $p\nmid Q$, take $B$ larger than the exceptional primes. Divisibility of $G/q(G)$ by $p^2$ puts a primitive pair in one of the lifted directions. Two pairs in the same direction have determinant divisible by $p^2$ and hence by $Qp^2$. By (7) the cost for each $G,p$ is

$$
 \ll_{\mathcal R,G} 1+E/p^2.
$$

Suppose throughout the rectangle that

$$
 |G(h,k)/q(G)|^{1/2}\ll E
 \tag{9}
$$

on the solutions, and $E\to\infty$. If $p^2$ divides this quotient, then $p\ll E$. All the remaining exclusions together cost $O(E/B)+o(E)$, since the number $\pi(y)$ of primes up to $y$ is $\ll y/\log y$. For this elementary estimate, observe that the primes in $(n,2n]$ divide $\binom{2n}{n}\le4^n$. Sum the resulting bound on dyadic intervals above $\sqrt y$ and use the trivial bound below it. The saving from counting primes is needed when (9) holds at equality of exponents.

In each application we specify the tests at the fixed primes and at the primes dividing $Q$. At distinct primes the conditional densities multiply by the Chinese remainder theorem. Once their product has a positive lower bound independent of $B$, choose $B$ beyond the fixed set and large enough for the $O(E/B)$ losses, then let $T$ grow. Equations (6) and (8) and the square estimate leave $\gg E$ primitive pairs. With only primitivity required, (9) and the square tests can be omitted.

## 4. Two small signed solutions

For the three forms $h,k,h+k$ we need moduli of specified sizes for which (5) holds. Two independent solutions of small height will give the lower bound for every nonzero solution by taking determinants.

**Lemma 4.** Let $u,v$ be positive integers, $w=u+v$, and $d_1,d_2,d_3$ nonnegative integers of even total. Put

$$
 e=(d_1+d_2+d_3)/2,\qquad M=\max(e,d_1,d_2,d_3).
$$

There are two nonproportional integer pairs $(h,k)$ satisfying

$$
 u^{d_1}\mid h,\qquad v^{d_2}\mid k,\qquad w^{d_3}\mid h+k,\qquad
 \max(|h|,|k|,|h+k|)\le 2(2w)^M .
 \tag{10}
$$

**Proof.** View the three entries as $h,k,-h-k$. If some $d_i\ge e$, it is at least the sum of the other two. Express its base as a signed sum of the other bases and expand its power. Each monomial is divisible by at least one of the other two prescribed powers, by its exponents. Grouping accordingly gives a triple of sum zero with the chosen entry nonzero. The sum of the absolute sizes in the expansion is at most $(2w)^{d_i}$. A second triple has zero in that entry and opposite entries equal up to sign to the product of the other two powers. These triples are independent, and projection onto the first two entries preserves independence on the plane of sum zero.

Otherwise put

$$
 A=e-d_1,\qquad B=e-d_2,\qquad \ell=e-d_3.
$$

All three are positive and $e=A+B+\ell$. The desired powers have exponents $B+\ell,A+\ell,A+B$. We construct two pairs with different relative signs.

For integers $b,i,j\ge0$ define $\Phi_b(i,j)=\Phi_b(i,j,u,v)$ by

$$
 \begin{aligned}
 \Phi_b(i,0)&=0,\\
 \Phi_b(0,j)&=\binom{b+j-1}{b}u^b w^{j-1} &&(j\ge1),\\
 \Phi_b(i,j)&=u \Phi_b(i-1,j)+v \Phi_b(i,j-1) &&(i,j\ge1).
 \end{aligned}
$$

For $j>0$ this is positive and divisible by $u^{i+b}$. The assertions follow along the recursion, as does the bound $\Phi_b(i,j)\le(2w)^{i+j+b-1}$ for $i+j>0$, starting with $\binom{b+j-1}{b}\le2^{b+j-1}$. Define the signed sum

$$
 H_b(i,j)=\Phi_b(i,j,u,v)+(-1)^b \Phi_b(j,i,v,u).
$$

We claim

$$
 w^{i+j-1}\mid H_b(i,j)\qquad(i+j>0).
 \tag{11}
$$

The same interior recursion holds for $H_b$. The boundary values give $H_0(i,j)=w^{i+j-1}$ for $i+j>0$ by induction. For the next index, Pascal's identity on the two axes gives

$$
 \begin{aligned}
 H_{b+1}(0,j)&=uH_b(0,j)+wH_{b+1}(0,j-1) &&(j\ge1),\\
 H_{b+1}(i,0)&=-vH_b(i,0)+wH_{b+1}(i-1,0) &&(i\ge1).
 \end{aligned}
$$

Here $H_b(0,0)=0$. The first identity extends to all $i$ in place of $0$. Indeed, set

$$
 D(i,j)=H_{b+1}(i,j)-uH_b(i,j)-wH_{b+1}(i,j-1)
 \qquad(j\ge1).
$$

Then $D(0,j)=0$. For $i\ge1$ the interior recursion and the second axis identity give

$$
 \begin{aligned}
 D(i,1)-uD(i-1,1)
 &=u\big(wH_{b+1}(i-1,0)-vH_b(i,0)-H_{b+1}(i,0)\big)=0 .
 \end{aligned}
$$

For $i\ge1,j\ge2$ we have $D(i,j)=uD(i-1,j)+vD(i,j-1)$. Thus $D$ vanishes. The two identities now prove (11) by induction on $b$, and within the step from $b$ to $b+1$ by induction on $i+j$. When $i+j=1$ the divisibility is automatic.

Use the two summands of $H_b(i,j)$ as the pair $(h,k)$, first with

$$
 (b,i,j)=(\ell-1,B+1,A+1),\qquad
 \text{then with }(b,i,j)=(\ell,B,A+1).
$$

The first choice gives $(i+b,j+b,i+j-1)=(d_1,d_2,d_3+1)$, the second $(d_1,d_2+1,d_3)$. Both have $i+j+b-1=e$. Each coordinate is bounded by $(2w)^e$ in absolute value and the sum by twice that. Both first entries are positive and the two second entries have opposite signs. This proves (10). $\square$

### Choosing fixed bases

Take $0<z_i\le1$ with $\beta=z_1+z_2+z_3-1>0$. Write

$$
 \sigma=\max(1-\min_i z_i,1-\beta/2)<1,\qquad
 (L_1,L_2,L_3)=(L,L+1,2L+1).
$$

For a positive integer $L$ these bases are pairwise coprime. Fix $L>2$ so large that

$$
 \sigma\frac{\log(2(2L+1))}{\log L}<1 .
$$

Take $d_i$ to be the largest even integer at most $(1-z_i)\log T/\log L_i$ and put $q_i=L_i^{d_i}$. Then

$$
 q_i\asymp T^{1-z_i},\qquad Q\asymp T^{2-\beta},\qquad
 E\asymp T^\beta,\qquad M\le\sigma\log T/\log L.
 \tag{12}
$$

All constants here may depend on the chosen bases. Apply (10) at $u=L,v=L+1$. Both pairs have norm at most $T^{1-2\kappa}$ for some fixed $\kappa>0$ and all large $T$. Every nonzero solution has nonzero determinant with at least one of them. Its absolute value is at least $Q$ by (4) and at most $2T^{1-2\kappa}\|(h,k)\|_\infty$. This gives (5). Adding a bounded number of even steps to the exponents preserves the argument, since $M$ then increases by at most a constant.

## 5. Three lines and additional forms

Use the notation

$$
 F_1=h,\qquad F_2=k,\qquad F_3=h+k .
$$

Add any fixed finite list of forms $G$ as in §3, distinct also from these lines up to proportionality. Let $d_*$ be the largest additional degree, or zero for the empty list.

**Lemma 5.** Suppose $0\le z_i\le1$, $\beta=\sum_i z_i-1>0$ and

$$
 2\beta\ge\max(z_1,z_2,z_3,d_*).
 \tag{13}
$$

In any rectangle $\mathcal R$ as in §3 avoiding all the zeros on its closure, there are $\gg T^\beta$ primitive pairs in $T\mathcal R$ with

$$
 \operatorname{rad} F_i(h,k)\asymp T^{z_i},\qquad
 \operatorname{rad} G(h,k)\asymp T^{\deg G}.
 \tag{14}
$$

For any given finite set of primes we can arrange, before choosing $\mathcal R$, that the orders of all the form values are fixed for large $T$, except for at most one initial line per prime whose order tends to infinity. Here the order at $p$ of a nonzero integer is the exponent of $p$ in its absolute value.

### Positive parameters

Use (12) for the three lines. Include in a fixed set $S$ all primes specified in the lemma, all primes of the bases and all primes needed for the gcd and root arguments of §3. We also include the small primes excluded there for the density bound.

At $p\mid q_i$ require $F_i/q_i$ and a complementary coordinate to be units modulo $p$. Either other line serves as the complement, since each pair of lines has determinant $\pm1$. Conditional on $q_i\mid F_i$ the density is $(1-1/p)^2$ at $p$, as one sees in these two coordinates. The order of $F_i$ at $p$ tends to infinity. In the complementary coordinates the pair approaches the line $F_i=0$ modulo every fixed power of $p$, with the second coordinate a unit. Each other form evaluated at the point $(0,1)$ in these coordinates is nonzero, since it has no factor $F_i$. Homogeneity therefore fixes its order for all large $T$.

At each remaining $p\in S$ choose a primitive integer pair away from all zeros and prescribe it modulo a sufficiently high fixed power of $p$ to fix every order. These classes have positive density. The set of primes dividing $Q$ is constant for large $T$. The tests outside $S$ through a fixed cutoff $B$ have a uniformly positive product by §3. All tests for (6) have fixed period multiplier for fixed $B$.

Take $q(F_i)=q_i$, $q(G)=1$. The corresponding quotients have magnitudes $\asymp T^{z_i}$ and $\asymp T^{\deg G}$. Thus (13) gives (9). After removing common divisors and squares as in §3, each quotient is squarefree outside $S$ and has bounded orders in $S$. Its radical is comparable to its magnitude. Restoring the prescribed powers changes each radical by at most a fixed factor. This proves (14).

### One zero parameter

Since $\beta>0$, at most one $z_j$ vanishes. Denote the other indices by $i,l$. Fix

$$
 F_j=H,\qquad H=2^r3^b\asymp T,
$$

with both exponents tending to infinity. For the two free lines take $q_i,q_l$ to be powers of two distinct fixed primes greater than three, of sizes $\asymp T^{1-z_i},\asymp T^{1-z_l}$. Use power zero for exponent one. Enlarge $S$ to contain these primes, two and three.

First specify the local orders. At two and three require a complementary coordinate to be a unit. As above, the other orders are those of the forms on the primitive direction $F_j=0$. At a prime of a growing free modulus the complementary coordinate $F_j=H$ is a unit. Require a unit quotient on the corresponding free line. This fixes the other orders in exactly the same way. For any remaining $p\in S$ choose an integer point with $F_j=1$ away from the zeros of the other forms. Only finitely many points of this affine line are forbidden. Prescribe its multiple by $H$ modulo a sufficiently high fixed power of $p$. As $H$ is a unit there, the orders are independent of $H$.

Now choose $\mathcal R$. There is a fixed interval of positive levels $(a_0,b_0)$ for $F_j$ cutting segments of lengths bounded below inside $\mathcal R$. For every large $T$ we can take $H\in(a_0 T,b_0 T)$ as above.

Indeed $\log3/\log2$ is irrational. Modulo $\log2$, a finite set of nonnegative multiples of $\log3$ meets every open arc of length $\log(b_0/a_0)$, taking a shorter length if necessary. By the pigeonhole principle some positive multiple has distance $e$ from $0$ with $0<e$ smaller than half that length. Starting at zero, the first $\lfloor(\log2)/e\rfloor$ steps by this multiple leave gaps at most $e$ in the circle, whichever way the steps run. Translate the finite set by $\lfloor\sqrt{\log T}\rfloor\log3$, then add an integer multiple of $\log2$ to reach the desired interval in logarithms. Thus $b\to\infty$, $b=O(\sqrt{\log T})$ and $r\to\infty$.

Use $F_i$ as the coordinate along $F_j=H$. The third line is $\pm F_i\pm H$, with signs fixed by the indices. The two free divisibilities give a single progression of step $q_iq_l$ by the Chinese remainder theorem. The segment in $T\mathcal R$ gives

$$
 \asymp T/(q_iq_l)\asymp T^{z_i+z_l-1}=T^\beta
$$

consecutive integer parameters. The slopes of the two quotients have absolute values $q_l,q_i$. Hence each required unit quotient removes one residue class at its base prime. Where the step is a unit the prescribed coordinate classes are available with fixed positive density. The conditions at two and three guarantee primitivity, since a common divisor must divide $H$.

At a good prime outside $S$, each lifted projective root modulo $p^2$ meets $F_j=H$ in at most one pair modulo $p^2$. Indeed $H$ is a unit, so a representative of the direction must have unit $F_j$ and its scalar is then determined. The step $q_iq_l$ is invertible modulo $p^2$. The density loss is $O(1/p^2)$, and beyond the fixed cutoff the cost for each prime is $O(1+T^\beta/p^2)$. The finite tests are counted in complete periods with bounded error for fixed cutoff. The free quotients and extra forms have sizes $\asymp T^{z_i},\asymp T^{z_l}$ and $\asymp T^{\deg G}$, respectively. As in §3, (13) bounds the prime bases by $O(T^\beta)$, so the tail is $O(T^\beta/B)+o(T^\beta)$. This proves (14) also in this case, since $\operatorname{rad} H=6$. $\square$

### Proof of Theorem 1 and the strict cutoffs

Choose a rectangle with closure inside the region

$$
 h,k>0,\qquad 1<h+k<2,\qquad h/(h+k)\in I .
$$

Take $T=X$, $z=x$ and no additional forms. Lemma 5 gives (2) with $(a,b,c)=(h,k,h+k)$.

For the strict cutoffs assume $x_i>0$ and $t>0$ without requiring $2t\ge m$. Omit the square tests and retain primitivity. In (12) increase each rounded exponent by four. The size argument still applies, and (6) and (8) give $\gg X^t$ primitive pairs. Indeed primitivity has conditional density $1-1/p$ at each prime of $Q$ and $1-1/p^2$ elsewhere. The new powers satisfy

$$
 \frac{q_i}{\operatorname{rad}q_i}\ge L_i X^{1-x_i}>(2X)^{1-x_i}.
$$

This uses the loss of less than two in rounding and $\operatorname{rad} q_i\le L_i$. By divisibility $n_i/\operatorname{rad} n_i\ge q_i/\operatorname{rad}q_i>n_i^{1-x_i}$, so all three strict cutoffs hold, even for $x_i=1$. Taking $X=N/2$ and a fixed interval, say $I=(1/3,2/3)$, gives the lower bound for $K_x^{<}(N)$ in §2.

## 6. From identities to primitive sums

We prove the table in Theorem 2. In each identity three integral homogeneous terms of degree $D$ add with signs to zero. We use each distinct irreducible factor once when computing radicals. The three terms have disjoint sets of such factors. Include the lines $h,k,h+k$ in the list for Lemma 5, counting a line already present only once.

### Normalization, placement and multiplicity

At primitive arguments the common divisor $g$ of the three terms divides a fixed integer. Indeed, for factors $A,B$ in different terms, $\gcd(A^i,B^j)$ divides $\gcd(A,B)^{\max(i,j)}$ on evaluation. Multiplying these bounds over pairs of factors and including the fixed contents suffices by §3. Include the primes of the resulting integer in the local choices of Lemma 5. At each prime at most one term has an order tending to infinity, so the minimum of the three orders is fixed for large $T$. This determines $g$ before the choice of the rectangle.

Choose a sector of positive inputs where the signs give a fixed assignment of the absolute values to a positive sum and the desired fraction lies in $I$. In each example the fraction is a nonconstant continuous function of $h/k$ with endpoint limits zero and one in some order. We can avoid the finitely many zero directions. By homogeneity we can scale an interior point so that the largest magnitude divided by $g$ is strictly between one and two, and then take a small rectangle about it. With $T=X^{1/D}$ the normalized sum on $T\mathcal R$ satisfies the height and ratio requirements of (1). The gcd of the two summands equals the common divisor of the three terms, so division by $g$ makes the sum primitive.

If distinct factors have radicals of sizes $T^{\gamma_j}$, their product with any fixed positive multiplicities has radical of size $T^{\sum_j\gamma_j}$. Repetitions contribute no additional primes, and any overcount in the product of radicals is bounded by the product of the pairwise gcds. Fixed contents and division by $g$ change the estimates by bounded factors. Thus the radical exponent at scale $X$ is $\sum_j\gamma_j/D$.

Finally, a prescribed fraction gives a nonzero polynomial equation of degree at most $D$ in $h/k$ by clearing denominators. Each slope gives at most one positive primitive pair. Consequently at most $D$ pairs give the same normalized ordered triple for the chosen assignment. In each case below $\beta=Dt$, so $\gg T^\beta$ pairs give (2).

### Degrees four and ten

For $h>k>0$ use

$$
 \begin{aligned}
 h^3(h+2k)&=k^3(k+2h)+(h+k)^3(h-k),\\
 h^7(h+2k)(h^2+3hk+3k^2)
 &=k^7(k+2h)(k^2+3hk+3h^2)\\
 &\quad +(h+k)^7(h-k)(h^2-hk+k^2).
 \end{aligned}
 \tag{15}
$$

Both equalities follow by expansion. The three distinct quadratics have discriminant $-3$. Each term has one of the initial lines and extra factors of total degree one or three, respectively. The largest individual extra degree is one or two, so (13) holds with $\beta=Z-1$ for $Z\ge3/2$ or $Z\ge2$, respectively. The first summand on the right divided by the left side tends to one as $h/k\downarrow1$ and to zero as $h/k\to\infty$. Assigning the three parameters to the initial lines in any order gives the two rows of the table.

### Degree three

The identity

$$
 h^2(h+3k)+k^2(3h+k)=(h+k)^3
$$

gives the exponents $((1+u)/3,(1+v)/3,w/3)$ by assigning $u,v,w$ to $h,k,h+k$. The extra factors are linear and $\beta=u+v+w-1\ge1/2$. For positive inputs the first fraction is $y^2(3-2y)$ with $y=h/(h+k)$, ranging from zero to one.

To put the first term at the sum, substitute $h=-H$, $k=H+K$ with $H,K>0$, $H/K>1/2$. The identity becomes

$$
 H^2(2H+3K)=K^3+(H+K)^2(2H-K).
$$

Now use $H,K,H+K$ as initial lines with parameters $u,w,v$. The fraction $K^3/(H^2(2H+3K))$ decreases from one to zero. Interchanging the first two roles and allowing the summands in either order gives all permutations.

### Degree six

Take $z=(u,v,1)$, so $\beta=u+v\ge1$. The identities are

$$
 \begin{aligned}
 h^6-k^6&=(h-k)(h+k)(h^2+hk+k^2)(h^2-hk+k^2),\\
 h^6+27k^6&=(h^2+3k^2)(h^2+3hk+3k^2)(h^2-3hk+3k^2).
 \end{aligned}
$$

The quadratics are distinct and have negative discriminants. The product in either row has radical exponent one at scale $X$, since in the first row the initial line $h+k$ already has parameter one. Count it just once. In the first identity use $h>k$ with $h^6$ at the sum. The fraction $(k/h)^6$ runs through $(0,1)$, and we may exchange $u,v$. In the second identity put the product at the sum and vary $h/k$ over all positive reals, so $h^6/(h^6+27k^6)$ runs through $(0,1)$. This permits every position of the unit exponent.

### Degree twenty-four

Here $z=(1,1,1)$, so $\beta=2$ and extra degrees up to four are allowed. Put

$$
 \begin{aligned}
 G&=h^8+14h^4k^4+k^8,\\
 J&=(h^4+k^4)(h^8-34h^4k^4+k^8),\\
 F&=hk(h^4-k^4),\\
 U&=h^8-14h^4k^4+k^8,\\
 V&=(h^4-k^4)(h^8+34h^4k^4+k^8),\\
 W&=hk(h^4+k^4).
 \end{aligned}
$$

Direct expansion gives

$$
 G^3=108F^4+J^2,\qquad V^2=U^3+108W^4 .
 \tag{16}
$$

For example the first equality follows by expanding

$$
 (y^2+14y+1)^3-(y+1)^2(y^2-34y+1)^2=108y(y-1)^4
$$

at $y=(h/k)^4$. Replacing $y$ by $-y$ gives the second.

Each octic splits into factors of degree at most four by the following identities.

$$
 \begin{aligned}
 G&=(h^2+k^2)^4-\big(2hk(h^2-k^2)\big)^2,\\
 h^8-34h^4k^4+k^8&=(h^4+k^4)^2-(6h^2k^2)^2,\\
 U&=(h^4+k^4)^2-(4h^2k^2)^2,\\
 h^8+34h^4k^4+k^8&=(h^4+8h^2k^2+k^4)^2-\big(4hk(h^2+k^2)\big)^2 .
 \end{aligned}
$$

Within each triple the two octics, viewed on the chart $k=1$ as quadratics in $y=h^4$, have distinct nonzero roots, none equal to $\pm1$. They have no common root since their difference is a nonzero multiple of $y$. Each root gives four simple roots in $h$. The factors $h^4\pm k^4$ have simple disjoint roots, and the two axes occur only in $F$ or $W$, once each. Hence the three bases in either identity are squarefree and pairwise coprime as forms. In the orders $(F,J,G)$ and $(W,V,U)$ the degrees $6,12,8$ give the exponents $1/4,1/2,1/3$. Here $24t=2=\beta$.

In the first identity, on $1<h/k<1+\sqrt2$, the fraction $J^2/G^3$ has endpoint limits one and zero. Indeed the octic in $J$ has its larger root in $y$ at $(1+\sqrt2)^4=17+12\sqrt2$, and $F$ vanishes at $h/k=1$. This puts $1/3$ at the sum.

For the second identity write $\alpha=(7-4\sqrt3)^{1/4}$. For $0<h/k<\alpha$ we have $U>0$ and $U^3/V^2$ has endpoint limits one and zero. The sum now has exponent $1/2$. For $\alpha<h/k<1$ we have $U<0$, so write $108W^4=V^2+(-U)^3$. The fraction $V^2/(108W^4)$ has endpoint limits one and zero, and the sum has exponent $1/4$. Exchanging summands gives all six orders.

## 7. A degree sixteen identity

To prove (3) we prescribe prime powers on quadratic factors. A single linear congruence at a simple root enforces each power. Splitting the required losses among several factors keeps the remaining quotients small enough for the square estimate.

### The factors and the height

Set

$$
 P=h^2+2hk-k^2,\qquad R=h^2-2hk-k^2,\qquad S=h^2+k^2 .
$$

Then $P^2+R^2=2S^2$ and

$$
 P^6(4S^2-P^2)+64S^6hk(k-h)(h+k)=R^6(4S^2-R^2).
 \tag{17}
$$

Indeed the last term minus the first is $(R^2-P^2)(R^2+P^2)^3$, and $R^2-P^2=8hk(k-h)(h+k)$. For $0<h/k<\sqrt2-1$ both summands are positive, since $P^2\le 2S^2$ and $P\ne0$. At the left endpoint the middle term vanishes and at the right endpoint $P=0$, with $R\ne0$ at both. The first summand divided by the sum therefore has endpoint limits one and zero.

The first and last terms each involve three distinct quadratics, and the middle term involves $S$ and four lines. All seven quadratics listed below are irreducible and pairwise nonproportional. The discriminants of $P,R,S$ are $8,8,-4$, respectively, and the four forms $2S\pm P,2S\pm R$ have discriminant $-8$.

For coprime odd $h,k$ the common divisor of the terms in (17) is exactly $768=2^8\cdot3$. At two, the congruences $h^2\equiv k^2\equiv1\pmod 8$ give order one for $P,R,S$, hence also for $2S\pm P,2S\pm R$. The first and last terms have order eight. Their gcd equals the common divisor by (17).

If an odd prime divides $S$, then $h,k$ are units there and $h\not\equiv\pm k$ modulo that prime. Reducing $P,R$ modulo it gives $2k(h-k),-2k(h+k)$, both units. Thus it cannot divide the first term. If $S$ is a unit and one of $P,R$ vanishes modulo the prime, the square of the other equals $2S^2$ there, so the opposite term is a unit. Otherwise a common prime must divide both differences $4S^2-P^2,4S^2-R^2$, whose sum is $6S^2$. This leaves only three.

Modulo three, $P,R,S$ are units on primitive pairs since their discriminants are nonsquares and their leading coefficients are units. Both differences vanish modulo three and their sum has order one, so their minimum order is one. This proves the assertion.

### Seven linear congruences

Use $T=X^{1/16}$. The following table gives the loss $\alpha_j$ in the radical exponent of each quadratic $G_j$ at scale $T$, a prime $p_j$ and a root $a_j$ of $G_j(h,1)$ modulo that prime.

| $G_j$ | $\alpha_j$ | $p_j$ | $a_j$ | $G_j'(a_j,1)\bmod p_j$ |
|---|---|---|---|---|
| $P$ | $\delta_1/3$ | $7$ | $2$ | $6$ |
| $2S+P$ | $\delta_1/3$ | $11$ | $6$ | $5$ |
| $2S-P$ | $\delta_1/3$ | $19$ | $7$ | $12$ |
| $S$ | $\delta_2$ | $5$ | $2$ | $4$ |
| $R$ | $\delta_3/3$ | $17$ | $7$ | $12$ |
| $2S+R$ | $\delta_3/3$ | $41$ | $4$ | $22$ |
| $2S-R$ | $\delta_3/3$ | $43$ | $15$ | $32$ |

The derivative is in the first variable. Substitution shows that at each indicated point every other quadratic and each of $h,k,k-h,h+k$ is a unit. The derivatives are nonzero, so if $\alpha_j>0$ we may take

$$
 q_j=p_j^{r_j}\asymp T^{\alpha_j}
$$

and lift the indicated root to $u_j$ modulo $q_j$. Impose the linear condition $q_j\mid h-u_j k$. Require $k$ to be a unit at $p_j$. If $u_j+q_jv_j$ is the root at the next power, exclude

$$
 (h-u_jk)/q_j\equiv v_jk\pmod {p_j}.
$$

The excluded class is exactly the one giving the further lift of $h/k$, so the resulting order in $G_j(h,k)$ is $r_j$. In the coordinates $k,(h-u_jk)/q_j$ the two tests have conditional density $(1-1/p_j)^2$. Their period multiplier in Lemma 3 divides $p_j$ even though the row varies. For zero loss use $q_j=1$ and omit the condition. Include all seven table primes in the fixed set of §3. At its remaining primes, including those of zero loss, prescribe orders using primitive points off the zeros, requiring odd inputs at two. Such an odd pair exists since only finitely many slopes are forbidden.

### The two size estimates

Here $Q\asymp T^\Delta$ and $E\asymp T^{2-\Delta}$. For a nonzero signed solution every $G_j(h,k)$ is nonzero by irreducibility. It is divisible by $q_j$ even if $k$ is a nonunit, since substitution of $h\equiv u_j k$ gives $G_j(h,k)\equiv k^2G_j(u_j,1)$. Thus

$$
 \|(h,k)\|_\infty\gg T^{\max_j\alpha_j/2}
 \ge T^{\Delta/14}.
$$

Since $\Delta/14>\Delta-1$ by (3), any $0<\kappa<1-13\Delta/14$ works in (5) for large $T$. At $\Delta=14/13$ the comparison with $\Delta/14$ would lose the strict saving.

For (9) the crucial inequalities in (3) are $\alpha_j\ge2(\Delta-1)_+$ for **every** quadratic. They give

$$
 |G_j(h,k)/q_j|^{1/2}\ll T^{1-\alpha_j/2}\le T^{2-\Delta}.
$$

The four lines require only $O(T^{1/2})$. Consequently §3 gives $\gg T^{2-\Delta}$ primitive pairs with

$$
 \operatorname{rad} G_j(h,k)\asymp T^{2-\alpha_j}
$$

and radical of size $T$ on each line. Indeed, outside the fixed primes the quotients are squarefree, and at the fixed primes the only unbounded orders have been removed by division by $q_j$.

In each term of (17) the product of the distinct factors has degree six. The three losses on the first term sum to $\delta_1$, the single loss on the middle term is $\delta_2$, and the losses on the last sum to $\delta_3$. Apply the normalization and placement argument of §6 with $g=768$ on the sector specified above. The output exponents are precisely (3), with multiplicity at most sixteen and $T^{2-\Delta}=X^t$. This finishes the proof of Theorem 2.

**Check at the diagonal endpoint.** With $\delta_i=6/17$ the six losses outside $S$ are $2/17$ and the loss on $S$ is $6/17$. Thus $Q\asymp T^{18/17}$ and $E\asymp T^{16/17}$. The power on $S$ gives signed size $\gg T^{3/17}$ against $Q/T\asymp T^{1/17}$. The six other quotients allow prime bases up to $O(T^{16/17})$, precisely the boundary covered by (9). Finally

$$
 \frac{6-6/17}{16}=\frac6{17},\qquad T^{16/17}=X^{1/17}.
$$

## 8. More triples with the same radical bounds

A variable part of one modulus can produce many disjoint sets of solutions. The amount of variation allowed by (9) is smaller at the boundary.

**Proposition 6.** In Theorem 1 suppose some $0<x_j<1$. For suitable fixed $C$ and $c_0>0$ the lower bound in (2) can be multiplied by

$$
 \begin{cases}
 \exp\!\left(c_0\sqrt{\log X/\log\log X}\right)&\text{if }2t>m,\\
 \exp\!\left(c_0(\log\log X)^2/\log\log\log X\right)&\text{if }2t=m .
 \end{cases}
 \tag{18}
$$

The second multiplier also holds for the diagonal point $r=6/17$ of Theorem 2. Everywhere in this proposition the constants may depend on the fixed target and ratio interval. We first prove the two cases for Theorem 1.

### Varying one modulus

Start at $T=X$. Choose a set of distinct primes whose minimum tends to infinity with $T$, so they avoid all fixed primes in §5. Assign each chosen prime an integer $r_p\ge2$. Put

$$
 D_0=\prod p=T^{o(1)},\qquad H_0=\prod p^{r_p}\le T^\xi,\qquad
 \sum_{p\mid D_0}1/p=o(1),
$$

where $\xi>0$ is fixed and sufficiently small. We use choices satisfying these estimates uniformly. Take $\xi<1-x_j$. In the rounding for the $j$th line replace the target $T^{1-x_j}$ by $T^{1-x_j}D_0/H_0$ and then multiply the rounded power by $H_0$. This applies also to a free line in the zero-parameter construction. The fixed-base part still grows. We obtain

$$
 q_j\asymp T^{1-x_j}D_0,\qquad
 \operatorname{rad}q_j\asymp D_0,\qquad
 E\asymp T^t/D_0,
 \tag{19}
$$

where in the fixed-level case $E$ denotes the length in the integer parameter up to constants.

For three positive parameters the initial degrees only decrease. Multiply both solutions of Lemma 4 for the rounded powers by $H_0$ to get independent solutions for the final moduli. For $\xi<\kappa$ in §4 their heights are at most $T^{1-2\kappa+\xi}$, so the determinant argument gives (5) with a possibly smaller exponent. Also $Q\le T^2$ for large $T$ since $t>0$ and $D_0=T^{o(1)}$. At every new prime require a unit quotient and unit complementary coordinate, with combined conditional density

$$
 \prod_{p\mid D_0}(1-1/p)^2=1-o(1).
$$

The period multiplier $d$ of Lemma 3 increases by at most $D_0$.

With one fixed level the complementary coordinate is already a unit at those primes. The quotient slope on line $j$ is a unit there, so each test has density $1-1/p$. Counting complete periods costs $O_B(D_0)=o(E)$ for fixed cutoff $B$. The common divisor estimate in the first case and primitivity in the second remain valid.

For primes outside the fixed and selected sets the same bound $O(1+E/p^2)$ applies to each square exclusion. The prime bases are at most $O(T^{m/2})$. In the strict range this is $o(E)$. At equality we will keep $D_0\le\sqrt{\log T}$, so for every fixed $A>0$ we have

$$
 \pi(A T^t)\ll_A T^t/\log T=o(E).
$$

Thus the loss beyond $B$ is $O(E/B)+o(E)$ uniformly, even at equality where we count the primes directly instead of using (9). The argument of §3 or the progression argument leaves $\gg T^t/D_0$ triples. Their radical constants are uniform. In fact the free quotient for line $j$ has magnitude $\asymp T^{x_j}/D_0$ and is coprime to all the selected primes. Their product restores exactly the missing factor in the radical. Unselected primes outside the fixed set occur to order at most one in $n_j$, whereas the selected primes occur to their exact orders $r_p$. Thus different choices give disjoint sets of triples.

### Summing the choices

Write $Y=\log T$. In the strict range choose primes from $(Y^2,Y^4]$. The sum of their reciprocals exceeds a fixed $b_0>0$ for all large $Y$. Indeed $\pi(y)\gg y/\log y$ follows from

$$
 4^n/(2n+1)\le\binom{2n}{n}\le (2n)^{\pi(2n)}.
$$

For the upper inequality each power $p^a\le2n$ contributes at most one to the order of $p$ in the binomial coefficient, by the formula with floors for factorials. Partial summation of this lower bound for $\pi$ gives an integral bounded below by a positive multiple of $\int_{Y^2}^{Y^4}du/(u\log u)=\log2$. The subtracted endpoint term $\pi(Y^2)/Y^2$ tends to zero by §3.

Take

$$
 K=\left\lfloor\lambda\sqrt{Y/\log Y}\right\rfloor,\qquad
 J=\left\lfloor\frac{\xi Y}{4K\log Y}\right\rfloor
$$

with fixed small $\lambda>0$. Choose $K$ primes and allow $2\le r_p\le J$. Then $\log D_0\le4K\log Y=o(Y)$, $H_0\le T^\xi$ and the selected reciprocal sum is at most $K/Y^2=o(1)$. At every step of an ordered selection the remaining reciprocal mass is at least $b_0/2$. Dividing by $K!$ to forget the order and summing the lower bounds of size $T^t/D_0$ gives a multiplier of at least

$$
 \frac{((J-1)b_0/2)^K}{K!}\ge
 \left(\frac{(J-1)b_0}{2K}\right)^K .
$$

The base tends to $\xi b_0/(8\lambda^2)$, so it exceeds two for small enough $\lambda$.

At equality instead fix one set of

$$
 K=\left\lfloor\frac{\log Y}{8\log\log Y}\right\rfloor
 \quad\text{primes in }((\log Y)^2,(\log Y)^4],\qquad
 J=\left\lfloor\frac{\xi Y}{4K\log\log Y}\right\rfloor .
$$

There are enough primes by the same bounds with $Y$ replaced by $\log Y$. Now $\log D_0\le4K\log\log Y\le(\log Y)/2$, so $D_0\le\sqrt Y$. We have $H_0\le T^\xi$ and $K/(\log Y)^2=o(1)$. Vary just the $K$ exponents between two and $J$. Since $\log(J-1)\sim\log Y$, the logarithm of the factor $(J-1)^K/D_0$ satisfies

$$
 K\log(J-1)-\log D_0\gg \frac{(\log Y)^2}{\log\log Y}.
$$

This proves both assertions for Theorem 1.

### The endpoint in degree sixteen

Use the second choice of primes at scale $T=X^{1/16}$. In (17) leave the six losses $2/17$ on the first and last terms unchanged. Split the middle loss into $4/17$ on $S$ and $2/17$ on the line $h$. For $h$ take a power of thirteen rounded down at size $T^{2/17}D_0/H_0$ and multiply it by $H_0$, with $\xi<2/17$. At $h=0$ and $k$ a unit the other three lines and all seven quadratics are units modulo thirteen and modulo every selected prime for large $T$. Indeed the quadratic values there are among $\pm k^2$ and $3k^2$. Require $k$ and the quotient of $h$ to be units at these primes. The extra density factor is $(1-1/13)^2\prod_{p\mid D_0}(1-1/p)^2$, bounded away from zero. The period multiplier is $O_B(D_0)$. We keep the oddness requirement, the normalization $g=768$ and the rectangle of §7.

The condition on $S$ gives signed size $\gg T^{2/17}$, while $Q/T\asymp T^{1/17}D_0$. This still gives (5). The prime bases in the square tests are $O(T^{16/17})$ since the new quotient of $S$ allows at most $O(T^{15/17})$ and the line quotient at most $O(T^{1/2})$. Hence their number is $o(E)$ for $E\asymp T^{16/17}/D_0$. The quotient of $h$ has size $\asymp T^{15/17}/D_0$ and the selected primes restore the factor $D_0$ in its radical. Thus $\operatorname{rad} h\asymp T^{15/17}$ and the total loss in the middle term remains $6/17$. Exact orders on $h$ give disjoint input pairs. Sum over the choices as in the equality case and apply the degree bound of sixteen to the union. Replacing $\log T$ by $(\log X)/16$ changes only the constant in the second multiplier in (18). $\square$

### Upper cutoffs alone

For $0<x_i\le1$, $t>0$ and at least one $x_j<1$, the first multiplier of (18) also applies to the lower bound $K_x^{<}(N)\gg_x N^t$ of §5, with $N$ in place of $X$. Use the strict-range choice of primes with the upward adjustment of four in the exponents of the fixed bases. The factor $H_0/D_0$ in $q_j/\operatorname{rad} q_j$ cancels the change of target for that base, so the strict cutoffs still hold. Keep the exact order tests at the selected primes. After ensuring primitivity we need square exclusions only for unselected primes in $(Y^2,Y^4]$ on the chosen line, to make the sets disjoint. By (7) the cost is

$$
 \ll Y^4+E/Y^2=o(E),\qquad E\asymp T^t/D_0 .
$$

This uses only $t>0$. Summing as above and taking $T=N/2$ proves the claim.

## 9. Lean companion

[RadicalCounts.lean](RadicalCounts.lean) uses only `Init` in Lean 4.34.1. The declarations are in the namespace `RadicalCounts`. The theorem [`independent_power_rows`](RadicalCounts.lean#L431-L455) gives (10) with nonzero determinant. For $L\ge1$, bases $L,L+1,2L+1$ and the same parity condition, [`consecutive_separation`](RadicalCounts.lean#L539-L552) gives $Q\le4(2(2L+1))^M\max(|h|,|k|)$ for every nonzero signed solution. The finite estimates [`primitive_pair_count`](RadicalCounts.lean#L660-L666) and [`square_tail`](RadicalCounts.lean#L780-L810) use lists of positive primitive pairs without repetitions.

Here is the combined statement [`simultaneous_windows`](RadicalCounts.lean#L1326-L1343) in mathematical notation. Use positive integers $T,n,L,B$ with $L>1$, a nonnegative integer $K$ and integers $0\le a_i\le n$ with $\sum_i a_i=n+b$, $b\ge0$ and $\max_i a_i\le2b$. For the three bases of §4 take $q_i=L_i^{d_i}$ with nonnegative even $d_i$ satisfying

$$
 q_i^n\le T^{n-a_i}<(q_i L_i^2)^n,\qquad Q=q_1q_2q_3.
$$

Start with any list without repetitions of positive primitive pairs with $h+k\le2T$, $q_i\mid F_i$, $T\le K F_i$ for all $i$. For each prime $p$ with $p\le B$ or $p\mid Q$, assume $p^2$ divides none of the $F_i/q_i$. Supply a strictly increasing list $\mathcal D$ of integers $d>B$ coprime to $Q$. It must contain every prime $p>B$ coprime to $Q$ with $pQ<2(2L+1)T^2$. There is a sublist obtained by losing at most

$$
 3\left(\#\mathcal D+\left\lfloor\frac{(2T)^2-1}{QB}\right\rfloor\right)
$$

pairs, on which the greatest squarefree divisors $R_i$ of the $F_i$ satisfy

$$
 T^{a_i}\le(K R_i)^n,\qquad R_i^n\le\big(2(2L+1)^3\big)^n T^{a_i}.
$$

This finite statement assumes the indicated square tests even at exceptional primes. Lemma 5 allows bounded orders there. The input list may be empty. Constructing a sufficiently large list in a prescribed rectangle and estimating the number of primes are separate tasks. To see how the hypotheses can be met, take positive rational targets in Theorem 1 and integer $T$. Fix $K$ large enough for the rectangle of §5 and choose $L$ as in §4. We may also take $L\ge6^{4n}$, so [`rounded_separation`](RadicalCounts.lean#L980-L985) gives $4T\max(|h|,|k|)\ge Q T^{1/(4n)}$ for each nonzero signed solution.

Use just the three initial lines. At $p\mid Q$ the unit tests of §5 make all three quotients units at $p$. At the remaining primes of the fixed set $S$, use $(h,k)\equiv(1,1)\pmod{p^2}$, which works even at two. Take $B$ larger than every prime in $S$ and use the ordinary tests of §3 for other primes up to $B$. Equations (6) and (8) then give a list of at least $c_1 E$ pairs, with $c_1>0$ independent of sufficiently large fixed $B$ and $T$ sufficiently large depending on $B$. Take exactly the required primes in increasing order for $\mathcal D$. The prime bound of §3 gives $\#\mathcal D=o(E)$ since the cutoff is $2(2L+1)E$. The other loss is at most $12E/B$. Choosing $B$ large enough leaves $\gg E$ pairs.

This construction of the list, the local densities, asymptotic counts for real parameters, fixed-level argument, polynomial substitutions and gains in §8 are written proofs.

For a separate arithmetic check, run `node RadicalCountsChecks.mjs` alongside this manuscript. The script compares [integer coefficients in §§6–7](RadicalCountsChecks.mjs#L32-L66), checks the [seven rows and sample lifts](RadicalCountsChecks.mjs#L68-L106) and tests the [extra line in §8](RadicalCountsChecks.mjs#L108-L114). The lifting argument for arbitrary powers is in §3.

## References

* Daniel M. Kane, [*On the Number of ABC Solutions with Restricted Radical Sizes*][kane], [arXiv:1104.2635v2](https://arxiv.org/abs/1104.2635v2), version of 15 September 2014, pp. 1–2, Conjecture 2 and Theorems 1 and 2.
* Greg Martin and Reginald M. Simpson, [*A three-dimensional set of limit points related to the abc conjecture*][ms], public abstract on Greg Martin’s website.

[kanedef]: https://arxiv.org/pdf/1104.2635v2#page=1
[kane]: https://arxiv.org/pdf/1104.2635v2#page=2
[ms]: https://personal.math.ubc.ca/~gerg/index.shtml?abstract=TDSLPRAC
