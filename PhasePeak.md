# The unique maximizing phase for the generalized Sun profile when the parameter is at least seven

## 1. Result

Write $\Omega(m)$ for the number of prime factors of a positive integer with multiplicity, $\Omega(1)=0$, and set
$$
 W_a(x)=\sum_{m\le x}(-a)^{\Omega(m)},\qquad
 q=\log_2 a,\qquad s_a=\limsup_{x\to\infty}\frac{|W_a(x)|}{x^q}.
$$
For an odd positive integer $m$ put $j_m=\lceil\log_2m\rceil-\Omega(m)$. In particular $j_1=0$. For odd $m>1$ put $e_m=\lfloor\log_2m\rfloor$ and $v_m=m/2^{e_m}-1$. Thus $0<v_m<1$.

**Theorem.** For every real $a\ge7$ one has the absolutely convergent formula
$$
 s_a=\frac{1}{1+1/a}\sum_{m\ {\rm odd}}(-1/a)^{j_m}
     =\lim_{n\to\infty}\frac{(-1)^n W_a(2^n)}{a^n}.           \tag{1}
$$
For $0\le v<1$ let $F_a(v)$ be the limit of $(-1)^n W_a(x)/x^q$ along $x=2^n(1+v)$ as $n\to\infty$. The function $|F_a(v)|$ takes its maximum only at $v=0$. In fact for every fixed $a\ge7$ and every sequence $x_l\to\infty$, the normalized absolute sum tends to $s_a$ if and only if $x_l/2^{\lfloor\log_2 x_l\rfloor}\to1$.

The profile method and the expansion of $s_a$ to all orders in $1/a$ are already in [Sihan Chen, Lemma 2.1 and Theorem 5.3](https://doi.org/10.5281/zenodo.23575496). Theorem 5.3 does not assert that a fixed phase attains the exact supremum for every sufficiently large $a$. We use a bound for the jumps in an interval starting at zero, uniform even when the interval is very short. It gives the exact value on a half-line. We do not determine the least parameter for this conclusion. For background see [Johnston, Leong and Tudzi, §5](https://arxiv.org/abs/2408.04143v3). Formula (1) concerns a limsup. Finite maxima and the value of $s_2$ are separate questions.

## 2. A bound on the jumps close to zero

For $0\le v\le1$ define the signed sum
$$
 P_a(v)=1+\sum_{\substack{m>1\\m\ {\rm odd}}}
              (-1/a)^{j_m-\mathbf1_{v_m\le v}} .
$$
A term with odd $j_m$ jumps upwards by $(a+1)a^{-j_m}$, and one with even $j_m$ jumps downwards by that amount. Since $m\ge3^{\Omega(m)}$ we have $j_m\ge1$ for $m>1$. All these jump sizes decrease with $a$ for $a\ge7$.

We first prove the uniform tail estimate
$$
 \sum_{\substack{m\ge4096,\ m\ {\rm odd}\\v_m\le v}}
      8\cdot7^{-j_m}<v/3\qquad(0<v\le1).                     \tag{2}
$$
The endpoint $v=1$ will also give absolute uniform convergence. Fix a dyadic block $L<m<2L$, $L=2^e$, $e\ge12$. Write $k=\lfloor\log_3(2L)\rfloor$, so $\Omega(m)\le k$ and $j_m=e+1-\Omega(m)$. There are at most $Lv$ eligible integers. This gives the coefficient $8L/7^{e+1-k}$ of $v$ as a first upper bound for their total jump.

Here is a second bound. For any $1\le b\le k$ put
$$
 g=3^b-(L\bmod 3^b),\qquad h=\left\lfloor\log_5(2L/3^{b-1})\right\rfloor .
$$
The first positive offset of a multiple of $3^b$ is $g$, and subsequent offsets are spaced $3^b\ge g$ apart. Hence there are at most $Lv/g$ such multiples. For all remaining odd $m$ we have $\Omega(m)\le b-1+h$. Indeed, if $m$ contains $c<b$ factors 3 and $l=\Omega(m)$, then $3^c5^{l-c}\le m<2L$. For $l\ge b-1$ this implies $3^{b-1}5^{l-b+1}<2L$ and for smaller $l$ the claim is automatic. Therefore another admissible coefficient of $v$ is
$$
 \frac{8L}{g\,7^{e+1-k}}+\frac{8L}{7^{e+1-(b-1+h)}}.           \tag{3}
$$
Only the positive distance to the *next* multiple appears. This gives a linear estimate in $v$ with no additive rounding error in the number of integers.

For $12\le e<400$ take the minimum of the first bound and (3) for all allowed $b$, rounding each positive summand **up** to a multiple of $10^{-18}$. Exact integer division in [PhasePeakChecks.cjs](PhasePeakChecks.cjs) gives a sum of $300977771921649794/10^{18}$. The integer powers of 3 and 5 defining $k,h$ are compared directly to the dyadic endpoint.

For $e\ge400$ use $3^{12}>2^{19}$ to majorize $k$ by $\lfloor12(e+1)/19\rfloor$. The first bound with this replacement has ratio $2^{19}/7^7<1$ on increasing $e$ by 19. Sum the 19 geometric series, rounding each up on the same scale. This gives $5685165445406880/10^{18}$. Adding proves (2).

## 3. Comparing an arbitrary phase with zero

For the remaining odd integers $1<m<4096$ let $A,B$ denote the sums of $7^{-j_m}$ with odd and even $j_m$ respectively. Let $U(v)$ be the sum of $8\cdot7^{-j_m}$ over the odd $j_m$ with $v_m\le v$ in this range. The same program finds
$$
 7^{12}(A,B)=(2341568803,1551348330),\qquad
 A<17/100,\qquad 8B<9/10 .
$$
It also checks
$$
 U(v)+v/3<\frac{39}{50}\,v\left(\frac{14}{5}+\frac{63}{25}v\right)
 \qquad(0<v\le1).                                           \tag{4}
$$
Indeed subtract $v/3$ on the right. The resulting expression increases strictly from zero, so only the 1045 upward jumps need checking, with equality in the inclusion test $v_m\le v$ allowed. All jump positions are exact multiples of $1/4096$. The program determines $\Omega$ by counting the incidences of positive powers of odd primes and makes all weight comparisons by integer arithmetic.

From (2) at 1 we have
$$
 P_a(0)>1-17/100-1/24>39/50,\qquad
 P_a(v)\ge P_a(0)-8B-1/3>-P_a(0).
$$
For the opposite inequality note that $7^5>2^{14}$, so $q>14/5$. By integrating the lower bound $q(q-1)$ on the second derivative of $(1+v)^q$,
$$
 (1+v)^q-1\ge qv+\tfrac12q(q-1)v^2
 \ge v\left(\frac{14}{5}+\frac{63}{25}v\right).
$$
Equations (2) and (4) now give $P_a(v)-P_a(0)<P_a(0)((1+v)^q-1)$ for every $v>0$. Thus
$$
 \frac{|P_a(v)|}{(1+v)^q}<P_a(0)\qquad(0<v\le1).              \tag{5}
$$
The gap is bounded below by a positive constant on every $[\delta,1]$ for $\delta>0$. In the upper comparison retain the factor $P_a(0)-39/50>0$ times the quadratic lower bound, and in the lower comparison use $2P_a(0)-9/10-1/3>0$. The convergent series gives right continuity at zero since every finite partial sum is constant on some interval to its right.

## 4. Returning to the finite sum

For $x=2^n(1+v)$ with $0\le v<1$, group integers according to their odd part $m\le x$ and write $K=\lfloor\log_2(x/m)\rfloor$. The group contributes
$$
 (-a)^{\Omega(m)}\frac{1+a(-a)^K}{1+a}
$$
to $W_a(x)$. For each fixed odd $m>1$ the equality $n-K-\Omega(m)=j_m-\mathbf1_{v_m\le v}$ holds, and the corresponding exponent is zero at $m=1$. After multiplication by $(-1)^n a^{-n}$ the term from 1 in the numerator of the fraction tends to zero uniformly in $v$ for each fixed $m$. The other term gives its summand in $P_a(v)/(1+1/a)$. The normalized group is bounded in modulus by $a^{\Omega(m)+K-n}$ since the finite alternating geometric sum is bounded by its largest term. Taking it as zero when $m>x$, this gives the summable majorant $a^{1-j_m}\le 7\cdot7^{-j_m}$ for $m>1$ by (2) and $j_m\ge1$. Cutting off the odd parts first and then taking $n\to\infty$ therefore proves
$$
 \frac{(-1)^n W_a(2^n(1+v))}{(2^n(1+v))^q}
 =\frac{P_a(v)}{(1+1/a)(1+v)^q}+o(1)
$$
uniformly in $0\le v<1$ for each fixed $a\ge7$. In particular $F_a(v)=P_a(v)/((1+1/a)(1+v)^q)$. For $0<\delta\le v<1$ we have
$$
 F_a(0)-|F_a(v)|\ge
 \frac{1}{a+1}\min\left\{\frac{\delta(70+63\delta)}{3000},\frac{49}{150}\right\}.
$$
Indeed the two margins in §3 use $P_a(0)-39/50>1/120$ and $2P_a(0)-9/10-1/3>49/150$, and $(1+v)^q\le a$. The value obtained by setting $v=1$ in this expression for the profile represents only the left limit of the branch, by uniform convergence and $v_m<1$ for every odd $m>1$. Now (5), its uniform gap and right continuity prove the theorem.

Run the accompanying finite checks with Node.js 22 using `node PhasePeakChecks.cjs`. The only floating-point operations in the finite sieve and indexing concern small integers and exact powers of two. All divisions for upper bounds use arbitrary precision integers.

## 5. Scope of the formal checks

[PhasePeak.lean](PhasePeak.lean) uses Lean 4.34.1 with Init alone. It proves a spacing bound for multiples, a comparison after replacing factors by 3, the exponent bound in the remaining class, the dyadic estimate and the step of the geometric progression. It checks the final numerical comparisons on supplied totals and the ordered-ring implications for the initial sum and the two signs. The program computes those totals and verifies the finite jump comparisons. The coefficient interpretation, convergence, comparison for real powers and identification of the limsup are written arguments.
