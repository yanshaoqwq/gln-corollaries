# When do completely split primes first take the lead?

**Abstract.** In a finite Galois extension, when does the completely split count first exceed the count for a nonidentity class divided by its size? Under the Artin hypotheses H we bound this first lead in terms of the absolute degree and discriminant of the top field and the class size. We also bound the first simultaneous lead against several classes. For the dihedral race of Fiorilli and Jouve the waiting time allows common zeros. A bound on combined nonreal multiplicities gives high bias. Over a quartic field we choose residue sets to delay the first lead. Its location is unconditional for a positive proportion of these tests. Under H we use an average over zeros to select tests that also have high bias and recurrent wins.

## 1. The question and the bounds

In a dihedral extension of degree $2\ell$ with $\ell$ odd, how far must we count before $\ell$ times the number of completely split primes exceeds the number of reflection primes? A small logarithmic density of wins gives little information about the first one. This is an instance of [Alexandre Bailleul’s Problem 9](https://arxiv.org/pdf/2407.03530v1#page=5) in Hamieh, Kadiri, Martin and Ng, *Comparative Prime Number Theory Problem List* (2407.03530v1). The problem asks for bounds on the first lead against a strong bias in terms of the parameters of the race.

Throughout, count unramified prime ideals of the base field by norm, including the upper endpoint. Use arithmetic Frobenius. For a union $C$ of conjugacy classes write $\pi_C(x)$ for this count with Frobenius in $C$, and write $1$ also for the identity class. All logarithms are natural unless a base is indicated. For a condition $E$ on $x$, set

$$
 \underline\delta(E)=\liminf_{Y\to\infty}\frac1Y
 \int_0^Y \mathbf{1}_{E(e^y)}\,dy,
 \qquad
 \overline\delta(E)=\limsup_{Y\to\infty}\frac1Y
 \int_0^Y \mathbf{1}_{E(e^y)}\,dy.
$$

We allow ties to have positive measure. All leads and losses are strict.

Let $F/K$ be finite Galois with $G=\operatorname{Gal}(F/K)$ of order $m>1$. Put

$$
 d=[K:\mathbb Q],\qquad n=dm,\qquad
 D=|\operatorname{disc}F|,\qquad L=3+\frac{\log D}{n}.
$$

Take a class function $w\ge0$ with $w(1)=0$ and $\sum_{g\in G}w(g)=1$. The weights are on **elements**. Put $\beta=\max_g w(g)$ and define

$$
 \begin{aligned}
 t&=\mathbf{1}_1-w,\\
 P_t(x)&=\sum_{N\mathfrak p\le x}^{*} t(\operatorname{Frob}_{\mathfrak p})
 =\pi_1(x)-\sum_{C\ne1}w(g_C)\pi_C(x),\\
 S_t&=\min\{x\ge2:P_t(x)>0\}.
 \end{aligned}
$$

The star omits ramified primes. The last sum runs over classes and $g_C\in C$. For a single opponent use $w=\mathbf{1}_C/|C|$. We take the minimum of an empty set to be $+\infty$ until existence is proved.

**Hypothesis H.** For each specified nontrivial irreducible complex representation with character $\chi$, include its dual. Use the usual Artin Euler product over the stated base for $\Re s>1$, with local factor

$$
 \det(1-(N\mathfrak p)^{-s}\rho_\chi(\sigma_{\mathfrak p})\mid V_\chi^{I_{\mathfrak p}})^{-1},
$$

where $\sigma_{\mathfrak p}$ lifts Frobenius and $I_{\mathfrak p}$ is inertia. Write $r_\chi=\chi(1)$, $d_\chi=d r_\chi$ and $Q_\chi=|\operatorname{disc}K|^{r_\chi}N\mathfrak f_\chi$ for the dimension, analytic degree and absolute conductor. We assume that $L_\chi$ extends to an entire function of polynomial growth in every fixed vertical strip. We also assume that

$$
 \Lambda_\chi(s)=Q_\chi^{s/2}L_\chi(s)
 \prod_{j=1}^{d_\chi}\Gamma_{\mathbb R}(s+\kappa_j),
 \qquad \Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)
$$

is entire, satisfies $\Lambda_\chi(s)=\epsilon_\chi\Lambda_{\bar\chi}(1-s)$ with $|\epsilon_\chi|=1$, and has all its zeros on $\Re s=1/2$. At a real place the shifts $0,1$ correspond to eigenvalues $+1,-1$ of complex conjugation. Each complex place contributes $r_\chi$ pairs $0,1$. In particular $L_\chi(1)\ne0$ since the gamma factors there are finite and nonzero. There is no uniformity requirement on the strip growth constants.

**Theorem A.** Assume H over $K$ for the irreducibles with nonzero coefficient in the character expansion of $t$. With $E=nL^{1+4\beta}(\log L)^2$ and an absolute $C_0$ we have

$$
 S_t\le\exp\exp(C_0 E),\qquad
 \min_{\pm}\underline\delta(\pm P_t>0)\ge\exp(-C_0 E).
 \tag{1}
$$

There also exist $2\le x_-<x_+\le\exp\exp(C_0 E)$ with $P_t(x_-)<0<P_t(x_+)$. The later witness need not be the first win.

For a nonempty finite list of nonidentity classes assume H for every nontrivial irreducible of $G$. A simultaneous win means $\pi_1>\pi_C/|C|$ for **every** listed class at the same point. A simultaneous loss reverses all the inequalities. The bounds on the first win, the two lower densities and the ordered pair hold for these events. Use

$$
 \beta=\max_{C\text{ listed}} |C|^{-1},
 \qquad E_{\rm all}=nL^{3+4\beta}
 \tag{2}
$$

in place of $E$. The constants are independent of the length of the list.

**Application A1.** In the construction of [Fiorilli and Jouve, Theorem 2.17 and §9.1.1](https://arxiv.org/abs/2001.05428v2), take $K=\mathbb Q$, $G$ dihedral of order $2\ell$ for a prime $\ell\ge7$, and $C$ the class of all $\ell$ reflections. Choose the fields as in §6 below, so that $\log D\ll\ell\log\ell$. Assume H for all nontrivial irreducible characters of this group. Then

$$
 \log\log\min\{x\ge2:\ell\pi_1(x)>\pi_C(x)\}
 \ll \ell\log\ell\,(\log\log\ell)^2.
 \tag{3}
$$

This and both lower density bounds in (1) allow arbitrary zero multiplicities and relations between ordinates. If in addition every **nonreal** zero up to absolute height $\ell\log\ell$ in $\prod_{\chi\ne\mathbf{1}}L_\chi(s)$, with one factor per nontrivial irreducible character, has uniformly bounded order, then

$$
 \overline\delta(\ell\pi_1\ge\pi_C)\ll\frac{\log\ell}{\ell}.
 \tag{4}
$$

The implied constant here may depend on the order bound. We impose no cap at the center.

**Idea of the proof.** The zero sum for the race takes large values of opposite signs on the two sides of log time zero. On the negative side the explicit conductor term disappears. A one-sided estimate at $s=1$ then determines how far from zero we can work. We translate both short intervals by returning finitely many phases close to their starting points. This uses a pattern already present in the zero sum and costs no hypothesis of linear independence. Sections 2–5 give the estimates, and §6 treats the dihedral family. Sections 7–9 give a second, deliberately constructed family with a prescribed delay.

## 2. Uniform estimates for the Artin functions

The relevant conditional statements are [ArtinConjectureAndRiemannHypothesis](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22706-L22714), [Completes](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9833-L9836) and [Poly](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L5967) at revision `9924a353b78b2920c20fdf585ae0e302d6206451` of `constantterm/gln`. We take H as an assumption with the stated identification of the local factors, exponents and signatures. A nontrivial irreducible has no invariants, so the multiset of pole corrections is empty and the finite part has no pole correction either. On $\Re s>1$ the two products then identify the entire function of polynomial strip growth with $L_\chi$ and the completed function with the gamma product above times $Q_\chi^{s/2}L_\chi$. The identities extend by analytic continuation. Conjugating the Euler factors and using the same real shifts and conductor for the dual gives $\overline{\Lambda_\chi(\bar s)}=\Lambda_{\bar\chi}(s)$. This converts conjugate reflection to the functional equation in H. We use no zero hypothesis for the trivial character.

All estimates in this section hold also for products of the indicated functions, using total degree and product conductor. Write $a=d_\chi$, $Q=Q_\chi$ within a single estimate. Let $\Lambda_{\rm ar}$ be the von Mangoldt function and define $b_\chi$ by

$$
 -\frac{L_\chi'}{L_\chi}(s)=\sum_{l\ge2} b_\chi(l)l^{-s}.
$$

At $p^j$ we have, with $f_{\mathfrak p}$ the residue degree over $p$,

$$
 \frac{b_\chi(p^j)}{\log p}
 =\sum_{\substack{\mathfrak p\mid p\\f_{\mathfrak p}\mid j}}
 \frac{f_{\mathfrak p}}{|I_{\mathfrak p}|}
 \sum_{h\in I_{\mathfrak p}}\chi(\sigma_{\mathfrak p}^{j/f_{\mathfrak p}}h).
 \tag{5}
$$

Indeed the inertia average projects onto the invariants and commutes with the lifted Frobenius. The power is taken before applying the projector. Unitarity and $\sum_{\mathfrak p\mid p} f_{\mathfrak p}\le d$ give $|b_\chi(l)|\le a\Lambda_{\rm ar}(l)$.

### Counting zeros

The Euler product on $\Re s\ge2$, Stirling’s formula there, reflection on the left and strip growth in between give

$$
 \log^+|\Lambda_\chi(s)|\ll_\chi (|s|+2)\log(|s|+2).
$$

Apparent gamma poles in a bounded region are removable in the completion. Its order is at most one and H gives $\Lambda_\chi(0)\ne0$. Write $\rho=1/2+i\gamma$ for its zeros, with repetitions. By Hadamard factorization, for $\sigma\ne1/2$,

$$
 \Re\frac{\Lambda_\chi'}{\Lambda_\chi}(\sigma+iv)
 =\sum_\gamma\frac{\sigma-1/2}{(\sigma-1/2)^2+(v-\gamma)^2}.
$$

In fact $\sum_\rho\Re(1/\rho)$ converges absolutely. The remaining real constant vanishes by evaluating the logarithmic derivative at a regular point on the critical line, where conjugate reflection makes it purely imaginary. At $\sigma=2$ each ordinate with $|\gamma-v|\le1$ contributes at least $6/13$. Stirling and (5) now give an absolute bound

$$
 \#\{\gamma:|\gamma-v|\le1\}\ll M_\chi(v),
 \qquad M_\chi(v)=\log Q+a\log(3+|v|).
 \tag{6}
$$

For $1/4\le\sigma\le2$ subtract the logarithmic derivative of the completion at $2+iv$. Terms with $|\gamma-v|>1$ have difference $O(|\gamma-v|^{-2})$ per zero, hence total $O(M_\chi(v))$ by summation over unit intervals. The other denominators stay at least $1/4$ in modulus on $\sigma=1/4$. Removing the gamma and conductor terms gives

$$
 |L_\chi'/L_\chi(1/4+iv)|\ll M_\chi(v).
 \tag{7}
$$

In each unit interval at large absolute height we can avoid the ordinates in the enlarged interval by distance $c/M_\chi(v)$ for small absolute $c$, by (6). At such heights the same subtraction gives $O(M_\chi(v)^2)$ on the horizontal segment from $1/4+iv$ to $2+iv$. In fact the subtraction gives $O(M_\chi(v))$ for $L_\chi'/L_\chi$ throughout $3/4\le\sigma\le2$ at all heights, since the near denominators are bounded away from zero. For the **completed** derivative, reflection across $\sigma=1/2$ preserves the height and the modulus. Thus at the chosen heights its $O(M_\chi(v)^2)$ bound extends over $-1\le\sigma\le2$. We can choose the upper and lower heights independently for each function. No representation-dependent growth constant occurs in (6) or (7).

### The logarithmic derivative at one

Fix a smooth $W$ on $(0,\infty)$ between zero and one, equal to one through $1$ and zero from $2$ onwards. For $X\ge2$,

$$
 B_\chi:=\frac{L_{\bar\chi}'}{L_{\bar\chi}}(1)
 =-\sum_{l\ge2}\frac{b_{\bar\chi}(l)}l W(l/X)
 +O((\log Q+a)X^{-1/2}).
 \tag{8}
$$

Indeed the Mellin transform $\widehat W(s)=-s^{-1}\int_0^\infty W'(v)v^s\,dv$ has residue one at zero and rapid vertical decay in bounded strips. Integrate $(L_{\bar\chi}'/L_{\bar\chi})(1+s)X^s\widehat W(s)$ on $\Re s=1$ with measure $ds/(2\pi i)$. Mellin inversion gives the negative sum. On moving to $-3/4$ we cross zero, with residue $B_\chi$, and the shifted zeros $\rho_{\bar\chi}-1$. Their residues cost $O((\log Q+a)X^{-1/2})$ in absolute sum by (6), including any central multiplicity. The new integral costs $O((\log Q+a)X^{-3/4})$ by (7).

We use the elementary estimates

$$
 \sum_{l\le X}\Lambda_{\rm ar}(l)\ll X,\qquad
 \sum_{l\le X}\frac{\Lambda_{\rm ar}(l)}l=\log X+O(1).
 \tag{9}
$$

Primes in $(k,2k]$ divide $\binom{2k}k\le4^k$, giving the first bound for primes by dyadic summation. Higher powers add $O(\sqrt X\log X)$. Summing $\log j=\sum_{l\mid j}\Lambda_{\rm ar}(l)$ for $j\le X$ gives the second bound since the floor errors cost $O(X)$. Smoothing to $2X$ changes the second sum by $O(1)$. Taking $X=(3+(\log Q)/a)^2$ in (8) gives

$$
 |B_\chi|\ll a\log(3+(\log Q)/a).
 \tag{10}
$$

### Local mean square

For every interval $J$ of length one and finite exponential sum,

$$
 \int_J\left|\sum_\gamma z_\gamma e^{i\gamma y}\right|^2dy
 \ll\sum_{j\in\mathbb Z}\left(\sum_{j\le\gamma<j+1}|z_\gamma|\right)^2.
 \tag{11}
$$

Majorize the indicator by a translate of a fixed nonnegative smooth bump. Its Fourier transform gives a kernel $O((1+|j-k|^2)^{-1})$ between bins $j,k$. Twice the product of two bin masses is bounded by the sum of their squares. Thus (6) gives a locally square integrable sum

$$
 Z_\chi(y)=-\sum_\gamma\frac{e^{i\gamma y}}{1/2+i\gamma},
 \qquad
 \begin{aligned}
 \|Z_\chi\|_{L^2(J)}&\ll \log Q+a,\\
 \|Z_{\chi,>T}\|_{L^2(J)}&\ll
 \frac{\log Q+a\log(3T)}{\sqrt T}\quad(T\ge2).
 \end{aligned}
 \tag{12}
$$

Here $>T$ means $|\gamma|>T$. The squared tail estimate follows by summing $(\log Q+a\log(3+j))^2/(1+j)^2$ over $j\ge\lfloor T\rfloor-1$ on each side, or by grouping dyadically. It holds for any subcollection of the tail. This proves convergence uniformly in the location of $J$ in the indicated norm.

## 3. Opposite signs near the origin

### Two inverse transforms

For a single function put

$$
 g_\chi(s)=\sum_j\frac{\Gamma_{\mathbb R}'}{\Gamma_{\mathbb R}}(s+\kappa_j),
 \quad a_0=\#\{j:\kappa_j=0\},
 \quad c_\chi^*=\lim_{s\to0}(g_\chi(s)+a_0/s)+g_\chi(1).
$$

Thus $c_\chi^*=O(d_\chi)$. For each shift sum over the indicated positive integers and set

$$
 H_{\chi,+}(u)=\sum_j\sum_{\substack{k>0\\ k\equiv\kappa_j\bmod 2}}\frac{e^{-ku}}k,
 \qquad
 H_{\chi,-}(u)=\sum_j\sum_{\substack{k>0\\ k\equiv1+\kappa_j\bmod 2}}\frac{e^{-ku}}k.
$$

The even sum is $-\tfrac12\log(1-e^{-2u})$ and the odd sum is its complement in $-\log(1-e^{-u})$. For $0<u\le1/2$ $H_{\chi,+}$ and $H_{\chi,-}$ each equal $\tfrac12 d_\chi\log(1/u)+O(d_\chi)$.

Write $\Psi_\chi(y)=e^{-y/2}\sum_{l\le e^y}b_\chi(l)$. The following identities hold in local $L^2$ on the stated open intervals.

$$
 \begin{aligned}
 Z_\chi(u)&=\Psi_\chi(u)-e^{-u/2}
 \big(\log Q_\chi+c_\chi^*+B_\chi-a_0 u+H_{\chi,+}(u)\big)
 &&(u>0),\\
 Z_\chi(-u)&=e^{u/2}\big(H_{\chi,-}(u)-B_\chi\big)
 &&(0<u<\log 2).
 \end{aligned}
 \tag{13}
$$

To prove them integrate $(-L_\chi'/L_\chi)(s)e^{(s-1/2)y}/s$ upwards on $\Re s=2$ with measure $ds/(2\pi i)$. Pair first with a smooth function of $y$ compactly supported inside the interval in question. This gives rapid decay on bounded vertical strips. The inverse of $e^{sv}/s$ is $\mathbf{1}_{v>0}$ on a positive line and $-\mathbf{1}_{v<0}$ on a negative one, away from $v=0$. The first integral thus gives $\Psi_\chi(y)$. Shift to $1/4$ using §2. The residues give $Z_\chi(y)$ by (12). In the remaining integral reflection replaces $-L_\chi'/L_\chi$ by

$$
 \log Q_\chi+g_\chi(s)+g_\chi(1-s)
 +\frac{L_{\bar\chi}'}{L_{\bar\chi}}(1-s).
 \tag{14}
$$

For $y=-u$ the starting integral is zero. Close the constant and gamma terms of (14) to the right. Only $g_\chi(1-s)$ contributes. Its poles at $1+\kappa_j+2r$ for $r\ge0$ have residue $+1$ per occurrence. The clockwise closure contributes $-e^{u/2}H_{\chi,-}(u)$. For the last term move **left** to $-1/2$. Here $3/4\le\Re(1-s)\le3/2$, so the bound after (7) controls the horizontal sides and the reflected derivative has no poles. The only pole comes from the denominator at zero, giving $e^{u/2}B_\chi$. On the new line the Dirichlet series is absolutely convergent and each inverse vanishes since $\log l-u>0$. Subtracting these contributions proves the negative-time formula.

For $y=u$ move all of (14) to $-1/2$. The residue at zero is $e^{-u/2}(\log Q_\chi+c_\chi^*+B_\chi-a_0 u)$, with $-a_0 u$ from the double pole. The Dirichlet terms vanish there since $\log l+u>0$. Close the other terms to the left. The poles at $-k<0$ of $g_\chi(s)$ have residue $-1$ per occurrence, giving $e^{-u/2}H_{\chi,+}(u)$ after division by $s$. This proves (13).

For both closures use remote half-integer lines. Digamma reflection and Stirling bound the logarithmic derivatives of the gamma factors there by $O(d_\chi\log(3+|s|))$. Integration by parts in the test variable gives arbitrary inverse powers of $|s-1/2|$ with exponential decay towards the side of closure, since the support stays away from zero.

### Summing with the race coefficients

Use the scaled coefficients

$$
 c_\chi=\frac1n\sum_{g\in G}t(g)\overline{\chi(g)},
 \qquad \sum_\chi c_\chi\chi=t/d.
$$

The trivial coefficient vanishes. Since $nc_\chi=r_\chi-z$ for $|z|\le r_\chi$, character inversion and $|r_\chi-z|^2\le2r_\chi\Re(r_\chi-z)$ give

$$
 \sum_\chi c_\chi d_\chi=1,\quad
 |c_\chi|\le\frac{2d_\chi}{dn},\quad
 |c_\chi|^2\le\frac{2d_\chi}{dn}\Re c_\chi,\quad
 \sum_\chi |c_\chi|d_\chi\le2.
 \tag{15}
$$

Here $\sum_\chi d_\chi^2=dn$. Including the trivial character in the conductor calculation, we have

$$
 \sum_\chi r_\chi\log Q_\chi=\log D,\qquad
 \frac{\log Q_\chi}{d_\chi}\le\frac{2\log D}{n}.
 \tag{16}
$$

Indeed for lower ramification groups $I_i$ at a prime of $K$ the Artin exponent is the sum of the codimensions of $I_i$-invariants weighted by $|I_i|/|I_0|$ for $i\ge0$. The regular representation gives $m\sum_i(|I_i|-1)/|I_0|$, the relative discriminant exponent by the different formula. For a single representation each codimension is at most $r_\chi$ and vanishes for $|I_i|=1$. Use $|I_i|\le2(|I_i|-1)$ otherwise, and $D=|\operatorname{disc}K|^m N\mathfrak d_{F/K}$. This proves (16). In particular $\sum |c_\chi|\log Q_\chi\ll L$.

Write $Z_t=\sum c_\chi Z_\chi$, $A_t=\sum c_\chi\log Q_\chi$ and $B_t=\sum c_\chi B_\chi$, summing over the support. Conjugation reverses ordinates and conjugates the coefficients, so all three are real. We need two different bounds,

$$
 B_t\le2\beta\log L+O(1),\qquad A_t+B_t\ge-O(1).
 \tag{17}
$$

For the first use (8) with $X=L^2$ for every character. The total error is $O(1)$ by (15)–(16). In (5) the sum with weights $c_\chi$ for the dual characters evaluates $t((\sigma_{\mathfrak p}^{j/f_{\mathfrak p}}h)^{-1})/d$. This is at least $-\beta/d$, so the sum of $c_\chi b_{\bar\chi}(p^j)/\log p$ is at least $-\beta$. The minus sign in (8) and (9) give the upper bound, including its coefficient.

For the second let $v=(\log Q_\chi)/d_\chi$. By (10) and (15),

$$
 |c_\chi B_\chi|
 \le (\Re c_\chi)\log Q_\chi+O(d_\chi^2/(dn)).
$$

For $v\le1$ use the absolute bound on $c_\chi$. For $v>1$ use the squared bound, applying $2ab\le a^2+b^2$ with first factor $\sqrt{(\Re c_\chi)d_\chi v}$ and absorbing $\log^2(3+v)/v$ into the constant. Sum to obtain (17). No inversion symmetry of a class is required.

Fix a constant margin $M>0$. For sufficiently large $K_M$ put

$$
 R=K_M L^{4\beta},\qquad J_R=[1/(2R),1/R].
$$

Take $K_M\ge2$ so $\Psi_\chi(u)=0$ on this interval. In each bracket of (13) the summed gamma contribution is $\tfrac12\log(1/u)+O(1)$ by (15). Equations (13) and (17) give

$$
 \begin{aligned}
 e^{-u/2}Z_t(-u)&\ge \tfrac12\log R-2\beta\log L-O(1),\\
 -e^{u/2}Z_t(u)&\ge \tfrac12\log R-O(1).
 \end{aligned}
$$

The first lower bound is $\tfrac12\log K_M-O(1)$. The second suffices even after multiplication by $e^{-u/2}\ge e^{-1/4}$. Thus for sufficiently large $K_M$, almost everywhere on $J_R$,

$$
 Z_t(-u)\ge M,\qquad Z_t(u)\le-M.
 \tag{18}
$$

The same choice works with any larger common $\beta\le1$.

## 4. From powers to ordinary primes

Define

$$
 \mathcal P_t(y)=\frac{y e^{-y/2}}d P_t(e^y),\qquad
 W_t(y)=\frac{e^{-y/2}}d
 \sum_{N\mathfrak p\le e^y}^* t(\operatorname{Frob}_{\mathfrak p})\log N\mathfrak p.
$$

We claim that $e_t=\mathcal P_t-Z_t$ satisfies

$$
 \begin{aligned}
 |e_t(y)|&\le C_1 &&(y\ge Y_0=C_2(nL)^2),\\
 e_t(y)&=-b_t+o(1),\qquad
 b_t=\frac1n\sum_{g\in G}t(g^2)
 &&(y\to\infty\text{ for a fixed race}).
 \end{aligned}
 \tag{19}
$$

Here $C_1,C_2$ are absolute. As throughout, estimates involving infinite zero sums hold off a null set. The coefficient $1/n$ includes the division by $d$.

By (10), (13) and (15)–(16), $\sum c_\chi\Psi_\chi(y)-Z_t(y)\ll (L+y)e^{-y/2}$ for $y\ge\log 2$. To reach $W_t$, remove the following terms.

* Ramified ideals lie over divisors of $D$, with at most $d$ ideals over each prime. Each contributes at most $y$ in log weight over all its powers by (5) and $|t|\le1$, before division by $d$. The cost is $O(y e^{-y/2}\log D)$.
* For $U\ge2$, $\sum_{N\mathfrak p\le U}\log N\mathfrak p\le d\sum_{p\le U}\log p\ll dU$. Each power $k\ge3$ thus costs $O(e^{-y/6})$, with at most $y/\log 2$ powers.
* Squares contribute
  $d^{-1}e^{-y/2}\sum_{N\mathfrak p\le e^{y/2}}^* t(\operatorname{Frob}_{\mathfrak p}^2)\log N\mathfrak p$.
  This is uniformly $O(1)$. With the field fixed it tends to $b_t$ by the qualitative Chebotarev prime ideal theorem and partial summation. We use the theorem in the form $(b+o(1))x/\log x$ for a conjugacy-invariant set of proportion $b$.

On every unit interval $Z_t$ has norm $\ll L$ by (12), and $W_t$ has norm $\ll nL$ above $\log 2$ by the estimates just given. Partial summation from $2^-$ gives

$$
 \mathcal P_t(y)-W_t(y)=
 y\int_{\log 2}^y e^{-(y-v)/2}W_t(v)\frac{dv}{v^2}.
 \tag{20}
$$

For $y\ge2$ split at $y/2$. On the first part the exponential is at most $e^{-y/4}$ and the weights $v^{-2}$ are summable over unit intervals. On the second part $y/v^2\le4/y$ and the exponential weights sum geometrically. Cauchy–Schwarz on each interval gives $O(nL(ye^{-y/4}+1/y))$. This proves both assertions of (19). In particular the first uses only an upper bound for squares.

Explicitly, for $y\ge Y_0$ the finite approximation is
$\mathcal P_t=Z_{t,\le T}+Z_{t,>T}+e_t$.
The middle term has norm $\ll(L+\log(3T))/\sqrt T$ on every unit interval by (12) and (15)–(16). We will obtain a smaller error for its smooth average.

### Means and shared ordinates

For any fixed finite linear combination $Z=\sum c_\chi Z_\chi$ of functions as in §2 put

$$
 m_c(\gamma)=\sum_\chi c_\chi\,\operatorname{ord}_{s=1/2+i\gamma}L_\chi(s).
$$

For a constant $b$ the mean of $Z-b$ is $-b-2m_c(0)$, and

$$
 \lim_{Y\to\infty}\frac1Y\int_0^Y |Z(y)-b|^2\,dy
 =|b+2m_c(0)|^2+
 \sum_{\gamma\ne0}\frac{|m_c(\gamma)|^2}{1/4+\gamma^2}.
 \tag{21}
$$

The last sum is over distinct nonzero ordinates of both signs. Group equal ordinates **before** squaring. For a finite sum the formulas follow by integrating exponentials of the differences. By (12) the removed tail tends to zero in root mean square uniformly for $Y\ge1$, by covering with $\lceil Y\rceil$ unit intervals. This proves (21) and convergence of the series. A locally square integrable error tending to zero off a null set has vanishing mean square by splitting at a fixed large time. Thus (19) transfers these formulas to $\mathcal P_t$ with $b=b_t$. In particular no translation changes the central term.

## 5. Returning to the two intervals

Fix $M>C_1+10$ and the corresponding $R$ of §3. We first give two elementary tools.

**Returns.** Use a step $h>0$ and a finite list of ordinates. For each $\gamma$ choose $0<\eta_\gamma\le1$. Partition $[0,2\pi)$ into $\lceil 2\pi/\eta_\gamma\rceil\le8/\eta_\gamma$ half-open arcs of width $\eta_\gamma$, shortening the last if necessary. Let $\mathcal B$ be the product of these counts. Among the phase vectors for $jh$, $0\le j\le N$, some box contains at least $(N+1)/\mathcal B$ vectors counted with their indices. Subtract the first index in that box from the others. This gives distinct positive $j\le N$ satisfying

$$
 |e^{ijh\gamma}-1|\le\eta_\gamma,\qquad
 |e^{2ijh\gamma}-1|\le2\eta_\gamma
 \tag{22}
$$

for the entire list. Indeed the angular difference modulo a turn has absolute value strictly less than $\eta_\gamma$. Chord length is bounded by absolute angle, also after doubling the difference. The number of positive differences is at least $(N+1)/\mathcal B-1$. Taking $N=\mathcal B$ gives at least one return. If $N+1\ge2\mathcal B$ there are at least $(N+1)/(2\mathcal B)$ returns. A repeated ordinate requires only one constraint.

**Averages.** On an interval of length $a$ center the convolution of the uniform probability densities on one centered interval of length $a/2$ and $k$ centered intervals of length $a/(2k)$, $k\ge1$. The resulting probability density $\omega$ is supported there and satisfies

$$
 \|\omega\|_\infty\le 2/a,\qquad
 \left|\int \omega(u)e^{i\gamma u}\,du\right|
 \le\min\{1,(4k/(a|\gamma|))^k\}.
 \tag{23}
$$

Convolution with a probability preserves the upper bound of the first factor. Integrating the exponential on each short interval gives the transform bound. At $\gamma=0$ the bound is understood to be one. We can use this compactly supported $L^2$ kernel in (12).

### 5.1. One comparison

For $T\ge2$, (6) and (15)–(16) show that the sum of $|c_\chi|/|\rho|$ over $U<|\gamma|\le2U$ is $\ll L+\log(3U)$ for $U\ge1$. Indeed the number for each character is $\ll U(\log Q_\chi+d_\chi\log(3U))$. The unit bin costs $O(L)$. Take $a=1/(2R)$ in (23) on $J_R$ and put $T=32kR$. In either average of $Z_t(v\pm u)$ over $u$ with this kernel the tail above $T$ costs at most

$$
 C\sum_{j\ge0}(2^{-j}/4)^k(L+\log(3T)+j)
 \ll 4^{-k}(L+\log(3T)).
 \tag{24}
$$

The bound is uniform in $v$. Since $R\le K_M L^4$, taking $k=\lceil C_3\log L\rceil$ with sufficiently large absolute $C_3$ makes (24) less than $1/4$. Below $T$ the same dyadic sum without the kernel gives total absolute coefficient mass $\ll(L+\log(3T))\log(3T)$. With $\eta_\gamma=c L^{-3}$ for sufficiently small absolute $c$, (22) changes this part of each average by less than one at both translations.

For the number of constraints use the **unweighted** sum. As $\sum d_\chi\le n$ and $\sum\log Q_\chi\le\log D$, (6) gives $O(nT(L+\log(3T)))=O(nTL)$ ordinates, even counting repetitions. Hence

$$
 \log\mathcal B\ll nTL\log L\ll n L^{1+4\beta}(\log L)^2=E.
 \tag{25}
$$

Take $h=2Y_0+10$. For each return $j$ and either $v=jh$ or $v=2jh$, the average of $\mathcal P_t(v-u)$ exceeds one and that of $\mathcal P_t(v+u)$ is below minus one. Indeed (18) gives margin $M$, the two tails and the finite change cost less than two, and (19) costs at most $C_1$.

Use a loss at $jh+u_1$ and a win at $2jh-u_2$. These are ordered since $h>2/R$. For some $j\le\mathcal B$ they occur by log time $2\mathcal B h$. We have $\log(2h)\ll E$, so exponentiating gives the asserted bound on $x$. The first win is attained since counts are right continuous with locally finite jumps, even if several ideals have the same norm.

For each sign the corresponding interval about $jh$ contains a set of that sign of length $\gg (RL)^{-2}$. Indeed the signed average from the desired set is at least one. If the set has length $s$, Cauchy–Schwarz bounds that contribution by $4R\sqrt{s}\,\|\mathcal P_t\|_2\ll RL\sqrt{s}$ using (12) and (19). The intervals for distinct $j$ are disjoint. With $N=\lfloor(Y-1)/h\rfloor$ the return count gives lower density $\gg 1/(h\mathcal B R^2L^2)$. By (25) this proves (1).

### 5.2. Simultaneous comparisons

Positive averages of several functions can occur on disjoint sets. We need control of every comparison at the same point. This time take

$$
 T=C_4 R L^2,\qquad
 \eta_\gamma=\min(1,(1+|\gamma|)/T)\quad (|\gamma|\le T)
$$

for all nontrivial characters. By (6) there are $O(n(L+\log(3T)))$ occurrences in $j\le|\gamma|<j+1$. The logarithm of the arc count per occurrence is at most $\log(16T/(1+j))$. These logarithms sum to $O(T)$ for $0\le j\le T$ by integral comparison. Thus for fixed $C_4$,

$$
 \log\mathcal B\ll nT(L+\log(3T))\ll nRL^3.
 \tag{26}
$$

For either return translation $v$ in (22) put $\Delta_\chi(u)=Z_\chi(v+u)-Z_\chi(u)$, with $\Delta_{\mathbf{1}}=0$. On either interval $J=\pm J_R$,

$$
 \int_J |\Delta_\chi(u)|^2du\ll
 \frac{(\log Q_\chi+d_\chi\log(3T))^2}{T}.
 \tag{27}
$$

Above $T$ apply (12) twice. Below $T$ the coefficient per zero is at most $2\eta_\gamma/|1/2+i\gamma|\ll1/T$, so (11) and (6) over $O(T)$ bins give (27). Form the real function

$$
 \Delta(g,u)=\frac1n\sum_\chi\overline{\chi(g)}\Delta_\chi(u).
$$

Conjugate characters pair to make $\Delta(g,u)$ real. Orthogonality with the unnormalized sum over $G$ gives the factor $m/n^2=1/(dn)$, so

$$
 \int_J\sum_{g\in G}|\Delta(g,u)|^2du
 =\frac1{dn}\sum_\chi\int_J |\Delta_\chi(u)|^2du
 \ll\frac{(L+\log(3T))^2}{T}.
 \tag{28}
$$

This uses (16) and $\sum d_\chi^2=dn$. Choose $C_4$ so large that the result is at most $1/(8R)$. This is possible uniformly since $(L+\log(3C_4RL^2))^2/(C_4L^2)\ll(1+\log C_4)^2/C_4$.

By (28) the set on which the sum of squares is at least one has length at most $1/(8R)$. Elsewhere every $|\Delta(g,u)|\le1$. The translation error for the class $C$ is $\Delta(1,u)-\Delta(g_C,u)$. Even excluding the exceptional sets for both translations leaves length at least $1/(4R)$ on each signed interval. All inequalities in (18) therefore survive (19) with the required strict signs on a common set. For these translations and the finite list we may discard the union of the null sets in (18) and (19). The ordering argument above applies, and the lower density is now $\gg1/(h\mathcal B R)$. Since $\log(hR)\ll 1+\log n+\log L$, equation (26) gives (2) and finishes the proof of Theorem A.

## 6. Reflections against complete splitting

We use the numbering of D. Fiorilli and F. Jouve, [*Distribution of Frobenius elements in families of Galois extensions*, 2001.05428v2](https://arxiv.org/abs/2001.05428v2), abbreviated FJ. In their construction for Theorem 2.17, take two distinct primes $p,r$ split in $\mathbb Q(\sqrt5)$ and congruent to $1$ modulo $\ell$. The [construction of Klüners as stated in FJ, Lemma 9.2](https://arxiv.org/pdf/2001.05428v2#page=68) gives a dihedral extension $F/\mathbb Q$ of degree $2\ell$ containing $\mathbb Q(\sqrt5)$, with

$$
 5^\ell\le D\le5^\ell(pr)^{2(\ell-1)}.
$$

The lower bound follows from the discriminant formula in the tower. As in FJ, Proposition 9.3, Linnik’s least-prime theorem gives polynomial size in $\ell$. To ensure distinctness use the two reduced classes $1,1+5\ell$ modulo $25\ell$. They are distinct and coprime to $25\ell$, so the least primes in them satisfy $p,r\ll\ell^A$ for an absolute $A$. Both classes are $1$ modulo $5$, giving the splitting by quadratic reciprocity. Hence $L\ll\log\ell$. The $\ell$ reflections form one class $C$, so $L^{4/\ell}$ is bounded. This proves (3) from (1) under H.

The nontrivial characters consist of the sign on reflections and $(\ell-1)/2$ characters of degree two induced from inverse pairs of nontrivial characters of the rotations. Indeed a reflection interchanges the two rotation eigenspaces, and these representations together with the two linear characters exhaust the sum of squared degrees. Thus the Artin functions here come from Dirichlet and Hecke characters, for which the analytic continuation and functional equations are classical. We retain the zero hypothesis of H.

For $t=\mathbf{1}_1-\mathbf{1}_C/\ell$ every nontrivial coefficient is exactly $1/\ell$. The sign character is $-1$ on $C$ and the degree-two characters vanish there. Squaring permutes the rotations and sends every reflection to $1$. In the convention of FJ just after (11), $t^{\rm FJ}_{C,\{1\}}=|G|(\mathbf{1}_C/|C|-\mathbf{1}_1)$. If $r_G(g)=\#\{h:h^2=g\}$ then

$$
 b_t=\frac{\ell+1}{2\ell},\qquad 1-r_G=-\ell t,\qquad
 t^{\rm FJ}_{C,\{1\}}=-2\ell t.
$$

Both FJ statistics therefore favor the strict loss of the identity. By (19)–(21) the mean of $\mathcal P_t$ is $\mu=-b_t-2m_c(0)\le-1/2$ regardless of central orders.

For $T\ge2$ put $M(T)=\max_{0<|\gamma|\le T}\sum_{\chi\ne\mathbf{1}}\operatorname{ord}_{1/2+i\gamma}L_\chi$, counting each character once, with empty maximum zero. The variance $V$ about $\mu$ satisfies

$$
 V\ll \frac{M(T)L}{\ell}+\frac{(L+\log(3T))^2}{T}.
 \tag{29}
$$

Indeed $\sum_\gamma m_c(\gamma)/(1/4+\gamma^2)\ll L$ by (6), (15) and (16), summing over unit bins. On the low nonzero ordinates use $0\le m_c(\gamma)\le M(T)/\ell$ for the other factor. For the tail use (12) summed with the weights and then squared, as in (21). Since $\mathbf{1}_{\mathcal P_t\ge0}\le4|\mathcal P_t-\mu|^2$, the upper density including ties is at most $4V$. Taking $T=\ell\log\ell$ proves (4) under the additional assumption. Bounds on the separate factors would leave coincidences between factors uncontrolled.

For this real race, equations (69)–(71) of FJ, Proposition 3.18, give the square term, central contribution and grouped variance. The sum in (21) counts both signs of the ordinates in place of their factor two. FJ, Theorem 2.17, gives the high bias under their generalized Riemann hypothesis (GRH) and bounded multiplicity hypothesis (BM). Their GRH ranges over all irreducibles. Their BM in §1.2 includes the trivial factor in the product, reaches height $(\log D\log\log D)^2$ and also bounds individual central orders. Since $\log D\ge\ell\log 5$, that cutoff exceeds $\ell\log\ell$ for large $\ell$. Under their additional linear independence hypothesis (LI), which includes rational independence of the positive ordinates as a multiset and conditions on real zeros, they obtain

$$
 e^{-c_1\ell}\le 1-\delta(1-r_G)\le e^{-c_2\ell/\log\ell}
$$

for positive absolute constants, where $\delta$ denotes the logarithmic density of strict positivity. This gives a stronger lower estimate for the rare direction under those assumptions.

Indeed ties have density zero there. For a finite truncation, rational independence gives independent uniform phases at the positive frequencies by integration of Fourier monomials. There is a nonconstant mode by (18), and its real sinusoid has an atomless law. The remaining modes converge in mean square on the product of circles by (21), independently of this mode. The limiting law is therefore atomless. By (12) and (19) it describes the race against bounded Lipschitz tests, and continuous piecewise linear majorants of shrinking neighborhoods of zero give the assertion about ties. Our finite waiting time uses none of this independence.

## 7. A family designed for a prescribed delay

We now change the question slightly. Can one arrange both a long initial deficit and high bias under the same analytic input? The tests below **move with the desired delay**. An interval determines the competitors through a rule on residues. Their first lead is a property of the resulting race, with no inference about the waiting time for the original two classes. The test for a given interval uses only integers and residues. To prove the density conclusions for a positive proportion, we select good intervals using a second condition that depends on zero multiplicities.

Write $z=2+i$ and $k=\mathbb Q(i)$. Take $\theta^4=z$ and use its complex conjugate $\bar\theta$ for the other radical. Put

$$
 \begin{aligned}
 K&=k(\sqrt{\bar z}),&
 F_0&=k(\sqrt[4]{z},\sqrt[4]{\bar z}),\\
 F_*&=F_0\mathbb Q(\zeta_{400}),&
 F_q&=F_*\mathbb Q(\zeta_q).
 \end{aligned}
$$

Here $q>5$ is prime, $q\equiv1\pmod4$, and $\zeta_j$ denotes a primitive $j$th root of unity. In this family write $\Pi_\psi$ for the sum of a class function over unramified prime ideals of $K$ in $F_q/K$, with norm at most the argument. We use the ordinary counts without division by $[K:\mathbb Q]$.

### A quotient and the excluded primes

The polynomial $T^4-z$ is Eisenstein at $(z)$ and its discriminant is supported over $2,5$, with no factor at $(\bar z)$. Thus the first radical extension is unramified at $(\bar z)$ and $T^4-\bar z$ is still Eisenstein at a prime above it. Since $i\in k$, the group over $k$ is $C_4\times C_4$, generated by $a,b$ multiplying the respective fourth roots by $i$ and fixing the other. Complex conjugation sends $a,b$ to $b^{-1},a^{-1}$. Hence $F_0/\mathbb Q$ is Galois of degree $32$, $K$ is quartic and

$$
 H_0=\operatorname{Gal}(F_0/K)=\langle a,b^2\rangle,\qquad
 u=a^2,\quad v=b^2,\quad f=\mathbf{1}_u-\mathbf{1}_v.
$$

In $H_0$, four elements square to $u$ and none to $v$. Put $r(h)=f(h^2)=\mathbf{1}_{h^2=u}$. The elements $u,v$ are conjugate in $\operatorname{Gal}(F_0/\mathbb Q)$. The subgroup $H_0$ is nonnormal since complex conjugation sends $a$ to $b^{-1}\notin H_0$. In particular the normality hypothesis of FJ, Corollary 3.10, used for the zero-mean inference in Remark 3.19, fails here.

The two fixed extensions share $\mathbb Q(i,\sqrt5)$, since $(\theta\bar\theta)^2=\sqrt5$ and $\sqrt5\in\mathbb Q(\zeta_5)$. In fact, writing $\lambda=\theta/\bar\theta$, we have

$$
 F_0\cap\mathbb Q(\zeta_{400})=k(\lambda),\qquad
 [k(\lambda):\mathbb Q]=8.
$$

Indeed the commutator subgroup of $\operatorname{Gal}(F_0/\mathbb Q)$ is $\langle ab\rangle$. For complex conjugation $c$, we have $cac^{-1}a^{-1}=(ab)^{-1}$, and the quotient by $\langle ab\rangle$ is abelian. The stabilizer of $\lambda$ over $k$ is precisely $\langle ab\rangle$, since $a^j b^l$ multiplies it by $i^{j-l}$. Thus every abelian subextension over $\mathbb Q$ lies in $k(\lambda)$.

For the reverse inclusion take $\zeta=e^{2\pi i/5}$, $\epsilon=e^{2\pi i/8}$ and $U_j=\zeta^j-\zeta^{-j}$. Then $U_1^2-U_2^2=U_1U_2=\zeta^2+\zeta^{-2}-\zeta-\zeta^{-1}=-\sqrt5$. Hence

$$
 (U_1-iU_2)^2=i\sqrt5\,z,\qquad
 \left(\frac{U_1-iU_2}{\epsilon\sqrt5}\right)^2
 =\frac{z}{\sqrt5}=\lambda^2.
$$

Both roots of unity lie in $\mathbb Q(\zeta_{400})$, which proves the assertion. Since the two extensions are Galois over $\mathbb Q$, the degree formula for the compositum gives $[F_*:\mathbb Q]=32\varphi(400)/8=640$.

Restriction $\operatorname{Gal}(F_*/K)\to H_0$ is onto. Any $K$-automorphism of $F_0$ extends to an algebraic closure and preserves the cyclotomic field by normality. This supplies compatible restrictions on the whole intersection.

Both factors of $F_*$ are unramified at $q$, so their local compositum is unramified there. The extension $\mathbb Q(\zeta_q)/\mathbb Q$ is totally ramified at $q$. Every nontrivial subfield of the latter ramifies at $q$, giving disjointness over $\mathbb Q$. Over each completion of $K$ at $q$, which is unramified over $\mathbb Q_q$, the shifted cyclotomic polynomial $\Phi_q(1+T)$ is still Eisenstein. Thus $K(\zeta_q)/K$ has degree $q-1$ and is totally ramified there. Every nontrivial intermediate extension is therefore ramified at each such prime, whereas $F_*/K$ is unramified there. This gives $F_*\cap K(\zeta_q)=K$. Both extensions are Galois over $K$, so restriction identifies the group of their compositum with the direct product. Writing $A_q=(\mathbb Z/q\mathbb Z)^\times$, the map

$$
 \operatorname{Gal}(F_q/K)
 \simeq \operatorname{Gal}(F_*/K)\times A_q
 \longrightarrow H_0\times A_q,\qquad
 \sigma\longmapsto(\sigma|_{F_0},s),\quad \sigma(\zeta_q)=\zeta_q^s
$$

is onto. In particular $[F_q:K]=160(q-1)$. In $\mathbb Q(\zeta_{400})$ the ramification indices at $2,5$ are $\varphi(16)=8$ and $\varphi(25)=20$, respectively. In $\mathbb Q(\zeta_q)$ the index at $q$ is $q-1$. All exceed $[K:\mathbb Q]$. Multiplicativity of indices forces every prime of $K$ over $2,5,q$ to ramify in $F_q/K$, with no others by the discriminant and cyclotomic descriptions. Thus the exclusions below remove whole rational primes. The quotient image at every remaining ideal is $(h_{\mathfrak p},N\mathfrak p\bmod q)$, where $h_{\mathfrak p}$ is its Frobenius in $F_0/K$.

### Exact cancellation

For any function $\phi$ on $A_q$, pulling functions back from the quotient, we claim

$$
 \Pi_{f(h)\phi(s)}(x)
 =-\tfrac12\Pi_{r(h)\phi(s^2)}(\sqrt x).
 \tag{30}
$$

Fix $p\notin\{2,5,q\}$ and a Frobenius $\sigma$ in $\operatorname{Gal}(F_0/\mathbb Q)$. The induction of $f$ from $H_0$ vanishes. In the conjugation sum defining induction, $u$ and $v$ occur equally often because they are conjugate. Evaluate at $\sigma^l$. A cycle of $\sigma$ on the four cosets corresponds to an ideal $\mathfrak p$ above $p$ of residue degree its length $j$. If $j\mid l$ all $j$ cosets are fixed by $\sigma^l$ and give $j f(h_{\mathfrak p}^{l/j})$ in total, by taking the conjugate of $\sigma^j$ in the stabilizer. Otherwise the cycle gives zero. This is the prime-power induction behind FJ, Proposition 3.11.

Let $A_j,B_j$ sum $f(h_{\mathfrak p}),r(h_{\mathfrak p})$ respectively over degree $j$ above this $p$, with empty sums zero. The group $H_0$ has exponent four. Odd powers fix its involutions and preserve order four, so they preserve $f$. An exponent twice an odd number gives $r$, and a multiple of four gives zero under $f$. Reindexing the second type by doubling the degree gives

$$
 0=\sum_{\substack{j\mid l\\l/j\ {\rm odd}}}j
 \left(A_j+\tfrac12\mathbf{1}_{2\mid j}B_{j/2}\right),
$$

omitting the second term for odd $j$. For $l=1$ this gives $A_1=0$. At $l>1$ all brackets with $j<l$ already vanish by induction. The remaining coefficient is $l$, so the bracket at $l$ is zero even when there are no degree-$l$ ideals. Multiply by $\phi(p^j\bmod q)$ and sum over $p^j\le x$. For even $j$ the argument is the square of $p^{j/2}$, proving (30) with the exact cutoff.

### The competitors and the result

Fix $0<\alpha\le1$. Let $J=J(q)$ be a positive integer tending to infinity with $J\le(\alpha/3)\log_2 q$. Let $X_0$ be the largest power of two at most $q^\alpha/8$ and use the scales $X=2^{-j}X_0$ for $0\le j<J$. Uniformly we have $3X<q/2$ and $X>q^\alpha/(8\cdot 2^J)\ge q^{2\alpha/3}/8$, so $\log X\gg_\alpha\log q$. Divide $(X,2X]$ from the left into full intervals

$$
 I=(A,A+h_X],\qquad h_X=\lfloor512\sqrt X\rfloor,
$$

discarding the last remainder. Let $P_I\subset A_q$ be the residues of the integers in $I$ having no prime divisor $\le X^{1/10}$. Define

$$
 \eta_I=\mathbf{1}_{P_I}-\mathbf{1}_{-P_I},\qquad
 \phi_I=1-\mathbf{1}_{P_I\cup(-P_I)},\qquad
 t_I(h,s)=f(h)\phi_I(s)+\eta_I(s).
 \tag{31}
$$

On the two opposite sets of residues the values are identically $+1$ and $-1$, respectively. Elsewhere we compare $u$ against $v$. Thus $t_I=\mathbf{1}_{U_I}-\mathbf{1}_{V_I}$ for disjoint equal-size unions of classes, also after pullback since all fibers have the same size. These are genuine unweighted prime-ideal counts.

**Theorem B.** Let $\tau$ be the permutation representation on the four embeddings of $K$. For each modulus under consideration assume H over $\mathbb Q$ for the irreducible constituents of every $\tau\otimes\xi$ as $\xi$ runs over the characters of $A_q$ satisfying $\xi(-1)=-1$. For each sufficiently large $q$ choose a scale uniformly and then a full interval uniformly on that scale. Set $P=\Pi_{t_I}$. With probability bounded below by a positive constant independent of $q$ and $J$, this race has a strict deficit before $S=\min\{x\ge2:P(x)>0\}$ and satisfies

$$
 \begin{gathered}
 \frac{q^\alpha}{16\cdot 2^J}\le A<S\le A+h_X\le A+512\sqrt A\le q^\alpha,\\
 \exp(-C q(\log q)^3)\le\underline\delta(P>0)
 \le\overline\delta(P\ge0)\ll_\alpha J^{-1}.
 \end{gathered}
 \tag{32}
$$

Here $C$ is absolute and the threshold for $q$ may depend on $\alpha$. The first line and the prior deficit hold for a positive proportion unconditionally. For example, if $J\to\infty$ and $J=o(\log q)$, we can choose tests with $S=q^{\alpha+o(1)}$. Under H we can choose them so that also $\underline\delta(P<0)\to1$, since $\underline\delta(P<0)=1-\overline\delta(P\ge0)$. Each density is taken for a fixed $q,I$ before $q$ tends to infinity.

### Locating the first win

Call $I$ good if it contains at least $\sqrt X/\log X$ rational primes split completely in $F_0$. For $x\le A$ there is no altered norm, since the representatives in $P_I$ are greater than $A$ and those in $-P_I$ exceed $q/2$. Hence $P(x)=\Pi_f(x)\le0$ by (30). Fix an ideal with $r(h_{\mathfrak p})=1$ outside $2,5$ by Chebotarev for $F_0/K$. For all large $q$ it is still counted and $(N\mathfrak p)^2<A$, giving a strict deficit at $x=(N\mathfrak p)^2$ by (30).

For $x\le2X$ the prime ideal theorem in the fixed field $K$ gives

$$
 |\Pi_f(x)|\le\tfrac12\#\{\mathfrak p:N\mathfrak p\le\sqrt{2X}\}
 \le 3\sqrt X/\log X
$$

for large $X$, since the middle expression is asymptotic to $\sqrt{2X}/\log X$. Through $A+h_X$ each alteration is nonnegative relative to $f$. Every split prime in $I$ belongs to $P_I$ and contributes a gain of four, since the four ideals have degree one and originally $f(1)=0$. The gain is therefore at least $4\sqrt X/\log X$ for a good interval. This forces $P(A+h_X)>0$. The first line of (32) follows from $q^\alpha/16<X_0\le q^\alpha/8$, $X\le A\le2X$ and $512\sqrt A\le A$ for large $q$.

### Counting good intervals

We need the uniform sieve estimate

$$
 |P_I|\ll\sqrt X/\log X.
 \tag{33}
$$

Let $Z=X^{1/10}$ and let the indices $j,l$ of the weights run over squarefree numbers at most $Z$. Set $G_0=\sum_j1/\varphi(j)$, with $\varphi$ Euler’s totient. The union bound using $\sum_{l\ge2}l^{-2}<1$ over all integers $l$ shows that a positive proportion of integers are squarefree. Summing their reciprocals gives $G_0\gg\log Z$. Define weights by

$$
 y_j=\sum_{j\mid l}\lambda_l/l=\mu(j)/(\varphi(j)G_0),
$$

where $\mu$ is the Möbius function. Inversion gives $\lambda_1=\sum_j\mu(j)y_j=1$ and $|\lambda_l|\le l\sum_{l\mid j}|y_j|\le l$. For each surviving integer $v$ the divisor sum $\sum_{l\mid v}\lambda_l$ equals one. Summing its square over $I$ gives

$$
 |P_I|\le h_X\sum_{l,e}\frac{\lambda_l\lambda_e}{[l,e]}+O(Z^4)
 = h_X\sum_j\varphi(j)y_j^2+O(Z^4)
 = h_X/G_0+O(Z^4).
$$

Here $[l,e]$ denotes the least common multiple. The identity expands $\gcd(l,e)=\sum_{j\mid l,\ j\mid e}\varphi(j)$, and endpoint errors cost $O((\sum_l|\lambda_l|)^2)$. Since $Z^4=X^{2/5}=o(\sqrt X/\log X)$ this proves (33).

By Chebotarev in $F_0/\mathbb Q$ there are $(1/32+o(1))X/\log X$ split primes in $(X,2X]$. The remainder loses $O(\sqrt X)$ and all full intervals failing goodness together contain at most $(1/512+o(1))X/\log X$ such primes. Each good interval contains at most the bound in (33) of them. Hence at least $c\sqrt X$ intervals are good, out of $\asymp\sqrt X$, with absolute constants. This proves the unconditional part. We next control the long-term effect of altering the residues.

## 8. A mean square over the odd twists

In §§8–9 put $N=|A_q|=q-1$ and keep $N\mathfrak p$ for the ideal norm. Write $L_\xi$ for the degree-four product attached to $\tau\otimes\xi$ for odd $\xi$, and $m_\xi(\gamma)$ for its order at $1/2+i\gamma$. Use the notation of §2 for this product. By disjointness over $\mathbb Q$ in §7 the cyclotomic factor acts by a nontrivial scalar character, so no constituent is trivial. Complex conjugation acts on the four embeddings in two transpositions since $K$ contains $i$. The odd twist negates both eigenvalues, each of multiplicity two, so the shifts are $0,0,1,1$. H for these constituents is sufficient. No hypothesis on the untwisted permutation representation is used.

### Uniform explicit formula

At primes other than $q$ the character twist is unramified and preserves the conductor exponents. At $q$ it is nontrivial and tame, and $\tau$ is unramified, so the codimension of inertia invariants is four and higher ramification contributes zero. Consequently

$$
 Q_\xi=Q_\tau q^4,\qquad
 b_\xi(l)=b_\tau(l)\xi(l),\qquad |b_\tau(l)|\le4\Lambda_{\rm ar}(l),
$$

with fixed $Q_\tau$ and $\xi$ extended by zero on multiples of $q$. In particular there is no Euler contribution at $q$. At $p\nmid 10q$ the trace of $\sigma^j$ on $\tau$ counts fixed cosets, hence equals $\sum_{\mathfrak p\mid p,\ f_{\mathfrak p}\mid j}f_{\mathfrak p}$. The coefficients therefore count prime ideal powers $\mathfrak p^a$ with $a=j/f_{\mathfrak p}$ and weight $\xi((N\mathfrak p)^a)\log N\mathfrak p$ away from the exclusions. In particular (6), (7) and (12) apply with $M_\xi(v)\ll\log q+\log(3+|v|)$.

We prove that, summing over **distinct** ordinates including zero,

$$
 \frac1N\sum_{\xi\ {\rm odd}}\sum_\gamma
 \frac{m_\xi(\gamma)^2}{1/4+\gamma^2}\ll\log q.
 \tag{34}
$$

Use $\widehat k(u)=\int_{\mathbb R} k(v)e^{-iuv}\,dv$. Fix a real even nonnegative Schwartz function $k_0$ positive at zero, with smooth transform supported in $[-1,1]$. One can square the inverse transform of a nonzero even nonnegative smooth bump supported in $[-1/2,1/2]$. Set $B=\tfrac12\log q$, $t_0\in\mathbb R$ and $H_{t_0}(v)=k_0(B(v-t_0))$. We have

$$
 \begin{aligned}
 S_\xi(t_0)&=\sum_\gamma m_\xi(\gamma) H_{t_0}(\gamma)\\
 &=\frac1{2\pi}\int_{\mathbb R}H_{t_0}(v)
 \big(\log Q_\xi+2\Re g_\xi(1/2+iv)\big)\,dv\\
 &\quad-\frac1{\pi B}\Re\sum_{2\le l\le e^B}
 \frac{b_\tau(l)\xi(l)}{l^{1/2+it_0}}\,
 \widehat k_0((\log l)/B).
 \end{aligned}
 \tag{35}
$$

Indeed subtract the upward integral on $\Re s=-1$ from that on $\Re s=2$ of

$$
 \frac{\Lambda_\xi'}{\Lambda_\xi}(s)
 H_{t_0}((s-1/2)/i)\frac{ds}{2\pi i}.
$$

Fourier inversion makes the test entire. For fixed $q,t_0$ and every $A>0$, integration by parts in the smooth compactly supported Fourier integral gives

$$
 H_{t_0}((s-1/2)/i)\ll_{q,t_0,A}(1+|\Im s|)^{-A}
 \qquad(-1\le\Re s\le2).
$$

At the heights chosen after (7) the completed logarithmic derivative is $O((\log q+\log(3+|\Im s|))^2)$ across this strip. Thus the horizontal integrals vanish in the limit. The residues sum absolutely by (6). Under $s\mapsto1-\bar s$ the test argument goes to its conjugate. The test is real on the real axis, and the completed logarithmic derivative satisfies

$$
 \frac{\Lambda_\xi'}{\Lambda_\xi}(1-\bar s)
 =-\overline{\frac{\Lambda_\xi'}{\Lambda_\xi}(s)}.
$$

Consequently the upward integral on the left is the negative conjugate of the one on the right, also for nonreal $\xi$. This proves the contour identity separately for every twist. Only the terms in the resulting exact formula need uniform bounds.

In twice the real part of the right integral, move the gamma and conductor terms to $1/2$ without crossing poles. Expand the logarithmic derivative of the finite part on $2$ by absolute convergence. For each $l^{-s}$ shift the test integral to $1/2$ to get $l^{-1/2}\widehat H_{t_0}(\log l)/(2\pi)$. The transform is $B^{-1}e^{-it_0 u}\widehat k_0(u/B)$ at $u$, yielding (35).

The integral term is $O(1+B^{-1}\log(3+|t_0|))$ by Stirling. Indeed, with $w=B(v-t_0)$ and $B\ge1$, its absolute value is at most a constant times

$$
 \frac1B\int_{\mathbb R} k_0(w)
 \big(\log q+\log(3+|t_0|)+\log(1+|w|)\big)\,dw .
$$

This uses the four fixed shifts and $Q_\xi=Q_\tau q^4$. To bound the square of the polynomial term enlarge the sum of squared moduli from odd to all characters, keeping denominator $N$. Since $e^B=\sqrt q<q$, orthogonality leaves only equal indices. The resulting average is

$$
 \ll B^{-2}\sum_{l\le e^B}\frac{\Lambda_{\rm ar}(l)^2}l\ll1
$$

by (9) and $\Lambda_{\rm ar}(l)\le B$ there. Therefore $N^{-1}\sum_{\xi\ {\rm odd}}S_\xi(t_0)^2\ll 1+B^{-2}\log^2(3+|t_0|)$. All constants here are uniform. The strip growth used to justify an identity contributes no error to this estimate.

Integrate against $dt_0/(1+t_0^2)$. The integrated upper bound is absolute since $\log^2(3+|t_0|)/(1+t_0^2)$ is integrable and $B\ge1$. Positivity is used on the **zero side** of (35). By H the ordinates are real and every summand is nonnegative. The square dominates the sum of their individual squares, even for overlapping intervals. Each such square contributes at least $c m_\xi(\gamma)^2/(B(1+\gamma^2))$ by restricting to $|t_0-\gamma|\le c'/B$. On this interval the test is bounded below by a positive constant and $1+t_0^2\ll1+\gamma^2$. Tonelli’s theorem and $1+\gamma^2\le4(1/4+\gamma^2)$ give (34), since $B=\tfrac12\log q$.

### From individual twists to a signed test

For $\eta$ on $A_q$ let $\widehat\eta(\xi)=N^{-1}\sum_s\eta(s)\overline{\xi(s)}$. Give the input space counting measure. Use one output coordinate for each distinct ordinate in the union over odd twists, setting absent multiplicities to zero. Define

$$
 (\mathcal T\eta)(\gamma)=
 \frac{\sum_{\xi\ {\rm odd}}\widehat\eta(\xi)m_\xi(\gamma)}{1/2+i\gamma}.
$$

For a point mass at $s$, the Fourier coefficient is $\overline{\xi(s)}/N$. Summing products with the conjugate coefficients over $s$ gives $1/N$ on the diagonal and zero elsewhere. Orthogonality on the input side gives the squared Hilbert–Schmidt norm

$$
 \sum_{s\in A_q}\|\mathcal T\mathbf{1}_s\|_2^2
 =\frac1N\sum_{\xi\ {\rm odd}}\sum_\gamma
 \frac{m_\xi(\gamma)^2}{1/4+\gamma^2}\ll\log q .
 \tag{36}
$$

For a single test, all terms at a shared ordinate are still added before taking the squared modulus.

The function $\eta_I$ is odd, so $Z_{\eta_I}=\sum_{\xi\ {\rm odd}}\widehat\eta_I(\xi)Z_\xi$ uses its entire Fourier expansion. For fixed $q,I$ we claim

$$
 \begin{aligned}
 \mathcal P_I(y)&:=y e^{-y/2}\Pi_{t_I}(e^y)
 =-b_I+Z_{\eta_I}(y)+e_I(y),\\
 b_I&=\frac1{2N}\sum_{s\in A_q}\phi_I(s^2)
 =\tfrac12+O(|P_I|/N),\\
 e_I(y)&=o(1)\quad\text{a.e. as }y\to\infty,\qquad
 \lim_{Y\to\infty}\frac1Y\int_0^Y|e_I(y)|^2dy=0 .
 \end{aligned}
 \tag{37}
$$

For $f\phi_I$ use (30) and Chebotarev for the **fixed** extension $F_q/K$. The quotient is onto, the mean of $r$ is $4/8$ and $\log\sqrt x=(\log x)/2$. With $x=e^y$, the factor $ye^{-y/2}$ times $\sqrt x/\log\sqrt x$ is two. Thus the factor $-1/2$ in (30) leaves the negative of the quotient average of $r(h)\phi_I(s^2)$, exactly $-b_I$. At most two elements square to each removed residue.

For $\eta_I$ use the weighted prime ideal powers just described. By (10) and (13) each $\Psi_\xi(y)-Z_\xi(y)$ costs $O((\log q+y)e^{-y/2})$ for $y\ge\log 2$. Discarding powers over $2,5$ costs $O(ye^{-y/2})$ per character by the coefficient bound, and those over $q$ are absent. By §4 powers at least three contribute $O(ye^{-y/6})$ after recombination, with fixed base degree four and $|\eta_I|\le1$. By the log-weighted form of Chebotarev in this same fixed extension and projection to $A_q$, squares have limiting contribution $N^{-1}\sum_s\eta_I(s^2)=0$, since multiplying $s$ by a square root of $-1$ negates the argument.

These estimates and (12) bound the weighted prime sum on unit intervals in $L^2$ for fixed $q$. Equation (20) without division by $d$ now gives an error $O_q(ye^{-y/4}+1/y)$. Thus for each $\varepsilon>0$ there is $Y_*(q,I,\varepsilon)$ such that $|e_I(y)|\le\varepsilon$ for all $y\ge Y_*$ outside one null set. Local square integrability follows from (12) and local boundedness of the counts. The mean square through $Y>Y_*$ is at most $Y^{-1}\int_0^{Y_*}|e_I|^2+\varepsilon^2$, which proves (37).

Applying (21) gives

$$
 V_I:=\|\mathcal T\eta_I\|_2^2
 =\lim_{Y\to\infty}\frac1Y\int_0^Y|\mathcal P_I(y)+b_I|^2\,dy,
 \qquad \overline\delta(P\ge0)\le V_I/b_I^2
 \quad(b_I>0).
 \tag{38}
$$

In (38) the contribution at zero is $4|\sum_{\xi\ {\rm odd}}\widehat\eta_I(\xi)m_\xi(0)|^2$. Thus $-b_I$ need not be the mean. On $P(e^y)\ge0$ for $y>0$ the integrand is at least $b_I^2$, which gives the asserted upper density including ties.

## 9. Selecting the intervals and proving recurrence

The supports of $\eta_I$ are disjoint over **all** full intervals on **all** the chosen scales. Indeed the positive intervals are disjoint below $q/2$, and negation puts their images above $q/2$. Thus the nonzero $\eta_I/\sqrt{2|P_I|}$ are orthonormal for counting measure. Applying Bessel’s inequality to each row of (36) gives

$$
 \sum_{I:P_I\ne\varnothing}\frac{V_I}{2|P_I|}\ll\log q,
 \qquad
 \sum_X\frac1{\sqrt X}\sum_{I\text{ at }X} V_I\ll_\alpha1.
 \tag{39}
$$

The second inequality uses (33), $\log X\gg_\alpha\log q$ and $V_I=0$ for empty support. Assign weight $1/\sqrt X$ to each interval at scale $X$. The good intervals have total weight $\ge cJ$ by §7. Those with $V_I>C_\alpha/J$ have weight at most $cJ/2$ for large enough $C_\alpha$, by (39). Each interval has probability $1/(J\lfloor X/h_X\rfloor)\asymp1/(J\sqrt X)$. Hence both goodness and $V_I\le C_\alpha/J$ hold with probability bounded below. Although the sampling rule uses no zeros, this criterion for successful intervals depends on the zeros through $V_I$. Also $1/3\le b_I\le1/2$ for large $q$ by (33) and (37). This proves the upper density bound in (32).

### A positive interval of the zero sum

We still have to prove that the early win recurs. Fix any good $I$ at scale $X$ and put

$$
 J_X=[\log(5X/2),\log(3X)],\qquad a=\log(6/5).
$$

Consider the log-weighted prime ideal **power** sum for $\eta_I$, omitting $2,5,q$ and multiplying by $e^{-y/2}$. For $y\in J_X$ every term is nonnegative, since the norms of the powers are at most $3X<q/2$. The split primes in $I$ alone give at least

$$
 \frac{4}{\sqrt{3X}}\frac{\sqrt X}{\log X}\log X
 =\frac4{\sqrt3}.
$$

By Parseval and Cauchy–Schwarz, $\sum_\xi|\widehat\eta_I(\xi)|\le\sqrt{2|P_I|}\ll X^{1/4}$. The uniform cost per character in passing from this power sum to $Z_{\eta_I}$, before weighting, is $O((\log q+y)e^{-y/2})$ by (13) and the discarded-prime estimate in §8. The total error is $O(X^{-1/4}\log q)=o(1)$ uniformly since $\log X\gg_\alpha\log q$. Hence $Z_{\eta_I}(y)>2$ almost everywhere on $J_X$ for large $q$. This step uses no asymptotic for primes in the varying fields.

### Translating the interval

Use (23) on $J_X$ with $k=\lceil C_5\log q\rceil$ and $T=16k/a$. Its supremum bound $2/a$ is absolute. By (6) the absolute coefficient mass on a dyadic range $U<|\gamma|\le2U$, $U\ge1$, is $\ll X^{1/4}(\log q+\log(3U))$ after summing the absolute Fourier weights. This also bounds the unit bin at $U=1$. As in (24), the tail in any translated average is bounded by

$$
 C X^{1/4}4^{-k}(\log q+\log(3T)).
$$

Since $X\le q$, choose an absolute $C_5$ large enough that this is below $1/8$ for large $q$. The low coefficient mass is $\ll X^{1/4}(\log q+\log(3T))\log(3T)$. The tolerances $\eta_\gamma=q^{-2}$ in (22) therefore give a change $O(q^{-7/4}\log q\log\log q)$ in the finite part, below $1/4$ for large $q$. This absolute estimate remains valid for coincident ordinates. There are $O(qT(\log q+\log(3T)))$ occurrences by (6), giving $\log\mathcal B\ll q(\log q)^3$.

Take $h=2$ in (22). The average of $Z_{\eta_I}$ on $J_X+jh$ against $\omega(y-jh)$ exceeds $2-2(1/8)-1/4=3/2$ for each return $j$. For fixed $q,I$, discard finitely many initial indices so that $|e_I|\le1/4$ almost everywhere on every remaining interval by (37). The corresponding average of $\mathcal P_I$ exceeds $3/2-1/2-1/4=3/4$ since $b_I\le1/2$. Its local $L^2$ norm is $\ll 1+X^{1/4}\log q$ there by (12), (37) and the absolute Fourier weight bound. As in §5, Cauchy–Schwarz with the bounded kernel gives positive length $\gg (1+X^{1/4}\log q)^{-2}$ for the win set in each interval.

The intervals are disjoint. Put $N_Y=\lfloor(Y-\log(3X))/2\rfloor$. If we discard indices through $s_0$, then (22) and its count still give at least $(N_Y+1)/(2\mathcal B)-s_0$ usable returns up to $N_Y$ for all sufficiently large $Y$. The discarded finite prefix disappears on division by $Y$ as $Y\to\infty$ with $q,I$ fixed. Thus with absolute constants,

$$
 \underline\delta(P>0)
 \ge\frac{c}{\mathcal B(1+X^{1/4}\log q)^2}
 \ge\exp(-Cq(\log q)^3).
 \tag{40}
$$

This completes Theorem B. The construction localizes the first win by the choice of residues and proves that wins occupy positive logarithmic measure arbitrarily far out. The order of limits in the density statement is essential.

## 10. Related results and scope

**Qualitative and quantitative questions.** For background on limiting laws see FJ, Proposition 3.18. On conditional results excluding extreme bias, see the discussion of L. Devin’s [*Chebyshev’s bias for analytic L-functions*](https://doi.org/10.1017/S0305004119000100) in [Hayani, p. 2, just before Definition 1.1](https://arxiv.org/pdf/2404.06804v1#page=2). Our proof of (1) gives a bound in field parameters before taking a limit. FJ, Theorem 2.3, bounds the least unramified prime ideal in a given class under its hypotheses. A single occurrence of a class need not decide the sign of a difference of cumulative counts.

**Progressions.** A. Bailleul, M. Hayani and T. Untrau, [*A Wasserstein metric approach to generalized Skewes’ numbers. I. Prime number races*, 2603.20093v2](https://arxiv.org/abs/2603.20093v2), Theorems 1.4–1.5, treat arbitrary distinct reduced residues $a,b$ modulo $q$. Under GRH and their effective linear independence hypothesis $\mathrm{ELI}_A$ with $A>1$ on the Fourier support of $\varphi(q)(\mathbf{1}_a-\mathbf{1}_b)$ they obtain a convergence estimate and $\log\log\log x_{q,a,b}\ll_A\log\varphi(q)$ for the first lead in the range where the iterated logarithm is defined. Our comparison has a distinguished identity and gives no rate of convergence to a sign density.

On a simultaneous win by $1\bmod q$, Bailleul, Hayani and Untrau cite J.-C. Schlage-Puchta, *Sign changes of $\pi(x,q,1)-\pi(x,q,a)$*, Acta Math. Hung. **102** (2004), 305–320, Theorem 1. On [p. 4 after Theorem 1.5](https://arxiv.org/pdf/2603.20093v2#page=4) they report that under GRH there is a point with $\pi(x,q,1)>\max_{a\ne1}\pi(x,q,a)$ over reduced residues satisfying

$$
 \log\log x<\max(q,e^{1260})^{170}+\exp(18\varrho(q)),
 \qquad
 \varrho(q)=[(\mathbb Z/q\mathbb Z)^\times:((\mathbb Z/q\mathbb Z)^\times)^2].
$$

For comparison, on $\mathbb Q(\zeta_q)$ with $q\ge3$ every class is a singleton, $n=\varphi(q)$ and $L\le3+\log q$ by (16) since each character conductor divides $q$. Under H for the nontrivial characters, (2) gives $\log\log x\ll\varphi(q)(3+\log q)^7$ for a simultaneous win, and also yields simultaneous losses.

For progression counts one must exclude every $p\mid q$. Odd divisors ramify by the prime cyclotomic subfields and $2$ ramifies if $4\mid q$. If $2\parallel q$, deleting the possible extra prime changes each normalized comparison by at most $ye^{-y/2}\le1$. Increase the margin in §5 by two and apply the same argument to the adjusted counts. This handles the first win itself, which can change under a finite deletion.

In the normalized quadratic residue race, Bailleul, Hayani and Untrau, Theorem 1.3, disprove Fiorilli’s general prediction unconditionally. For $\varrho(q)/\log\operatorname{rad}(q)\to\infty$, Theorem 1.6 assumes GRH and $\mathrm{ELI}_A$ with $A>1$ for the nontrivial quadratic characters and bounds the triple logarithm of the first residue lead by $O_A(\varrho(q)/\log\operatorname{rad}(q)+\log\varrho(q))$. Here $\operatorname{rad}(q)$ is the product of the distinct prime divisors. Our parameters include field data. We make no general prediction of a first lead from the strength of a bias.

**Relative races.** In [*Unconditional Chebyshev biases in number fields*, 2012.12245v2](https://arxiv.org/abs/2012.12245v2), Theorem 1.1, D. Fiorilli and F. Jouve assume the top field is Galois over $\mathbb Q$. When two relative classes fuse over $\mathbb Q$ and have unequal square-root counts, the class with fewer roots eventually leads strictly after normalization by class size. In §7 this favors $v$ over $u$ in $F_0/K$. The extra finite exclusions preserve that eventual sign by (30) and Chebotarev.

M. Hayani, [*On the influence of the Galois group structure on the Chebyshev bias in number fields*, 2404.06804v1](https://arxiv.org/abs/2404.06804v1), treats classes of equal element order in a regular embedding in Theorem 1.2. Theorem 1.9 gives an eventual inequality over an intermediate field for a $p$-group with a $p$th power generating a nonnormal subgroup. For ground field $\mathbb Q$, Theorem 1.11 bounds the threshold assuming RH for the Dedekind zeta function of the top field. The identity cannot fuse with a nonidentity element.

In [Hayani, *On the role of higher roots in prime ideal races*, 2607.23150v1](https://arxiv.org/abs/2607.23150v1), Definition 1.1 and Theorem 1.2 give a criterion for density in $(0,1)$ for real mean-zero tests under GRH, Artin holomorphy and $\mathrm{LI}^{-}$ for the absolute Galois closure. The criterion is $\iota(t)<\infty$ and $\gamma(t)\ge 2\iota(t)$. For Theorem A the pullback to the relative group in the closure takes value one at the identity. Its induction at power one therefore has positive value there, so $\iota(t)=1$, and mean zero gives $\gamma(t)\ge2$ in that notation, allowing $\gamma(t)=\infty$. In Theorem B the main bias comes from squares. The moving tests allow a first lead in a selected range and preserve a positive lower density of later wins. They give no such conclusion for a pair fixed independently of that range.

## 11. Lean companion

[ChebotarevLeads.lean](ChebotarevLeads.lean) imports only `Init` and uses the namespace `ChebotarevLeads`. Its scalar arguments work over a linearly ordered commutative ring. For (22) take a turn of $2\pi$, reduce $h\gamma$ modulo the turn and use the positive tolerance as the arc width. Each entry satisfies `Phase.covers`. The condition `IsReturn` uses strict angular tolerances modulo integer turns.

[The finite count](ChebotarevLeads.lean#L212-L292) gives $N+1\le\mathcal B(d'+1)$ for an increasing list of $d'$ positive returns through $N$. `shortReturn` gives a return by $\mathcal B$ and `manyReturns` gives at least $(N+1)/(2\mathcal B)$ returns when $N+1\ge2\mathcal B$. Given a periodic cost bounded by absolute angle, `IsReturn.twoShifts` gives (22). For (25)–(26) the [integer budgets](ChebotarevLeads.lean#L377-L490) are `uniformBudget` and `adaptiveBudget`. For the latter take $n'=\lfloor T\rfloor+1$ bins and an integer cap $v$ on occurrences per bin. In bin $j$, $j+1\le n'\eta_\gamma$ and the arc count $b$ satisfies $b\eta_\gamma\le8$. Thus `binCost` gives $(j+1)b\le8n'$ and the product is at most $32^{n'v}$. The analytic count giving $v$ is an input.

The [integral interface](ChebotarevLeads.lean#L501-L525) assumes linearity on an integrable domain and monotonicity off a common exceptional set. In applying it, supply integrability of the tests and event indicators and discard the countable union of the null sets in use. With $0\le r<h/2$, [orderedPair](ChebotarevLeads.lean#L668-L683) requires, for every positive return, minorants with a common cap and a common positive integral lower bound in the right half-window at $jh$ and the left half-window at $2jh$. It yields a loss followed by a win by time $2\mathcal B h$. [returnMassAfter](ChebotarevLeads.lean#L748-L779) packs windows at $jh$ and allows an initial segment of indices to be skipped.

For the finite measure bounds take $r=1/R$ and $Y\ge r$ with $Y-r<j_0 h$ for some natural number $j_0$. Write $V(Y)$ for the measure of the desired sign event through $Y$.

* In §5.1 [singleMass](ChebotarevLeads.lean#L923-L950) assumes the circle identities and coefficient bounds, initial margin and error budget, a nonnegative kernel bounded by $K_0$ and supported in each prescribed window, and the approximation and second moment bound $U>0$ on all positive translates by integer steps. It gives $(Y-r-\mathcal B h)U\le\mathcal B h(UK_0)^2V(Y)$. One can take $K_0=4R$ and $U\ll L^2$. The local test in `singleWindow` uses completion of the square.
* In §5.2 [commonMass](ChebotarevLeads.lean#L797-L824) assumes signed scores bounded below by two plus a difference of two coordinates, both included in the energy sum. Given offsets of length $a$ within $[-r,r]$ and integrated energy at most $e\le a$ at each return, it gives $(Y-r-\mathcal B h)(a-e)\le\mathcal B h V(Y)$. Here use $a=1/(2R)$ and $e=1/(8R)$ for one translation, changing the sign of the coordinates for losses.

The additional lemma `boundedGaps` gives a gap bound depending on the phase list. We use the quantitative prefix counts above. The analytic estimates, interpretation by prime counts, first attainment, density limits and both applications are written proofs. The module assumes no upstream project result.
