# Real moments of the derivative of the Riemann zeta function at simple zeros on the critical line

**Abstract.** For each fixed real $k$ we prove a lower bound of order $T(\log T)^{(1-k)^2}$ for the sum of $|\zeta'(\rho)|^{-2k}$ over simple critical-line zeros with $T<\Im\rho<2T$. We may require separation from every other zero by a positive constant times $1/\log T$, upper and lower bounds for $|\zeta(2\rho)|$, and a band of width $O_k(\sqrt{\log\log T})$ for $\log|\zeta'(\rho)|$ about $(1-k)\log\log T$. The same lower bound persists with logarithmic discrepancy for counts in intervals around each center. We obtain two-sided order on a family defined using only separation, zero counts and horizontal displacement, allowing any fixed power strictly between zero and one in the latter two error bounds. No hypothesis on the zeros is needed. A short Dirichlet polynomial changes the distribution of the sampled height. At that height a stationary limit of a mollified zeta function detects a nearby simple zero. Two mean square estimates then relate the sampling weight to the derivative at the zero.

## 1. Results and the exponent

Put $L=\log T$ and $\ell=\log L$, with $T$ real and sufficiently large. All logarithms of positive numbers are natural. A zero is counted once. For $0<d<1<D$ let $\mathcal S=\mathcal S(T,k,d,D)$ consist of all simple zeros $\rho=1/2+i\gamma$ of $\zeta$ with $T<\gamma<2T$ satisfying

$$
\begin{aligned}
|\rho-\rho'|&\ge d/L &&\text{for every other zero }\rho'\text{ of }\zeta,\\
D^{-1}&\le |\zeta(2\rho)|\le D,\\
\big|\log|\zeta'(\rho)|-(1-k)\ell\big|&\le D\sqrt{\ell}.
\end{aligned}
\tag{1}
$$

The distance in (1) is in the complex plane. An off-line zero with a nearby ordinate can lie outside the excluded disk.

**Theorem 1.** For every fixed real $k$ there exist $d,D$ as above such that for every fixed real $v$ and all sufficiently large $T$,

$$
\sum_{\rho\in\mathcal S}
|\zeta(2\rho)|^{2v}|\zeta'(\rho)|^{-2k}
\gg_{k,v} T L^{(1-k)^2}.
\tag{2}
$$

The constants $d,D$ can be chosen independently of $v$. With $A_k=2|k|D\ge0$ the same family satisfies

$$
\#\mathcal S\gg_k T L^{1-k^2}\exp(-A_k\sqrt{\ell}).
\tag{3}
$$

In particular positive $k$ gives inverse moments, negative $k$ gives positive moments, and at $k=0$ the count is $\gg TL$. The constants are existential and may depend on the fixed exponent $k$. We make no uniformity assertion for this lower bound as $k$ varies with $T$.

**Theorem 2.** With the choices in Theorem 1 there is a further selection giving a two-sided estimate. Use the polynomial $C_k$ defined in §5.1, (36), with suitable fixed parameters $c,m,b$ depending on $k$. For some fixed $Q>1$ let $\mathcal S_*$ consist of the members of $\mathcal S$ satisfying

$$
Q^{-1} L^{-2k}|C_k(\gamma)|^2
\le |\zeta'(\rho)|^{-2k}
\le Q L^{-2k}|C_k(\gamma)|^2.
\tag{4}
$$

Then

$$
\sum_{\rho\in\mathcal S_*}
|\zeta(2\rho)|^{2v}|\zeta'(\rho)|^{-2k}
\asymp_{k,v} T L^{(1-k)^2}.
\tag{5}
$$

Here $C_0=1$, so the extra test is automatic at $k=0$. For $k\ne0$ the upper bound in this theorem uses (4). No upper bound for the unrestricted moment is claimed.

Theorem 7 in §8 gives a uniform growth estimate around the selected zeros. Theorem 8 in §9 retains the same lower bound when we impose further tests at all scales. For instance the number of nontrivial zeros within ordinate distance $R/L$ of **each** selected center, counted with multiplicity, is

$$
 R/\pi+O_k(\log(2+R))\qquad(1\le R\le L).
$$

Either endpoint convention is allowed. Equation (61) gives the corresponding result for asymmetric intervals, with the varying density retained up to $R=TL/100$. Equation (62) bounds the horizontal displacement of nearby zeros.

**Two-sided order using only zero locations.** Theorem 9 in §10 gives another way of obtaining the order in (5). Keep simplicity, the critical line and the complex separation of the center in (1). Replace all other tests, including (4), by the two bounds in (71) for the discrepancy of zero counts and the horizontal displacement of zeros in ordinate distance at most $L$. Both bounds allow an error $C(2+R)^\theta$ on the scaled distance $R$ for any fixed $0<\theta<1$. For $C$ sufficiently large and $d$ sufficiently small depending on $k,\theta$, the whole resulting family gives two-sided order $TL^{(1-k)^2}$, for every fixed real $v$. All these conclusions are unconditional.

### 1.1. The quotient and its interpretation

For $v=k>0$ the summand is $|\zeta(2\rho)/\zeta'(\rho)|^{2k}$. Using Theorem 1 at height $T/3$ gives

$$
\sum_{\substack{0<\gamma<T,\ \rho=1/2+i\gamma\\
                 \zeta(\rho)=0,\ \zeta'(\rho)\ne0}}
\left|\frac{\zeta(2\rho)}{\zeta'(\rho)}\right|^{2k}
\gg_k T(\log T)^{(k-1)^2}.
\tag{6}
$$

Indeed $(T/3,2T/3)$ is inside the summation range and $\log(T/3)\sim\log T$. If all nontrivial zeros are simple we may extend this quotient sum to all nontrivial zeros in the range by positivity, without assuming the Riemann hypothesis (RH). At a multiple zero the ordinary quotient has a zero denominator. There is also an unconditional residue bound for $k>0$. Summing over **distinct** nontrivial zeros, we have

$$
\sum_{\substack{\zeta(\rho)=0\\0<\Im\rho<T}}
\left|\operatorname*{Res}_{s=\rho}\frac{\zeta(2s)}{\zeta(s)}\right|^{2k}
\gg_k T(\log T)^{(k-1)^2}.
$$

In fact $\zeta(2s)$ is holomorphic at each such zero, and at a simple zero the local Taylor expansion identifies the residue with the quotient in (6). All further terms are nonnegative. This distinction is also discussed in [Pearce-Crump, Remark 2](https://arxiv.org/abs/2606.12376v2).

The statement of Ng's Problem 2 in [Hamieh, Kadiri, Martin and Ng, item 5](https://arxiv.org/abs/2407.03530v1) prints $(k+1)^2$ for the quotient to the power $2k$. That display has $0<\gamma<T$ and does not separately specify the range of $k$ or a simplicity assumption. The comparison with the derivative moment that follows it mentions $k>0$. [Pearce-Crump](https://arxiv.org/abs/2606.12376v2) identifies the misprint immediately after (1.1) and uses $(k-1)^2$ for $k\ge1$. Equation (6) gives the **corrected exponent** for all fixed real $k\ge1$ and extends the bound to $0<k<1$. For the ordinary quotient over all nontrivial zeros the simplicity qualification above applies. In particular at $k=1$ the power of the logarithm is zero. Problem 1 asks for the specific lower coefficient $1/(4\pi)$ up to $o(1)$ at this value of $k$. Our bound leaves the coefficient unspecified.

For comparison, [Ng, Conjecture 1.11, (1.43)](https://arxiv.org/abs/2505.11295v1) has exponent $(s/2-1)^2$ for the absolute quotient to the power $s$ in the range $0\le s<3$. Thus $s=2k$ gives the same power in the overlap. We draw no conclusion about a full asymptotic, in particular no extrapolation of that conjecture to $k\ge3/2$.

Under RH and simplicity, [Sinha, Theorem 4.4, (4.10)](https://doi.org/10.32469/10355/109524) and [Pearce-Crump, Theorem 3](https://arxiv.org/abs/2606.12376v2) give the lower coefficient in Problem 1 for $0<\gamma\le T$. Under the same two assumptions Pearce-Crump's Theorem 6 gives the corrected exponent for each fixed rational $k\ge1$, and Corollary 7 gives $(k-1)^2-\varepsilon$ for each fixed real $k\ge1$ and $\varepsilon>0$. For the derivative alone, [Gao and Zhao, Theorem 1.1](https://arxiv.org/abs/2208.06922v1) use $J_r(T)=\sum_{0<\Im\rho\le T}|\zeta'(\rho)|^{2r}$ and obtain the lower bound with exponent $(r+1)^2$ for $r<0$ under RH and simplicity. Here the corresponding index is $r=-k$.

For positive derivative powers, [Gao, Theorem 1.1](https://arxiv.org/abs/2106.03057v1) gives the lower bound under RH in the normalization by the number of zeros, with exponent $r(r+2)$ for power $2r$, $r\ge0$. In the unnormalized sum here, $k=-r$ gives the exponent $1+r(r+2)$.

A different comparison is [Lamzouri, Theorem 1.1](https://arxiv.org/abs/2610.26841v2), which gives unconditionally a positive lower proportion of zeros up to $T$ separated in ordinate from both neighbors by more than $2\pi c/\log T$ for some $c>0$, with ordinates listed with multiplicities. Such an unweighted count by itself gives no control of mass in the derivative band of (1). None of these comparisons is used as a premise in the proof.

### 1.2. Proof strategy

We use two sampling densities. The first permits evaluation of a mollified moment with independent complex shifts on $\zeta$ and on its mollifier (§§2–3). In §4 the shifts allow us to separate the two expected logarithms in a stationary limit. An argument variation taken on the left of the critical line gives a positive contribution from simple zeros and a nonpositive one from each multiple zero. A strict second moment inequality forces a simple zero with positive probability.

The second density is proportional to $|C_k|^2$. It assigns positive probability to the same event and allows separate estimates for the two factors of the mollified function (§§5–6). On a set of positive sampling probability the derivative at a nearby zero has inverse power comparable to $L^{-2k}|C_k|^2$. Passing from heights to zeros in §7 supplies a factor $L$. Together with the mass $L^{k^2}$ of the density before normalization this gives

$$
L\cdot L^{k^2}\cdot L^{-2k}=L^{(1-k)^2}.
$$

For $k=0$ the two densities reduce to the original smooth measure. We give the corresponding argument without any limiting passage in $k$.

The use of a linear combination of zeta and its derivative with a truncated Möbius series comes from Levinson’s method. See [Bui, §2.1, (2) and the first mollifier there](https://arxiv.org/abs/1410.2433v1). For the division of primes into blocks and approximation by short polynomials, compare [Heap, Radziwiłł and Soundararajan, (1)](https://arxiv.org/abs/1901.08423v1) and [Heap and Soundararajan, §2](https://arxiv.org/abs/2007.13154v1). Here we truncate powers of the Euler factors themselves, use the squared modulus of the resulting polynomial as a sampling density, and compare the three neighboring exponents in (36). The two-variable limiting field in §4 permits a separate analysis of the logarithms under the change of measure.

## 2. A short twisted second moment

Fix a nonnegative $W\in C_c^\infty((0,\infty))$ with integral one in this section. Starting in §3 we fix it with support in $(1,2)$, except when explicitly invoking Lemma 3 with a different weight. Write

$$
E_T U=\frac1T\int_{\mathbb R}U(t)W(t/T)\,dt,\qquad
Z_t(z)=\zeta(1/2+it+z/L).
$$

For a function of complex variables a star conjugates the arguments and the value, so $Z_t^*(y)=\zeta(1/2-it+y/L)$. The variables $z,y$ are independent. Uniformity in shifts will always mean uniformity on fixed compact sets of the scaled variables such as $z,y$. Implicit constants may depend on the compact sets, $W$, the fixed exponents and fixed auxiliary functions. Dependence on parameters still to be chosen will be specified where needed.

### 2.1. Analytic preliminaries

We record derivations of the zeta and gamma estimates used below. Write

$$
G(s)=\pi^{-s/2}\Gamma(s/2),\qquad
\Lambda(s)=G(s)\zeta(s),\qquad \chi(s)=G(1-s)/G(s).
$$

To see the continuation and symmetry, put $\vartheta(x)=\sum_{n\in\mathbb Z}e^{-\pi n^2 x}$ for $x>0$. Periodize $e^{-\pi x u^2}$ with period one. Its Fourier coefficient at $n$ is $x^{-1/2}e^{-\pi n^2/x}$ by the Gaussian integral (differentiate the Fourier integral in the frequency and integrate by parts). The translates and their first two derivatives converge absolutely and uniformly on $[0,1]$, so evaluation of the Fourier series at zero gives $\vartheta(x)=x^{-1/2}\vartheta(1/x)$. Termwise integration of $(\vartheta(x)-1)x^{s/2}/(2x)$ for $\Re s>1$ is justified by the convergent series at $\Re s$. Splitting at 1 and changing $x$ to $1/x$ on the lower interval gives

$$
\Lambda(s)=\frac1{s-1}-\frac1s+
\frac12\int_1^\infty(\vartheta(x)-1)
\big(x^{s/2}+x^{(1-s)/2}\big)\frac{dx}{x}.
\tag{7}
$$

The integral is entire by exponential decay, locally uniformly with all derivatives. Thus $\Lambda(s)=\Lambda(1-s)$ with just the displayed simple poles. In particular $\zeta(s)=\chi(s)\zeta(1-s)$, and $\zeta(1+x)=x^{-1}+\gamma_E+O(|x|)$ near zero, where $\gamma_E$ denotes the constant Laurent coefficient. Here $G(1)=1$ by the Gaussian integral. Conjugation symmetry follows from the Dirichlet series and continuation.

For later truncations, if $N$ is a positive integer and $\sigma_0=\Re s>0$, $s\ne1$, then

$$
\begin{aligned}
\zeta(s)={}&\sum_{n\le N}n^{-s}+\frac{N^{1-s}}{s-1}
-\frac12 N^{-s}+\frac{s}{12}N^{-1-s}\\
&-\frac{s(s+1)}2\int_N^\infty B_2(\{u\})u^{-s-2}\,du,\qquad
B_2(x)=x^2-x+1/6.
\end{aligned}
\tag{8}
$$

Indeed for $g(u)=u^{-s}$ integrate $(\{u\}-1/2)g'(u)$ on each unit interval. The result is the half sum of the endpoint values minus the integral of $g$. Integrate once more using $B_2'/2=x-1/2$ and $B_2(0)=B_2(1)=1/6$, sum initially for $\sigma_0>1$ and continue. The last integral including its multiplier is $O(|s(s+1)|N^{-1-\sigma_0}/(1+\sigma_0))$.

We need the phase as well as the growth of the gamma factors. On every closed subsector of $|\arg z|<\pi$, as $|z|\to\infty$,

$$
\psi(z)=\Gamma'(z)/\Gamma(z)=\log z+O(|z|^{-1}),\qquad
(\psi-\log)^{(j)}(z)=O_j(|z|^{-1-j})
\tag{9}
$$

with the principal logarithm. Here are details. For $\Re z>0$ the integrals of $u^{z-1}(1-u/N)^N$ on $[0,N]$ tend locally uniformly to $\Gamma(z)$, by comparison with $u^{\Re z-1}e^{-u}$. Integration by parts after scaling gives $N!N^z/\prod_{n=0}^N(z+n)$. These nonvanishing functions have a nonzero limit at $z=1$, hence the limit is nonvanishing throughout the half-plane by the argument principle on a small circle around any putative zero. The recurrence extends the limit locally uniformly away from the nonpositive integers, where $\Gamma$ has simple poles. Indeed the ratio of successive arguments $z+1,z$ in the approximants is $Nz/(N+1+z)$. The reciprocal gamma function is entire. Logarithmic differentiation therefore gives the limit of

$$
\log N-\sum_{n=0}^N(z+n)^{-1}.
$$

The sum differs from $\int_0^N(z+u)^{-1}du$ by at most $|z+N|^{-1}+\int_0^N|z+u|^{-2}du$. In the sector $|z+u|\gg |z|+u$. This proves (9), using Cauchy's formula on a slightly larger sector for the derivatives.

On bounded real strips at large $|t|$, integrating $-\Im\psi(\sigma_0+it)$ in $t$ gives

$$
\log|\Gamma(\sigma_0+it)|=-\pi |t|/2+O(\log(2+|t|)).
$$

It follows from (8) with $N=\lfloor(2+|t|)^2\rfloor$ for $\sigma_0\ge1/4$, and reflection for $\sigma_0\le1/4$, that $\zeta$ has at most polynomial growth on fixed strips away from its pole. Also (9) gives

$$
\begin{aligned}
\frac{G'}G(\sigma_0\pm it)
 &=\frac12\log(t/2\pi)\pm\frac{i\pi}{4}+O(1/t),\\
\frac{\chi'}{\chi}(\sigma_0+it)&=-\log(t/2\pi)+O(1/t)
\end{aligned}
\tag{10}
$$

for positive large $t$, with $j$-th $t$-derivatives of the errors $O_j(t^{-1-j})$. Bounded complex changes in $\sigma_0$ are allowed by (9).

### 2.2. Statement of the mean value estimate

Put $\alpha=z/L$, $\beta=y/L$, $\Delta=\alpha+\beta$, and let $g=(h,l)$, $h_0=h/g$, $l_0=l/g$ for positive integers $h,l$. Set $J_T(a)=E_T[(t/2\pi)^{-a/L}]$.

**Lemma 3.** Fix $0\le\lambda<1/2$. For $h,l\le T^\lambda$ we have

$$
\begin{aligned}
E_T[(h/l)^{-it}Z_t(z)Z_t^*(y)]
={}&\frac{g}{\sqrt{hl}}\big[
 l_0^{-\alpha}h_0^{-\beta}\zeta(1+\Delta)\\
&\quad+J_T(z+y)l_0^\beta h_0^\alpha\zeta(1-\Delta)\big]
+\mathcal E_{h,l}.
\end{aligned}
\tag{11}
$$

The bracket is continued across $\Delta=0$. Suppose $|b_h|\ll_\xi h^\xi$, $|c_l|\ll_\xi l^\xi$ for every $\xi>0$, uniformly in the indices and $T$. For every $\varepsilon>0$,

$$
\sum_{h,l\le T^\lambda}\frac{|b_h c_l|}{\sqrt{hl}}\,
\sup_{z,y}|\mathcal E_{h,l}|
\ll_\varepsilon T^{-(1-2\lambda)/4+\varepsilon},
\tag{12}
$$

where the supremum is on any fixed compact set. The same estimate holds for each fixed shift derivative of the error.

### 2.3. The two series

Write $s_+=1/2+it$, $s_-=1/2-it$. For an integral on the upward line $\Re u=a$ we use $\int_{(a)}$ with measure $du/(2\pi i)$ understood. Start with

$$
\int_{(2)}
\frac{e^{u^2}}u
\frac{\Lambda(s_++\alpha+u)\Lambda(s_-+\beta+u)}
     {G(s_++\alpha)G(s_-+\beta)}.
$$

Shift to $-2$. For each $t$ the horizontal integrals tend to zero by the Gaussian and (7), which is bounded in a fixed strip away from its two poles. The residue at zero is the desired product of zeta functions. The four other possible poles have imaginary parts $\pm t+O(1/L)$ and are distinct for large $T$. The other completed factor is bounded there by (7), the reciprocal denominator costs at most $e^{O(T)}$ and the Gaussian gives $e^{-t^2+O(T)}$. Their total is $O(e^{-c_0 T^2})$ for some $c_0>0$.

Define

$$
\begin{aligned}
R_{\alpha,\beta}(u,t)&=
\frac{G(s_++\alpha+u)G(s_-+\beta+u)}
     {G(s_++\alpha)G(s_-+\beta)},\\
V_{\alpha,\beta}(x,t)&=\int_{(2)}\frac{e^{u^2}}u R_{\alpha,\beta}(u,t)x^{-u},\\
X(t)&=\frac{G(s_+-\beta)G(s_--\alpha)}
             {G(s_++\alpha)G(s_-+\beta)},\\
\mathcal D_{\alpha,\beta}(t)&=
\sum_{m,n\ge1}\frac{(m/n)^{-it}}{m^{1/2+\alpha}n^{1/2+\beta}}\,
V_{\alpha,\beta}(mn,t).
\end{aligned}
$$

Under $u\mapsto-u$ the left integral is the negative of the reflected integral on 2, by (7) and the factor $1/u$. Ordering the reflected arguments by positive height first and solving for the residue at zero gives

$$
Z_t(z)Z_t^*(y)=
\mathcal D_{\alpha,\beta}(t)+X(t)\mathcal D_{-\beta,-\alpha}(t)
+O(e^{-c_0 T^2}).
\tag{13}
$$

Both expansions on 2 are absolutely integrable term by term, since both zeta series there converge absolutely and the gamma ratios have at most polynomial growth in the integration height for each $t$.

We give bounds uniform for $t$ on the support of the weight and on $[T,2T]$. For the former, $c_W T\le t\le C_W T$ with $0<c_W<C_W$ fixed. The constant $c_0$ in (13) may depend on this support. On any fixed strip $-1/4\le\Re u\le A$ and for $|\Im u|\le T^{1/4}$, integration of $G'/G$ along the two increments $u$ gives

$$
R_{\alpha,\beta}(u,t)=(t/2\pi)^u\exp E(u,t),\qquad
\partial_t^j E(u,t)\ll_{j,A} (|u|+|u|^2)T^{-1-j}.
\tag{14}
$$

In fact the two initial logarithmic derivatives in (10) sum to $\log(t/2\pi)+O(1/T)$, with opposite imaginary constants. At distance at most $|u|$ along the increments the change in their sum, after $j$ differentiations, is $O_j(|u|T^{-1-j})$ by (9), as all intermediate heights have magnitude $\asymp T$. The same reasoning with both increments $-\Delta$ gives $X(t)=(t/2\pi)^{-\Delta}(1+O(T^{-1}))$, with derivatives of order $j$ of the relative error $O_j(T^{-1-j})$. In particular $\partial_t^j X\ll_j T^{-j}$.

For $v=\Im u$ outside the indicated range the exponential part of $|R|$ is bounded, since $|t+v|+|v-t|\ge2t$ and the shifts add only bounded errors. All numerator arguments have real parts bounded away from zero. Thus the ratio and each fixed $t$-derivative are bounded by a power of $T+|v|+2$, by the gamma magnitude estimate and (9) or boundedness on compacta. This applies also to the reflected ratio. The factor $e^{-v^2}$ absorbs these powers, giving arbitrary power savings on these tails before the factor $x^{-\Re u}$.

Differentiation under the integral is now justified by integrable majorants locally in $t$. For $x\ge T$ move the weight line to any fixed $A>0$, and for $1\le x<T$ move it to $-1/4$, crossing only a residue 1. Horizontal integrals vanish by the same estimates. On each line (14) gives $|\partial_t^j R|\ll T^{\Re u-j}(1+|u|)^{O_j(1)}$ on the central range by the product rule. Thus in both series

$$
\partial_t^j V_{\alpha,\beta}(x,t)\ll_{A,j}
T^{-j}(1+x/T)^{-A}\qquad (x\ge1).
\tag{15}
$$

### 2.4. Diagonal and error

Choose $0<\kappa<1-2\lambda$. Terms with $mn>T^{1+\kappa}$ in (13) cost $O_B(T^{-B})$ for any fixed $B$, even after summing the twists with the weights in (12). Indeed, grouping by $a=mn$, there are at most $a$ pairs, the powers $m^{-1/2-\alpha}n^{-1/2-\beta}$ have modulus at most 1, and $\sum_{a>T^{1+\kappa}} a(T/a)^A\ll_A T^{2(1+\kappa)-\kappa A}$ for $A>2$. The twist weights cost at most a fixed power of $T$.

In either series the frequency after twisting is $-\log(hm/(ln))$. For $hm\ne ln$ with ratio in $[1/2,2]$, both integers are $\ll\sqrt{hlmn}$, so

$$
T|\log(hm/(ln))|\gg T^{(1-2\lambda-\kappa)/2}.
$$

Outside this ratio range the logarithm has modulus at least $\log 2$. Repeated integration by parts in $t/T$ gives an arbitrary negative power of $T$ by (15) and the bounds for $X$. The number of terms and the sum of absolute coefficient weights are bounded by fixed powers of $T$. We may therefore discard all off-diagonal terms and restore the diagonal tails with errors $O_B(T^{-B})$ in (12).

On $hm=ln$ we have $m=l_0 a,\ n=h_0 a$. Sum over $a$ on the original line 2 by absolute convergence. After removing $g/\sqrt{hl}$, the direct integral at fixed $t$ is

$$
\int_{(2)}\frac{e^{u^2}}u R_{\alpha,\beta}(u,t)
 l_0^{-\alpha-u}h_0^{-\beta-u}\zeta(1+\Delta+2u).
\tag{16}
$$

The other is (16) with $(\alpha,\beta)$ replaced by $(-\beta,-\alpha)$ and multiplied by $X(t)$. First take $|z+y|\ge a_0$ for a fixed $a_0>0$. Move both lines to $-1/4$. At the poles $u=-\Delta/2$ and $u=\Delta/2$ the powers in both are $l_0^{(\beta-\alpha)/2}h_0^{(\alpha-\beta)/2}$. The gamma arguments in both numerators are

$$
s_++(\alpha-\beta)/2,\qquad s_-+(\beta-\alpha)/2,
$$

and $X$ supplies the common denominator. The Gaussian values agree and both zeta residues in $u$ are $1/2$. The factors $1/u$ therefore give exact cancellation. The two residues at zero give the bracket in (11) with $X$ in place of $J_T$ before averaging. The new integrals, with the common prefactor restored, are bounded by

$$
\ll \frac{g}{\sqrt{hl}}\left(\frac{h_0l_0}{T}\right)^{1/4}.
$$

Indeed the zeta factors on the new lines are on $\Re s=1/2+O(1/L)$ and bounded by a polynomial in $1+|\Im u|$. Use (14) and the Gaussian tail bound, observing that powers such as $h_0^{O(1/L)}$ are bounded. These bounds also justify the contour shifts. Replacing $X$ by $(t/2\pi)^{-\Delta}$ in the residue costs $\ll_{a_0}(g/\sqrt{hl})L/T$ by the Laurent expansion.

At $y=-z$ the singular parts in (11) cancel since $J_T(0)=1$. In fact the bracket there is

$$
(h_0/l_0)^\alpha
\left(2\gamma_E+E_T[\log(t/2\pi)]-\log(h_0l_0)\right),
$$

by taking $\beta=-\alpha+\Delta$ and expanding in $\Delta$. The expectation on the left of (11) is holomorphic on every fixed shift polydisk for large $T$, since the zeta poles are far away. For each $h,l$ apply the maximum principle in $y+z$ with $z$ fixed on the disk of radius $a_0$, using the preceding individual bounds on its boundary on an enlarged compact set. This also works for the arbitrarily small errors, which were uniform per pair. Finally with $Y=T^\lambda$,

$$
\sum_{h,l\le Y}\frac{(h,l)}{hl}
\le\sum_{g\le Y}\frac{(1+\log(Y/g))^2}{g}
\ll (1+\log Y)^3.
$$

Grouping by the gcd proves the inequality. The line cost contains at most $T^{-(1-2\lambda)/4}$ beyond this sum. Taking the coefficient exponent $\xi$ sufficiently small and absorbing the logarithms proves (12). Cauchy's formula on larger compact sets gives the derivative assertion. This proves Lemma 3.

### 2.5. Ordinary polynomial means

For $B(t)=\sum_n b(n)n^{-it}$ of finite support write $\|B\|^2=\sum_n|b(n)|^2$. This convention includes any $n^{-1/2}$ in $b(n)$. If $B,D$ have length at most $T^{1-\delta}$ for fixed $\delta>0$ and total absolute coefficients bounded by a fixed power of $T$, then for any fixed $\Phi\in C_c^\infty(\mathbb R)$,

$$
\frac1T\int B(t)\overline{D(t)}\Phi(t/T)\,dt
=\left(\int\Phi\right)\sum_n b(n)\overline{d(n)}+O_A(T^{-A})
\tag{17}
$$

for every $A>0$, where $d(n)$ are the coefficients of $D$. Unequal frequencies have $T|\log(m/n)|\gg T^\delta$, and each integration by parts gains the reciprocal of this quantity. The error is uniform under real translations of either polynomial, which only rotate coefficients. We apply the length condition after forming the products on each side.

For coefficient computations we may replace $p^{-it}$ by independent variables $X_p$ uniform on the unit circle and extend multiplicatively. The expectation of $X_m\overline{X_n}$ is $\mathbf1_{m=n}$ by unique prime exponents. Thus this model evaluates the diagonal in (17). Its use for infinite coefficient sums below is by square summability or by absolutely convergent expansions on finite sets of primes.

## 3. The mollified moments under a change of measure

For real $r$ let $d_r$ be multiplicative with $d_r(1)=1$ and

$$
\sum_{j\ge0} d_r(p^j)u^j=(1-u)^{-r}\qquad (|u|<1),
$$

using the analytic logarithm zero at $u=0$. Thus $d_{-1}=\mu$ is the Möbius function. For $j\ge1$ the coefficient is $r(r+1)\cdots(r+j-1)/j!$. Its modulus is at most $d_N(p^j)$ for an integer $N>|r|$, a polynomial in $j$ of degree $N-1$. Products of a fixed number of these series obey the same majorization with $N$ enlarged. For every $\xi>0$ we have $d_N(n)\ll_{\xi,N}n^\xi$. Indeed $d_N(p^j)\le N^j$ by counting ordered distributions of $j$ labeled objects among $N$ boxes as an upper bound. For large $p$ this is at most $p^{\xi j}$, and for each of the finitely many smaller primes polynomial growth gives a bounded ratio to $p^{\xi j}$. The same bounds apply if terms are deleted before convolution, by positivity of the majorants.

Choose real $f,F\in C_c^\infty(\mathbb R)$ with $f(0)=F(0)=1$, $\operatorname{supp}f\subset(-\infty,9/20)$ and $F=0$ on $[1,\infty)$. For $0<b<1/100$ put

$$
\begin{aligned}
f_w(x)&=e^{-wx}f(x),&
M_t(w)&=\sum_{n\ge1}\mu(n)n^{-1/2-it}f_w(\log n/L),\\
K_t(z,w)&=Z_t(z)M_t(w),&
A(t)&=\sum_{n\ge1}d_{-k}(n)n^{-1/2-it}F(\log n/(bL)),\\
E_\nu U&=\frac{E_T[|A|^2U]}{E_T|A|^2}.
\end{aligned}
\tag{18}
$$

The lengths of $M_t$ and $A$ are at most $T^{9/20}$ and $T^b$. Each has constant term 1, so neither vanishes identically as a function of height. In particular the denominator is positive. For $k=0$, $A=1$.

**Proposition 4.** For each fixed $F$, first letting $T\to\infty$ at fixed $b$, then $b\downarrow0$, one has

$$
\begin{aligned}
E_\nu K_t(z,w)&\longrightarrow 1,\\
E_\nu[K_t(z,w)K_t^*(y,v)]&\longrightarrow
1+\mathcal I(z+y)\,\mathcal D(z,w,y,v),\\
\mathcal I(\xi)&=\int_0^1 e^{-\xi u}\,du,\\
\mathcal D(z,w,y,v)&=
\int_0^\infty (f_w'+z f_w)(x)(f_v'+y f_v)(x)\,dx .
\end{aligned}
\tag{19}
$$

Here $v$ is an independent complex shift, unrelated to the real weight in (2). Both limits are locally uniform, also with any fixed shift derivatives. For $k=0$ the limit in $T$ alone suffices.

### 3.1. Inversion and normalization

Write $\widehat q(a)=\int_{\mathbb R}q(x)e^{ax}\,dx$. For $q$ smooth of compact support we have $q(x)=\int_{(c)}\widehat q(a)e^{-ax}$ on every fixed vertical line. Repeated integration by parts gives decay faster than any power of $1+|\Im a|$, uniformly for $q=f_w$ as $w$ varies on compact sets. For inversion one can insert $e^{-\epsilon(\Im a)^2}$ and evaluate the Fourier integral. This convolves $e^{cx}q(x)$ with the mass-one Gaussian of variance $2\epsilon$ before multiplication by $e^{-cx}$. Continuity and rapid decay give the formula on taking $\epsilon\downarrow0$. Differentiation in $x$ costs only powers of $a$.

Use variables $r,s$ for $f_w,f_v$ and $a,a'$ for the two copies of $F$, and put

$$
R=r/L,\quad S=s/L,\quad U=a/(bL),\quad V=a'/(bL),\quad
\mathcal Z(x)=\zeta(1+x).
$$

The real parts of the four integration variables are a common fixed $c_1>2+2\max(|z|,|y|)$ throughout the chosen compact set. All powers of $\mathcal Z(x)$ with $\Re x>0$ use the absolutely convergent Euler logarithm

$$
\log\mathcal Z(x)=\sum_p\sum_{j\ge1}\frac{p^{-j(1+x)}}{j}.
$$

This follows by expanding the absolutely convergent product over primes. Products and ratios of powers always use sums and differences of these individual logarithms. The same convention after pole extraction uses the individual principal logarithms of arguments in the right half-plane. Indeed near zero there $\log\mathcal Z(x)=-\log x+O(|x|)$, by taking the analytic log of $x\mathcal Z(x)$ equal to zero at zero and comparing on the positive axis. Taking a new principal logarithm of an entire quotient could change a nonintegral power.

For $k\ne0$ the diagonal norm in (17) for $A$ is the double integral against $\widehat F(a)\widehat F(a')$ of

$$
\begin{aligned}
\sum_{n\ge1}\frac{d_{-k}(n)^2}{n^{1+U+V}}
&=\mathcal Z(U+V)^{k^2}\mathcal B_0(U+V),\\
\mathcal B_0(x)&=\prod_p\left\{(1-p^{-1-x})^{k^2}
\sum_{j\ge0}d_{-k}(p^j)^2p^{-j(1+x)}\right\}.
\end{aligned}
\tag{20}
$$

Indeed the series converges absolutely at the given real parts by the coefficient bound, so we can integrate its terms and recover the cutoffs. In each residual factor the linear term in $p^{-1-x}$ cancels and the higher terms are $O_k(p^{-2+2|\Re x|})$ for $|\Re x|\le1/8$, by polynomial growth of the local coefficients. The product thus converges uniformly there and $\mathcal B_0(0)>0$ since every factor is positive at zero.

On our lines both $|\mathcal Z(x)|$ and $|1/\mathcal Z(x)|$ for $\Re x\gg1/L$ are $O(L)$, by absolute products bounded by $\zeta(1+\Re x)$. Consequently the part of the integral with either height larger in modulus than $L^{1/3}$ is $O_A(L^{-A})$ for every $A>0$, by rapid decay. On the remaining region, for fixed $b$ we have $U+V=O_b(L^{-2/3})$. Divide by $(bL)^{k^2}$ and use the pole expansion. The integrand without transforms is $\mathcal B_0(0)(a+a')^{-k^2}+o_b(1)$ uniformly there since $|a+a'|\ge2c_1$. The power has the representation

$$
(a+a')^{-k^2}
=\frac1{\Gamma(k^2)}\int_0^\infty x^{k^2-1}e^{-(a+a')x}\,dx,
$$

by the defining integral and analytic continuation in the right half-plane. Absolute integrability follows from $k^2>0$, exponential decay in $x$ and the integrable transforms. Inversion in $a,a'$ and (17) therefore yield

$$
E_T|A|^2\sim \mathcal B_0(0)(bL)^{k^2} I_F,\qquad
I_F=\frac1{\Gamma(k^2)}\int_0^\infty F(x)^2 x^{k^2-1}\,dx>0 .
\tag{21}
$$

Positivity uses $F(0)=1$. At $k=0$ we instead use $E_T|A|^2=1$ exactly. In the calculations that follow we then omit both $F$ integrations, every factor involving $U,V$ and the normalization (21), and use $\mathcal B_0(0)=1$.

### 3.2. The second moment before taking limits

Apply Lemma 3 to $M_t(w)A(t)$ and the starred product with $v$. Their coefficients after removal of $n^{-1/2}$ satisfy the uniform subpower bounds by the convolution majorant, and their lengths are at most $T^{9/20+b}<T^{0.46}$. Thus (12) gives a power saving before division by (21), or by 1 for $k=0$. We invert the cutoffs only in the two main terms. The outside factor of the direct term is $\mathcal Z(\alpha+\beta)$. The remaining sum has weight $l_0^{-\alpha}h_0^{-\beta}/[h,l]$ with $[h,l]$ the least common multiple. After inversion the coefficient on the $h$ side is the convolution of $\mu(n)n^{-R}$ with $d_{-k}(n)n^{-U}$, and on the $l$ side one uses $S,V$. The shifts in $f_w,f_v$ are in the transforms.

At exponents $i,j$ of a prime $p$ in $h,l$ the weight is

$$
p^{-\max(i,j)-\beta(i-j)_+-\alpha(j-i)_+},\qquad x_+=\max(x,0).
$$

The pairs $(1,0),(0,1),(1,1)$ give in total $1/p$ times

$$
\begin{aligned}
&p^{-R-S}-p^{-R-\beta}-p^{-S-\alpha}+k^2p^{-U-V}\\
&\qquad + k\big(p^{-R-V}+p^{-S-U}-p^{-U-\beta}-p^{-V-\alpha}\big).
\end{aligned}
\tag{22}
$$

Indeed the two coefficients at exponent one are $-p^{-R}-kp^{-U}$ and $-p^{-S}-kp^{-V}$. Expanding all convolutions in absolute value, terms with $\max(i,j)=a\ge2$ are bounded in sum by $O_k((1+a)^{O_k(1)}p^{-a(1-C/L)})$ for fixed $C$ depending on the shift compact set. Their sum is $O_k(p^{-2+2C/L})$ uniformly in integration heights for large $T$, by a geometric bound with ratio at most $2^{-1+C/L}$ before the polynomial weights. The same estimates apply to the reflection $(\alpha,\beta)\mapsto(-\beta,-\alpha)$. All linear terms in either calculation are absolutely summable at each fixed large $T$, since the real parts of their exponents after $1/p$ are $\gg1/L$. These bounds, with the rapid transforms, justify integrating the extended infinite coefficient sums in either order. Termwise inversion restores exactly the original finite supports.

By (22) the direct sum, excluding its outside factor, is

$$
\frac{\mathcal Z(R+S)}{\mathcal Z(R+\beta)\mathcal Z(S+\alpha)}
\,\mathcal Z(U+V)^{k^2}
\frac{\mathcal Z(R+V)^k\mathcal Z(S+U)^k}
     {\mathcal Z(U+\beta)^k\mathcal Z(V+\alpha)^k}
\,\mathcal B .
\tag{23}
$$

Here $\mathcal B$ is the product of the local sums divided by the indicated local zeta factors. Each residual factor is $1+O_k(p^{-2+2C/L})$ by expansion of the individual powers through degree one. The constants may depend on the shift compact set. Thus the product is uniformly bounded for large $T$, and tends to its value at zero shifts whenever all the arguments tend uniformly to zero, by the summable bound $O(p^{-3/2})$ and continuity at each prime.

To compute that value write $b_i=d_{-k-1}(p^i)$. At zero shifts each convolution has these coefficients. The local sum is

$$
\begin{aligned}
\sum_{i,j\ge0}b_i b_j p^{-\max(i,j)}
&=(1-1/p)\sum_{h\ge0}p^{-h}\left(\sum_{i\le h}b_i\right)^2\\
&=(1-1/p)\sum_{h\ge0}p^{-h}d_{-k}(p^h)^2 .
\end{aligned}
$$

The geometric summation is absolutely convergent, and the second equality uses $(1-u)^{k+1}/(1-u)=(1-u)^k$. The net zeta exponent in (23) is $k^2-1$, so the residual value is exactly $\mathcal B_0(0)$ for both terms.

### 3.3. The kernel

Fix first $|z+y|\ge a_0>0$. Both outside factors are $O_{a_0}(L)$ since, with $\xi=z+y$,

$$
\mathcal Z(\pm \xi/L)=\pm L/\xi+O(1),\qquad
J_T(\xi)=e^{-\xi}(1+O(1/L)).
$$

The latter follows from $\log(t/2\pi)=L+O(1)$ on the support. All internal zeta factors and reciprocals in (23) are $O(L)$ as in §3.1. The region with any inversion height exceeding $L^{1/3}$ in modulus again contributes $O_A(L^{-A})$ for each $A$. On the remaining region every internal argument is $O_b(L^{-2/3})$. The pole replacements in (23) are valid with relative errors $O_{k,b}(L^{-2/3})$ for the powers separately. The residual product has additive error $o_b(1)$ from $\mathcal B_0(0)$ there. In the direct term the three groups of zeta factors become respectively

$$
\begin{aligned}
&L^{-1}\frac{(r+y)(s+z)}{r+s},\qquad
(bL)^{k^2}(a+a')^{-k^2},\\
&\exp\left(k\big[\log(a+by)+\log(a'+bz)
                    -\log(br+a')-\log(bs+a)\big]\right).
\end{aligned}
\tag{24}
$$

The reflected groups use $z,y$ replaced by $-y,-z$, keeping the transforms unchanged. Each argument of a logarithm in (24) has real part bounded below by a common positive constant for $0<b<1/100$ and is at most linear in the absolute heights. The last expression and its reciprocal are therefore bounded by a fixed polynomial in those heights, uniformly in $b$. It tends to 1 pointwise, uniformly in the shifts on compact sets, as $b\downarrow0$. After multiplication by the outside factor and division by the normalizing scale in (21), the other groups have the same polynomial domination. The rapid transforms supply an integrable bound. This proves convergence first for fixed $b$ by the preceding estimates, then as $b\downarrow0$ by dominated convergence. The $F$ integrals cancel $I_F$ at the second step. For $k=0$ only the first group occurs and the preceding residual calculation still applies.

To invert that first group, write $1/(r+s)=\int_0^\infty e^{-(r+s)x}dx$. This separates absolutely integrable transforms even with the factors $r,s$, which act as minus differentiation in $x$. The resulting two integrals, with $D_2=\mathcal D(z,w,y,v)$, are

$$
\begin{aligned}
D_1&=\int_0^\infty(f_w'-y f_w)(f_v'-z f_v)\,dx,\\
D_2&=\int_0^\infty(f_w'+z f_w)(f_v'+y f_v)\,dx.
\end{aligned}
$$

Their difference is $-\xi\int_0^\infty(f_w f_v)'dx=\xi$ since $f_w(0)f_v(0)=1$. Thus $(D_1-e^{-\xi}D_2)/\xi=1+\mathcal I(\xi)D_2$, which proves the second line of (19), including its constant 1. To extend convergence across $\xi=0$, hold $z,w,v$ fixed and use the maximum principle on $|\xi|\le a_0$ on differences of the holomorphic expectations for two large values of $T$ at fixed $b$. The boundary convergence gives a locally uniform limit inside by the uniform Cauchy criterion. Apply the principle again to its difference from (19) as $b\downarrow0$. Cauchy's formula gives the derivative statements.

### 3.4. The first moment

Use (8) at $s=s_++\alpha$, $N=\lfloor T^2\rfloor$. Beyond the finite sum and $N^{1-s}/(s-1)$ the total error is $O(T^{-1})$, since $N^{-\Re s}=O(T^{-1})$ and $T^2N^{-1-\Re s}=O(T^{-1})$. The sum of absolute coefficients of $M_t(w)A(t)\overline{A(t)}$ is $\ll_\varepsilon T^{9/40+b+\varepsilon}$ by the coefficient bound. The resulting error tends to zero. In the integral term, after extracting $N^{-it}$ the amplitude $N^{1/2-\alpha}/(s-1)$ has $j$-th $t$-derivative $O_j(T^{-j})$. Its frequency in the product has modulus at least $\log(N/T^b)\gg L$, so integration by parts yields arbitrary power savings.

In the finite sum the opposite index $l$ from $\overline A$ is at most $T^b$. If the combined index $nh$ on the other side is comparable to $l$ but different, the log frequency has modulus $\gg T^{-b}$. If the ratio is outside $[1/2,2]$ it is bounded away from zero. The coefficient cost of including the long sum is still polynomial in $T$, so only $nh=l$ contributes up to arbitrary power savings. This forces $n\le T^b$, allowing removal of the long cutoff on the diagonal.

For $k\ne0$ invert $f_w,F,F$ in that diagonal. The coefficient at a prime from the long side, before the square root weight, is $p^{-\alpha}-p^{-R}-kp^{-U}$, paired with $-kp^{-V}$. Thus the Euler series is

$$
\mathcal Z(U+V)^{k^2}\,
\frac{\mathcal Z(R+V)^k}{\mathcal Z(\alpha+V)^k}\,\mathcal B_1 .
\tag{25}
$$

At common exponent $j\ge2$ the absolute sum at a prime is $O_k((1+j)^{O_k(1)}p^{-j(1-C/L)})$. The first-degree terms are $1/p$ times $k^2p^{-U-V}+k p^{-R-V}-k p^{-\alpha-V}$. All three additional exponents $U+V,R+V,\alpha+V$ have real part $\gg1/L$ on the chosen contours. This proves absolute convergence for inversion, and removal of the first-degree factors gives a uniformly summable residual error as in (23). At zero shifts the identity $\sum_{m\mid n}\mu(m)=\mathbf1_{n=1}$ cancels the zeta and Möbius factors, leaving $d_{-k}(p^j)$ on each side. Hence $\mathcal B_1$ has limit $\mathcal B_0(0)$. The tails past $L^{1/3}$ are negligible by the internal zeta bounds and rapid decay. On the remaining region the extra ratio in (25) becomes

$$
\exp\big(k[\log(a'+bz)-\log(br+a')]\big)
$$

up to relative error $O_{k,b}(L^{-2/3})$, with the same uniform polynomial domination as in (24). It tends to 1 as $b\downarrow0$. Normalizing by (21) and applying dominated convergence in the stated order leaves $\int_{(c_1)}\widehat f_w(r)=f_w(0)=1$. If $k=0$, the opposite index equals 1, so the diagonal is simply 1. This proves the first line of (19), including local uniformity and thus convergence of derivatives. Proposition 4 follows.

### 3.5. Translation of the density

Let $p_\nu(t)=|A(t)|^2 W(t/T)/(T E_T|A|^2)$ be the Lebesgue density. For fixed $F,b$ and bounded real $h$,

$$
\int_{\mathbb R}|p_\nu(t+h/L)-p_\nu(t)|\,dt
\le 2b|h|+o(1).
\tag{26}
$$

In fact the coefficient multiplier of $A(t+h/L)-A(t)$ has modulus at most $|h|\log n/L\le b|h|$. Its mean square is bounded by $b^2h^2\|A\|^2+O_B(T^{-B})$ for every fixed $B>0$, by (17). Both translated and original squared means equal $\|A\|^2+o(1)$, with $\|A\|\ge1$. Apply Cauchy–Schwarz to the difference of squared moduli at the original weight. The variation of $W$ is bounded pointwise by $O(|h|/(TL))$ times a fixed smooth compactly supported majorant in $t/T$, so (17) bounds the additional normalized integral by $O(|h|/(TL))$. These errors are uniform on each bounded $h$ interval. When $k=0$ there is only the variation of $W$. Since

$$
K_{t+h/L}(z,w)=K_t(z+ih,w+ih),
$$

(26) controls the changes in expectations of all bounded measurable tests of this field, by their suprema times the density error.

## 4. A simple zero near the sampled height

**Lemma 5.** We can fix $f$ as in §3 and constants $H>1$, $0<\eta,p_0<1$ with the following property. For every admissible $F$, for all sufficiently small fixed $b>0$ depending on $F$, and then for all sufficiently large $T$ depending on $F,b$, an event of $\nu$-probability at least $p_0$ is that some real $u$ with $|u|<H$ satisfies

$$
\begin{aligned}
&Z_t(iu)=0,\qquad |Z_t'(iu)M_t(0)|>\eta,\\
&Z_t(z)\ne0\qquad (0<|z-iu|\le\eta).
\end{aligned}
\tag{27}
$$

Here the prime is differentiation in $z$, so the detected zero is simple. The mollifier is evaluated at the sampled height $t$. In particular $H,\eta,p_0$ are available before choosing $F$.

### 4.1. A subsequential law

We will compare two ways of bounding the left derivative of an expected logarithm. The argument variation of a real-symmetric function constrains the derivative if there are no simple zeros on the axis. The moment kernel, evaluated one unit to the left, will give a conflicting bound. To use both facts we must separate the logarithms of the two factors of $K_t$ after taking the limit.

We first work with any fixed $f$ as in §3. Consider a sequence of choices $F_j,b_j,T_j$ with $T_j\to\infty$ such that the two expectations in (19) converge locally uniformly to the indicated limits and the left side of (26) tends to zero on each bounded $h$ interval. We explain in §4.6 how failure of the lemma would give such a sequence. In this section expectations denoted by $\mathbb E$ refer to a common probability space for a subsequence and its limit.

The pole of $Z_t$ has imaginary part $-tL$ in the $z$ variable. On each fixed polydisk about the origin the fields are holomorphic for all sufficiently large indices uniformly in the sampled height. On the closed polydisk of radius $R$ the supremum of $|K_t|^2$ is bounded by a fixed constant times the integral of $|K_t|^2$ over the polydisk of radius $R+1$, by the disk submean inequality in each variable. Integrating in $t$ and using (19) with $y=\bar z,v=\bar w$ gives a uniform bound for the expected squared supremum. The same holds for derivatives by Cauchy's formula.

For precision about extracting the limit, use the countable product of the spaces of holomorphic functions on the open polydisks of integer radii with local uniform convergence. Record each restriction, using the zero function whenever the radius is too large to guarantee holomorphy for all $T_j\le t\le2T_j$, and record also $t/T_j\in[1,2]$. The resulting space is complete and separable. Indeed on each disk one may sum the sup distances truncated at 1 over a compact exhaustion with weights $2^{-n}$. Uniform limits on compacta are holomorphic, and Taylor polynomials with rational real and imaginary coefficients form a countable dense set. A weighted sum of the bounded coordinate metrics gives the product topology and completeness, and finite-coordinate approximations give separability. Specifically, record a restriction only for radii at most $T_j\log T_j/2$, and use the zero function on larger disks.

The laws are tight. For each coordinate and each member of its compact exhaustion the squared supremum has bounded expectation along the sequence, including any finitely many earlier indices by compactness in the height parameter. For any prescribed total exceptional probability, distribute it in a positive summable series among all these constraints. Markov's inequality gives simultaneous fixed bounds off that exceptional set. The closed set of functions satisfying the bounds is compact by Cauchy equicontinuity on smaller compacta and diagonal extraction, first on each disk and then in the product.

Here is a coupling argument to specify the convergence we use. At depth $n$ cover the space by a countable ordered list of open balls of radii $2^{-n-2}$, make them disjoint by removing earlier balls, and refine by the preceding partitions. Each cell has diameter at most $2^{-n}$. Each compact set is contained in a finite union of cells at that depth, by using a finite initial subcover at every depth up to $n$. Take a subsequence on which all cell masses converge. At each depth the limiting masses sum to one and each parent mass is the sum over its children. Indeed tightness and finite coverage bound all the discarded tails by an arbitrarily small common error.

For each law, and also for these limiting masses, subdivide $[0,1)$ recursively into intervals of the cell masses, ordering the children of each cell in a fixed list. Use the same uniform point for every subdivision. Apart from countably many endpoints the path for the subsequence eventually agrees with the limiting path at every fixed depth, since the endpoints of any fixed cell converge by finite addition along the path. Pick representatives in the successive nonempty cells. They are Cauchy by nesting and give a sample by completeness. For each original law the constructed sample has that law, since integrals of bounded Lipschitz functions differ from the finite-depth representative sums by at most the Lipschitz constant times $2^{-n}$ for both distributions. Such functions determine the law by approximating closed-set indicators with functions of the distance. The coupled samples converge almost surely, since agreement to depth $n$ places the two limits in the closure of a common cell.

Restrictions to each fixed pair of disks are compatible eventually, hence compatible in the limit almost surely. Thus we have an entire random function $K(z,w)$ and almost sure local uniform convergence to it, also of derivatives. The recorded heights retain their original joint laws with the restrictions, so statements at each finite index can still be applied on this probability space.

### 4.2. Stationarity and logarithms

For each real $h$ the field $K(z+ih,w+ih)$ has the same law as $K(z,w)$. Indeed use (26) on bounded continuous tests of finitely many restrictions, evaluating the translated functions on a sufficiently large fixed disk. The coupled convergence passes these tests to the limit by bounded convergence. Such tests determine the product law. This gives stationarity under **joint** imaginary translation.

Set

$$
J(z,w)=(1+\partial_z)K(z,w),\qquad H_0(z)=J(z,z).
$$

Fixed evaluations of $K,J$ have mean 1. The corresponding first moments converge by (19) and Cauchy's formula, and uniformly bounded second moments give uniform integrability of first powers. For second moments Fatou gives an upper bound by the limiting formula. In particular define

$$
\begin{aligned}
B_K(z,w,u,x)&=e^{-zu-wx}\big[f'(x)+(z-w)f(x)\big],\\
B_J(z,w,u,x)&=e^{-zu-wx}
\big[(1-u)(f'(x)+(z-w)f(x))+f(x)\big].
\end{aligned}
$$

For either $P=K$ or $P=J$ we have

$$
\mathbb E|P(z,w)-1|^2
\le \int_0^1\int_0^\infty |B_P(z,w,u,x)|^2\,dx\,du .
\tag{28}
$$

For $J$ apply $(1+\partial_z)(1+\partial_y)$ to the kernel in (19) before setting $y=\bar z$, $v=\bar w$. In particular $w$ stays fixed when differentiating in $z$. The local expected squared supremum bounds also pass by Fatou.

For fixed offsets $c_1,c_2\in\mathbb C$ consider $Q(z)=P(z+c_1,z+c_2)$. Its law is invariant under imaginary translations. As the real number $a\to+\infty$, $Q(a)\to1$ in mean square. In (28) the bracket is independent of $a$ and the squared exponential contributes $e^{-2a(u+x)}$ in addition to the bounded offset factors on the compact domain of support. Dominated convergence applies, since $u+x=0$ only at one corner.

We claim that $m_Q(a)=\mathbb E\log|Q(a)|$ is finite, nonnegative, nonincreasing and convex. For $\epsilon>0$ the function $\tfrac12\log(|Q|^2+\epsilon)$ is subharmonic, as seen by taking its Laplacian. Its expectation is continuous by the local supremum bound and the constant lower bound. It satisfies the submean inequality by integration and depends only on the real part by stationarity. Such a function is convex in the real variable. Indeed convolution with a smooth nonnegative radial approximate identity preserves the disk inequalities, so the smooth convolutions have nonnegative Laplacian by Taylor expansion of circle means. This is just their second derivative in the real coordinate. Passing to the limit gives convexity.

For fixed $\epsilon$ the regularized logarithm is Lipschitz as a function of the complex value, so its expectation tends to $\tfrac12\log(1+\epsilon)$ at $+\infty$. Convexity forces it to be nonincreasing and at least that limit. Let $\epsilon\downarrow0$ using monotone convergence after subtraction from the integrable upper bound at $\epsilon=1$. This proves the claim, including finiteness since the expectations are bounded below by zero. Varying the offsets gives, at each fixed pair $(z,w)$,

$$
\begin{aligned}
0\le\mathbb E\log|P(z,w)|
&\le\tfrac12\log\mathbb E|P(z,w)|^2,\\
\mathbb E\big|\log|P(z,w)|\big|&\le2\mathbb E\log^+|P(z,w)|.
\end{aligned}
\tag{29}
$$

The upper bounds are locally bounded by (28). In particular every fixed evaluation of $K,J$ is nonzero almost surely. This assertion leaves open zeros at random points.

### 4.3. Separating the two factors

The identity $K_t(z,w)K_t(0,0)=K_t(z,0)K_t(0,w)$ passes to the limit as an identity of entire functions. By (29) we may now divide by $K(0,0)$ almost surely. Differentiation in the first variable shows that $J$ has the same second factor. Thus with

$$
A_0(z)=\mathbb E\log|K(z,0)|,\quad
D_0(w)=\mathbb E\log|K(0,w)|,\quad C=A_0(0)
$$

we have $\mathbb E\log|K(z,w)|=A_0(z)+D_0(w)-C$. Stationarity gives

$$
A_0(z+ih)-A_0(z)=D_0(w)-D_0(w+ih)=q(h).
$$

The common difference is independent of $z,w$ and additive in $h$. At $z=ih,w=0$ the integral in (28) is $O(1+h^2)$, so (29) gives $|q(h)|=|A_0(ih)-C|\ll\log(2+|h|)$. Applying this bound to $nh$ and dividing by $n\to\infty$ gives $q(h)=0$. In particular the expected logarithms of the two factors are separately invariant under imaginary translation. The identity for $J$ and the invariance of $D_0$ give the same invariance for $\mathbb E\log|J(z,0)|$.

Write $a(x)=\mathbb E\log|J(x,0)|$ and $d_0(x)=D_0(x)$ for real $x$. Both are convex. Indeed the expected logarithms on the corresponding complex slices satisfy the submean inequality by (29) and Fubini. They are upper semicontinuous by reverse Fatou with the integrable local supremum of the positive part. The radial smoothings used above converge at each point also in this case, since the submean inequality bounds them below by the value there and upper semicontinuity bounds their limsup above by that value. Imaginary invariance now yields convexity. For $x>0$ the factor in (28) for $K(0,x)$ is $e^{-xv}(f'(v)-xf(v))$ in the integration variable $v$. Hence $0\le d_0(x)\ll\log(2+x)$ by (29). No secant slope of $d_0$ can be positive, by convexity and this growth bound. We have proved

$$
m_{H_0}(x)=a(x)+d_0(x)-C,\qquad d'_{0,-}(0)\le0 ,
\tag{30}
$$

where a subscript $-$ denotes a left derivative. All the convex functions here are finite on the whole real line and have finite one-sided derivatives at every point.

### 4.4. A signed argument variation

Consider

$$
\begin{aligned}
Y(z)&=e^{z/2}K(z,0)/K(0,0),\\
B(z)&=Y'(z)+Y(z)/2=e^{z/2}J(z,0)/K(0,0).
\end{aligned}
$$

Almost surely $Y(0)=1$ and $Y(z)=\overline{Y(-\bar z)}$. To check the symmetry, at finite height $\nu$ is absolutely continuous and $Z_t(0)$ and $M_t(0)$ vanish only on sets of measure zero by analyticity and nontriviality. Thus $K_t(z,0)/K_t(0,0)=Z_t(z)/Z_t(0)=R_t(z)$ almost surely. By the functional equation

$$
R_t(z)=\frac{\chi(s_++z/L)}{\chi(s_+)}\overline{R_t(-\bar z)}.
$$

Integrating (10) along the increment $z/L$ shows that the multiplier is $e^{-z}(1+O(1/L))$ locally uniformly. Passing to the limit proves the symmetry. We shall use the normalization by $K(0,0)$ only for zeros and logarithms.

Fix $V>0$. The endpoints $0,iV$ are almost surely regular for both functions by (29). Put $g(y)=Y(iy)$, which is real. On the axis

$$
B(iy)=\tfrac12g(y)-ig'(y).
$$

Off zeros of $g$ let $\theta(y)=\arg(B(iy)/Y(iy))$ in $(-\pi/2,\pi/2)$, possible because the quotient has real part $1/2$. Let $iy_j$, $0<y_j<V$, be the distinct axis zeros of $Y$ there, of orders $m_j$. They are finite in number. For

$$
U(x)=\int_0^V\log|B(x+iy)|\,dy
$$

we have the pathwise identity

$$
U'_-(0)=\theta(V)-\theta(0)+\pi\sum_j(2-m_j).
\tag{31}
$$

To prove it, first take $x<0$ sufficiently close to zero for the segment from $x$ to $x+iV$ to miss all zeros of $B$. This is possible sample by sample since $B(0)\ne0$ and there are finitely many zeros in a compact neighborhood. By the Cauchy–Riemann equations $U'(x)$ equals the change in a continuous argument of $B$ up that segment. On the axis away from the $iy_j$, $B$ does not vanish and the variation is that of $\theta$, since $g$ has constant real sign on each piece. At $y_j$ one has $g'/g=m_j/(y-y_j)+O(1)$, so $\theta$ approaches $+\pi/2$ from below in height and $-\pi/2$ from above in height. Adding the variations on the open pieces gives $\theta(V)-\theta(0)$ plus $\pi$ per distinct zero.

Near $iy_j$ the order of $B$ is exactly $m_j-1$, including order zero if $m_j=1$. Factor $B$ there into $(z-iy_j)^{m_j-1}$ times a nonvanishing analytic function. On a fixed small interval $|y-y_j|<\delta$ the extra argument change of the power as $x\uparrow0$ is

$$
(m_j-1)\lim_{x\uparrow0}\int_{-\delta}^{\delta}
             \frac{x}{x^2+u^2}\,du=-(m_j-1)\pi .
$$

The nonvanishing factor contributes continuously as $x\uparrow0$, with variation tending to zero as $\delta\downarrow0$. First taking the limit in $x$ off and on such disjoint intervals, then shrinking them, gives the right side of (31) as the limit of $U'(x)$. Continuity of $U$ at zero, proved below, identifies this limit with $U'_-(0)$. In particular orders one, two and three give respectively $+\pi,0,-\pi$ beyond the endpoint difference.

### 4.5. Taking the expectation and choosing the mollifier

Let $R>2V+4$, $M=\sup_{|z|\le4R}|B(z)|$, and $D_B=\log M-\log|B(0)|$. This is nonnegative and integrable, since the random denominator cancels and

$$
D_B\le 2R+\log^+\sup_{|z|\le4R}|J(z,0)|
                   +\big|\log|J(0,0)|\big|.
$$

Use the supremum bound of §4.1 and (29). The number of zeros of $B$ in $|z|<2R$ counted with multiplicity is at most $D_B/\log 2$. Indeed for $|\alpha|<r$ use the disk factor

$$
b_{\alpha,r}(z)=\frac{r(z-\alpha)}{r^2-\bar\alpha z}.
$$

It has modulus one on $|z|=r$ and $|b_{\alpha,r}(0)|=|\alpha|/r$. Divide $B$ by the factors with $r=4R$ for the zeros inside $2R$. The quotient is bounded by $M$ on the disk by maximum modulus, and each division increases the central modulus by at least two.

Now remove those same zeros with factors of radius $2R$. The logarithm $h$ of the modulus of the remaining function is harmonic inside $2R$, at most $\log M$ there and at least $\log|B(0)|$ at zero. Zeros on the boundary do not affect the maximum modulus bound or harmonicity inside. The gradient of $\log M-h$ on $|z|\le R$ is $O(D_B/R)$. In fact apply the Poisson formula on radius $3R/2$. Derivatives of its kernel against normalized angle measure are $O(1/R)$ on the inner disk, and the nonnegative boundary data have mean at most $D_B$. For each removed factor the denominator log modulus has gradient $O(1/R)$ on $|z|\le R$. The numerator contributes, up to a constant,

$$
x\longmapsto\int_0^V\log|x+iy-\alpha|\,dy .
$$

This is continuous for $|x|\le1$ by domination, since the positive part is bounded there and the negative part is at most $\log^-|y-\Im\alpha|$, an integrable function. Off $x=\Re\alpha$ its derivative has absolute value at most $\int_{\mathbb R}|x-\Re\alpha|/((x-\Re\alpha)^2+y^2)\,dy=\pi$. Continuity gives the Lipschitz bound across the exceptional abscissa as well. Combining the bounds proves continuity of $U$ and

$$
\left|\frac{U(x)-U(0)}x\right|\ll_V D_B\qquad (0<|x|\le1),
\tag{32}
$$

taking for example $R=2V+5$.

By (29), Fubini and §4.3 we have $\mathbb E U(x)=V(x/2+a(x)-C)$. Thus (32) permits dominated convergence in the left difference quotient. If almost surely $Y$ had no simple zero on the imaginary axis, every summand in (31) would be nonpositive, giving

$$
V(1/2+a'_-(0))=\mathbb E U'_-(0)\le\pi .
$$

Let $V$ tend to infinity through the integers. By (30) we would have $m_{H_0,-}'(0)\le -1/2$. The secant slope from $-1$ to 0 is at most this derivative, and $m_{H_0}(0)\ge0$. Consequently

$$
m_{H_0}(-1)\ge1/2.
\tag{33}
$$

We choose $f$ to contradict (33). In (28) for $J(-1,-1)$ set $P(v)=e^v f(v)$. Since $\mathbb E H_0(-1)=1$,

$$
\mathbb E|H_0(-1)|^2\le
1+\int_0^1 e^{2u}\int_0^\infty
       \big((1-u)P'(v)+uP(v)\big)^2\,dv\,du .
\tag{34}
$$

Use first $P(v)=(1-v/\theta)_+$ on $v\ge0$, with $\theta=2/5$. The integrals of $P'^2,2P'P,P^2$ are $1/\theta,-1,\theta/3$. By integration by parts the integrals on $[0,1]$ of $e^{2u}$ times $(1-u)^2,u(1-u),u^2$ are $(e^2-5)/4,1/2,(e^2-1)/4$. Thus the right side of (34) is

$$
1+\frac{e^2-5}{4\theta}-\frac12+\frac{\theta(e^2-1)}{12}<2.22 .
$$

For instance $5/2<e<2.72$ follows from the sum through degree 5 of $\sum 1/n!$ and the tail bound $7/(6\cdot6!)$, giving $e^2<7.4$. Substituting $7.4$ for $e^2$ gives the upper bound $332/150<2.22$.

Extend the linear part to negative $v$, cutting off smoothly below $-1$ while keeping it affine near zero. Convolve with a nonnegative even smooth kernel of mass one supported in $(-\delta,\delta)$ for $\delta<1/20$. On the positive half-line only $|v-\theta|\le\delta$ changes, with function and first derivative uniformly bounded there by the original local bounds. Hence the expression in (34) converges to the computed value as $\delta\downarrow0$, and the value at zero stays 1. Fix such a smoothing with (34) below $2.3$, and set $f(v)=e^{-v}P(v)$ with this smoothed $P$. Its support lies strictly to the left of $9/20$. By (29) we obtain $m_{H_0}(-1)\le\frac12\log(2.3)<1/2$. This proves that the limiting function has a simple axis zero with positive probability.

### 4.6. Return to the finite heights

With $f$ fixed as just chosen, suppose Lemma 5 fails. For each integer $j\ge2$ take $H=j$ and $\eta=p_0=1/j$. There must be an admissible $F_j$ for which there are arbitrarily small $b>0$, each admitting arbitrarily large violating $T$. By Proposition 4 for this fixed $F_j$ choose one such $b_j<j^{-3}$ so that the fixed-$b_j$ limits in (19) are within $1/j$ of the target limits on the closed polydisks of radius $j$. Then choose a violating $T_j>j$ so large that the expectations are within another $1/j$ of those fixed-$b_j$ limits and the error in (26) is at most $1/j$ for $|h|\le j$. We may ensure $T_j\log T_j>4j$. For $k=0$ the same choices work with the first approximation exact. This provides the sequence of §4.1 without any uniform limit in $F$ or any rate for a prescribed $b=b(T)$.

The events in (27) are measurable. At finite height only finitely many zeta zeros in a bounded region can contribute, and each gives measurable tests on the height. In the limit the existence of a simple axis zero of $K(z,0)$ can be tested on countably many disks centered at imaginary rational points with rational radii. Require a nonvanishing boundary, exactly one zero counted with multiplicity, and real part zero for that zero. The count and the sum of the enclosed zeros are given by the integrals of the logarithmic derivative and of $z$ times that derivative, divided by $2\pi i$, continuous on the set with nonvanishing boundary. Such a disk exists around any simple axis zero by isolation.

On a coupled sample with a simple axis zero of $Y$, the same zero is simple for $K(z,0)$. Take a small disk centered at the zero with no further zero on its closure. By uniform convergence and Rouché's theorem the approximating slices eventually have exactly one zero there with multiplicity. It converges to the center by using smaller disks, and the derivatives at the zeros converge to the nonzero limiting derivative by Cauchy's formula. In particular $M_t(0)\ne0$ for these approximants. Their zeros are zeros of $Z_t$. Near the disk the zeta arguments have high positive imaginary part, so the functional equation and conjugation reflect the zero set by $z\mapsto-\bar z$ without poles or zeros of the gamma multiplier. The disk is invariant under that reflection. Uniqueness puts the approximating zero on the axis already at finite height. A closed disk of half the original radius about it is eventually contained in the original disk. Thus the tests (27) with $j,1/j$ hold eventually on every such sample outside a null set. Fatou's lemma for the indicators contradicts the probabilities $<1/j$, since the limiting event has positive probability. Lemma 5 follows.

## 5. A second density and two comparison estimates

Keep $f,H,\eta,p_0$ fixed from Lemma 5. We shall transfer (27) to a measure for which we can control the sizes of $Z_t'$ and $M_t$ separately.

### 5.1. The polynomials

We first derive the elementary prime estimates we will use. Put $\Lambda_0(p^j)=\log p$ for primes $p$, $j\ge1$, and $\Lambda_0(n)=0$ otherwise. For integers $a\ge1$,

$$
\sum_{a<n\le2a}\Lambda_0(n)\le\log\binom{2a}{a}\le 2a\log 2.
$$

Indeed each prime power in this interval contributes a term 1 in the difference of the factorial valuations $\lfloor 2a/p^j\rfloor-2\lfloor a/p^j\rfloor$, whose other terms are nonnegative. Summing on intervals between powers of two gives $\sum_{n\le x}\Lambda_0(n)\ll x$. Since $\sum_{n\mid m}\Lambda_0(n)=\log m$, summing over $m\le x$ gives

$$
\sum_{m\le x}\log m=x\sum_{n\le x}\Lambda_0(n)/n+O(x).
$$

The left side is $x\log x+O(x)$ by integral comparison, and powers beyond the first contribute $O(1)$ to the sum weighted by $1/n$ since $\sum_{p}\log p/(p(p-1))<\infty$. Thus, for $x\ge2$,

$$
\sum_{p\le x}\frac{\log p}{p}=\log x+O(1),\qquad
\sum_{p\le x}\frac1p=\log\log x+B_{\rm p}+O(1/\log x).
\tag{35}
$$

For the second formula apply partial summation with $1/\log x$. The integral of the bounded error against $du/(u\log^2 u)$ converges with tail $O(1/\log x)$, giving the constant $B_{\rm p}$ after including the lower endpoint.

Choose a real $g\in C_c^\infty(\mathbb R)$ with $0\le g\le1$, equal to 1 on $[0,1/2]$ and zero on $[1,\infty)$. Use

$$
F(x)=e^{-cx}g(x),\qquad c\ge1,\qquad
\sigma=\frac{c}{bL},\qquad x_p(t)=p^{-1/2-\sigma-it}.
$$

We choose $c$, then a positive integer $m$, then $b>0$ so small that $b(2m+4)<1/100$. For integers $j\ge0$ set $m_j=m+j$ and define

$$
\mathcal P_j=\{p\text{ prime}\mid T^{b2^{-j-1}}<p\le T^{b2^{-j}}\},
\qquad S_j=\sum_{p\in\mathcal P_j}p^{-1}.
$$

Only nonempty blocks are used. They partition the primes up to $T^b$, there are $O(1+\ell)$ such blocks since $b2^{-j}L\ge\log 2$ is necessary, and $S_j\ll1$ absolutely by (35). If the lower endpoint is below 2 the upper endpoint is below 4, so this bound holds also there.

For $r=k,k-1,k+1$ let $C_{j,r}(t)$ be the Taylor polynomial through degree $m_j$ at zero of $\prod_{p\in\mathcal P_j}(1-zx_p(t))^r$, evaluated at $z=1$. Use the power series of §3. Define

$$
C_r(t)=\prod_j C_{j,r}(t),\qquad
P_j(t)=\sum_{p\in\mathcal P_j}x_p(t),\qquad
V(t)=\prod_{p\le T^b}|1-x_p(t)|.
\tag{36}
$$

In particular $C_0=1$ when $r=0$. Each coefficient of $C_r$ is $d_{-r}(n)n^{-1/2-\sigma}$ on the retained integers. Their primes lie in the blocks and the total number of prime factors from block $j$, counted with multiplicity, is at most $m_j$. Since $\sum_{j\ge0}(m+j)2^{-j}=2m+2$, their length is at most $T^\tau$, where $\tau=b(2m+2)$.

We give a bound for repeated use with these degree cutoffs. Take $q=6/5$. At local degrees $i,l$ on two sides of a diagonal sum, mark each occurrence of a prime in a factor to be truncated by multiplying by $q$. Taking absolute values after expansion of the convolutions, a bound for all terms at these degrees in our applications is

$$
(1+i+l)^{\kappa_1}O(1)\ q^{i+l}p^{-\max(i,l)+A(i+l)/L}.
\tag{37}
$$

Here $\kappa_1,A\ge0$ are fixed. Indeed the convolution majorants of §3 give the polynomial, the weight $1/[h,n]$ gives $p^{-\max(i,l)}$, and the remaining shifts have growth at most $p^{A(i+l)/L}$, ignoring damping. For ordinary squared norms impose $i=l$, with $p^{-i}$ from the two square roots. Factors without marks only reduce the majorant. The constant term is 1. For large $T$, $q^2p^{-1+2A/L}\le q^2 2^{-1+2A/L}<0.8$. Summing (37) by $\max(i,l)$, the terms with maximum at least $a=1$ or $2$ contribute $O(p^{-a})$ for $p\le T^b$, since $p^{2aA/L}\le e^{2aAb}$. Thus the marked absolute block sum is at most $\prod_{p\in\mathcal P_j}(1+O(1/p))\ll1$. Any omitted term has more than $m_j$ marked occurrences. Consequently imposing the cuts on one or both sides changes a block sum by $O(q^{-m_j})$. These constants are independent of $j,b,c,m$ when the exponents, number of factors and compact shift bounds in (37) are fixed. This estimate for the error does not require multiplicativity within a cut block.

### 5.2. Transfer of the event

Write

$$
d\omega(t)=\frac{|C_k(t)|^2}{E_T|C_k|^2}\,W(t/T)\frac{dt}{T}.
$$

For any prescribed $\epsilon>0$ one can take $c$ sufficiently large, then $m$ sufficiently large, so that for each sufficiently small fixed $b$ and all sufficiently large $T$,

$$
\sup_{\mathcal E}|\omega(\mathcal E)-\nu(\mathcal E)|<\epsilon,
\qquad E_T|C_k|^2\asymp_{k,b,c,m}L^{k^2},
\tag{38}
$$

where the supremum runs over measurable events. For $k=0$ both densities are the original one, so this is exact with mean square 1.

To prove (38) compare the two coefficient vectors to the vector with entries $d_{-k}(n)n^{-1/2-\sigma}$ for all $n$. Its squared norm by (20) is

$$
S(\sigma)=\mathcal Z(2\sigma)^{k^2}\mathcal B_0(2\sigma)
\sim (2\sigma)^{-k^2}\mathcal B_0(0)
$$

at fixed $b,c$. The squared distance of $A$ from this vector is at most $e^{-c/2}S(\sigma/2)$, since the difference is supported on $n>T^{b/2}$ and we can extract $n^{-\sigma}$ from the squared coefficients there. Removing primes above $T^b$ for $C_k$ costs at most the same amount. For the discarded degrees use (37) in an ordinary norm, marking one copy of the block. Its unrestricted squared norm is at least 1, so the discarded fraction in this block is $O_k(q^{-m_j})$. The other prime factors cancel in the fraction by multiplication of the unrestricted norm factors. Summing over the possible offending blocks bounds the additional squared distance by $O_k(q^{-m}S(\sigma))$.

Since $S(\sigma/2)/S(\sigma)\to2^{k^2}$, both distances divided by $\sqrt{S(\sigma)}$ are $O_k(e^{-c/4}+q^{-m/2})$ for large $T$. This bound has no leading dependence on $b$, though the threshold in $T$ may depend on it. Apply (17) to $A,C_k$ and their finite difference. With $\|\cdot\|_{2,T}$ the $L^2(E_T)$ norm the $L^1(E_T)$ distance between their normalized squared moduli is at most

$$
2\left\|\frac A{\|A\|_{2,T}}-\frac{C_k}{\|C_k\|_{2,T}}\right\|_{2,T}
\le4\frac{\|A-C_k\|_{2,T}}{\|A\|_{2,T}},
$$

by Cauchy–Schwarz and the reverse triangle inequality. Taking $c,m$ large proves (38) by the triangle inequality in coefficient space and $\sigma=c/(bL)$. Only the coefficient vector of the infinite series has been used. We apply the probability comparison to (27), and will bound moments under the new measure directly.

### 5.3. Pointwise comparison

There is $\epsilon_k>0$ such that for all sufficiently large $m$ we have, simultaneously for $r=k,k-1,k+1$,

$$
\bigl(|P_j(t)|\le\epsilon_k m_j\ \text{for every }j\bigr)
\quad\Longrightarrow\quad
|C_r(t)|\asymp_k V(t)^r .
\tag{39}
$$

Indeed on $|z|\le q$ the logarithm of the analytic block product equals $-rzP_j(t)+O_k(1)$, since $q/\sqrt2<1$ and the terms after the first in each logarithm sum in modulus to $O_q(|x_p|^2)$, with $\sum_{\mathcal P_j}|x_p|^2\le S_j$. Its supremum in modulus as a product is therefore at most $\exp(q|r||P_j|+O_k(1))$, and the modulus at 1 is at least $\exp(-|r||P_j|-O_k(1))$. Cauchy's coefficient bound and the geometric tail give a relative error at 1 of at most

$$
O_k\big(q^{-m_j}\exp((q+1)|r|\,|P_j|)\big).
$$

Choose $(q+1)(|k|+1)\epsilon_k<(\log q)/2$. Under the tests in (39) each relative error is then $O_k(q^{-m_j/2})$. Take $m$ large enough that they are all below $1/2$. Their sum is $O_k(q^{-m/2})$, so both the product of modulus ratios and its reciprocal are bounded. For real $r$ the uncut product has modulus $V(t)^r$, proving (39) for either sign and for zero.

### 5.4. Two complementary mean squares

**Lemma 6.** With the above parameters fixed and $R_0>0$ fixed,

$$
\begin{aligned}
E_T\!\left[|C_{k+1}(t)|^2\sup_{|z|\le R_0}
                 \left(|Z_t(z)|^2+|Z_t'(z)|^2\right)\right]&\ll L^{k^2},\\
E_T|M_t(0)C_{k-1}(t)|^2&\ll L^{k^2}.
\end{aligned}
\tag{40}
$$

The implied constants may depend on $b,c,m,k,f,W,R_0$. We keep the signs of the first-degree terms in both estimates.

**The zeta factor.** Let $C_r(t)=\sum_h c_h h^{-1/2-it}$, so the $c_h$ are real. Use (11) for $E_T[Z_t(z)Z_t^*(y)|C_r(t)|^2]$ with independent shifts on a fixed larger compact set. The coefficients satisfy (12) by §3, and $\tau<1/100$. The direct sum after removing $\mathcal Z(\alpha+\beta)$ is

$$
\sum_{h,l}\frac{c_h c_l}{[h,l]}\,l_0^{-\alpha}h_0^{-\beta}.
\tag{41}
$$

The sum (41) factors over blocks because both the weights and the degree constraints separate across them. Without the degree cuts the factor at each $p\le T^b$ is

$$
1+\frac{r^2p^{-2\sigma}-rp^{-\sigma}(p^{-\alpha}+p^{-\beta})}{p}
+O_{r,R_1}(p^{-2}),
$$

where $R_1$ bounds the shifts $z,y$. Use exponents $(1,1),(0,1),(1,0)$ and the tail bound (37). The numerator of $1/p$ differs from $r^2-2r$ by $O_{r,R_1}((1+c/b)\log p/L)$. This uses $1-e^{-u}\le u$ for $u\ge0$ and $|e^w-1|\le |w|e^{|w|}$ for the bounded complex shifts. Thus by $|1+w|\le\exp(\Re w+|w|^2/2)$ an upper bound for the modulus of the uncut block sum is

$$
E_j=\exp\left((r^2-2r)S_j+
\kappa_2\sum_{p\in\mathcal P_j}
\left(\frac{(1+c/b)\log p}{Lp}+\frac1{p^2}\right)\right)
\tag{42}
$$

with $\kappa_2>0$ sufficiently large. Here the actual numerator is bounded in modulus by a constant depending on $r,R_1$, even when $c/b$ is large.

We also have $E_j\gg_r1$ because $S_j\ll1$, even when $r^2-2r<0$. By (37) the cut block is bounded by $E_j+\kappa_3 q^{-m_j}$. Hence the product is at most

$$
\prod_j E_j\cdot\exp\left(O_{r,R_1}\left(\sum_j q^{-m_j}\right)\right)
\ll_{r,R_1,b,c} L^{r^2-2r},
$$

using (35) and $\log\log(T^b)=\ell+\log b$. Only the positive upper bounds $E_j$ occur in denominators, so zeros of local sums are harmless. The reflected term uses $-\beta,-\alpha$ and satisfies the same bound. The outside zeta factors cost $O(L)$ away from $z+y=0$ as in §3.3, and the remaining error in (12) is a negative power of $T$. Take $r=k+1$, so $1+r^2-2r=k^2$. Extend the bound for the whole expectation by the maximum principle in $y+z$ as in §2.4, then set $y=\bar z$. The submean inequality on unit disks bounds the supremum on $|z|\le R_0+1$ by an integral of the squared modulus on $|z|\le R_0+2$. Cauchy's formula on circles of radius one bounds the derivatives on $|z|\le R_0$. Applying these to $Z_t(z)C_r(t)$ and using Fubini proves the first estimate in (40).

**The mollifier.** Now $r=k-1$. The product $M_t(0)C_r(t)$ has length at most $T^{9/20+\tau}$, so by (17) it suffices to estimate its coefficient norm. Write $c(n)$ for the coefficients of $C_r$ including $n^{-1/2}$, and for $\Re a=1$ define a sequence

$$
u_a(n)=\sum_{dh=n}\mu(d)d^{-1/2-a/L}c(h).
$$

Inverting $f$ in each finite coefficient sum gives the bound

$$
\|M_t(0)C_r(t)\|
\le\frac1{2\pi}\int_{\Re a=1}|\widehat f(a)|
             \left(\sum_n |u_a(n)|^2\right)^{1/2}|da|.
\tag{43}
$$

One can first apply the triangle inequality on finite coordinate projections. The following integrable majorant justifies the full bound. This procedure requires no convergence of a Dirichlet series for $1/\zeta$ on the line of the mollifier.

The squared norm on the right factors over the cut blocks and the primes above $T^b$. At the latter primes its product is $\prod_{p>T^b}(1+p^{-1-2/L})\ll_b1$. Indeed split $\log p>bL$ into intervals $(b2^j L,b2^{j+1}L]$ for $j\ge0$. The harmonic prime sums are bounded by (35) and the additional weights are at most $\exp(-2b2^j)$. Inside a block, before cuts, the local coefficient at degree $i\ge1$ apart from $p^{-i/2}$ is

$$
d_{-r}(p^i)p^{-i\sigma}
-p^{-a/L}d_{-r}(p^{i-1})p^{-(i-1)\sigma}.
$$

Thus the uncut local sum of squares is

$$
1+\frac{|r p^{-\sigma}+p^{-a/L}|^2}{p}+O_r(p^{-2}).
$$

In the expanded square mark the degrees contributed by $C_r$ on the two sides. At total degree $i$ on each side their combined weight is at most $q^{2i}$ and (37) applies uniformly in $\Im a$. This bounds the block error by $O_r(q^{-m_j})$. It also proves absolute convergence of the expanded sums on each block. Together with the estimate outside the blocks this justifies the squared norm factorization, by first restricting to finitely many primes and exhausting the indices.

The numerator of $1/p$ differs from $(r+1)^2$ by

$$
O_r\left(\sigma\log p+\min(2,|a|\log p/L)\right).
$$

Indeed $|p^{-a/L}-1|$ is bounded both by 2 and by the integral of the derivative along the straight segment from 0 to $a\log p/L$ for $e^{-z}$, of length $|a|\log p/L$ in the closed right half-plane. Summed with $1/p$ weights, the first error costs $O(c)$ by (35). For the second split at $Y=\exp(L/(1+|a|))$. Below $\min(Y,T^b)$ the logarithmic prime sum in (35) gives $O(1)$ if $Y\ge2$. When $2\le Y<T^b$ the remaining sum is $O(1+\log(b(1+|a|)))$. If $Y<2$ then $1+|a|\gg L$ and the full harmonic prime sum is $O(1+\log(2+|a|))$. Thus we can bound the uncut blocks by exponentiating the leading term and positive error bounds, giving upper bounds at least 1. Adding the cut errors multiplies their product by $O_r(1)$ as in (42). We obtain

$$
\sum_n|u_a(n)|^2\ll_{r,b,c} L^{(r+1)^2}(2+|a|)^{O_r(1)}.
$$

The rapid decay in (43) gives the desired norm bound after taking the square root. Squaring and using $(r+1)^2=k^2$ finishes Lemma 6.

## 6. Estimates at sampled heights

We need simultaneous tests on $t$ and the segment $t+h/L$, $|h|\le H$, so that we can use a shift chosen by the zero in (27). In this section all probabilities are under $\omega$.

### 6.1. Stability and the block tests

For any Dirichlet polynomial $B$ of length at most $T^\delta$, $0\le\delta\le1/2$, with coefficients bounded by a fixed power of $T$, the fundamental theorem of calculus and Cauchy–Schwarz give

$$
\sup_{|h|\le H}|B(t+h/L)-B(t)|^2
\le H\int_{-H}^H |B'(t+u/L)/L|^2du .
$$

Here the prime denotes the real height derivative. Using $\|B'\|\le\delta L\|B\|$ from the multipliers $-i\log n$ and (17) uniformly in the translations gives, for every $A>0$,

$$
\begin{aligned}
E_T\sup_{|h|\le H}|B(t+h/L)-B(t)|^2
&\le 2H^2\delta^2\|B\|^2+O_{A,H}(T^{-A}),\\
E_T\sup_{|h|\le H}|B(t+h/L)|^2
&\ll_H\|B\|^2+O_{A,H}(T^{-A}).
\end{aligned}
\tag{44}
$$

The second inequality follows by adding $B(t)$ back and using (17). Uniform coefficient bounds suffice for uniform remainders.

Let $\mathcal H$ denote the event that for all $|h|\le H$,

$$
\tfrac12 |C_k(t)|\le |C_k(t+h/L)|\le 2|C_k(t)|.
\tag{45}
$$

On failure the squared supremum of the difference in (44) is at least $|C_k(t)|^2/4$. Integrating against $E_T$ and using the density and (17) gives

$$
\omega(\mathcal H^c)\le 8H^2\tau^2+o(1).
\tag{46}
$$

A height with $C_k(t)=0$ has zero sampling density.

For each block $\|C_k P_j\|^2\ll_k\|C_k\|^2$ with a constant independent of $b,c,m,j$. All other blocks cancel from this comparison by disjoint prime supports, and $\|C_{j,k}\|\ge1$. In the remaining block the absolute coefficients of $C_{j,k}P_j$ are bounded termwise by those of

$$
\prod_{p\in\mathcal P_j}(1-X_p/\sqrt p)^{-(|k|+1)}.
$$

Indeed $|d_{-k}(p^a)|\le d_{|k|}(p^a)$, and the positive degree-one sum is contained in the product of exponent $-1$. The squared norm of this majorant is at most $\prod_{p\in\mathcal P_j}(1+O_k(1/p))\ll_k1$ by the local series. This argument also applies to the uncut block in coefficient space.

On $\mathcal H$, a failure of $|P_j(t+h/L)|\le\epsilon_k m_j$ anywhere on the segment forces

$$
\sup_{|h|\le H}|(C_k P_j)(t+h/L)|
\ge \epsilon_k m_j |C_k(t)|/2 .
$$

The polynomial in this inequality has length exponent at most $\tau+b<1/100$. Apply (44) and divide by $E_T|C_k|^2$. Summing over the $O(1+\ell)$ blocks gives, for the event $\mathcal P$ that all the block tests hold on the whole segment,

$$
\omega(\mathcal H\cap\mathcal P^c)
\ll_{k,H}\sum_{j\ge0}(m+j)^{-2}+o(1)
\ll_{k,H}1/m+o(1).
\tag{47}
$$

All errors from (17) and (44) are negligible after this summation, since the products have uniform subpower coefficient bounds by the majorant of §3. In particular the leading bound in (47) permits choosing $m$ before $b$.

### 6.2. The location of the derivative band

We prove

$$
E_\omega\big[(\log V(t)-k\ell)^2\big]\ll_{k,b,c,m}\ell.
\tag{48}
$$

The analytic series for the logarithm gives

$$
\begin{aligned}
\log V(t)&=\Re D(t)+O(1),\qquad D(t)=\sum_j D_j(t),\\
D_j(t)&=-\sum_{p\in\mathcal P_j}\big(x_p(t)+x_p(t)^2/2\big).
\end{aligned}
$$

The terms of order at least three total $O(\sum_p p^{-3/2})$ absolutely and uniformly. In the independent prime model of §2.5 use the density $|C_k|^2/\|C_k\|^2$, replacing $p^{-it}$ in the definitions by $X_p$. The blocks remain independent because the density is a product of normalized block densities. For the cut block $G=C_{j,k}$ or the full product $G=\prod_{p\in\mathcal P_j}(1-x_p)^k$, we have $\|D_jG\|\ll_k1$ and $1\le\|G\|\ll_k1$. Indeed §6.1 bounds the linear part, and the quadratic part of $D_j$ is bounded pointwise by $S_j/2$. The norm here is the ordinary model $L^2$ norm. The uncut power series converge absolutely and uniformly on this finite product of circles since every $|x_p|\le1/\sqrt2$.

For the full block the primes are independent under the normalized weight. At a single prime write $x=p^{-1/2-\sigma}X_p$ and $a_i=d_{-k}(p^i)$. The constant term in $(-x-x^2/2)|(1-x)^k|^2$ is

$$
-\sum_{i\ge0}a_i a_{i+1}|x|^{2i+2}
-\tfrac12\sum_{i\ge0}a_i a_{i+2}|x|^{2i+4}
=k p^{-1-2\sigma}+O_k(p^{-2}),
$$

since $a_1=-k$ and the higher coefficients grow polynomially. The normalizer is $1+O_k(1/p)$ and at least 1, so the error stays $O_k(p^{-2})$ after division. Summing gives the full block mean.

Let $G_1,G_2$ be the full and cut block functions, respectively. The omitted coefficients give $\|G_1-G_2\|^2=\|G_1\|^2-\|G_2\|^2\ll_k q^{-m_j}$ by (37) and orthogonality. The change in the unnormalized mean of $D_j$ is at most

$$
\|G_1-G_2\|\left(\|D_jG_1\|+\|D_jG_2\|\right),
$$

by expanding the difference of squared moduli and applying Cauchy–Schwarz. Changing the normalizers costs $O_k(q^{-m_j})$ by their lower bound and the bounded moments just proved. Hence the cut mean equals

$$
k\sum_{p\in\mathcal P_j}p^{-1-2\sigma}
+O_k\left(\sum_{p\in\mathcal P_j}p^{-2}+q^{-m_j/2}\right).
$$

The errors sum to $O_k(1)$. By (35) and $1-p^{-2\sigma}\le2\sigma\log p$ the total mean is $k\ell+O_{k,b,c}(1)$. The variance, defined by the second absolute moment about the complex mean, is $O_k(1+\ell)$ by independence across blocks and the uniform second moment per block. Thus

$$
\|C_k(D-k\ell)\|^2\ll_{k,b,c,m}\ell\,\|C_k\|^2 .
$$

The product here has length at most $T^{\tau+2b}<T^{1/100}$ and polynomially bounded coefficients. Applying (17) to this centered product and to $C_k$ transfers the bound to $E_\omega|D-k\ell|^2$. Taking real parts and adding the bounded remainder proves (48). Consequently for sufficiently large fixed $D_1$ the condition

$$
|\log V(t)-k\ell|\le D_1\sqrt{\ell}
\tag{49}
$$

fails with arbitrarily small probability, by Markov's inequality.

### 6.3. The zeta value on the line of real part one

Given any $\epsilon>0$, we show that for some fixed $D_2>1$ the probability of $\mathcal H$ and failure of

$$
D_2^{-1}\le|\zeta(1+2i(t+h/L))|\le D_2
\qquad (|h|\le H)
\tag{50}
$$

is below $\epsilon$ for all sufficiently large $T$. Take $X=T^{1/10}$ and put

$$
U(u)=\sum_{n\le X}n^{-1-2iu},\qquad
B(u)=\sum_{n\le X}\mu(n)n^{-1-2iu}.
$$

Here the frequency index of $n^{-2iu}$ is $n^2$. We claim

$$
\|C_k U\|^2+\|C_k B\|^2\ll_{k,b,c} L^{k^2}.
\tag{51}
$$

Indeed after passing to absolute coefficient majorants and removing cutoffs, the prime series for either product is bounded coefficientwise by

$$
(1-p^{-1/2-\sigma}X_p)^{-|k|}(1-p^{-1}X_p^2)^{-1}
$$

for $p\le T^b$, with just the second factor for $p>T^b$. At degree one only the first series contributes. At degrees $j\ge2$ the absolute coefficients are bounded by $O_k((1+j)^{O_k(1)}p^{-j/2})$ by convolution. Thus the local squared norm is $1+k^2p^{-1-2\sigma}+O_k(p^{-2})$ in the first range, $1+O(p^{-2})$ otherwise. Their product gives (51) by (35). Both finite products have length exponent at most $\tau+1/5<0.21$. On $\mathcal H$, if the supremum of either $|U|$ or $|B|$ on the segment exceeds $K_1\ge1$, the supremum of the corresponding product exceeds $K_1 |C_k(t)|/2$. Hence (44), (51) and (38) bound the probability of this event intersected with $\mathcal H$ by $O_{k,b,c,m,H}(K_1^{-2})+o(1)$.

We require two further estimates under the original, untilted smooth mean. Write $\sup_h$ for $|h|\le H$ and $u=t+h/L$ inside the supremum. We have

$$
\begin{aligned}
E_T\sup_h |U(u)B(u)-1|^2 &\ll_H X^{-1+o(1)},\\
E_T\sup_h |\zeta(1+2iu)-U(u)|^2 &\ll_H L^2(X^{-1}+T^{-1}).
\end{aligned}
\tag{52}
$$

For the first, cancellation by $\sum_{d\mid n}\mu(d)$ is exact for $n\le X$. The remaining indices are $n^2$ with $X<n\le X^2$, of coefficients bounded by $d_2(n)/n$. The squared coefficient norm is at most $\sum_{n>X}d_2(n)^2/n^2\ll_\xi X^{-1+2\xi}$ for every $0<\xi<1/2$. The length is at most $X^4=T^{2/5}$, so (44) proves the bound.

For the second use (8) at $s=1+2iu$ and $N=\lfloor T^2\rfloor$. The term $N^{1-s}/(s-1)$ is $O(1/T)$ and the endpoint corrections and remainder are $O(T^{-2})$, uniformly on the segment since $u\asymp T$. Split $X<n\le N$ into $O(L)$ intervals $(M,2M]$ beginning at $M=X$ and doubling, truncating the last if necessary. For any coefficients supported in such an interval and fixed real $h$,

$$
E_T\left|\sum_n b_n n^{-2i(t+h/L)}\right|^2
\ll (1+M/T)\sum_n |b_n|^2 .
$$

Indeed two integrations by parts with $W$ and the trivial bound give absolute matrix entries $\ll(1+T|n-m|/M)^{-2}$ since $|\log(n/m)|\gg |n-m|/M$. The row and column sums are $O(1+M/T)$ by integral comparison. Use $2|b_n b_m|\le |b_n|^2+|b_m|^2$. For $b_n=1/n$ the sum of squares is $O(1/M)$, also after differentiation in $h$ since $2\log n/L\le4$. The deterministic inequality preceding (44) therefore bounds the expected squared supremum on this block by $O_H(1/M+1/T)$. Summing by Cauchy–Schwarz over the $O(L)$ blocks proves (52).

The coefficients of $C_k$ give $\sup_t|C_k(t)|^2\ll_\xi T^{\tau+2\xi}$ for every $\xi>0$, by summing the bound $O_\xi(n^{-1/2+\xi})$ up to $T^\tau$. As $\tau<1/100$, both right sides of (52) tend to zero even after multiplication by $\sup |C_k|^2/E_T|C_k|^2$ from (38). Hence the two suprema tend to zero in $\omega$-probability. Choose $K_1$ large enough that the upper bound following (51) is below $\epsilon/2$ for all large $T$. Whenever both polynomial suprema are at most $K_1$, the product error is at most $1/2$, and the zeta error is at most $1/(4K_1)$, we have $|U(u)|\ge1/(2K_1)$ and

$$
1/(4K_1)\le|\zeta(1+2iu)|\le K_1+1/(4K_1)
$$

throughout the segment. Taking $D_2=4K_1$ and then $T$ sufficiently large proves the stated estimate for (50).

## 7. From the sampling measure to the sum over zeros

### 7.1. Simultaneous choices

We specify the order of choices to keep a positive probability independent of $T$. With $k,W$ fixed, choose $f,H,\eta,p_0$ from Lemma 5 and fix $g$ as in §5.1.

1. Choose $c$ sufficiently large, fixing $F$, and then $m$ sufficiently large for the error in (38) to be below $p_0/10$ for each sufficiently small fixed $b$ and all large $T$. Enlarge $m$ as needed for (39) and for the leading bound in (47) to be below $p_0/24$. The bounds for the coefficient tails in §5.2 persist as $m$ is increased.
2. Fix $b>0$ sufficiently small for Lemma 5 with this $F$, the length constraint $b(2m+4)<1/100$, and $8H^2 b^2(2m+2)^2<p_0/24$ in (46). The constants in (40), (48) and (51) may now depend on all the fixed parameters.
3. Choose $D_1,D_2$ so that the probability of failure in (49), and that of failure in (50) intersected with $\mathcal H$, are each below $p_0/12$ for all large $T$.

For the measure $\nu$ of (18), Lemma 5 gives (27) probability at least $p_0$. By (38) the event (27) has $\omega$-probability at least $9p_0/10$. For large enough $T$ each of (46) and (47) costs at most $p_0/12$. Thus the probability of (27), $\mathcal H$, $\mathcal P$, (49) and (50) together is at least $p_0/2$. These events are measurable since the segment suprema of continuous functions can be tested on countable dense subsets and (27) was treated in §4.6.

We finally impose

$$
N(t)=|C_{k+1}(t)|\sup_{|u|\le H}|Z_t'(iu)|
      +|M_t(0)C_{k-1}(t)|\le D_3 |C_k(t)|.
\tag{53}
$$

Lemma 6 gives $E_T N^2\ll L^{k^2}$, so

$$
\omega\{N>D_3|C_k|\}
\le\frac{E_T N^2}{D_3^2 E_T|C_k|^2}
\ll D_3^{-2}
$$

by (38). This uses the density directly on the exceptional set. Taking $D_3$ large enough leaves an intersection $\mathcal G$ of $\omega$-probability at least $p_0/4$. All parameters are fixed before the final threshold in $T$.

### 7.2. The derivative at a detected zero

Take any $t\in\mathcal G$ in the support of the weight, and any $u$ supplied by (27). Write $\gamma=t+u/L$ and $\rho=1/2+i\gamma$. The support margin of $W$ puts $\gamma$ inside $(T,2T)$ for all sufficiently large $T$. From (39) at $t$ and (53),

$$
|Z_t'(iu)|\ll V(t)^{-1},\qquad |M_t(0)|\ll V(t).
$$

The lower bound in (27) now gives $|Z_t'(iu)|\gg V(t)^{-1}$, since it uses the same $M_t(0)$. Remembering the derivative scaling we get

$$
\frac{|\zeta'(\rho)|}{L}=|Z_t'(iu)|\asymp V(t)^{-1},\qquad
\log|\zeta'(\rho)|=\ell-\log V(t)+O(1).
\tag{54}
$$

Thus (49) gives the band in (1) after enlarging $D$, and (50) gives the required bounds for $|\zeta(2\rho)|$. The closed disk in (27) maps to the disk of radius $\eta/L$ about $\rho$. We may take $d=\eta/2$ and a fixed sufficiently large $D$. All comparisons are uniform for the detected zeros. Raising the positive quantities in (54) to the fixed real power $-2k$ and using (39), then (45), gives

$$
|\zeta'(\rho)|^{-2k}
\asymp L^{-2k} V(t)^{2k}
\asymp L^{-2k}|C_k(t)|^2
\asymp L^{-2k}|C_k(\gamma)|^2 .
\tag{55}
$$

This step uses no $k$-th root. It covers $k=0$ and $k<0$ as well. By (55) we can fix $Q$ in (4) large enough that every such witness belongs to $\mathcal S_*$. This defines the set by tests at the zeros alone.

### 7.3. Covering and the upper estimate on the further selection

For every $t$ in the support of the weight,

$$
\mathbf1_{\mathcal G}(t)|C_k(t)|^2
\le 4\sum_{\rho\in\mathcal S_*}|C_k(\gamma)|^2
                       \mathbf1_{\{|t-\gamma|\le H/L\}} .
$$

Indeed a single witness satisfying (45) suffices when $t\in\mathcal G$. No choice of a first witness or bound on overlaps is needed. Integrating against $W(t/T)\,dt$, using (38) and the probability of $\mathcal G$, yields

$$
T L^{k^2}\ll
\int_{\mathcal G}|C_k(t)|^2 W(t/T)\,dt
\le\frac{8H\|W\|_\infty}{L}
           \sum_{\rho\in\mathcal S_*}|C_k(\gamma)|^2 .
\tag{56}
$$

Conversely take intervals $I_\gamma$ of radius $d/(3L)$ around the selected ordinates. They are disjoint because all selected zeros lie on the same line and satisfy (1). For each $u\in I_\gamma$ write $C_k(\gamma)=C_k(u)+\int_u^\gamma C_k'(t)\,dt$. Squaring, applying Cauchy–Schwarz and averaging over $u$ gives

$$
|C_k(\gamma)|^2\le
\frac{2}{|I_\gamma|}\int_{I_\gamma}|C_k|^2
 +2|I_\gamma|\int_{I_\gamma}|C_k'|^2 .
$$

Use (17) with a fixed nonnegative smooth compactly supported majorant in $t/T$ equal to 1 on $[1/2,3]$, and $\|C_k'\|\le\tau L\|C_k\|$. Since $\|C_k\|^2\asymp L^{k^2}$ by (17) and (38),

$$
\begin{aligned}
\sum_{\rho\in\mathcal S_*}|C_k(\gamma)|^2
&\ll_d L\int_{T-1}^{2T+1}|C_k(t)|^2dt
   + L^{-1}\int_{T-1}^{2T+1}|C_k'(t)|^2dt\\
&\ll T L^{1+k^2}.
\end{aligned}
$$

Together with (56) this gives two-sided order $TL^{1+k^2}$ for the polynomial sum. By (4) its conversion to the derivative moment costs the factor $L^{-2k}$. The numerator weight is between $D^{-2|v|}$ and $D^{2|v|}$ by (1). We obtain (5) since $1+k^2-2k=(1-k)^2$, and then (2) by inclusion and nonnegativity.

Finally, on $\mathcal S$ the summand with $v=0$ is at most $L^{-2k(1-k)}\exp(2|k|D\sqrt{\ell})$ by (1). Dividing the lower bound by this quantity proves (3), since $(1-k)^2+2k(1-k)=1-k^2$. At $k=0$ the exponential loss is exactly 1. This completes both proofs.

## 8. Uniform growth and nearby zeros

**Theorem 7.** With the notation of Theorems 1 and 2, restrict both sets by (57) below, with suitable fixed constants $A,B>1$ depending only on $k$. Then (2), (3) and (5) still hold for these smaller sets, and (6) follows using only these zeros at the base height $T/3$, with (57) evaluated at that same scale. The extra test at a simple zero $\rho$ is

$$
\frac{L|\zeta(\rho+z/L)|}{|\zeta'(\rho)|}
\le A(1+|z|)^B\exp(\max(0,-\Re z))
\quad (|\Re z|\le L/2,\ |\Im z|\le TL/10).
\tag{57}
$$

This is uniform throughout an expanding rectangle and requires no zero hypotheses. We derive two consequences. If $1\le R\le L/2$ then

$$
\sum_{0<L|\rho'-\rho|\le R}
\log\frac{R}{L|\rho'-\rho|}
\le \frac{R}{\pi}+O_k(\log(2+R)).
\tag{58}
$$

All other zeros are included with multiplicity. Moreover for every fixed real $s>1$,

$$
\sum_{\rho'\ne\rho} (L|\rho'-\rho|)^{-s}\ll_{k,s}1
\tag{59}
$$

on the very same selection, simultaneously for all such $s$. The sums include trivial zeros and count multiplicities. Without RH (59) concerns complex distances. The comparison with unfolded ordinates in §8.3 assumes RH.

### 8.1. Proof of the growth bound

Set $r=k+1$. We need the following bound for $Z_t$ from §2. For some $D_4>0$ we have

$$
E_T[|C_r(t) Z_t(z)|^2]\ll
L^{k^2}(1+|z|)^{D_4}\exp(2\max(0,-\Re z))
\quad (|\Re z|\le L,\ |\Im z|\le TL/4).
\tag{60}
$$

All implied constants can depend on the fixed choices of §7.1. We prove the bound first on $z=ih$ with $|h|\le TL/3$. Translate the height to $u=t+h/L$. On the support $2T/3\le u\le 7T/3$. Replace the weight by a fixed smooth nonnegative majorant supported inside $[T/2,3T]$ in this variable. Specifically, choose a fixed nonnegative smooth function supported in $[1/2,3]$ that is at least $\|W\|_\infty$ on $[2/3,7/3]$, and evaluate it at $u/T$. Divide by its integral in the scaled variable when applying Lemma 3. The fixed integral is restored as a factor in the bound. Use the polynomial $C_r(u-h/L)$ at height $u$, rotating each coefficient $c_n$ by $n^{ih/L}$. The diagonal mean is evaluated with independent bounded shifts as in Lemma 6, conjugating the coefficients on the second side. Thus in the uncut prime factor of (41) the terms with different exponents 1 and 0 acquire phases $p^{ih/L}$ and $p^{-ih/L}$, respectively, while the $(1,1)$ term is unchanged. In (42) it suffices to add to the exponent

$$
O_{r,R_1}\left(\sum_{p\in\mathcal P_j}
\frac{\min(2,|h|\log p/L)}p\right)
$$

as a positive upper bound. This follows from $|e^{ix}-1|\le\min(2,|x|)$ and the uniform bound for the individual linear terms before division by $p$. The absolute cut errors are unchanged. By (35), splitting at $p=\exp(L/(1+|h|))$ as after (43), the total addition is $O_{r,R_1}(1+\log(2+|h|))$. The reflected term has the same bound. Now use (11), (12) and the maximum principle across the cancelling poles just as for (40), and evaluate the two shifts at zero. This proves the polynomial bound on the imaginary axis. The large height shift was made only in the coefficients and the choice of majorant. All shift variables supplied to Lemma 3 stayed in a fixed compact set.

We record the strip argument also used below. Let $Q_t(z)$ be holomorphic in $0\le\Re z\le L$, $|\Im z|\le TL/3$ and continuous jointly on the closed rectangle and the compact height support. Suppose it is bounded there by a fixed power of $T$ and that on both vertical sides
$E_T|Q_t(z)|^2\ll L^{k^2}(1+|z|)^D$.
For each $|h_0|\le TL/4$ and integer $b_0\ge D/2$, consider

$$
L^{-k^2} E_T\left|
e^{((z-ih_0)/L)^2}(1+z)^{-b_0}Q_t(z)
\right|^2.
$$

This is subharmonic by integration of the submean inequalities. The vertical boundary bounds are uniform since $|1+z|\gg1+|z|$ in this half-plane. On both horizontal edges the Gaussian after squaring has modulus at most $\exp(2-T^2/72)$. The maximum principle gives a uniform bound throughout. Evaluating at $\Im z=h_0$ gives
$E_T|Q_t(z)|^2\ll L^{k^2}(1+|z|)^{2b_0}$
on the narrower rectangle $|\Im z|\le TL/4$.

Apply this to $Q_t(z)=C_r(t) Z_t(z)$, which is polynomially bounded by §2.1 and the coefficient bounds. On the edge $\Re z=L$ the argument of zeta has real part $3/2$. There $Z_t$ is bounded absolutely and $E_T|C_r|^2\ll L^{r^2}$ by (17) and §5.2 with $k$ replaced by $r$, including $r=0$. Increase $D$ to at least $r^2-k^2$ to cover this edge. This proves (60) in the right half with $D_4=2b_0$. On the left use reflection and conjugation to replace $Z_t(z)$ by $Z_t(-\bar z)$ in absolute value at a cost $\ll e^{-\Re z}$. Indeed integrate the real part of (10) from the critical line at the shifted height $t+\Im z/L\asymp T$. The modulus of $\chi$ starts at 1 and the real part of its logarithmic derivative is $-L+O(1)$. This proves (60).

Choose $2B>D_4+2$, $B>1$. For $t$ on the support of the weight put

$$
D_Z(t)=\sup_{|\Re z|\le 7L/8,\ |\Im z|\le TL/8}
\frac{|Z_t(z)|\exp(-\max(0,-\Re z))}{(1+|z|)^B}.
$$

On each unit disk about such a point the two real weights vary by bounded factors, and the disk lies in the rectangle of (60) for all sufficiently large $T$. Apply the submean inequality to $|Z_t|^2$, bounding the weighted disk integral by the integral over that larger rectangle. This gives the same bound for the supremum squared. By (60), Fubini and convergence of the plane integral of $(1+|z|)^{D_4-2B}$,

$$
E_T[|C_r(t) D_Z(t)|^2]\ll L^{k^2}.
$$

The supremum is measurable by continuity on the compact rectangle. Keep $\mathcal G$ and all the earlier constants fixed. As in (53), the additional condition $|C_r(t)|D_Z(t)\le K_Z |C_k(t)|$ fails with $\omega$-probability $O(K_Z^{-2})$. Take $K_Z$ large enough that this costs at most $p_0/16$. Thus at least $3p_0/16$ remains. At a witness $\gamma=t+u/L$ as in §7.2, (39), (53) and (54) yield

$$
D_Z(t)\ll V(t)^{-1}\ll |\zeta'(\rho)|/L .
$$

Replacing $z$ in $Z_t$ by $z+iu$ for $z$ in (57) stays in the rectangle for $D_Z(t)$ since $|u|<H$. This translation multiplies the polynomial weight by at most $(1+H)^B$ without changing the exponential. This proves (57) for every witness for some fixed $A$. The covering proof of §7.3 uses only a fixed positive lower probability, so it gives the same order on the restricted sets. Their upper bounds follow by inclusion.

### 8.2. Consequences for distances

For (58) apply Jensen's formula to $L\zeta(\rho+z/L)/(z\zeta'(\rho))$, with removable value 1 at zero. The circle mean of $\max(0,-\Re z)$ is $R/\pi$. The other terms contribute at most $\log A+B\log(1+R)-\log R$. Boundary zeros may be included by continuity, or by increasing radii to $R$ from below. The formula also follows by removing each interior zero by the disk factor of §4.5 and using the harmonic mean property, first at any positive radius with zero-free boundary. The unsimplified bound holds below radius 1 as well, which covers the limiting argument at 1. Consequently the number of other zeros in $L|\rho'-\rho|\le R$ is $O_k(R)$ for $1\le R\le L/4$, by applying (58) at $2R$. Separation (1) handles distances below 1 in this scale. Summing over dyadic scales up to $L/4$ gives $O_{k,s}(1)$ in (59), taking the final radius to be $L/4$ if necessary.

For completeness there are $O(\log(2+|a|))$ zeros counted with multiplicity in $0\le\Re s'\le1$, $|\Im s'-a|\le1$ for real $a$. For large $|a|$ take disks of radii 3 and 4 at $2+ia$. Polynomial growth from §2.1 bounds the outer supremum, and the absolutely convergent inverse Euler product bounds the central modulus below. Use the disk argument of §4.5. Bounded $a$ follows by compactness. Zeros outside the closed strip are confined to the negative even integers, with multiplicity one by (7) and the Euler product. Thus for $Y\ge1/4$ there are $O((1+Y)\log(2+T+Y))$ zeros in $|\rho'-\rho|\le 2Y$. Putting $Y=2^j/4$ for $j\ge0$ and summing the dyadic annuli costs $\ll_s L^{-s}\sum_{j\ge0}2^{j(1-s)}(L+j+1)\ll_s L^{1-s}$ in (59). This proves the claims.

### 8.3. Comparison with the families of Yizhe Sun

This comparison alone assumes RH. To distinguish the two uses of the subscript 2 in [Sun, (1.2) and p. 3](https://doi.org/10.5281/zenodo.25082711), put $L_T=\log(T/(2\pi))$ and $u_{\rho'}=(\gamma-\gamma')L_T/(2\pi)$. For simple centers $T<\gamma\le 2T$ use the two tests

$$
\begin{aligned}
\mathcal B^{\rm prod}_2(C_0)\quad &\prod_{\rho'\ne\rho}
 (1+|u_{\rho'}|^{-2})^{m(\rho')}\le C_0,\\
\mathcal B^{\rm sum}_{2q}(C_0)\quad &\sum_{\rho'\ne\rho}
 m(\rho')|u_{\rho'}|^{-2q}\le C_0,\qquad 1/2<q\le1.
\end{aligned}
$$

Here $\rho'$ ranges over all other distinct nontrivial zeros, with $m(\rho')$ their multiplicities. Under RH the complex distance is the ordinate distance, and $L_T\ge L/2$ for large $T$. Thus if $K_{k,s}$ bounds (59), put $U_{k,s}=(4\pi)^s K_{k,s}$. Every zero selected by Theorem 7 belongs to the sum family for $C_0\ge U_{k,2q}$. The logarithm of the product is bounded by $U_{k,2}$ since $\log(1+x)\le x$ for $x\ge0$. Consequently all these centers belong to the product family for

$$
 C_0\ge C_*(k)=\max(2,\exp U_{k,2}).
$$

If we also take the upper bound in Sun, Theorem 1.1 (1), equation (1.5), as an input, then for $0<k\le1$ and each such fixed $C_0$,

$$
 \sum_{\rho\in\mathcal B^{\rm prod}_2(C_0)}|\zeta'(\rho)|^{-2k}
 \asymp_{k,C_0} T L^{(1-k)^2}.
$$

The lower bound follows from Theorem 7 with $v=0$, using the open dyadic interval inside the half-open one. The upper bound for the entire product family in this comparison is the cited external input. The unconditional upper bound in §10 concerns a different family.

## 9. Local zero counts around the selected zeros

**Theorem 8.** In Theorem 7 we can impose two more conditions with constants depending only on $k$. Simultaneously for $1\le R\le TL/100$ and $-R\le y_1\le y_2\le R$ we require

$$
N_\gamma(y_1,y_2)=\frac{1}{2\pi}\int_{\gamma+y_1/L}^{\gamma+y_2/L}
                  \log\frac{v}{2\pi}\,dv+O_k(\log(2+R)).
\tag{61}
$$

Here $N_h(y_1,y_2)$ counts all nontrivial zeros with multiplicity in the half-open ordinate interval $(h+y_1/L,h+y_2/L]$. For $1\le R\le L$ the integral term including its coefficient is $(y_2-y_1)/(2\pi)+O(1)$.

For **every** nontrivial zero $\rho'=\beta'+i\gamma'$ we also require

$$
L|\beta'-1/2|\le A_1\log(2+|L(\gamma'-\gamma)|).
\tag{62}
$$

In particular no RH or simplicity hypothesis on the other zeros is needed. The second conclusion places the nearby zeros in a logarithmically widening strip. Equation (61) has a main term that dominates the error for symmetric intervals as $R\to\infty$ throughout the stated range. This is a local count around a selected family of centers. No assertion for typical heights outside the selection follows.

For comparison, [Maples and Rodgers, Theorem 1.2](https://arxiv.org/abs/1404.3080v2) obtain a central limit theorem for linear statistics of zeros at a uniformly sampled height, including interval counts on scales $2\pi n(T)/L$ with $n(T)\to\infty$ and $n(T)=o(L)$. See also [Fan, Theorem 1.5](https://arxiv.org/abs/2612.25550v1) for convergence in distribution of a centered zero measure in a dual space. Our centers are simple zeros supporting the moment bound. Each such center satisfies all the tests, including those on scales comparable to $1/L$.

### 9.1. An approximation to the inverse

Fix a real $g_1\in C_c^\infty(\mathbb R)$ equal to 1 on $[0,1/8]$ and zero on $[1/4,\infty)$. Write

$$
M_t^+(z)=\sum_n\mu(n)n^{-1/2-it-z/L}g_1(\log n/L).
$$

This has length at most $T^{1/4}$. With $\delta=1/32$ we claim on $0\le\Re z\le L,\ |\Im z|\le TL/4$ that

$$
\begin{aligned}
E_T|C_{k-1}(t)M_t^+(z)|^2
&\ll L^{k^2}(1+|z|)^{D_5},\\
E_T|C_k(t)(Z_t(z)M_t^+(z)-1)|^2
&\ll L^{k^2}(1+|z|)^{D_5}e^{-2\delta\Re z}
\end{aligned}
\tag{63}
$$

for some fixed $D_5$. First work at $z=ih$ with $|h|\le TL/3$. The first line follows directly from (43) and its proof with $g_1$ instead of $f$ and $a+ih$ instead of $a$ in $u_a$. The transform is still $\widehat g_1(a)$, so integration gives at most polynomial growth in $1+|h|$. The off-diagonal estimates in (17) are uniform in these rotations.

For the second line at $ih$ it suffices by (38) to estimate the mean square of the full product $C_k Z_t M_t^+$ before subtraction. Translate the height as in (60), rotating $C_k$ and leaving the mollifier at the new height. Use Lemma 3 with the enlarged weight and bounded independent shifts, twisting by $C_k(u-h/L)M_u^+(0)$ and its conjugate. The length exponent is $\tau+1/4<0.26$ and the coefficient bound for (12) follows from the convolution majorants. As in (41), invert the two $g_1$ cutoffs in the main terms only, with variables $a,a'$ of common real part $c_2>2+2R_1$ where $R_1$ bounds the shift moduli. This allows independent unbounded imaginary parts on the two mollifiers.

Here are details of the diagonal estimate. On $p\le T^b$ the local degree-one coefficients on the two sides before block cuts, with square root weights removed, are

$$
B_1=-p^{-a/L}-k p^{-\sigma+ih/L},
\qquad B_2=-p^{-a'/L}-k p^{-\sigma-ih/L}.
$$

Consequently the three terms with maximum degree 1 in the analogue of (41) give $1/p$ times

$$
B_1p^{-\beta}+B_2p^{-\alpha}+B_1B_2 .
$$

At vanishing shifts and damping this is $k^2-1$ before division by $p$. With the actual parameters the difference from $k^2-1$ is

$$
\ll_{k,R_1}
(1+c/b)\frac{\log p}L+
\sum_{\xi\in\{a,a',h\}}\min(2,|\xi|\log p/L).
$$

The bound follows by replacing each bounded factor in turn. The higher degrees cost $O_{k,R_1}(p^{-2})$, and the cut errors in the blocks are $O_{k,R_1}(q^{-m_j})$ by (37), marking only occurrences from the truncated polynomial $C_k$. The shifts of the Möbius terms do not increase the absolute majorants. All these estimates hold also with $(-\beta,-\alpha)$ replacing $(\alpha,\beta)$. Above $T^b$ only the two Möbius factors occur, so each local sum is $1+O(p^{-1-(c_2-R_1)/L})$. The product of the absolute majorants in this range is bounded in terms of $b,c_2,R_1$ by the dyadic split in $\log p$ following (43). This gives absolute convergence for extending the coefficient sums under inversion at each $T$, as in §3.2. In particular one may first restore the cutoffs term by term, giving zero on all the additional indices.

Exponentiating positive block upper bounds as in (42) and using (35) and the split after (43) for each of the three new errors gives

$$
\ll L^{k^2-1}(2+|a|+|a'|+|h|)^{O(1)}
$$

for the internal sum, with all fixed parameters allowed. The block upper majorants before cut errors are bounded below by a positive constant even if $k^2-1<0$, since $S_j\ll1$. Integrate the rapidly decreasing transforms, multiply by the outside zeta factor $O(L)$ away from the cancelling poles, and pass across the poles by the same maximum principle as in §5.4. This proves the bound on the imaginary axis.

For the right edge $\Re z=L$, absolute convergence gives $|M_t^+(z)|\ll1$. Since the coefficients coincide with those of the reciprocal through $T^{1/8}$, the absolutely convergent Euler series gives

$$
|Z_t(z)M_t^+(z)-1|\ll\sum_{n>T^{1/8}} n^{-3/2}\ll T^{-1/16}.
$$

The norms of the $C$ factors are at most fixed powers of $L$. Thus multiplying the second product by $e^{\delta z}$ still leaves polynomial bounds in $1+|z|$ relative to $L^{k^2}$ for the two squared means on this edge. On horizontal edges $|\Im z|=TL/3$ in the right half strip all factors are at most polynomial in $T$. Apply the centered Gaussian and subharmonic maximum principle argument of (60) to both products, including the exponential multiplier on the second one. This proves (63).

### 9.2. A lower bound to the right

We may use a larger $B$ in the estimates below. This decreases the old suprema and we retain all prior tests with their original constants. Use the suprema

$$
\begin{aligned}
D_M(t)&=\sup_z |M_t^+(z)|(1+|z|)^{-B},\\
D_E(t)&=\sup_z |Z_t(z)M_t^+(z)-1|e^{\delta\Re z}(1+|z|)^{-B}
\end{aligned}
$$

over $1\le\Re z\le 3L/4,\ |\Im z|\le TL/8$. They are measurable by continuity and compactness. The unit disk argument following (60) with $2B>D_5+2$ gives

$$
E_T\big[|C_{k-1}(t)D_M(t)|^2+|C_k(t)D_E(t)|^2\big]\ll L^{k^2}.
$$

On the good set of §8.1 impose $|C_{k-1}(t)|D_M(t)+|C_k(t)|D_E(t)\le K_M |C_k(t)|$. As in (53) this costs $O(K_M^{-2})$ in $\omega$-probability. Take $K_M$ sufficiently large that the cost is at most $p_0/16$, leaving at least $p_0/8$. On the surviving set (39) shows $D_M(t)\ll V(t)$ and $D_E(t)\ll1$. No division by a vanishing $C$ is needed since (39) gives positive lower bounds there.

Let

$$
F_\rho(z)=L\zeta(\rho+z/L)/\zeta'(\rho).
$$

The upper bound (57) holds by our choice of the good set. For the lower bound put $z=x+iy$. In (63) and the two suprema use $z+iu$ with $\gamma=t+u/L$ and $|u|<H$. Thus for $1\le x\le L/2,\ |y|\le TL/10$ the approximation error is at most $C(1+|z|)^B e^{-\delta x}$. It is below $1/2$ whenever $x\ge C_1\log(2+|y|)$ for a sufficiently large fixed $C_1$, since $(1+|z|)^B\le (1+x)^B(1+|y|)^B$. The bound for $D_M$ then yields $|\zeta(\rho+z/L)|\gg (1+|z|)^{-B}V(t)^{-1}$. Using (54) we have proved

$$
(1+|z|)^{-B}\ll |F_\rho(z)|\ll (1+|z|)^B
\quad(C_1\log(2+|y|)\le x\le L/2,\ |y|\le TL/10).
\tag{64}
$$

This proves (62) for those ordinates, since the functional equation and conjugation reflect the zeros across the critical line in this region. All tests so far hold at every witness with constants independent of $T$.

### 9.3. A short approximation for the logarithmic derivative

Put $\lambda_n=\log n/L$, $X=3L/4$, $\delta=1/32$ as above, and set

$$
P_t^+(z)=\sum_{n\le T^{1/8}}\frac{\Lambda_0(n)}L n^{-1/2-it-z/L},
\qquad
H_t(z)=Z_t'(z)M_t^+(z)+P_t^+(z).
$$

Primes on $Z_t$ denote differentiation in the scaled complex variable. We claim

$$
E_T|C_k(t)H_t(z)|^2
\ll L^{k^2}(1+|z|)^{D_6}e^{-2\delta\Re z}
\quad(0\le\Re z\le L,\ |\Im z|\le TL/4)
\tag{65}
$$

for a fixed $D_6$. In the proof of the second line of (63) on the imaginary axis, keep $M_t^+(ih)$ fixed and replace $Z_t(ih)$ by $Z_t(ih+w)$ throughout the full product, $|w|\le1$. The argument there already permits those two independent bounded shifts on zeta, using $w$ and $\bar w$ after the maximum principle. Thus Cauchy's formula in $w$ and Cauchy–Schwarz on its unit circle give the required mean square bound for the first summand at $ih$.

For the second summand we record a diagonal majorant. Write $Y_p$ for independent variables uniform on the unit circle. Put

$$
U=\prod_{p\le T^{1/8}}(1-Y_p/\sqrt p)^{-|k|}.
$$

The absolute coefficients of $C_k$ are bounded by those of $U$, which are nonnegative, by the binomial expansion and $b<1/8$. Its square norm is
$\mathbb E |U|^2=\prod_{p\le T^{1/8}}(1+k^2/p+O_k(p^{-2}))\ll_k L^{k^2}$
by (35). Write $\mathbb E_*$ for expectation with density $|U|^2/\mathbb E|U|^2$. The variables are still independent, with $|\mathbb E_*Y_p|\ll_k p^{-1/2}$ since the single-prime density differs uniformly from 1 by $O_k(p^{-1/2})$. For any Dirichlet polynomial $J$ on these primes and any positive integer $d$,

$$
\|C_k J^d\|^2\ll_k L^{k^2}\mathbb E_* |J^\#|^{2d}.
\tag{66}
$$

Here $J^\#$ replaces the coefficients by their moduli and the phases by the independent multiplicative variables. Indeed take absolute values in each coefficient convolution before squaring, then use §2.5. Absolute convergence for each finite prime set permits the infinite powers in $U$.

For $J=P_t^+(ih)$ the prime powers of degree at least two in $J^\#$ contribute $O(1)$ pointwise since $\sum_{p\le T^{1/8}}\lambda_p/p\ll1$ by (35). The prime part has expectation $O_k(1)$ by the bound for $\mathbb E_*Y_p$ and variance at most $\sum_{p\le T^{1/8}}\lambda_p^2/p\ll1$. Thus (66) with $d=1$ and (17) give the desired estimate, uniformly in $h$.

On $\Re z=L$, the absolutely convergent Dirichlet series for $Z_t'(z)/Z_t(z)$ begins with $-P_t^+(z)$ by the Euler product. The tail is
$\ll\sum_{n>T^{1/8}}(\log n)n^{-3/2}/L\ll T^{-1/16}$.
The right edge estimate in (63) and boundedness of $Z_t'/Z_t$ there give $H_t(z)\ll T^{-1/16}$. On the two horizontal sides at heights $\pm TL/3$ all factors are polynomially bounded in $T$, using Cauchy's formula for the derivative. Apply the centered Gaussian argument of §8.1 to $C_k(t)e^{\delta z} H_t(z)$. This proves (65).

As for $D_E$, take the supremum of $|H_t(z)|e^{\delta\Re z}(1+|z|)^{-B}$ for $1\le\Re z\le X,\ |\Im z|\le TL/8$, increasing $B$ to have $2B>D_6+2$ as well. The second moment under $\omega$ is bounded by (38) and (65). Imposing an adequate fixed upper bound costs at most $p_0/32$ in probability. On the remaining set write $z=x+iy$. As in §9.2,

$$
|Z_t(z)M_t^+(z)-1|+|H_t(z)|\ll_k (1+|z|)^B e^{-\delta x}.
$$

By the bounds for $D_Z,D_M$ before translation to the witness, and Cauchy's formula for $Z_t'$ on a unit circle, we also have
$|Z_t'(z)M_t^+(z)|\ll_k(1+|z|)^{2B}$
for $2\le x\le X$, $|y|\le TL/9$. The margin between $X=3L/4$ and $7L/8$ in the definition of $D_Z$ permits the unit circle here. In particular for all $2\le x\le X$, $|y|\le TL/9$ and $x\ge C_2\log(2+|y|)$ with $C_2$ sufficiently large we have $|Z_t M_t^+-1|\le1/2$. Using
$Z_t'/Z_t+P_t^+=H_t+(Z_t'/Z_t)(1-Z_t M_t^+)$
gives, after increasing $C_2$,

$$
\left|Z_t'(z)/Z_t(z)+P_t^+(z)\right|\ll_k e^{-\delta x/2}.
\tag{67}
$$

This uses $(1+|z|)\le(1+x)(1+|y|)$ and $|Z_t'/Z_t|\le2|Z_t'M_t^+|$ there.

### 9.4. Differences of horizontal integrals

Here $R$ indexes dyadic scales at the sampled height, before passing to the final interval in (61). For dyadic $R=2^j$ put $A_0=\log(2+R)$, $a=C_3 A_0$ with $C_3$ a sufficiently large fixed constant. Take $R\ge R_0$ with a fixed large $R_0$ and $a\le L/16$. We prove that, at further cost at most $p_0/32$ in $\omega$-probability, we have simultaneously for every such $R$ and all integers $|y|\le R$,

$$
\left|\int_a^X\left(P_t^+(x+iy)-P_t^+(x)\right)\,dx\right|\ll_k A_0 .
\tag{68}
$$

It is essential here that the contributions at two heights are subtracted. For $n=p^l$ the coefficient multiplying $n^{-1/2-it}$ in this difference is

$$
b_n=\frac1l(e^{-a\lambda_n}-e^{-X\lambda_n})(e^{-iy\lambda_n}-1).
$$

The powers with $l\ge3$ contribute $O(1)$ absolutely. The squares contribute $O(A_0)$ by (35), since

$$
\sum_{p\le T^{1/8}}\frac{\min(2,2R\lambda_p)}p\ll A_0
\tag{69}
$$

by splitting at $\lambda_p=1/R$ as in §8.1. If the split falls below the first prime then $R\gg L$ and the bound follows directly from (35).

We describe the high moment estimate for the prime part. For any block $\mathcal I$ of primes with $\lambda_p\le u\le1/8$, put

$$
J(t)=\sum_{p\in\mathcal I} b_p p^{-1/2-it},\qquad
d=\lfloor1/(8u)\rfloor,\qquad
M_1=\sum_{p\in\mathcal I}\frac{|b_p|}{p},\quad
M_2=\sum_{p\in\mathcal I}\frac{|b_p|^2}{p}.
$$

We have $1/(16u)\le d\le1/(8u)$. For each nonempty block, (17), (38) and (66) give

$$
E_\omega |J|^{2d}\le
C_4\left(C_4(M_1+\sqrt{d M_2})\right)^{2d}+O(T^{-10})
\tag{70}
$$

for a fixed $C_4\ge1$. In fact the length of $C_k J^d$ is at most $T^{\tau+1/8}$ and the sum of absolute coefficients is bounded by a fixed power of $T$. To see the latter for $J^d$, bound it by $(4T^{u/2})^d$ and use $uL\ge\log 2$ for a nonempty block. This verifies the uniformity needed for a growing moment in (17).

For the diagonal in (66), the mean of $J^\#$ under $\mathbb E_*$ is $O_k(M_1)$. The centered sum has $2d$-norm $O(\sqrt{dM_2})$. Indeed each real or imaginary part of a centered summand has mean zero and lies in $[-h_p,h_p]$, with $h_p=2|b_p|/\sqrt p$. By convexity its exponential moment at real $v$ is at most $\cosh(v h_p)\le e^{v^2 h_p^2/2}$. By independence, optimizing $v$ and taking both tails and both components bounds the probability of modulus exceeding $s$ by $4e^{-s^2/(16M_2)}$ when $M_2>0$. Integrating gives a $2d$-th moment at most $4(16 M_2)^d d!$. The zero case is immediate. The triangle inequality proves (70).

Use the first block $\lambda_p\le 1/A_0$, with $u=1/A_0$, assuming $A_0>8$. Both $M_1,M_2$ are $O(A_0)$ by (69), and $A_0/16\le d\le A_0/8$. By (70), for a sufficiently large fixed $K$ the probability of $|J|>K A_0$ is $O(e^{-8A_0}+T^{-10})$.

Use successive doublings of $u$ up to $1/8$, stopping at that endpoint even if a doubling would overshoot. The new primes in each step have $u/2<\lambda_p\le u$ with $u$ now the new endpoint. By (35) the sum of $1/p$ on each block is bounded. Therefore $M_1\ll e^{-au/2}$ and $M_2\ll e^{-au}$, since $|b_p|\le 2e^{-au/2}$. The base $C_4(M_1+\sqrt{dM_2})$ in (70) is at most $K A_0 e^{-au/2}$ on increasing $K$, since $d\le A_0/8$. Apply (70) at threshold $K A_0 e^{-au/4}$. The first term divided by the threshold to the power $2d$ is at most

$$
C_4 e^{-dau/2}\le C_4 e^{-a/32}\le C_4 e^{-8A_0}
$$

if $C_3\ge256$. In dividing the remainder we lose at most $e^{dau/2}\le e^{a/16}\le T^{1/256}$. The thresholds sum to $O_k(A_0)$ since $au$ starts at least at $C_3$ and doubles apart from the possible final step.

There are $O(1+\log A_0)$ blocks and $O(R)$ heights for each dyadic $R$. The sum of the errors involving $e^{-8A_0}$ is arbitrarily small by taking $R_0$ large. Those from $T^{-10+1/256}$ give $o(1)$ since $a\le L/16$ implies $R\le T^{1/(16C_3)}$. This proves (68) as claimed, leaving at least $p_0/16$ in $\omega$-probability.

### 9.5. Counting with multiplicity

First work relative to $t$. We may discard the null set on which some $t+j/L$ for integer $j$ is the ordinate of a nontrivial zero, by absolute continuity of $\omega$. For integers $-R\le y_1<y_2\le R$, take the positively oriented rectangle $[-X,X]+i[y_1,y_2]$ for $Z_t$. We allow heights $|y_i|\le TL/15$ in the following boundary observations. Its vertical sides are outside the critical strip, the heights are positive and comparable to $T$, and the scaled zeta function has no pole in or on the rectangle. Thus all zeros at these heights are accounted for.

On the right side the real part of the zeta argument is $5/4$. The absolutely convergent Euler logarithm there is bounded, so the net argument change is $O(1)$ regardless of the length of the side. On the left, reflection gives the conjugate of the value on the right times $\chi$ at the left point. The change from the conjugate is $O(1)$. Traversing downwards, (10) gives for the change from $\chi$

$$
\int_{t+y_1/L}^{t+y_2/L}\log\frac{v}{2\pi}\,dv+O(1),
$$

since the integrated error is $O((y_2-y_1)/(TL))$. Also (10) shows that on any horizontal part the change in argument of $\chi$ is $O(1/T)$, by taking the imaginary part in the real direction. In particular the changes on the parts $-X\le x\le-a$ equal the changes on the respective parts $a\le x\le X$ up to $O(1/T)$. Conjugation and direction reversal cancel.

Take now the dyadic scales of (68), choosing $C_3\ge C_2$ as well. By (67) the combined net argument change on the two horizontal pieces $a\le x\le X$ is

$$
\Im\int_a^X \left(P_t^+(x+iy_2)-P_t^+(x+iy_1)\right)\,dx+O_k(1)
=O_k(A_0).
$$

Indeed the error bound is integrable, and (68) applies at both ordinates. The subtraction in (68) avoids a separate bound for either long integral.

It remains to bound the change along $[-a,a]+iy_j$ for $j=1,2$. Use $G(w)=V(t)Z_t(w+iy_j)$. At $w=a$ the estimate $|Z_t M_t^+-1|\le1/2$ and $D_M\ll V(t)$ give $|G(a)|\gg_k(2+R)^{-B'}$ for some fixed $B'$. On $|w-a|\le3a$ the bound $D_Z\ll V(t)^{-1}$ gives $|G(w)|\ll_k(2+R)^{B''}$ for some fixed $B''$, since $4a\le L/4$, $|\Im w+y_j|\le 3a+R\le TL/8$ and $e^{2a}=(2+R)^{2C_3}$. Set $\phi=\arg G(a)$ and consider

$$
\frac{e^{-i\phi}G(w)+ e^{i\phi}\overline{G(\bar w)}}{2}.
$$

It is holomorphic on the disk, with central value $|G(a)|$ and the same supremum bound. The disk argument of §4.5 with radii $2a,3a$ gives $O_k(A_0)$ zeros on the segment $[-a,a]$. Between consecutive zeros of this rotated real part the values of the rotated $G$ stay in one open half-plane. Each such interval, including the two end intervals when present, contributes net change of absolute value at most $\pi$ by continuity because $G$ is nonzero on the segment. The argument change on the whole segment is therefore $O_k(A_0)$. Applying the argument principle proves (61) relative to $t$ for these scales and integer endpoints.

For larger scales a bound $O(L)$ in place of $O_k(A_0)$ is always available for $|y_j|\le TL/15$. Indeed estimate each entire horizontal side by the same rotated real part argument, now using $Z_t(w+iy_j)$ on the disk about $X$ with radii $2X,3X$. The central modulus is bounded below by absolute convergence of the inverse series, and the outer supremum is polynomial in $T$ by §2.1 on a fixed real strip. There are $O(L)$ crossings to bound. The two vertical side estimates are unchanged. Where $C_3\log(2+R)>L/16$ this suffices for logarithmic discrepancy.

Finally replace $t$ by any witness $\gamma=t+u/L$ with $|u|<H$. For real $-R\le y_1\le y_2\le R$, $1\le R\le TL/100$, bound the count from above and below by rounding $y_i+u$ outwards and inwards to integers. When the inward interval is empty use zero as the lower bound. The new integrals including the factor $1/(2\pi)$ differ from the desired one by $O(1)$, also when the interval is too short for inward rounding. Use the first dyadic scale at least $\max(R_0,R+H+2)$, which is at most $TL/15$ for large $T$. Its logarithmic error is $O_k(\log(2+R))$. This gives (61) simultaneously, including at endpoints containing zeros. The same bracketing works with either endpoint convention since the grid has no zeros. For (62) we used (64) up to $|y|=TL/10$. Beyond this range $L|\beta'-1/2|\le L/2\ll\log(2+|y|)$ for every nontrivial zero. This finishes the proof, since §7.3 needs only a fixed positive remaining probability and the upper moment bound persists by inclusion.

## 10. Two-sided order under tests on the zeros alone

**Theorem 9.** Fix $0<\theta<1$, $C\ge1$, $0<d<1$. Let $\mathcal A_\theta(C,d)$ consist of the simple zeros $\rho=1/2+i\gamma$, $T<\gamma<2T$, at complex distance at least $d/L$ from every other zero, satisfying the following two tests. Write $v'=L(\gamma'-\gamma)$ and $r'=L(\beta'-1/2)$ for the coordinates of any nontrivial zero $\rho'=\beta'+i\gamma'$, including the center. For all $1\le R\le L^2$, $-R\le y_1\le y_2\le R$, and all zeros with $|v'|\le L^2$, require

$$
\begin{aligned}
\left|N_\gamma(y_1,y_2)-\frac1{2\pi}
 \int_{\gamma+y_1/L}^{\gamma+y_2/L}\log\frac{v}{2\pi}\,dv\right|
 &\le C(2+R)^\theta,\\
|r'| &\le C(2+|v'|)^\theta.
\end{aligned}
\tag{71}
$$

Then for all fixed real $k,v$,

$$
\sum_{\rho\in\mathcal A_\theta(C,d)}
 |\zeta(2\rho)|^{2v}|\zeta'(\rho)|^{-2k}
 \ll_{k,v,\theta,C,d} T L^{(1-k)^2}.
\tag{72}
$$

For each fixed $k,\theta$ this is a two-sided order estimate for all sufficiently large fixed $C$ and sufficiently small fixed $d$, with thresholds independent of $v$. Indeed Theorem 8 gives the lower bound on a subset because $L^2\le TL/100$ for large $T$ and $\log(2+R)\ll_\theta(2+R)^\theta$. Thus a logarithmic error in (71) also suffices for two-sided order with suitable constants. The set in (72) has no derivative band, numerator bound or Dirichlet polynomial test. Under RH the second condition in (71) is automatic. The estimate (72) assumes no global hypothesis on the zeros.

### 10.1. Growth from the geometry of the zeros

This proof starts afresh from (71), separation and simplicity. Put $Y=L^2$, $z=x+iy$ and $F_\rho(z)=L\zeta(\rho+z/L)/\zeta'(\rho)$. We prove for a sufficiently large constant $A$ depending on $\theta,C$ that in the region

$$
A(2+|y|)^\theta\le x\le L,\qquad |y|\le Y/2
\tag{73}
$$

the function is nonzero and satisfies

$$
\big|\log|F_\rho(z)|\big|\ll_{\theta,C,d}
 (2+|z|)^\theta\log(2+|z|).
\tag{74}
$$

Nonvanishing follows already from (71) if $A>C$.

We give a local derivation of the logarithmic derivative formula needed here. Use the completion $\Lambda(s)=G(s)\zeta(s)$ in (7) and put
$J(z)=\Lambda(\rho+z/L)/G(\rho)$.
It is holomorphic for $|z|\le 5Y$ and satisfies $|J(z)|=|J(-\bar z)|$. On this disk $\log|J|\le O(Y)$. In fact the arguments of the gamma functions stay in a closed sector away from the negative real axis and have modulus comparable to $T$. By (9) the change in the log modulus of the gamma factor is $O(L^2)$ on integrating over distances $O(L)$ in the original variable. For $\Re s\ge1/2$ use (8) with $N=\lfloor T^2\rfloor$ for a polynomial upper bound on $|\zeta|$ uniform even as $\Re s$ increases. For smaller real parts use reflection. Also $\log|J(L)|\ge -O(L)$ by absolute convergence at $3/2+i\gamma$ and (9).

There are $O(Y)$ zeros in $|z|\le2Y$ by the unit interval count in §8.2 over $O(L)$ unit intervals. Form the polynomial
$P(z)=\prod_{|w|\le2Y}\big((z-w)/Y\big)$
over these zeros, each factor understood as $(z-w)/Y$ and with multiplicities. On $|z|=4Y$ every factor has modulus at least 2, so $\log|J/P|\le O(Y)$ inside by the maximum principle. The function $h=\log|J/P|$ is harmonic on $|z|<2Y$, symmetric in $x$, and $h(L)\ge -O(Y)$ since $|P(L)|\le 3^{O(Y)}$. Thus $|h|\ll Y$ on $|z|\le 3Y/2$. For instance apply the Poisson formula on the circle of radius $7Y/4$ to $K Y-h$ with $K$ large. At $L$ and at every point of the smaller disk the Poisson kernels are comparable to their values at zero. Differentiating the Poisson formula on disks of radius $Y/4$ now gives $|\partial_x^2 h|\ll 1/Y$ for $|z|\le Y$. Hence $\partial_x h=O(|x|/Y)$ there since it vanishes at $x=0$. Symmetry of $|P|$ follows from that of the zero multiset.

Write $K_x(s)=x/(x^2+s^2)$. Subtract the gamma derivative using (9) or (10). For $0\le x\le L$, $|y|\le Y/2$, away from the zeros we obtain

$$
\partial_x\log |F_\rho(x+iy)|
 = \sum_{-Y<v'\le Y} K_{x-r'}(y-v')-\tfrac12+O(1/L).
\tag{75}
$$

In this formula the fraction defining $K$ is used for either sign of its subscript wherever the denominator is nonzero. The gamma term is $-\tfrac12\log((\gamma+y/L)/(2\pi))/L+O(1/(TL))$. All zeros with $-Y<v'\le Y$ are included in $P$ because $|r'|\le L/2$. All zeros of $P$ with $v'=-Y$ are treated among the additional zeros. Each additional zero of $P$ contributes $O(L/Y^2)$, so discarding them costs $O(1/L)$. All errors are uniform.

Set
$D(x,y)=\sum_{-Y<v'\le Y}K_{x-r'}(y-v')-\tfrac12$.
We will use

$$
\begin{aligned}
|D(x,y)|&\ll (2+|y|+x)^\theta/x+1/L,\\
|\partial_y D(x,y)|&\ll (2+|y|+x)^\theta/x^2+1/(Lx)
\end{aligned}
\tag{76}
$$

throughout (73). To verify this put $S=2+|y|+x$. On $|v'-y|\le x$ or the annuli $w/2<|v'-y|\le w$ for $w=2^j x,\ j\ge1$, use $w=x$ for the central part. The number in each part intersected with $-Y<v'\le Y$ is $O(w)$ by (71). For instance use the containing interval $(y-2w,y+2w]$ clipped to $(-Y,Y]$, taking $R=\min(Y,2+|y|+2w)$. The density in scaled coordinates is bounded and $(2+|y|+w)^\theta\ll w$ under (73).

For $j=0,1$ the change in $\partial_y^j K$ on replacing $x-r'$ by $x$ is
$O(|r'|w^{-2-j})$
in such a part. In the central part $|r'|\le C(2+|y|+x)^\theta\le x/2$ on taking $A$ sufficiently large, using $\theta<1$ and $x\ge A(2+|y|)^\theta$. In the other parts the imaginary separation alone suffices, by differentiating the kernel. Summing using (71) gives
$O(\sum_{w=x,2x,\ldots}(2+|y|+w)^\theta/w^{1+j})=O(S^\theta/x^{1+j})$.

For the kernels with subscript $x$, replace the counting measure on $(-Y,Y]$ by
$g(v)\,dv=\log((\gamma+v/L)/(2\pi))\,dv/(2\pi L)$.
The signed cumulative difference from zero to $v$ (using half-open intervals, with a minus sign for $v<0$) is $O((2+|v|)^\theta)$ by (71). Integration by parts gives error $O(S^\theta/x^{1+j})$. Indeed the boundary terms are $O(Y^{\theta-1-j})$ and the integral of
$(2+|v|)^\theta/(x+|v-y|)^{2+j}$
has the asserted bound by the same dyadic decomposition. This use of the primitive includes any atom at zero and skips the left endpoint $-Y$ as required in (75). Replacing $g$ by $1/(2\pi)$ costs $O(1/(Lx^j))$ by the integral of the absolute kernel or its derivative. Extending the constant density to the real line costs $O(x/Y^{1+j})$, which is $O(1/(Lx^j))$. Its convolution equals $1/2$ for $j=0$ and zero for $j=1$. This proves (76).

To anchor the normalization put $a_0=A2^\theta$. We have $|\log|F_\rho(a_0)||\ll1$. To see this, remove the central factor and all the factors in $P$ with $|v'|\le 2a_0+2$ before integrating the logarithmic derivative along $[0,a_0]$. The central factor cancels in $F_\rho(z)/z$, whose value at zero is 1. Each other removed factor contributes $\log|(a_0-w)/w|=O(1)$ to the difference between endpoints. Indeed $d\le|w|\ll1$ by separation and (71), and $|a_0-w|\gg1$ by $a_0>C3^\theta+1$ for $|v'|\le1$ and by the imaginary separation otherwise. There are $O(1)$ such factors by (71). For the remaining zeros in (75) the absolute sum on the segment is

$$
\ll\sum_{\substack{-Y<v'\le Y\\ |v'|>2a_0+2}}(a_0+(2+|v'|)^\theta)/|v'|^2\ll1
$$

by dyadic summation and (71). The errors and gamma term are bounded as well. This argument uses the regularized function along the segment even if some removed zeros lie on it.

At $x=L$ the log moduli of $F_\rho(L+iy)$ and $F_\rho(L)$ differ by $O(1)$ by absolute convergence at real part $3/2$. Hence (75) gives

$$
\log |F_\rho(x+iy)|-\log |F_\rho(a_0)|
= \int_{a_0}^L D(u,0)\,du-\int_x^L D(u,y)\,du+O(1).
$$

Use (76) separately up to $\min(S,L)$, at cost $O(S^\theta\log S)$, including both lower limits since $x\ge a_0$. On the common part $S\le u\le L$ use the second line of (76) between $0$ and $y$, at cost
$O(|y|\int_S^L (u^{\theta-2}+1/(Lu))\,du)=O(S^\theta+1)$
when this part is present. This proves (74). In particular evaluation at $L$ shows

$$
\left|\log\left(\frac{|\zeta'(\rho)|}{L}\right)\right|
\ll L^\theta\log L=o(L).
\tag{77}
$$

### 10.2. Detecting the derivative by one polynomial

Fix real $k$. We construct a polynomial $B_k(t)$ of length at most $T^{1/8}$, with coefficients in modulus at most $d_{|k|}(n)n^{-1/2}$, such that uniformly on the entire tested family

$$
 |B_k(\gamma)|\asymp_{k,\theta,C,d}
 (|\zeta'(\rho)|/L)^{-k}.
\tag{78}
$$

Choose fixed $\theta<\alpha<1$ and $1/\alpha<b_1<\min(2,1/\theta)$, taking $\alpha>1/2$. Put $H_1=L^{b_1}$. We use a probability measure $\mu_1$ supported in $[\eta,2\eta]$, $\eta=1/16$, with transform

$$
\Phi(z)=\int e^{zu}\,d\mu_1(u),\qquad
|\Phi(s+it)|\ll
 \exp(2\eta\max(s,0)+\eta\min(s,0)-c_1 |t|^\alpha).
\tag{79}
$$

Indeed take the law of $\eta+\sum_{j\ge1}U_j$ with independent uniforms on $[0,h_j]$, $h_j=c_2 j^{-1/\alpha}$ chosen to sum to $\eta$. This measure has no atoms. Each factor beyond $e^{\eta z}$ is at most $e^{h_j\max(s,0)}$ by integration, and also at most $2e^{h_j\max(s,0)}/(h_j|t|)$ by evaluating the integral. For all $h_j|t|\ge4$ use the latter bound, gaining $1/2$ on $\gg |t|^\alpha$ indices for large $|t|$. Passage to the limit uses bounded support. This proves (79).

Take a large fixed real $D>a_0$ and set
$w_D(u)=e^{-Du}\mu_1([u,\infty))$.
Let

$$
 B_k(t)=\sum_n d_{-k}(n)n^{-1/2-it} w_D(\lambda_n).
$$

Thus the asserted length and coefficient bounds hold. Fourier inversion on the line $\Re z=L>D$ gives

$$
 B_k(\gamma)=\frac1{2\pi i}\int_{L-i\infty}^{L+i\infty}
 \zeta(\rho+z/L)^{-k}\frac{\Phi(z-D)}{z-D}\,dz .
\tag{80}
$$

Indeed $\Phi(z-D)/(z-D)=\int_{\mathbb R} w_D(u)e^{zu}\,du$ by integrating first over $u$ up to a point sampled from $\mu_1$. The function $w_D(u)e^{Lu}$ is continuous and integrable, and its transform is integrable by (79). Now use the absolutely convergent Euler expansion at real part $3/2$ with the Euler logarithm.

In the integral use the branch on the right and normalize by multiplying by $a_\rho^k$, $a_\rho=\zeta'(\rho)/L$, with any fixed choice of logarithm of $a_\rho$. The resulting zeta power $W_\rho(z)=a_\rho^k\zeta(\rho+z/L)^{-k}$ has modulus $|F_\rho(z)|^{-k}$. It extends holomorphically across the region between $x=L$ and
$x=A(2+|y|)^\theta$ for $|y|\le H_1$ by nonvanishing and simple connectivity. More precisely take the logarithm continued from the Euler side on this closed region and a sufficiently small open neighborhood. For large $T$ the region lies in (73) because $b_1<2$ and $b_1\theta<1$. On it,

$$
 |W_\rho(z)|^{\pm1}\le \exp(K(2+|z|)^\theta\log(2+|z|))
$$

with fixed $K$ by (74). On the full line $x=L$ the same bound with $L$ in place of $|z|$ holds on increasing $K$, by (77) and absolute convergence. The integral tails $|y|>H_1$ there are $o(1)$ after normalization by (79), since $H_1^\alpha/L\to\infty$. The same holds for the horizontal integrals at $\pm H_1$ in moving to the curved boundary, by (79) and $\theta<\alpha$.

We cross a single pole at $D$, with residue $W_\rho(D)$ since $\Phi(0)=1$. On the new curve, $|z-D|\ge1$ if $D$ is sufficiently large, and arc length is bounded by a constant times $dy$ in either half. By (79) and (74) the remaining normalized integral has modulus at most

$$
K_1 e^{-\eta D}\int_{\mathbb R}
\exp\left(K_2 (2+|y|)^\theta\log(2+|y|)-c_1 |y|^\alpha\right)\,dy
\ll e^{-\eta D},
$$

with constants independent of $D,T$. Since
$|W_\rho(D)|\ge\exp(-K(2+D)^\theta\log(2+D))$,
we may fix $D$ so large that the boundary bound is less than a quarter of this lower bound. The horizontal integrals and tails are smaller still for sufficiently large $T$. The residue also has a fixed upper bound. This proves (78) without requiring integer $k$ or a branch near the central zero.

### 10.3. The numerator and the sum

For all large real $u\asymp T$ we have

$$
 |\zeta(1+2iu)|+|\zeta(1+2iu)|^{-1}\ll L^{10}.
\tag{81}
$$

Indeed on the segment from real part 1 to 2 at height $2u$ or $4u$ we have $|\zeta|\ll L$, $|\zeta'|\ll L^2$ by (8) with $N=\lfloor T^2\rfloor$ and Cauchy's formula on circles of radius $1/L$ (the same bound for $\zeta$ holds on these circles). Let $\sigma_1=1+L^{-12}$. Expanding the logarithms by the Euler product, $3+4\cos s+\cos(2s)=2(1+\cos s)^2\ge0$ gives

$$
 1\le\zeta(\sigma_1)^3|\zeta(\sigma_1+2iu)|^4|\zeta(\sigma_1+4iu)|.
$$

Since $\zeta(\sigma_1)\ll L^{12}$ by integral comparison, the middle base is $\gg L^{-37/4}$. Moving to the line of real part 1 costs $O(L^{-10})$, which proves (81).

Choose an integer $m\ge\max(1,|v|)$, put $\xi=1/(16m)$, and use the polynomials $U,B$ of §6.3 with $X=T^\xi$. Outside a set of at most $T^{1-\xi/2}$ centers in $\mathcal A_\theta(C,d)$ we have

$$
 |\zeta(1+2i\gamma)-U(\gamma)|\le T^{-\xi/8},
 \qquad |U(\gamma)B(\gamma)-1|\le T^{-\xi/8}.
\tag{82}
$$

Indeed (52) applies unchanged with this $X$ and a smooth nonnegative weight in $t/T$ equal to at least 1 on $[1,2]$, supported in $[1/2,3]$, without normalization. Its proof uses $X^4<T^{1/2}$ and the dyadic estimates there for the remaining coefficients. Take suprema for $|h|\le1$ with $u=t+h/L$. Failure at a center forces the corresponding supremum squared to exceed $T^{-\xi/4}$ throughout the interval of radius $d/(3L)$ about that center. The intervals are disjoint by separation. Consequently the number of failures is $\ll TL T^{-3\xi/4+o(1)}\le T^{1-\xi/2}$ for large $T$. Equations (77) and (81) make their contribution to (72) at most $T^{1-\xi/2+o(1)}$.

At the remaining centers (82) and $|B(\gamma)|\ll L$ give $|\zeta(1+2i\gamma)B(\gamma)|\ge 1/2$. Hence

$$
 |\zeta(2\rho)|^{2v}\ll_v
 1+|U(\gamma)|^{2m}+|B(\gamma)|^{2m}.
$$

By (78) it remains to sum the squared moduli of the three polynomials $B_k$, $B_k U^m$, $B_k B^m$ and multiply the result by $L^{-2k}$. All have length at most $T^{1/8+2m\xi}=T^{1/4}$, and squared coefficient norm $\ll_{k,m} L^{k^2}$. Indeed as in (51) a coefficient majorant uses the local series
$(1-p^{-1/2}X_p)^{-|k|}(1-p^{-1}X_p^2)^{-m}$
at all $p\le T^{1/8}$. The local squared norm is $1+k^2/p+O_{k,m}(p^{-2})$ by the polynomial bounds on the binomial coefficients, so (35) suffices. The sum of absolute coefficients is polynomially bounded by Cauchy–Schwarz.

For each such polynomial the disjoint interval argument in §7.3, using (17) and the coefficient norm of the derivative bounded by $L$ times that of the polynomial, gives a sum of squares on our centers $\ll TL\cdot L^{k^2}$. The resulting bound $T L^{1+k^2-2k}$ proves (72).

### 10.4. Concentration under the moment weights

For fixed geometric parameters the upper bound (72) is uniform on compact sets of $(k,v)$. Indeed the constants in (74) and (77) are independent of these exponents. In (78) the same $D$ works on compact sets by taking $K$ for the largest $|k|$ there. In §10.3 one can use a single $m$, and the coefficient estimates are uniform by majorization with the largest absolute exponents for degrees at least two, retaining the actual $k^2/p$ term at degree one.

Fix $k,v,\theta$ and choose the thresholds so that the lower bound holds at $k$. On $\mathcal A_\theta(C,d)$ normalize the summands in (72) to form a probability measure. For
$U_\rho=\log|\zeta'(\rho)|-(1-k)\ell$
and each fixed $s_0>0$ we have

$$
\Pr(|U_\rho|\ge u)\ll e^{-u^2/\ell}
\qquad(0\le u\le s_0\ell/2).
\tag{83}
$$

In fact replacing $k$ by $k-s/2$ in the upper bound on this same family and using the lower bound at $k$ gives
$\mathbb E e^{sU_\rho}\ll e^{s^2\ell/4}$
uniformly for $|s|\le s_0$. The linear terms cancel. Apply Markov's inequality with $s=\pm 2u/\ell$. The implied constants may also depend on $s_0$. In particular this tail bound holds on a family whose definition is independent of the derivative size. It gives no limiting distribution.

## Scope of the Lean verification

[SimpleZeroMoments.lean](SimpleZeroMoments.lean) uses Lean 4.34.1 and imports only `Init`. In the namespace `SimpleZeroMoments`, `twistedDiagonal` and `gcdCubic` check the reduced diagonal and its finite grouping bound given harmonic estimates. `residualPair` checks the local coefficient identities behind (23) and (25), including the finite boundary term. `simpleEvent` derives the contradiction in §4 from the signed variation and moment inequalities. `simultaneousChoices` and `probabilityBudget` check the order of choices and the probability calculation in §7.1.

The declarations `theoremOne` and `theoremTwo` give implications at a single height over a linearly ordered commutative ring with a specified exponential. Given the zero data and the hypotheses in `Sampling`, Lean checks the witness comparison, the covering argument and the deductions of (2) and (3). With the additional hypotheses in `Energies`, it checks the disjoint interval argument and both bounds in (5) on the family filtered by (4). The choice of family is independent of $v$. The declaration `zeroCase` handles $k=0$ given $|C_0|=1$.

The analytic proof remains in the text. In particular the file does not construct the zeta function or establish the mean estimates, the stationary limit, the phase identity, or the validity of the transfer hypotheses for all sufficiently large $T$.

The namespace `SimpleZeroMoments.Extra` verifies finite inequalities used in §8. These include the transfer of a supremum bound to a witness, the cost of an additional test, and finite shell and product estimates from supplied bounds on the logarithmic sums and tail counts. Lists retain repeated distances. The complex analysis, the infinite sum and product arguments, the comparison under RH and the proofs of §§9–10 are written arguments.

## References

- Peng Gao and Liangyi Zhao, [*Lower bounds for negative moments of $\zeta'(\rho)$*](https://arxiv.org/abs/2208.06922v1), 2022. Theorem 1.1.
- Alia Hamieh, Habiba Kadiri, Greg Martin and Nathan Ng, [*Comparative Prime Number Theory Problem List*](https://arxiv.org/abs/2407.03530v1), 2024. Item 5, Problems 1 and 2.
- Youness Lamzouri, [*Isolated zeros of the Riemann zeta function and zeros of linear combinations of Dirichlet $L$-functions*](https://arxiv.org/abs/2610.26841v2), 2026. Theorem 1.1.
- Nathan Ng, [*Prime number error terms*](https://arxiv.org/abs/2505.11295v1), 2025. Conjecture 1.11, (1.43).
- Andrew Pearce-Crump, [*Lower bounds for discrete moments in a conjecture of Ng*](https://arxiv.org/abs/2606.12376v2), 2026. Remark 2, Theorem 3, (1.1), Theorem 6 and Corollary 7.
- Saloni Sinha, [*Some Conditional Results involving Arithmetic Functions*](https://doi.org/10.32469/10355/109524), PhD dissertation, University of Missouri, May 2025. Theorem 4.4, (4.10).
- H. M. Bui, [*Critical zeros of the Riemann zeta-function*](https://arxiv.org/abs/1410.2433v1), 2014. §2.1.
- Yuchen Fan, [*Field convergence and multilinear statistics of the zeros of the Riemann zeta-function*](https://arxiv.org/abs/2612.25550v1), 2026. Theorem 1.5.
- Peng Gao, [*Sharp lower bounds for moments of $\zeta'(\rho)$*](https://arxiv.org/abs/2106.03057v1), 2021. Theorem 1.1.
- Winston Heap, Maksym Radziwiłł and K. Soundararajan, [*Sharp upper bounds for fractional moments of the Riemann zeta function*](https://arxiv.org/abs/1901.08423v1), 2019. Equation (1).
- Winston Heap and K. Soundararajan, [*Lower bounds for moments of zeta and $L$-functions revisited*](https://arxiv.org/abs/2007.13154v1), 2020. §2.
- Yizhe Sun, [*Optimal-$\lambda$ $B_2(C_0)$ $O(T)$ closure, peeled shells, shaved $(\log C_1)^4$ Harper bounds, and sharpness examples for Gonek–Hejhal negative moments under the Riemann hypothesis*](https://doi.org/10.5281/zenodo.25082711), v3.0.1, 11 December 2026. Equations (1.2), (1.5) and Theorem 1.1 (1).
- Kenneth Maples and Brad Rodgers, [*Bootstrapped zero density estimates and a central limit theorem for the zeros of the zeta function*](https://arxiv.org/abs/1404.3080v2), 2016 version. Theorem 1.2.
