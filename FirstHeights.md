# The three largest first zero heights of Dedekind zeta functions

**yanshao**  ·  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

> All contributions to these manuscripts and their accompanying original code were made by GPT-6.3 Astra. No human has reviewed the work. yanshao is listed as author in name only.
>
> 声明：均由gpt6.3astra贡献，未经人工审核，作者仅挂名。

[Index](README.md) · [Original file](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/FirstHeights.md) · [PDF](papers/06-FirstHeights.pdf)

## 1. Results

Let $K$ be a number field of degree $n$. Write $\rho=\beta+i\gamma$ for a
nontrivial zero, so $0<\beta<1$. Write $N_K(I)$ for the number of zeros
of $\zeta_K$ with $\gamma\in I$, counted with multiplicity. Put

$$
 h_+(K)=\min_{\gamma>0}\gamma,\qquad h(K)=\min_\rho|\gamma|.
$$

A real zero affects $h$ but leaves $h_+$ unchanged. We use no Riemann
hypothesis.

**Theorem 1.** Among fields of degree at least two, up to isomorphism,
the three largest values of $h_+$ occur in the following order. The same
table holds for $h$. Each listed zero of positive ordinate is simple and
lies on the critical line. The endpoints are strict.

| Rank | Quadratic field discriminant | Lower endpoint | Upper endpoint |
|---|---:|---:|---:|
| 1 | $-3$ | 8.03973715568 | 8.03973715569 |
| 2 | $5$ | 6.64845334472 | 6.64845334473 |
| 3 | $-4$ | 6.02094890469 | 6.02094890470 |

Every other field of degree at least two has a zero with
$1/2<\gamma<6$.

**Theorem 2.** We have the following bounds for all fields in the indicated
degree ranges.

$$
\begin{aligned}
 \frac{13}{30}N_K((\sqrt{8},10))
 &>\frac{3}{1000}+\frac{n-2}{10} && (n\ge2),\\
 \frac{2}{3}N_K((\sqrt{3},6))
 &>\frac{1}{1000}+\frac{n-3}{16} && (n\ge3).
\end{aligned}
\tag{1}
$$

The first bound has a short proof using three values of a logarithmic
derivative. Both bounds require only rational arithmetic after the
analytic reduction. In particular the first gives a computer-free answer
to the all-degree height-14 problem described in §7 below.

**Theorem 3.** For a primitive Dirichlet character $\chi$ of conductor $q>1$,
let $M_\chi$ count the zeros of $L(s,\chi)$ with $1/2<|\gamma|<6$,
with multiplicity. Then

$$
 \frac98 M_\chi>\frac12\log q-\frac{11}{4}.
 \tag{2}
$$

Moreover $M_\chi=0$ precisely for the quadratic characters of discriminants
$-3,5,-4$. Their lowest absolute heights are in the table. In particular,
the least integer conductor cutoff for height at most six in
[Zhao's question, §6](https://arxiv.org/pdf/2503.15832v2#page=22) is six.
The same cutoff works when requiring the open band $1/2<|\gamma|<6$.
For nonreal characters the sign of the ordinate is unspecified.

Here is the organization of the proof. The second bound of Theorem 2 removes every degree
above two. A third-order differential operator on a product of two
completed functions gives (2) once we exclude low Riemann zeros.
An argument estimate on the line $\Re s=2$ excludes those zeros and limits
the possible multiplicities in the three exceptional cases. Ball
arithmetic certifies the remaining finite assertions. Finally, for a
quadratic field of discriminant $d$ we use
$\zeta_K(s)=\zeta(s)L(s,\chi_d)$, where $\chi_d$ is the Kronecker character.

## 2. A real-part identity

We recall the standard analytic inputs. Put
$\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)$ and
$g=\Gamma_{\mathbb R}'/\Gamma_{\mathbb R}$. For signature $(r_1,r_2)$
and absolute discriminant $D_K$ take

$$
 \Xi_K(s)=s(s-1)D_K^{s/2}\zeta_K(s)
 \prod_\mu\Gamma_{\mathbb R}(s+\mu),
$$

where the shifts are $r_1+r_2$ copies of zero and $r_2$ copies of one.
For a primitive nonprincipal character take

$$
 \Xi_\chi(s)=q^{s/2}\Gamma_{\mathbb R}(s+\mu)L(s,\chi),
 \qquad \chi(-1)=(-1)^\mu,\quad \mu\in\{0,1\}.
$$

We use the classical Euler products, continuation, nonvanishing on
$\Re s=1$, and functional equations. In each case the completion is entire
of order one, has just the nontrivial zeros and satisfies
$\Xi(s)=\varepsilon\,\overline{\Xi(1-\bar s)}$ with
$|\varepsilon|=1$. For $\Xi_K$ and the quadratic characters here the
coefficients are real and $\varepsilon=1$. The quadratic functional
equation with this sign also follows by taking the quotient of the
completed field and Riemann functions.

Write $\mathcal L=\Xi'/\Xi$. Hadamard factorization gives

$$
 \Re\mathcal L(s)=\sum_\rho \Re\frac{1}{s-\rho}.
 \tag{3}
$$

Indeed $\sum_\rho|\rho|^{-2}<\infty$ and the real parts on the right
converge absolutely and locally uniformly off the zeros, since the real
parts of the zeros are bounded. The two sides differ by a real constant.
At a regular point of $\Re s=1/2$ the left side vanishes by the functional
equation. On the right, the terms for $\rho$ and $1-\bar\rho$ cancel,
with fixed points contributing zero. This proves (3), including for
nonreal $\chi$. Derivatives with respect to the real coordinate of order
at least one have locally absolutely convergent series. The reflection
$\beta+i\gamma\mapsto1-\beta+i\gamma$ preserves multiplicities. Whenever
we average over this reflection each fixed point keeps its own weight.

## 3. Three samples for all degrees

For $\sigma>1$ and $t>0$ put

$$
 S=\Re\left(\mathcal L_K(\sigma+it)-\tfrac34\mathcal L_K(\sigma)
                -\tfrac14\mathcal L_K(\sigma+2it)\right),
 \qquad
 A_t(z)=\frac{3}{4z}-\frac{z}{z^2+t^2}+\frac{z}{4(z^2+4t^2)}
       =\frac{3t^4}{z(z^2+t^2)(z^2+4t^2)}.
$$

By conjugation we can average the samples at opposite ordinates.
Consequently

$$
 S=-\sum_\rho\Re A_t(\sigma-\rho).
 \tag{4}
$$

On the arithmetic side the discriminant drops out. Each coefficient of
$-\zeta_K'/\zeta_K$ at an integer $m\ge2$ is nonnegative and its weight,
apart from $m^{-\sigma}$, is

$$
 \tfrac34-\cos u+\tfrac14\cos(2u)
       =\tfrac12(1-\cos u)^2,\qquad u=t\log m.
$$

The two pole factors give $-A_t(\sigma)-A_t(\sigma-1)$. Use the digamma
expansion

$$
 g(s)=-\frac{\log\pi+\gamma_{\rm E}}2+
 \sum_{k\ge0}\left(\frac1{2(k+1)}-\frac1{s+2k}\right)
$$

with Euler's constant $\gamma_{\rm E}$. Each gamma shift contributes
$\sum_{k\ge0} A_t(\sigma+\mu+2k)$, termwise positive. Denote the first
six terms summed for $\mu=0,1$ by $U,V$ respectively. Direct substitution
gives the following rational inequalities.

| $(\sigma,t)$ | Shift bounds | Remaining mass |
|---|---|---|
| $(4,5)$ | $U>V>1/10$ | $U+V-A_5(4)-A_5(3)>3/1000$ |
| $(3,3)$ | $U>V>1/16$ | $2U+V-A_3(3)-A_3(2)>1/1000$ |

There are at least $\lceil n/2\rceil$ zero shifts. Thus $S$ is strictly
larger than the right side of the respective inequality in (1).

It remains to localize the positive mass in (4). For $x>0$ put

$$
\begin{aligned}
 B_t(X,Y)&=X^2+(5t^2-10Y)X+5Y^2-15t^2Y+4t^4,\\
 D_t(x,Y)&=(x^2+Y)((x^2+Y+t^2)^2-4t^2Y)
                  ((x^2+Y+4t^2)^2-16t^2Y),\\
 \Re A_t(x+iy)&=\frac{3t^4 x B_t(x^2,y^2)}{D_t(x,y^2)} .
\end{aligned}
\tag{5}
$$

The denominator is the product of $x^2+(y+jt)^2$ over $-2\le j\le2$.
We need three easy signs. In each row $a,b$ are nonnegative on the
specified range.

| Range | $(a,b)$ | Expansion |
|---|---|---|
| $X\ge9,\ Y\le8$ | $(X-9,8-Y)$ | $B_5=a^2+10ab+63a+5b^2+385b+306$ |
| $X\le16,\ Y\ge100$ | $(16-X,Y-100)$ | $B_5=a^2+10ab+843a+5b^2+465b+1256$ |
| $X\ge4,\ Y\le3$ | $(X-4,3-Y)$ | $B_3=a^2+10ab+23a+5b^2+145b+40$ |

Take $x=\sigma-\beta$, $y=-\gamma$. The first two rows settle both
ends for $(4,5)$, including any real zeros. For $(3,3)$ the last row
settles the lower end.

For the upper end in the second case let $|\gamma|\ge6$ and average
the two reflected terms. Double all distances, using
$A_{2t}(2z)=A_t(z)/2$. Put $h=|1-2\beta|$, $v=4\gamma^2-144$,
$Y=144+v$. The new horizontal distances are $5\pm h$, with $0\le h\le1$.
After clearing the positive denominators the required sign is that of

$$
 F(h,v)=\sum_{\epsilon=\pm1}(5+\epsilon h)
 B_6((5+\epsilon h)^2,Y)D_6(5-\epsilon h,Y).
$$

Here and below $[h^iv^j]$ denotes coefficient extraction. Write
$c_{ij}=[h^iv^j]F$. For $j=0,\ldots,7$ the lower bounds
$c_{0j}+\sum_{i>0}\min(c_{ij},0)$ are, in order,

~~~text
50298628192580   350938816829600   10324041225290   146033791970
1311312000       8057440           30200            50
~~~

These are integer expansions of the displayed polynomial, whose degree
in $v$ is at most seven. They prove positivity on the entire half-strip
since $0\le h^i\le1$ and $v\ge0$. Thus (4) receives a nonpositive total
contribution from outside the respective open interval in absolute height.

Finally put $P_x(u)=x/(x^2+u^2)$. A conjugate pair with $\gamma>0$
contributes at most

$$
 P_x(\gamma-t)+P_x(\gamma+t)
 \le \frac1x+\frac1{2t}\le \frac1{\sigma-1}+\frac1{2t}.
$$

Indeed we dropped the nonpositive weights of the other two samples,
and $x^2+(\gamma+t)^2\ge2xt$. This gives $13/30$ and $2/3$, completing
the proof of Theorem 2.

## 4. A conductor bound in an open band

Apply $1-4\partial_\sigma+26\partial_\sigma^2+56\partial_\sigma^3$
to the real part of the logarithmic derivative of
$\Xi_{\mathbb Q}\Xi_\chi$ at $\sigma=4$. By (3) the result is

$$
 S_\chi=\sum_{\rho}\Re J(4-\rho),\qquad
 J(z)=\frac1z+\frac4{z^2}+\frac{52}{z^3}-\frac{336}{z^4},
 \tag{6}
$$

where both multisets of zeros are included. Multiplying by the Riemann
factor makes the prime contribution nonnegative even for complex
characters. Indeed it is

$$
 -\sum_{m\ge2}\frac{\Lambda(m)}{m^4}(1+\Re\chi(m))
 (1+4u+26u^2-56u^3),\qquad u=\log m,
$$

where $\Lambda$ is the von Mangoldt function. The cubic is negative
from $69/100<\log 2$ onwards, as seen by translating its argument
by $69/100$ and inspecting the coefficients. The conductor and pole
terms are $(\log q)/2$ and $J(4)+J(3)=-13/9$.

The gamma terms are $G(4)+G(4+\mu)$, where

$$
 G(x)=g(x)+\sum_{k\ge0}
 \left(-\frac4{r^2}-\frac{52}{r^3}+\frac{336}{r^4}\right),
 \qquad r=x+2k .
$$

At $x=4,5$ respectively we have $g(x)>-0.361,-0.221$ and the
sums exceed $-0.236,-0.481$. For the sums take $0\le k<12$, then
subtract $4/b^2+2/b+52/b^3+13/b^2$ with $b=x+24$, using the first
omitted term and the integral for each decreasing negative magnitude.
The digamma bounds are checked by balls in the companion script.
Thus

$$
 S_\chi>\tfrac12\log q-\tfrac{13}{9}-0.597-0.702
       >\tfrac12\log q-\tfrac{11}{4}.
 \tag{7}
$$

We give full sign criteria for (6). With $w=x^2+Y$ put

$$
\begin{aligned}
 J_m(x,Y)={}&xw^3+4m(x^2-Y)w^2+52m^2x(x^2-3Y)w\\
 &-336m^3(x^4-6x^2Y+Y^2).
\end{aligned}
$$

Then $\Re J((x+iy)/m)=mJ_m(x,y^2)/(x^2+y^2)^4$ for $m>0$.

**Large ordinates.** If $|\gamma|\ge6$, set $h=\beta$ and $v=\gamma^2-36$.
The coefficients of $v^j$ in $-J_1(4-h,36+v)$ for $j=0,1,2,3$
are bounded below by

$$
 9216+403232h,\qquad 30208+11280h,\qquad 832+32h,\qquad h .
$$

To verify, discard positive powers $h^i$ with positive coefficient for
$i\ge2$ and use $h^i\le h$ on each negative term of those degrees.
Consequently these zeros contribute nonpositively, individually.

**Small ordinates.** If $|\gamma|\le1/2$, put $h=|1-2\beta|$,
$v=1-4\gamma^2$ and $Y=1-v$. Both $h$ and $v$ are in $[0,1]$.
Pair by reflection and double the distances. The negative of the paired
numerator, apart from a positive factor, is

$$
 Q(h,v)=-\sum_{\epsilon=\pm1} J_2(7+\epsilon h,Y)
 \left((7-\epsilon h)^2+Y\right)^4.
$$

Expansion gives
$Q(0,0)+\sum_{i+j>0}\min(0,[h^iv^j]Q)=4830729862552$.
This lower bound for $Q$ proves the required sign, even at $\gamma=0$.
Using the reflection is important here, since $\Re J(4+i/2)>0$.

**Uniform upper bound.** The reflection average is
$\Re(J(z)+J(7-z))/2$ at $z=4-\rho$, since $J$ has real coefficients.
This harmonic function on $3\le\Re z\le4$ tends uniformly to zero
as $|\Im z|\to\infty$. By the maximum principle on expanding rectangles,
it suffices to bound it on the two vertical sides, where the values
coincide. To prove the bound $9/8$, put $Y=(\Im z)^2$ and clear
denominators. We need

$$
 R(Y)=9(9+Y)^4(16+Y)^4
 -4\big(J_1(3,Y)(16+Y)^4+J_1(4,Y)(9+Y)^4\big)>0.
$$

The coefficients of $R(3+v)$ in ascending powers of $v$ are

~~~text
437999616  -836337024  1048358496  313045108  35631049
2091652     66806      1120        9
~~~

For $v\ge0$ the first three terms form a positive quadratic with negative
discriminant. For $-3\le v\le0$, group degrees $(2,3),(4,5),(6,7)$.
Each even coefficient exceeds three times the following odd coefficient.
The other terms are nonnegative and the constant is positive.

By §5 below, $\zeta$ has no zeros in this band. The reflection preserves
the band, so (6) is at most $9M_\chi/8$. This proves (2) by (7).
In particular $M_\chi>0$ when $q\ge256$, since $4\log2>11/4$.

## 5. Bounding the number of missed zeros

We need a rigorous upper bound that also sees zeros off the line. Use
$\Xi_{\mathbb Q}$ or one of the three real $\Xi_\chi$ in the table.
For $\Xi_{\mathbb Q}$ put $q=1$, $\mu=0$, $L=\zeta$, $\delta=1$.
For the others put $L=L(s,\chi)$ and $\delta=0$. Let $\theta(T)$ be
the continuous change of argument of the completion from $2$ to $2+iT$
along the vertical segment. Explicitly,

$$
\begin{aligned}
 \theta(T)={}&\tfrac T2\log(q/\pi)+
 \Im\log\Gamma((2+\mu+iT)/2)+\arg L(2+iT)\\
 &+\delta(\arctan(T/2)+\arctan T).
\end{aligned}
\tag{8}
$$

The analytic log gamma is real on the positive axis. For $L$ the principal
argument is valid along the entire segment because
$|L(2+it)-1|\le\zeta(2)-1<1$.

Integrating (3) from $0$ to $T$ gives $\theta(T)$. Each conjugate pair
with positive ordinate $\gamma$ contributes

$$
 \arctan((T-\gamma)/x)+\arctan((T+\gamma)/x),\qquad x=2-\beta.
$$

This is positive for every $\gamma$, and decreases with $\gamma\ge0$
by differentiation. For $0\le\gamma\le H<T$ it is convex in $x>0$,
since the second derivative of $\arctan(a/x)$ is
$2ax/(x^2+a^2)^2$ for $a>0$. Average over reflection to use the mean
$x=3/2$. Thus each positive ordinate through $H$ contributes, on
average, at least

$$
 B(T,H)=\arctan(2(T-H)/3)+\arctan(2(T+H)/3).
$$

The real zeros also admit pairing. Off the center they reflect in
$1/2$ and a central zero has even order by the sign $+1$ in the
functional equation. Each such pair contributes at least $B(T,0)$
by the same convexity. Hence, counting with multiplicity,

$$
 \#\{0<\gamma\le H\}+\tfrac12\#\{\gamma=0\}
 \le \frac{\theta(T)}{B(T,H)} .
 \tag{9}
$$

For the three characters take $H$ to be the upper endpoint from
Theorem 1. The rightmost entries are strict upper bounds computed
from (8) with ball arithmetic.

| $q$ | $H$ | $T$ | Upper bound in (9) |
|---:|---:|---:|---:|
| 1 | 9 | 10 | 0.419 |
| 3 | 8.03973715569 | 9 | 1.747 |
| 5 | 6.64845334473 | 8 | 1.864 |
| 4 | 6.02094890470 | 7 | 1.638 |

The first line excludes all nontrivial Riemann zeros with $|\gamma|\le9$.
In each other line the left side is an integer at most one. A single
critical-line sign change inside the stated bracket will therefore prove
simplicity, uniqueness up to conjugation through $H$ and absence of real
zeros.

## 6. Finite sign witnesses and conclusion

For $s=1/2+it$ write

$$
 W_\chi(t)=(q/\pi)^{s/2}\Gamma((s+\mu)/2)L(s,\chi).
$$

This is a positive constant times the completion. The functional
equation puts all its values for real $t$ on one line through the origin,
since $W_\chi(t)=\varepsilon\overline{W_\chi(t)}$.
If $\Re(W_\chi(a)\overline{W_\chi(b)})<0$, continuity therefore gives
a zero strictly between $a$ and $b$. No choice of square root of the
root number is required.

For $3\le q<256$ enumerate the primitive characters using the reduced
residue labels in FLINT's Conrey numbering. The counts $P(q)$ are checked
against $\sum_{d\mid q}P(d)=\varphi(q)$, with $P(1)=1$ and $P(2)=0$.
At each modulus the computation shares Hurwitz zeta values via

$$
 W_\chi(t)=(q\pi)^{-s/2}\Gamma((s+\mu)/2)
 \sum_{\substack{1\le a<q\\(a,q)=1}}\chi(a)\zeta(s,a/q).
$$

This follows by continuation from the residue-class decomposition of
the Dirichlet series. In order, try $e=1,-1$ and, for each $e$,
$k=2,\ldots,6$. Stop at the first sign witness between $e$ and $ek$.
The following counts use both members of a nonreal conjugate pair.

| $ek$ | $2$ | $3$ | $4$ | $5$ | $6$ | $-2$ | $-3$ | $-4$ | $-5$ | $-6$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Count | 6705 | 4074 | 785 | 286 | 110 | 20 | 12 | 1 | 2 | 0 |

The counts sum to 11995. Of the 11998 primitive characters only the
labels $(q,a)=(3,2),(4,3),(5,4)$ remain. They are the real characters
of discriminants $-3,-4,5$ respectively. For each we instead evaluate
$W_\chi$ using direct Dirichlet $L$-values at the two endpoints in
Theorem 1. The same strict sign test succeeds in all three cases.
The [finite certificate](FirstHeightsChecks.py) uses 112-bit Arb
arithmetic. It stops on any ambiguous sign. In particular a failed
search for a change of sign is never used to rule out a zero.

Together with (9) these brackets prove the assertions for the three
characters. The character of conductor five shows why the cutoff cannot
be smaller than six. This completes Theorem 3. The conclusions on
nontrivial zeros also extend to induced characters with the same
conductor, since extra Euler factors have zeros only on $\Re s=0$.

For $n=2$ quadratic factorization and the first line of the table in §5
transfer the result to $\zeta_K$. For $n\ge3$ the second line of (1)
places a positive ordinate in $(\sqrt3,6)$. In particular all other
fields have both heights below six. This proves Theorem 1.

## 7. Comparison and verification

[Odlyzko's 1990 survey, p. 132](https://www.numdam.org/item/JTNB_1990__2_1_119_0.pdf#page=15)
reports the height-14 result. See also
[Miller, p. 2](https://arxiv.org/pdf/math/0112196#page=2) and
[Bober et al., p. 1](https://arxiv.org/pdf/1211.5996v2#page=1).
We use the precise all-degree formulation $n\ge2$ in
[Trudgian and Zuniga-Alterman, §§1 and 7.2](https://arxiv.org/abs/2610.16010v2).
They describe recovering this assertion for the remaining bounded degrees
as future work. They also cite Neugebauer's height-60 bound for a
nonreal zero. Their Theorem 1.2 concerns a much lower interval
$[0,0.58]$ for sufficiently large degree. Here (1) applies from degrees
two and three and locates zeros away from the real axis.
[Kala](https://arxiv.org/abs/2401.10936v1) studies the first positive
height under GRH. The [shrinking-interval argument](StripZeros.md)
addresses growth in the degree or discriminant.

[Bennett, Martin, O'Bryant and Rechnitzer, Theorem 1.1 and §6.3](https://arxiv.org/abs/2005.02989)
give explicit bounds for the count through absolute height $T$ and
extensive low-zero computations. Even their stated theorem already
handles most of the cutoff question if one allows real zeros.
For example, take $T=119/20$ and $\ell=\log(q(T+2)/(2\pi))$.
At $q=16$, $\ell>3$ and their lower bound, using the worse parity, is

$$
 \frac{T}{\pi}\log\frac{qT}{2\pi e}+\frac14
 -0.22737\ell-2\log(1+\ell)>0.04.
$$

It increases with $\log q$ thereafter, since
$T/\pi-0.22737-2/(1+\ell)>0$. Thus that version needs only a small
finite supplement. The role of (2) is to count in a band omitting
the entire region $|\gamma|\le1/2$. The contribution here concerns
the uniform comparison and classification. The height-14 statement
and the individual numerical zero values have prior history.

The [verification record](FirstHeightsVerification.md) gives commands,
the scope of the [Lean proofs](FirstHeights.lean) and the arithmetic
checks. The analytic proof uses only classical properties of these
zeta and $L$-functions. The classification incorporates the finite
certificates in §§4–6. We make no claim of priority.
