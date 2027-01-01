# Sharp conductor cutoffs for the lowest Dirichlet zero from height two onwards

**yanshao**  ·  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

> All contributions to these manuscripts and their accompanying original code were made by GPT-6.3 Astra. No human has reviewed the work. yanshao is listed as author in name only.
>
> 声明：均由gpt6.3astra贡献，未经人工审核，作者仅挂名。

[Index](README.md) · [Original file](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/DirichletCutoffs.md) · [PDF](papers/07-DirichletCutoffs.pdf)

## 1. The cutoff function

For a primitive Dirichlet character $\chi$ of conductor $q>1$ put

$$
 h(\chi)=\min_\rho |\gamma|,\qquad
 h_*(\chi)=\min_{\rho,\ \gamma\ne0}|\gamma|,
 \qquad \rho=\beta+i\gamma,\quad 0<\beta<1.
$$

The zeros are those of $L(s,\chi)$. In particular $h$ counts a real zero
at height zero. For $t>0$ let $Q(t)$ be the least positive integer $Q$
such that $h(\chi)\le t$ for all these characters with $q\ge Q$.
Define $Q_*(t)$ using $h_*$ in place of $h$. The range $q>1$ stays in
force even if $Q=1$. With the convention $Q>1$ take the maximum with
two throughout.

[Zhao, §6](https://arxiv.org/pdf/2503.15832v2#page=22) asks for $Q(t)$.
[Bennett, Martin, O'Bryant and Rechnitzer (BMOR), p. 3](https://arxiv.org/pdf/2005.02989v1#page=3)
report that **241** was the largest conductor in their data with no
zero of absolute height at most two. Their Theorem 1.1 gives the
sufficient cutoff $1.2\cdot10^7$ at that height.

**Theorem 1.** We have

$$
 Q(2)=Q_*(2)=242.
$$

In fact **247** primitive characters have $h>2$, comprising 33 real
characters and 107 nonreal conjugate pairs. For all of them $h=h_*$.
Every other primitive character of conductor $q>1$ has a zero with
$0<|\gamma|<2$.

For every real $t\ge2$, use the following table in order from top to
bottom. In each row $r$ is the exact first absolute height of the
character with the indicated Conrey label $(q,a)$. The column $l$ gives
a strict enclosure $l<r<l+10^{-10}$. Take the first row with **$r>t$**.
The answer $Q(t)=Q_*(t)$ is the last column of that row, or one if
there is no such row.

| $q$ | $a$ | $l$ | $q+1$ |
|---:|---:|---:|---:|
| 241 | 240 | 2.1738321015 | 242 |
| 145 | 144 | 2.2080036734 | 146 |
| 107 | 64 | 2.2138333081 | 108 |
| 97 | 96 | 2.3145786451 | 98 |
| 73 | 72 | 2.5980806326 | 74 |
| 47 | 2 | 2.6828150345 | 48 |
| 37 | 7 | 2.9677344762 | 38 |
| 33 | 32 | 2.9969509374 | 34 |
| 25 | 4 | 3.0651642116 | 26 |
| 23 | 9 | 3.1800677608 | 24 |
| 17 | 16 | 3.7281420850 | 18 |
| 12 | 11 | 3.8046276330 | 13 |
| 8 | 5 | 4.8999739970 | 9 |
| 5 | 4 | 6.6484533447 | 6 |
| 3 | 2 | 8.0397371556 | 4 |

Thus $Q(3)=26$, $Q(4)=9$, and $Q(5)=Q(6)=6$. Equality at a jump
passes to the next row. For the variant requiring $h<t$ or $h_*<t$,
use the first row with $r\ge t$. The [complete table](DirichletCutoffs.csv)
also determines the exceptions for any $t\ge2$, up to conjugation.

**Theorem 2.** The following sufficient cutoffs hold without GRH.

| Conclusion | even $\chi$ | odd $\chi$ |
|:--|--:|--:|
| $h<2$ | $1540$ | $387$ |
| a zero with $1/5<\lvert\gamma\rvert<2$ | $346000$ | $235000$ |
| $h<1$ | $3280000000$ | $303000000$ |

In particular $Q(1)\le 3.28\cdot10^9$. This leaves the optimal value
open. BMOR give $1.3\cdot10^{47}$ and report an exception of conductor
840 at height one. Zhao gives about $4.1\cdot10^9$ under GRH. For
another explicit comparison, [Bellotti and Wong, Corollary 1.5 and Remark 5](https://arxiv.org/pdf/2606.31441v1#page=5)
allow the error $0.240\log(qT)+3.976$ around
$(T/\pi)\log(qT/(2\pi e))$ for $T\ge1$. At $T=1$ their lower bound
with this pair is still negative at $q=3.28\cdot10^9$.

The proof of Theorem 2 uses three rational functions. We give the
finite sign and constant checks in §§2–3. The first row reduces the
entire $h$ question at heights $t\ge2$ to a computation in §§4–5.
For $h_*$ we combine the second row with
[Platt, Theorems 7.1–7.2](https://arxiv.org/pdf/1305.3087v1#page=14).
This last step is the only use of Platt's finite verification.

## 2. Testing the reflected zeros

Let $\mu=0,1$ according as $\chi$ is even or odd. Use the completion

$$
 \Xi(s)=q^{s/2}\pi^{-(s+\mu)/2}\Gamma((s+\mu)/2)L(s,\chi).
$$

This entire function of order one has exactly the nontrivial zeros.
It satisfies $\Xi(s)=\varepsilon\overline{\Xi(1-\bar s)}$ with
$|\varepsilon|=1$. We use the real-part identity

$$
 \Re\frac{\Xi'}{\Xi}(s)=\sum_\rho\Re\frac1{s-\rho}.
 \tag{1}
$$

Indeed Hadamard factorization gives (1) up to a real constant. Both
sides vanish at any regular point of the critical line, by the functional
equation and the involution $\rho\mapsto1-\bar\rho$ respectively.
The series of real parts converges absolutely and locally uniformly
off the zeros since the $\beta$ are bounded and
$\sum_\rho|\rho|^{-2}<\infty$. Its real derivatives of positive order
also converge locally absolutely. This argument applies to an individual
nonreal character with no change of character. See also
[the preceding paper, §2](FirstHeights.md#2-a-real-part-identity).

Take real coefficients $a_1=1,a_2,\ldots,a_d$ and a real $s>1$.
Introduce

$$
 J(z)=\sum_{j=1}^d a_j z^{-j},\qquad
 P(u)=\sum_{j=1}^d a_j\frac{u^{j-1}}{(j-1)!},\qquad
 D=\sum_{j=1}^d\frac{a_j}{(j-1)!}(-\partial_s)^{j-1}.
$$

Write $G_\mu=D(\tfrac12\psi((s+\mu)/2)-\tfrac12\log\pi)$ with
$\psi=\Gamma'/\Gamma$, and $b_m=\Lambda(m)P(\log m)m^{-s}$,
where $\Lambda$ denotes the von Mangoldt function. Applying $D$ in
(1) and using the absolutely convergent Euler product gives

$$
 \sum_\rho\Re J(s-\rho)
 =\tfrac12\log q+G_\mu-\sum_{m\ge2} b_m\Re\chi(m).
 \tag{2}
$$

To restrict the possible heights giving positive contributions,
put $F(z)=\Re(J(z)+J(2s-1-z))$. By reflection of the zeros the left
side of (2) is $\tfrac12\sum_\rho F(s-\rho)$. In particular a strictly
positive right side forces some zero with $F(s-\rho)>0$.

Here are the three tests. The [integer lists in the verifier](DirichletCutoffsChecks.py)
define the coefficients exactly. For B and C divide each integer
after the leading one by $10^6$. For A the vector is

$$
 (1,7/2,29/2,-5,880,-6130,36145,-104690,105840).
$$

| test | $s$ | $d$ | upper height $T$ | excluded low heights |
|:--|--:|--:|--:|:--|
| A | $4$ | $9$ | $2$ | none |
| B | $4$ | $18$ | $2$ | $[0,1/5]$ |
| C | $7/2$ | $20$ | $1$ | none |

**Boundary claim.** On $s-1\le\Re z\le s$ each test has $F(z)\le0$
when $|\Im z|\ge T$. Test B has $F(z)\le0$ also for $|\Im z|\le1/5$.

To prove this, put $Y=(\Im z)^2$, $x=\Re z$, $w=x^2+Y$ and form

$$
 R(x,Y)=\sum_{j=1}^d a_j w^{d-j}
 \sum_{k=0}^{\lfloor j/2\rfloor}\binom{j}{2k}x^{j-2k}(-Y)^k .
$$

Then $\Re J(z)=R(x,Y)/w^d$. For $v=2s-1-x$ set

$$
 U(x,Y)=-R(x,Y)(v^2+Y)^d-R(v,Y)(x^2+Y)^d.
$$

The needed signs on the boundary are precisely positivity of
$U(s,Y)$ on $[T^2,\infty)$ and $U(s-u,T^2)$ on $0\le u\le1$.
For B include $U(s,Y)$ on $[0,1/25]$ and $U(s-u,1/25)$ on $[0,1]$.
Symmetry supplies the opposite sides. The Sturm variation counts below
are the same at both ends of each interval, with both endpoint signs
positive. At infinity use leading coefficients. The last column, used
in §3, tests $\operatorname{sgn}(a_d)P$ on $[L,\infty)$.

| test | vertical | horizontal | low vertical | low horizontal | $L$ | tail |
|:--|--:|--:|--:|--:|--:|--:|
| A | 7 | 16 | | | $24/5$ | 3 |
| B | 16 | 35 | 18 | 35 | $19/2$ | 6 |
| C | 18 | 39 | | | $1209/100$ | 7 |

These are exact rational polynomial calculations. Start the Sturm
sequence with the polynomial and its derivative and use negative
remainders, allowing positive rescaling and skipping zero values when
counting variations. The [Lean proof](DirichletCutoffs.lean) separately
checks both boundary inequalities for A by positive polynomial
expansions. For example the vertical calculation splits $Y\ge4$ at
$20$ and $100$.

Finally $F$ is harmonic on the closed strip and tends uniformly to zero
at the two infinite ends. The maximum principle on truncated rectangles,
letting the truncation height tend to infinity, proves the high part
of the claim. Use the bounded rectangle for the low part of B.

## 3. Bounding the arithmetic side

Let $M$ be an upper bound for the prime sum on the right of (2), uniform
in $\chi$. Test A uses $M=\sum_m|b_m|$. For B and C start with the same
bound and reduce it by using the dependence of $\chi(p^j)$ on $\chi(p)$.

Here is a finite evaluation of the initial absolute sum. Let $N$ be
128, 16384 or 180000, respectively. In each case $\log N>L$, with
$L$ as in §2. Write $\eta=\operatorname{sgn}(a_d)$. For a power series
$f$ write $[a]f=\sum_{j=1}^d a_j[u^{j-1}]f(u)$. The tail sign from §2
gives

$$
 \sum_m |b_m|=
 \eta[a]\frac{d}{du}\log\zeta(s-u)
 +\sum_{m\le N}(|b_m|-\eta b_m).
 \tag{3}
$$

Indeed the derivative of $\log\zeta(s-u)$ is
$\sum_m\Lambda(m)m^{-s}\exp(u\log m)$. The analogous gamma computation
uses

$$
 G_\mu=[a]\left(-\frac{d}{du}\log\Gamma((s+\mu-u)/2)\right)
          -\tfrac12\log\pi.
$$

For each prime $p\le13$ in B and C put
$f_p(\theta)=\sum_{p^j\le N,\ j\ge1} b_{p^j}\cos(j\theta)$ and
$K_p=\sum_{p^j\le N,\ j\ge1} j^2 |b_{p^j}|$. In (3) replace the block
$\sum_{p^j\le N,\ j\ge1}|b_{p^j}|$ by

$$
 \max\left(0,\max_{0\le i\le128}f_p(i\pi/128)\right)
 +\frac{K_p}{8}\left(\frac{\pi}{128}\right)^2 .
 \tag{4}
$$

If $p\mid q$ the sum for this prime vanishes. Otherwise a phase
$\theta\in[0,\pi]$ gives all the real parts $\cos(j\theta)$.
At an interior maximum the derivative vanishes, and the distance to the
nearest grid point is at most $\pi/256$. Thus $|f_p''|\le K_p$ proves
(4), including the endpoints which are grid points. Prime powers above
$N$ keep their absolute bounds.

The following entries display the results to limited precision. The
verifier uses the full ball enclosures and checks
$\tfrac12\log q+G_\mu-M>0$ at the six integer cutoffs in Theorem 2.

| test | $G_0$ | $G_1$ | $M$ | $\exp(2(M-G_0))$ | $\exp(2(M-G_1))$ |
|:--|--:|--:|--:|--:|--:|
| A | $-1.725615$ | $-1.034741$ | $1.943990$ | $1539.495$ | $386.628$ |
| B | $-1.098180$ | $-0.903012$ | $5.278628$ | $345800.144$ | $234047.589$ |
| C | $-2.325882$ | $-1.133972$ | $8.629629$ | $3279711554.447$ | $302382194.873$ |

Positivity persists for larger $q$, so the boundary claim and (2)
prove Theorem 2.

## 4. Reducing the finite range

Use test A for $3\le q\le1539$. Enumerate primitive characters by
Conrey labels and keep one representative of each conjugation orbit,
using the smaller of $a$ and $a^{-1}\bmod q$. Conjugation reverses
ordinates and preserves both heights. There are 437763 characters
and 219348 representatives. As a count check, if $c(d)$ counts primitive
characters of conductor $d$, then $\sum_{d\mid q} c(d)=\varphi(q)$,
including $c(1)=1$.

Start with the lower bound $\tfrac12\log q+G_\mu-M$ from A and add

$$
 |b_m|-b_m\Re\chi(m)
 \tag{5}
$$

for successive prime powers $m\le128$, stopping as soon as the lower
bound is positive. Each addition is nonnegative and the resulting sum
is still a lower bound in (2). Only 518 representatives require a
further check.

On the critical line all values of $\Xi$ lie on a single real line
through zero in the complex plane, since $\Xi=\varepsilon\bar\Xi$
there. For two ordinates $t_1,t_2$, a negative real value of

$$
 \Xi(1/2+it_1)\overline{\Xi(1/2+it_2)}
 \tag{6}
$$

therefore forces a zero strictly between them. The verifier omits
the constant positive factor $\pi^{-\mu/2}$ in each completion.
Taking $t_1=0$ gives 249 sign witnesses at $t_2=2$ and another 129 at
$t_2=-2$. This leaves 140 representatives. To prove that their first
heights exceed two we need an upper bound on the total number of
zeros, including any off the critical line.

## 5. Certifying the first heights

For each remaining representative the CSV gives an integer $k$ and
a sign $e$. Set

$$
 l=k/10^{10},\quad u=(k+1)/10^{10},\qquad
 H=(\lfloor10l\rfloor+2)/10.
$$

We check $2<l<u<H$ and a sign change between $el$ and $eu$ by (6),
using zero as a common reference ordinate. For a real character this
also gives the reflected sign change. We now account for **all** zeros
of absolute height at most $H$.

Let $\alpha_\pm$ be the principal arguments of $L(1/2\pm iH,\chi)$.
We check that on both segments $1/2\le x\le3/2$, at heights $\pm H$,
the values $L(x\pm iH,\chi)$ avoid the closed negative real ray,
including zero. Then the exact number of zeros with $|\gamma|\le H$,
counted with multiplicity, is

$$
 n=\frac{1}{\pi}\left(
 H\log(q/\pi)+2\Im\log\Gamma(1/4+\mu/2+iH/2)
 +\alpha_+-\alpha_-\right),
 \tag{7}
$$

where the log gamma is continued from positive real arguments in the
right half-plane.

To see this, go from $1/2-iH$ to $3/2-iH$, up the right edge and
back to $1/2+iH$. The change of argument of $\Xi$ on this path equals
the numerator of (7). On the right edge the Euler logarithm of $L$
has modulus at most $\log\zeta(3/2)\le\log3<\pi$, so its argument
values agree with the principal choices on both horizontal segments.
The remainder of the rectangle is the reverse of the reflected path,
and the functional equation makes its change of argument equal to that
of the first path. There are no boundary zeros. This proves (7) by the
argument principle, with no assumption about real zeros or symmetry
in the real axis.

For the ray test put $z=1\pm iH$ and expand $L(z+w,\chi)/(z+w)$ at
$w=0$. Every Taylor coefficient has absolute value at most $q$.
Indeed the summatory function $S(x)=\sum_{m\le x}\chi(m)$ has
$|S(x)|\le q$ by periodicity and cancellation, and partial summation
gives

$$
 \frac{L(z+w,\chi)}{z+w}=\int_1^\infty S(x)x^{-z-w-1}\,dx,
 \qquad \Re(z+w)>0.
$$

For coefficient $j$ the majorant integral is
$q\int_1^\infty x^{-2}(\log x)^j\,dx/j!=q$. Keeping degrees zero
through 21 thus gives a remainder of absolute value at most $q/2^{21}$
on $|w|\le1/2$. On each subinterval of $[-1/2,1/2]$ use interval
Horner evaluation, add the remainder in both coordinates and multiply
back by $z+w$. Accept a piece if the real part is strictly positive
or the imaginary part excludes zero. Otherwise bisect. At most nine
accepted pieces per segment suffice. For real characters conjugation
supplies the second segment.

The ball in (7) contains a unique integer in every case. The integer
counts and sign tests give the following breakdown.

| representatives | type | $n$ | witnesses in addition to the one in $(l,u)$ in absolute height |
|---:|:--|---:|:--|
| 33 | real | 2 | its reflection |
| 87 | nonreal | 1 | none needed |
| 20 | nonreal | 2 | a sign change between $-eu$ and $-eH$ |

Thus the indicated first zero is simple, has absolute height in
$(l,u)$, and there is no smaller zero anywhere in the strip. The
second zero for a real character has the same absolute height. This
proves the classification of $h>2$ and gives $33+2(87+20)=247$.
All 140 open brackets are disjoint. Scanning the representatives in
decreasing order of conductor and retaining successive record heights
gives exactly the table in §1. Equivalently, the last failing conductor
is the largest $q$ having an entry with $h>t$.

Finally, for $q\le400000$ Platt's Theorem 7.1 places any nontrivial
real zero at $1/2$ and his Theorem 7.2 excludes that central zero.
For $q>400000$ test B gives a nonreal zero of absolute height strictly
less than two. This proves the assertions for $h_*$ and completes
Theorem 1.

## 6. Scope and reproducibility

The [verification record](DirichletCutoffsVerification.md) describes
the exact and interval checks, the separate local Lean proofs and the
independent numerical comparison. The analytic steps are written proofs.
The classification for $h$ uses no external zero files. In particular
the small-conductor computations of BMOR and the
[public collection of O'Bryant and Rechnitzer](https://github.com/truculentmath/DirichletCharacters/tree/4cb2d20c63e4bf92b49ff92ca54b395e3dcc48ac)
are precedents for the data. The issue addressed here is the extension
to **all** conductors, together with a reproducible determination of
the entire cutoff function for $t\ge2$. We make no priority claim.
