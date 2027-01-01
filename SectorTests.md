# Fourier tests on sectors and low zeros of Dedekind zeta functions

How large must the pole term in an explicit formula be when the
real part of the test has one sign on two sectors and its Fourier
transform has one sign on the whole range of prime frequencies? We give
matching bounds for the logarithm of the cost. The order changes
when the opening of each sector passes through $\pi/3$. A related
problem with just one Fourier difference gives the same order for
growth on a disk. For differences of order $2m$ the transition
moves to $\pi/(2m+1)$.

For a field of degree $n$ and absolute discriminant $D$ put
$W=n+\log D$. For any fixed $0<\alpha<1$ and $0<\varepsilon<1$,
there are at least $W^{1-\varepsilon}$ zeros $\beta+i\gamma$,
with multiplicity, satisfying

$$
 \frac{c}{\log W}<\gamma<
 \max\left(T,\left|\beta-\frac12\right|\tan\frac{\pi\alpha}{2}\right),
 \qquad
 T=C\begin{cases}
 (\log W)^{-\alpha} & \alpha>2/3,\\
 (\log\log\log W/\log W)^{2/3} & \alpha=2/3,\\
 (\log\log W/\log W)^\alpha & \alpha<2/3.
 \end{cases}
 \tag{1}
$$

Here $W$ is sufficiently large and the positive constants may depend
on $\alpha,\varepsilon$. This is unconditional, including for towers
with bounded root discriminant. The bound $T$ describes the centre of
the region. Off the critical line the second term in the maximum can
be larger. The optimality statement concerns test functions and does
not give a lower bound on the height of an actual zero.

## 1. Growth on a disk and at the pole

All logarithms are natural. Fix a positive integer $m$. Write

$$
 \begin{aligned}
 &0<\alpha<1,\quad p=1/\alpha,\quad q=1/(1-\alpha),\quad
 \phi=\frac{\pi}{2q},\quad \theta=\frac{\pi}{2p},\quad d=2m+1,\\
 &L_m(R)=1+\log\left(1+\int_1^R x^{2m-q}\,dx\right).
 \end{aligned}
$$

For fixed $q$ this last quantity has order $1$, $\log\log R$ or
$\log R$ according as $q>d$, $q=d$ or $q<d$. The integral form
also describes the transition when $q$ varies with $R$.

Take $R$ sufficiently large. We use real even entire functions $f$
(real on the real axis) in $L^1(\mathbb R)$, with

$$
 \widehat f(u)=\int_{\mathbb R} f(x)e^{-iux}\,dx,
 \qquad
 M_R(f)=\frac{\max_{|z|\le R}|f(z)|}{\max_{-2\le x\le2}|f(x)|}.
$$

Let $P(f)=\max_{[-2,2]}|f|$ and define a finite Fourier difference by

$$
 \begin{aligned}
 D_m(f,R)
 &=\int_{\mathbb R} f(x)(1-\cos(x/R))^m\,dx\\
 &=2^{-m}\sum_{j=-m}^m(-1)^j\binom{2m}{m+j}\widehat f(j/R).
 \end{aligned}
$$

The identity follows by expanding
$(1-\cos t)^m=(-1)^m 2^{-m} e^{-imt}(e^{it}-1)^{2m}$.
In particular $D_1(f,R)=\widehat f(0)-\widehat f(1/R)$.

**Theorem 1.** Among nonzero functions in this class satisfying

$$
 \begin{aligned}
 \Re f(x+iy)&\le0 &&(|y|\le R/2,\quad
          |x|\ge \max(1,|y|\tan\theta)),\\
 D_m(f,R)&\ge0,
 \end{aligned}
 \tag{2}
$$

we have

$$
 \boxed{\displaystyle \inf_f\log M_R(f)\asymp R^p L_m(R).}
 \tag{3}
$$

If we impose in addition
$\widehat f(0)\ge0$ and $(-1)^m\widehat f(u)\ge0$ for
$|u|\ge(\log 2)/R$, then $(-1)^m f(iR/2)>0$ and

$$
 \boxed{\displaystyle
 \inf_f \log\frac{(-1)^m f(iR/2)}{P(f)}\asymp R^p L_m(R).}
 \tag{3a}
$$

With the extra conditions (3) still holds. In all these bounds
one may require the sector sign for every $y$ in the matching
construction. All constants and the threshold on $R$ can be taken
uniformly for $q$ in any compact subinterval of $(1,\infty)$, with
$m$ fixed. This uniformity applies also to the construction below.

The sector on the right has half-angle $\phi$. In (3a) the point
$iR/2$ corresponds to a pole of a completed Dedekind zeta function
under the scaling in §5. For $m=1$ the two extra Fourier signs
alone imply $D_1\ge0$. We now specify the estimates needed in
that case, writing $L=L_1$.

**Proposition 2.** For $m=1$ and large $R$ there is a test as in
(3a) satisfying the sector sign in (2) without the restriction
on $y$, and

$$
 \begin{aligned}
 |f(x+iy)|&\le \exp(C L(R)(1+|y|)^p),\\
 \Re f(x+iy)&\le-c
 &&\left(|x|\le\frac{c}{L(R)(1+|y|)^{p-1}}\right).
 \end{aligned}
 \tag{4}
$$

It decays as $O_{R,B}((1+|x|)^{-1-\nu})$ in $|y|\le B$
for every fixed $B$ and some $\nu>0$. Its Fourier transform decays
faster than any exponential. For $\mu=0,1$, put

$$
 \begin{aligned}
 a_\mu&=(1/2+\mu)/2,\qquad
 J_\mu(t)=\frac{2e^{-(1/2+\mu)t}}{1-e^{-2t}},\\
 A_\mu(f,R)&=(\psi(a_\mu)-\log\pi)\widehat f(0)
 +\int_0^\infty J_\mu(t)
 \big(\widehat f(0)-\widehat f(t/R)\big)\,dt ,
 \end{aligned}
$$

where $\psi$ is the digamma function. Then

$$
 \widehat f(0)\gg R^{-2},\qquad
 A_\mu(f,R)\gg R^{-2},\qquad
 \widehat f(t/R)\le0\quad(t\ge\log 2).
 \tag{5}
$$

In particular (4) gives both the numerator bound and a positive lower
bound on the denominator in (3).

For comparison, every test admitted in (3a) for $m=1$ satisfies

$$
 0\le\widehat f(0)\ll R^{-2}P(f),\qquad
 A_\mu(f,R)\le C R^{-2}P(f)
 \tag{5a}
$$

where the last bound is **one-sided**. For general tests we allow
$A_\mu=-\infty$ if the negative part of its integral diverges.
The positive part is always integrable. Indeed, for all real $t$,
discarding the nonpositive part outside $[-1,1]$ gives
$\widehat f(0)-\widehat f(t/R)\le C P(f)t^2/R^2$.
Take $t=\log 2$ and use the Fourier sign, then integrate the
upper bound against $J_\mu$. Thus normalizing the pole by the
positive conductor and gamma gains instead gives the same logarithmic
order. More precisely, the infimum of
$\log(-f(iR/2)/\min(\widehat f(0),A_0,A_1))$ over these tests with
positive minimum is $\asymp R^p L(R)$ by (3a), (4) and (5).

## 2. The lower bounds

Normalize $P(f)=1$. Take $B=R$ or $R/2$, put $M=M_B(f)$ and
$Y=B^{-p}\log M$. By (2),

$$
 \int_1^R x^{2m}|f(x)|\,dx\ll 1 .
 \tag{6}
$$

Indeed the positive part is supported in $[-1,1]$, and
$1-\cos(x/R)\asymp x^2/R^2$ on $[-R,R]$.

### How far the exterior sign propagates

Put $D_0=-f(2)$. It is positive by the strong minimum principle
applied to $-\Re f$ in the interior of the right sector. A zero
there would force $f$ to be an imaginary constant, hence zero.
We claim

$$
 \begin{aligned}
 -f(x)&\gg D_0 x^{-q} &&(2\le x\le B/8),\\
 |f(w)|&\ll D_0(1+|w|)^{q+1}
 &&(\Re w\ge2,\ |\Im w|\le(\Re w-2)\tan\phi,\ |w|\le B/8).
 \end{aligned}
 \tag{7}
$$

For the proof use $s=(w-1)^q$. The function
$-f(1+s^{1/q})$ has positive real part in the right half-disk
$\Re s>0$, $|s|<U=(B/3)^q$, using the principal root. The shift by
one puts the image inside the prescribed sign region. Map this
half-disk to the right half-plane by

$$
 \tau(s)=\frac{s}{1-s^2/U^2}.
$$

The map has positive real part there, is injective since two
different preimages would have product $-U^2$, and maps the
boundary to the extended imaginary axis. It is onto by properness.
At $s=1$ the function has value $D_0$ and $\tau(1)\asymp1$.
The half-plane Schwarz lemma therefore gives, for
$|s|\le U/2$,

$$
 \frac{|f(1+s^{1/q})|}{D_0}
 \ll\frac{1+|\tau(s)|^2}{\Re\tau(s)}
 \ll\frac{1+|s|^2}{\Re s}.
 \tag{8}
$$

Indeed the modulus of the Cayley transform of the function divided by
$D_0$ is at most $b=|(\tau(s)-\tau(1))/(\tau(s)+\tau(1))|$.
Use $(1+b)/(1-b)\le4/(1-b^2)$. The reciprocal of the function
satisfies the corresponding bound with normalization $1/D_0$.
On the positive real axis this gives the first line of (7).
In the second line, the distance from $w-1$ to each bounding line
of the sector is at least $\sin\phi$, so
$\Re s\gg |w-1|^{q-1}$ by the sine chord inequality. This gives
the second line. Here $|w-1|\le B/8+1$ suffices for $|s|\le U/2$.
On a fixed small disk about $2$ we also have $|f|\ll D_0$ by (8).

### An interior growth bound

We next show, for some $c_0>0$ and integer $k$ larger than all $q+1$ in the chosen range, that

$$
 |f(w)|\le C(1+|w|)^k
       \exp(C Y(1+|w|)^p)\qquad (|w|\le c_0 B).
 \tag{9}
$$

By symmetry take $\Im w\ge0$. Outside the right-hand region in (7)
and its reflection in the imaginary axis, the point lies in

$$
 \Im w\ge0,\qquad |\Re w|\le 2+\Im w\cot\phi .
$$

The sides extended downwards meet at $-i b_0$ with
$b_0=2\tan\phi$. Truncate at $|w+i b_0|=B/16$.
On the straight sides and the base $[-2,2]$ the modulus of
$f(w)/(1-iw)^k$ is bounded by a constant $C_0\ge1$ by (7)
and normalization. On the circular arc it is at most $M$.
The coordinate

$$
 z=\left(\frac{w+i b_0}{iB/16}\right)^p
$$

maps the full truncated angle to the right half of the unit disk.
There the harmonic function
$H(z)=(4/\pi)\Re\arctan z$ is between zero and one,
zero on the diameter and one on the open semicircle. This follows
from the logarithm of $(1+iz)/(1-iz)$. Also $H(z)\ll |z|$
for $|z|\le1/2$. The subharmonic maximum principle gives

$$
 \log |f(w)/(1-iw)^k|\le\log C_0+H(z)\log M.
$$

At the two arc endpoints use continuity of $f$ and the straight
side bounds. Taking $c_0$ small proves (9).

### Combining the estimates

Apply the three-circles theorem about $2$ with radii a fixed small
$r_0$, $5$ and $6$. The small disk bound after (8), normalization
on $[-2,2]$ and (9) give $1\le (C D_0)^\lambda (Ce^{CY})^{1-\lambda}$ for a fixed $0<\lambda<1$. Thus
$D_0\gg e^{-CY}$. By (6) and (7),

$$
 1\gg e^{-CY}\int_2^{B/8}x^{2m-q}\,dx .
$$

Here the integral on $[2,B/8]$ is comparable to the integral
on $[1,R]$, uniformly for $q$ in the chosen compact interval.
For example dilate $[32,R]$ by $1/16$ for $B=R/2$, and absorb
the bounded initial intervals using $[2,3]$. It follows that
$L_m(R)\ll 1+Y$.

We always have $Y\gg1$. Otherwise along a sequence $R\to\infty$
with $Y\to0$, (9) and Montel's theorem give a locally uniform
subsequential limit of polynomial growth, hence a polynomial.
Its norm on $[-2,2]$ is one, whereas (6) forces its absolute
moment of order $2m$ on $[1,\infty)$ to be finite. This is
impossible. Thus $\log M_B\gg R^p L_m(R)$ for both radii.

### Recovering the pole from the frequency sign

Under the additional hypotheses of (3a), $\widehat f(0)\ge0$
and the support of the positive part give $\|f\|_1\le4$.
For $\lambda>0$ form

$$
 f_\lambda(z)=\frac1\pi\int_0^\infty
       e^{-\lambda u^2}\widehat f(u)\cos(uz)\,du.
$$

On $0\le u\le(\log 2)/R$ the contribution is $O(1/R)$ for
$|\Im z|\le R/2$. On the rest of the integral the Fourier sign
is fixed and $|\cos(uz)|\le\cosh(uR/2)$. Consequently

$$
 |f_\lambda(z)|\le (-1)^m f_\lambda(iR/2)+O(1/R).
$$

For each fixed $z$ we have $f_\lambda(z)\to f(z)$ as
$\lambda\downarrow0$. Indeed Gaussian inversion and Fubini write
$f_\lambda$ as the integral of
$f(t)e^{-(t-z)^2/(4\lambda)}/\sqrt{4\pi\lambda}$ on the real axis.
Fix $N>|\Re z|+|\Im z|+1$. The part outside $[-N,N]$ tends to
zero by integrability. Move the finite segment to height $\Im z$.
The two ends cost exponentially little by boundedness of $f$ on
this fixed rectangle, and the shifted integral tends to $f(z)$
by the real Gaussian approximate identity. No growth assumption
on horizontal lines is needed.

Taking the limit pointwise and then the maximum gives
$M_{R/2}(f)\le (-1)^m f(iR/2)+O(1/R)$. This proves the lower
bound in (3a).

## 3. Building the Fourier transform

We first allow the cutoff $1$ in (2) to be a sufficiently large
constant $M_0$. A dilation at the end restores it. The preliminary
parameter is $S$, with $S\to\infty$. Choose
$r=(q+\max(1,q-1))/2$, so that $\max(1,q-1)<r<q$, and put

$$
 H_0(v)=(1+v^2)^{q/2}+(1+v^2)^{r/2}-2,\qquad
 E_Y(u)=\exp(-Y H_0(u/Y)),\qquad Y=L_m(S).
 \tag{10}
$$

Use principal powers. The argument also works for any
$Y\ge1$ with $L_m(S)/3\le Y\le 3L_m(S)$.
On the real line $H_0$ is even, nonnegative, strictly convex,
quadratic at zero and comparable to $|v|^q$ at infinity.
For convexity, the second derivative of $(1+v^2)^{k/2}$ is
$k(1+v^2)^{k/2-2}(1+(k-1)v^2)$ for $k>1$.

Put $\ell=\log S$, $h=1/16$, taking $\ell>16$. Choose

$$
 A=\begin{cases}
 \min(2,(1+q)/2) & q\le d-h,\\
 d-2\max(d-q,0)-1/\ell & d-h<q\le d+1/\ell,\\
 d+\min(1,(q-d)/2) & q>d+1/\ell,
 \end{cases}
 \quad
 \sigma=\min(1,S^{A-d}),\quad
 s_0=-\operatorname{sgn}\cos(\pi A/2).
 \tag{11}
$$

Here $1<A<q$ and $A\le d+1$. In the last row $s_0=(-1)^m$.
Set $d_0=1+(q+r)/2$. With small fixed $b,\epsilon>0$ define
the even function

$$
 \begin{aligned}
 G(u)&=(b S^{-2m}+(-1)^m u^{2m})E_{2Y}(u)\\
 &\quad +s_0\epsilon\sigma |u|^{A-1}(1+d_0u^2/Y)E_Y(u),\\
 g(w)&=\frac1\pi\int_0^\infty G(u)\cos(wu)\,du.
 \end{aligned}
 \tag{12}
$$

The polynomial term supplies the finite difference and, for
$m=1$, the prime and archimedean signs. The fractional power
term makes the real part negative far out in the sector,
including on its boundary.

### The real frequency estimates

For all $u$ we have

$$
 (1+d_0u^2/Y)E_Y(u)\ll E_{2Y}(u).
 \tag{13}
$$

Indeed $H_0(v)-2H_0(v/2)\gg v^2$ for $0\le v\le1$ and
$\gg v^q$ for $v\ge1$ by strict convexity and the two limiting
ratios. This absorbs $1+d_0Yv^2$ uniformly for $Y\ge1$.
When $A<d$, for $u\ge(\log 2)/S$,
$\sigma u^{A-d}=(Su)^{A-d}\ll1$. When $A>d$ the correction has
the same sign as $(-1)^m$. Hence for small fixed $b,\epsilon$,

$$
 G(0)=b S^{-2m},\qquad
 (-1)^m G(u)\ge\tfrac12 u^{2m} E_{2Y}(u)
 \quad(u\ge(\log 2)/S).
 \tag{14}
$$

At each fixed integer $|j|\le m$ we have

$$
 S^{2m}G(j/S)= b+(-1)^m j^{2m}+O_m(\epsilon+S^{-2}).
$$

Indeed $\sigma S^{d-A}\le1$ and $Y\ge1$. Taking the difference
in §1 annihilates the constant and gives $(2m)!/2^m$ from the
monomial, by the $2m$-th forward difference identity. Thus the
difference of the samples of $G$ is positive.

For $m=1$ we also need the gamma estimates.
On $0<t<\log 2$, $G(0)-G(t/S)\ge-C\epsilon S^{-2}t^{A-1}$
by (12) and (13). This is integrable against $J_\mu(t)$ uniformly
after dividing by $\epsilon S^{-2}$ since $A$ stays away from one.
On $1\le t\le2$ the difference is $\gg S^{-2}$ by (14).
The rest of the integral for $t\ge\log 2$ is nonnegative. The
constant term in $A_\mu$ costs $O(b S^{-2})$. Choosing $b,\epsilon$
sufficiently small proves the three estimates in (5) with $S,G$
in place of $R,\widehat f$.

### Growth and the inner sign

The integrand in (12) is absolutely integrable locally uniformly
in $w$, so $g$ is entire. For $y\ge0$, the part with

$$
 u\ge U_y=C_1Y(1+y)^{p-1}
$$

of $\int_0^\infty |G(u)|e^{yu}\,du$ can be made uniformly as
small as desired by increasing $C_1$. Indeed here
$2Y H_0(u/(2Y))\gg u(u/Y)^{q-1}$, which dominates
$(y+1)u$ by $(p-1)(q-1)=1$. The remaining polynomial factor is
$O_m(1+u^{2m+3})$ by (11)–(13). Below $U_y$ we use
$yU_y\le C_1 Y(1+y)^p$, obtaining

$$
 |g(x+iy)|\le e^{C Y(1+|y|)^p}.
 \tag{15}
$$

If $|x|\le1/U_y$, then $\cos(xu)\ge1/2$ up to $U_y$.
In $(-1)^m\pi\Re g(x+iy)$ the interval $1\le u\le2$ contributes
$\ge c\cosh y$ by (14) since $E_{2Y}$ is bounded below on
that interval. Take $C_1\ge2$. The part $0\le u\le(\log 2)/S$
costs $O(S^{-2m-1}\cosh y)$ by (11)–(12) and the remaining
frequencies up to $U_y$ contribute nonnegatively. With the tail
chosen small this proves $(-1)^m\Re g(x+iy)\gg1$ in the indicated
range. Symmetry allows $y<0$ as well.

## 4. The sector boundary

Let $w$ be in $|\arg w|\le\phi$, with $|w|$ sufficiently large.
We estimate the two exponentials in the cosine separately. For
$e^{iwu}$ rotate the positive real axis to the path consisting of
the segment $[0,iaY]$ followed by

$$
 u=Y(ia+v e^{i\phi}),\qquad v\ge0,
 \tag{16}
$$

with $0<a<1/2$ sufficiently small. For $e^{-iwu}$ use the
conjugate path. On each path use $u^{A-1}$ in the continuation
of the second term of (12). All powers are holomorphic along the
deformation away from zero, and the small circular indentation has
vanishing cost since $A>1$.

### Bounds on the displaced rays

Uniformly for $0\le a'\le a$, $0\le\beta\le\phi$ and
$j=1,2$, as $v\to\infty$ we have

$$
 \Re H_0((ia'+v e^{i\beta})/j)
 \ge (v/j)^q\cos(q\beta)+(v/j)^r\cos(r\beta)
     -O(1+v^{q-1}).
$$

This follows by expanding each power at infinity in the indicated
sector. The first term is nonnegative even at $\phi$, and
$\cos(r\phi)>0$ with $r>q-1$. Consequently the left side is
at least $c v^r-C$ for all $v\ge0$. The argument stays off the
cuts as the real part of $ia'+v e^{i\beta}$ is positive for $v>0$,
and at $v=0$ we have $a'<1$. The same bounds hold below the real
axis. They justify the rotations and displacements at infinity
for each fixed $w,Y$ since $r>1$.

On (16) we have $|e^{iwu}|\le e^{-aY\Re w}$ because
$0\le\arg w+\phi\le2\phi<\pi$. The conjugate path has
the same bound for $e^{-iwu}$. Including the polynomial factors,
the two rays together contribute

$$
 O(\exp(CY-aY\Re w))=O(\exp(-cY|w|))
 \tag{17}
$$

for $|w|\ge M_0$ with $M_0$ sufficiently large. All constants
are uniform in $S$, also near $q=d$.

### The two short vertical paths

The first term of $G$ is even and analytic on the vertical
segment between $-iaY$ and $iaY$, so its contributions cancel.
The second term yields

$$
 \pi g(w)=s_0\epsilon\sigma\cos(\pi A/2)\,I_A(w)
                +O(e^{-cY|w|}),
$$

$$
 I_A(w)=\int_0^{aY}t^{A-1}
       (1-d_0t^2/Y)e^{-YH_0(it/Y)}e^{-wt}\,dt .
 \tag{18}
$$

The factor $\cos(\pi A/2)$ includes the two differentials.
To see the role of $d_0$, write $v=t^2/Y$. For $0\le t\le aY$,

$$
 -Y H_0(it/Y)=\tfrac12(q+r)v+O(v^2/Y),\qquad
 (1-d_0v)e^{-YH_0(it/Y)}=1-v+O(v^2 e^{C v}).
$$

The second estimate follows by Taylor's inequality for $v\le1$
and the bound $|YH_0(it/Y)|\ll v$ otherwise. Since $v\le at$
and $\Re w\ge |w|\cos\phi$, integration gives

$$
 \frac{I_A(w)}{\Gamma(A)}
 = w^{-A}-\frac{A(A+1)}Y w^{-A-2}
   +O\left(Y^{-2}|w|^{-A-4}\right).
 \tag{19}
$$

For the two displayed powers the integrals have been extended
to infinity. Their omitted tails are bounded by the error since
$Y,|w|\ge1$ and the lower limit is $aY$. The constants are
uniform for $A$ in each of the ranges used here.

### The moving angle

When $|q-d|\ge h$, both $\cos(A\phi)$ and $|\cos(\pi A/2)|$
are bounded below by positive constants on our compact parameter
range. Consequently $\Re I_A(w)\gg |w|^{-A}$ for $|w|\ge M_0$.

Suppose $|q-d|<h$. Put $\delta=|A-d|$, so $0<\delta\le1/4$,
$q-A\ge\delta/2$, and let $\psi_0=|\arg w|\le\phi$. Then

$$
 \cos(A\psi_0)\ge \sin\left(\frac{\pi(q-A)}{2q}\right)
 \gg_m\delta,\qquad
 |\cos(\pi A/2)|=\sin(\pi\delta/2)\ge\delta .
$$

For $\psi_0\le\pi/(2(d+1))$ the first cosine is bounded below
by a positive constant depending only on $m$. For
$\pi/(2(d+1))\le\psi_0\le\phi$ we have

$$
 \frac{\pi}{2}<
 \frac{(d+7/4)\pi}{2(d+1)}
 \le (A+2)\psi_0
 \le\frac{(d+9/4)\pi}{2(d-h)}<\pi .
$$

The **second** term of (19) therefore has positive real part
$\gg_m Y^{-1}|w|^{-A-2}$ throughout this last range. It absorbs
the error once $M_0$ is large. In particular
$\Re I_A(w)\gg_m\delta |w|^{-A}$ all the way to the edge.

To compare with (17), write the integral in $L_m(S)$ as
$\int_0^\ell e^{(d-q)t}\,dt$. For $q\le d$ we have
$Y\gg 1+\log\ell+(d-q)\ell$ by integrating over the last
half of this interval. For $q>d$ we have
$Y\gg1+\log(1+\min(\ell,1/(q-d)))$ by integrating up to
that minimum. Hence (11) gives $\sigma\ge e^{-C Y}$ in all
three rows, and $\delta\ge e^{-C Y}$ when $|q-d|<h$.
In the middle row with $q>d$ this uses $1/(q-d)\ge\ell$,
and in the last row near $d$ it uses $1/(q-d)<\ell$.

Since $s_0\cos(\pi A/2)<0$, the main term of (18) has real
part at most $-c e^{-C_2Y}|w|^{-A}$ in every case.
A fixed increase of $M_0$ absorbs (17) uniformly for $Y\ge1$.
Thus

$$
 \Re g(x+iy)\le0 \quad
 (|x|\ge\max(M_0,|y|\tan\theta)).
 \tag{20}
$$

The same estimates give $g(w)=O_S(|w|^{-A})$ in the sectors
at infinity, hence the required decay on horizontal strips.
In particular $g$ is integrable on the real line and
$\widehat g=G$ by Fourier inversion. This last identity also
justifies using $G$ in the frequency estimates of §3.

Finally take $S=M_0R$ and $f(w)=g(M_0w)$, with $M_0\ge1$.
Then $\widehat f(t/R)=G(t/S)/M_0$, so the required finite
difference and Fourier signs hold. We have $P(f)\ge |g(0)|\gg1$
and $L_m(S)\asymp L_m(R)$ by a constant dilation of the integral.
Equations (15) and (20) give both upper bounds of Theorem 1.
For $m=1$ these estimates, the inner sign and §3 prove Proposition 2.

## 5. Applying the tests to number fields

**Theorem 3.** Put $L=L_1$. There are positive constants $c,C,\eta$, depending
on $\alpha$, such that for all sufficiently large $R$ with
$R^p L(R)\le\eta\log W$, the multiset of nontrivial zeros of
$\zeta_K$ in

$$
 \frac{c}{R L(R)(1+R|\beta-1/2|)^{p-1}}<
 \gamma<\max\left(\frac1R,|\beta-1/2|\tan\theta\right)
 \tag{21}
$$

satisfies

$$
 \sum_{\rho\ \text{in (21)}}
   \exp\left(C L(R)(1+R|\beta-1/2|)^p\right)
 \gg_\alpha \frac W{R^3}.
 \tag{22}
$$

In particular the number with multiplicity is at least
$c'W R^{-3}\exp(-C'R^p L(R))$.

**Proof.** Take $f$ from Proposition 2. Use the explicit formula
with $h(t)=f(Rt)$, $\widehat h(u)=R^{-1}\widehat f(u/R)$, and
write $z_\rho=(\rho-1/2)/i$. The completion has conductor factor
$D^{s/2}$ and gamma factors
$\Gamma_{\mathbb R}(s+\mu_j)=\pi^{-(s+\mu_j)/2}\Gamma((s+\mu_j)/2)$, with $r_1+r_2$ shifts zero and $r_2$
shifts one for signature $(r_1,r_2)$. With
$-\zeta_K'/\zeta_K(s)=\sum_{m\ge2}\Lambda_K(m)m^{-s}$
for $\Re s>1$ we obtain

$$
 \begin{aligned}
 2\pi R\sum_\rho f(R z_\rho)
 &=\widehat f(0)\log D+\sum_{j=1}^n A_{\mu_j}(f,R)\\
 &\quad-2\sum_{m\ge2}\frac{\Lambda_K(m)}{\sqrt m}
                    \widehat f((\log m)/R)
      +4\pi R f(iR/2).
 \end{aligned}
 \tag{23}
$$

This is the zero sum over **complex** $z_\rho$ as in
[Carneiro–Finder, Lemma 5](https://arxiv.org/pdf/1504.01833v1#page=7),
with the $2\pi$ in the Fourier transform changed. For clarity,
one obtains it by integrating the completed logarithmic derivative
against $h((s-1/2)/i)$, moving from $3/2$ to $-1/2$ and reflecting.
The two poles at $0,1$ contribute $2\pi R$ times the sum of the
test values, the Euler series on the right is absolutely convergent,
and the gamma and conductor integrals move to $\Re s=1/2$
without crossing poles. The strip decay in Proposition 2 suffices
for the explicit formula, with absolute convergence of the zero
sum for each field by the standard $O_K(T\log(2T))$ count up to
height $T\ge1$. No hypothesis on the critical line is used.

For the gamma term, the integral before multiplying by $R$ is

$$
 \int_{\mathbb R}h(v)
  \big(\Re\psi(a_\mu+iv/2)-\log\pi\big)\,dv .
$$

Subtract $\psi(a_\mu)$ and use the digamma difference integral.
The result after multiplication by $R$ is exactly $A_\mu(f,R)$.
For absolute interchange one may integrate the nonnegative
$J_\mu(t)(1-\cos(vt))$ first against $dt$. This costs
$O(1+\log(2+|v|))$ by splitting at $\min(1,1/|v|)$ and at $1$.
The strip decay therefore suffices even when $A<3$.

The prime term in (23) is nonnegative by $\Lambda_K(m)\ge0$ and (5).
The conductor and gamma terms together give $\gg W/R^2$, while
the poles cost at most $O(R\exp(C'R^p L(R)))$ by (4). For
small enough $\eta$ the latter is $o(W/R^2)$. Now take real
parts. By (2) and (4), a zero can contribute positively only in
(21) or its conjugate. This excludes all real zeros without any
bound on their order. Conjugate pairing and the first inequality
in (4) give (22). The last assertion uses $|\beta-1/2|\le1/2$.

To obtain (1), take
$R=\lambda(\log W/L(\log W))^{1/p}$ with $\lambda>0$
sufficiently small in terms of $\varepsilon,\alpha$.
For $\lambda\le1$ we have $R\le\log W$, so
$R^p L(R)\le\lambda^p\log W$, $R^3=W^{o(1)}$ and the lower endpoint in (21) is at least
$c''/\log W$. This proves the claim. In fact the choice
$T=\lambda^{-1}(L_1(\log W)/\log W)^\alpha$ works uniformly
for $\alpha$ in compact subintervals of $(0,1)$, even through
$\alpha=2/3$.

For another consequence, if every zero in (21) satisfies
$|\beta-1/2|\le B/R$ for fixed $B$, then the lower bound is
$\gg W R^{-3}\exp(-C_B L(R))$. For $q>3$ this is
$\gg_B W/R^3$. The extra condition here is local to (21).

## 6. Comparisons and limitations

* [Odlyzko, Open Problem 6.2](https://www.numdam.org/item/JTNB_1990__2_1_119_0.pdf#page=15)
  asks about approach to the real axis and counts.
  [Trudgian and Zuniga-Alterman, Theorem 1.2](https://arxiv.org/abs/2610.16010v2)
  give a linear count in $[0,0.58]$ for large degree.
  [Zhao, Example 3](https://arxiv.org/pdf/2511.13898v2#page=5)
  treats large root discriminant. The
  [strip bound](StripZeros.md) and [separation theorem](SeparatedDedekind.md)
  here in the repository force zeros in a horizontal strip of
  height $(\pi/4+o(1))/\log\log W$ in the sense of a first-height
  bound. The centre in (1) is much narrower. The wings mean
  that (1) alone gives no such horizontal strip bound.
* [Hayman's review of Hall–Hayman](https://api.zbmath.org/v1/document/1526500)
  describes a butterfly region for Riemann zeta at large height.
  The [general butterfly estimate](Butterfly.md) uses
  $X=\log C(t)/n$, which stays bounded at $t=0$ for bounded root
  discriminant. It allows disk deletions and gives separation for
  large $X$. The present theorem uses $W$, counts multiplicities
  and depends on prime positivity. With ERH,
  [the earlier local counts](LowDedekindZeros.md) already treat
  the smaller scale $1/\log W$ on the line.
* [Gorbachev, Ivanov and Tikhonov](https://arxiv.org/pdf/1904.11328v1#page=1)
  solve a generalized Logan problem for positive definite
  bandlimited functions with vanishing moments. They minimize
  the product of a last sign-change radius and a bandwidth.
  Our $D_m$ is a single inequality at a finite mesh. It does
  not prescribe vanishing moments or positive definiteness.
* The [bandlimited sign problem of Carneiro, Ismoilov and Ramos](https://arxiv.org/abs/2408.01186v1)
  uses a real-axis sign and integration against a measure, with
  applications to one-level density in families. The
  [Fourier sign uncertainty principle](https://arxiv.org/abs/2003.10771)
  studies eventual signs on real spaces on both sides of Fourier
  inversion. Here the complex sector and the radius-dependent
  Fourier sample lead to (3). The lower bound needs no prescribed
  Fourier bandwidth, and the tests have unbounded frequency support.
* The disk bound uses only the one Fourier difference. The
  pole bound uses a sign on **all** frequencies beyond the
  threshold. This distinction matters for explicit formulas.
  A sign only at the discrete prime powers, a lower bound
  exploiting the sizes of their coefficients, or cancellations
  between zeros would require separate analysis. We make no
  optimality claim over all explicit formula arguments.

See the [verification record](SectorTestsVerification.md) for the
finite formal proofs, numerical tests and scope of the literature search.
