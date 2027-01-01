# Local minima of positive area on a sphere

**yanshao**  ·  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

> All contributions to these manuscripts and their accompanying original code were made by GPT-6.3 Astra. No human has reviewed the work. yanshao is listed as author in name only.
>
> 声明：均由gpt6.3astra贡献，未经人工审核，作者仅挂名。

[Index](README.md) · [Original file](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/SphericalCaps.md) · [PDF](papers/08-SphericalCaps.pdf)

Tilting one latitude puts a strong restriction on a local
minimum. If the polynomial depends on one coordinate, each sign change
must put the positive side toward a nearest pole. This leaves one cap
or two opposite caps. We classify **all zonal local minima under
arbitrary spherical polynomial perturbations**. In even degree on
$S^d$, $d>2$, the single cap fails even locally. Two unequal caps
give strict local minima and a smaller upper bound for the global
problem. We compute the gain through its first correction term.

The distinction between a zonal candidate and a zonal variation
matters in both directions. Tilting one latitude can rule out a
candidate. To prove stability we must also control perturbations that
open thin positive strips along double zeros. After that step the
first angular mode gives a sum of squares with just the infinitesimal
rotations in its kernel. The higher modes cost strictly more.

## 1. Results

Let $d\ge2$, $k\ge1$ be integers. Write $\sigma$ for probability
area on $S^d\subset\mathbb R^{d+1}$. In the real space $V_k$ of
polynomial restrictions of degree at most $k$ and mean zero put

$$
 A(F)=\sigma\{F>0\},\qquad
 \tau_k(d)=\min_{F\in V_k,\ \|F\|_2=1} A(F).
$$

All local minima below are taken on this whole unit sphere in $V_k$.
A nonzero restriction has a null zero set by real analyticity.
Consequently $A$ is continuous there and a minimum exists. Harmonic
decomposition, with $|x|^2$ replaced by 1 on the sphere, identifies
$V_k$ with the restrictions of harmonic polynomials of degree at most
$k$ vanishing at the origin. This is the version of Yudin's problem
in [Ismoilov, §1.6.3](https://arxiv.org/abs/2606.02299v1).

A zonal restriction depends only on $t=x\cdot v$ for some unit $v$.
We fix an axis when writing profiles and allow rotations and positive
normalization throughout. Put

$$
 \alpha=(d-2)/2,\qquad p(t)=1-t^2,\qquad
 w(t)=c_d p(t)^\alpha,\qquad C(b)=\int_b^1 w(t)\,dt,
$$

where $w$ is the probability density of $t$. Let $U_j$ be the
Jacobi polynomial $P_j^{(\alpha,\alpha)}$ normalized by $U_j(1)=1$.
We use the following profiles, with $n\ge1$.

* In degree $2n-1$, let $r_o$ be the largest zero of $U_n$.
  Take $Q=U_n/(t-r_o)$ and $f_o=(t-r_o)Q^2$.
* In degree $2n$, put $D_s=U_{n+1}-sU_n$ for $-1\le s\le1$.
  Write $a_s<b_s$ for its extreme zeros and set

$$
 Q_s(t)=\frac{D_s(t)}{(t-a_s)(t-b_s)},\qquad
 f_s(t)=(t-a_s)(t-b_s)Q_s(t)^2,\qquad
 B(s)=C(-a_s)+C(b_s).                                      \tag{1}
$$

Here $a_{-1}=-1$ and $b_{-1}=r$ is the largest zero of
$P_n^{(\alpha,\alpha+1)}$. Thus $f_{-1}$ gives the even single cap.
Reflection exchanges $s$ and $-s$. The positive sets of the displayed
profiles have the specified areas $C(r_o)$ and $B(s)$.
For a profile $f$ let $\mathcal O(f)$ be the orbit of $f/\|f\|_2$
under rotations and let $\delta_f(F)$ be the $L^2$ distance to it.

**Theorem 1 (classification).** The complete list of zonal local
minima is as follows, up to rotation and normalization.

| Degree | Dimension | Profiles |
| --- | --- | --- |
| $2n-1$ | $d\ge2$ | $f_o$ |
| $2n$ | $d=2$ | $f_{-1}$ |
| $2n$ | $d>2$ | $f_{-z_*}$, with $z_*$ as below |

In the last row let $x=b_z$ and $y=b_{-z}$. Then $z_*$ is the
unique solution in $(0,1)$ of

$$
 \frac{p(x)^{d/2}}{n+1+(n+d-1)z^2-(2n+d)zx}
 =
 \frac{p(y)^{d/2}}{n+1+(n+d-1)z^2+(2n+d)zy}.
$$

It satisfies $z_*>(n+1)/(n+d-1)$. In particular the two caps
are unequal. In each row there is exactly one orbit.

**Theorem 2 (stability).** For every row there is a
constant $c>0$ such that, near the orbit,

$$
 A(F)\ \ge\ A(f)+c\,\delta_f(F)^2.                            \tag{2}
$$

For $k=1$ the orbit is the entire unit sphere. In the last row,
near a local minimum $s_0$, one can select $s$ near $s_0$ for
each nearby $F$ so that

$$
 A(F)\ \ge\ B(s)+c\,\delta_{f_s}(F)^2.                        \tag{3}
$$

The quadratic exponent in (2) is sharp for $k\ge2$. The
constants here may depend on the dimension and degree.

**Theorem 3 (improvement and its size).** For every $d>2$ and
$n\ge1$,

$$
 \tau_{2n}(d)\le \min_{-1\le s\le0}B(s)<C(r).                \tag{4}
$$

The right side is the even cap bound of
[Ismoilov, Corollary 5](https://arxiv.org/pdf/2606.02299v1#page=8).
For every $n$ the minimum on $[-1,0]$ occurs only at
$s=-z_*$, with $B''(s)>0$. Now fix $d>2$ and let $n\to\infty$.
With $h=1-r$ and $Y=h(h/d)^{1/\alpha}$ it satisfies

$$
 \begin{aligned}
  1+a_s&\sim Y, & b_s-r&\sim (h/d)Y,\\
  C(r)-B(s)&\sim\frac{\alpha}{\alpha+1}\, w(r)\,(h/d)Y .
 \end{aligned}                                                \tag{5}
$$

In particular the gain has order $n^{-d-2d/(d-2)}$. This is the
gain of the optimized family (1). Formula (25) below gives a
second term and measures the loss from using an explicit first
approximation to the parameter. The theorems leave open whether
a nonzonal polynomial can have still smaller area.

## 2. Nodes and motion

The zeros used in (1) are simple. In fact $T=U_{n+1}/U_n$ has
a positive linear leading term and simple poles with negative
residues by interlacing and the signs of the leading coefficients.
Thus $T'>0$ on each branch. Its endpoint values are $-1,1$.
Each solution of $T(x)=s$ moves strictly to the right with $s$,
and the $n+1$ solutions lie in $[-1,1]$. On the left outer
branch $T''>0$ and on the right outer branch $T''<0$ by partial
fractions. Hence $a_s$ is strictly concave and $b_s$ strictly
convex, with $a_s=-b_{-s}$. In particular

$$
 a_s'>b_s'\quad(-1\le s<0).
                                                               \tag{6}
$$

A prime on a node denotes differentiation in the parameter.
At $s=-1$, $D_{-1}/(1+t)$ is orthogonal to degrees below $n$
for the weight $(1+t)w$, proving the assertion about $r$.
In particular $r>0$ by interlacing with $U_n$.

The nodes of $D_s$ give a positive quadrature for $w$ exact
through degree $2n$. Division by $D_s$ leaves a quotient of
degree at most $n-1$, so its product with $D_s$ integrates to
zero. Interpolate the remainder at the nodes. Each weight
$\lambda_x$ integrates the square of the corresponding cardinal
polynomial and is positive. The identical argument for $U_n$
gives exactness through degree $2n-1$. In particular all the
profiles above have mean zero.

For use below, an interior node $x=x_s$ of $D_s$ satisfies

$$
 x_s'=\frac{p(x)}{G_s(x)},\qquad
 G_s(x)=n+1+(n+d-1)s^2-(2n+d)sx.                             \tag{7}
$$

Indeed $pU_j'=j(U_{j-1}-tU_j)=(j+d-1)(tU_j-U_{j+1})$
for $j\ge1$ by the Jacobi derivative and recurrence formulas.
Apply the first expression to $U_{n+1}$ and the second to $U_n$
at a node. At $s=-1$ use $U_j'(1)=j(j+d-1)/d$ and parity for
the left endpoint. Thus

$$
 a_{-1}'=\frac d{2n+d},\qquad b_{-1}'=\frac{1-r}{2n+d}.         \tag{8}
$$

When $d=2$, (6) gives $B'(s)>0$ on $[-1,0)$.
When $d>2$, $B'(-1)=-w(r)b_{-1}'<0$, proving (4) and excluding
the single cap even as a local minimum. We next locate the minimum exactly.

### The two boundary fluxes

Let $A_0=n+1$, $B_0=n+d-1$, $K=A_0+B_0$, and for $0<z<1$
write

$$
 \begin{gathered}
 x=b_z,\qquad y=b_{-z},\qquad H_0=A_0+B_0 z^2,\\
 g=H_0-Kzx,\qquad h_0=H_0+Kzy,\qquad
 R=\frac{p(x)^{d/2}h_0}{p(y)^{d/2}g}.
 \end{gathered}
$$

Both denominators are positive by (7). As $z$ increases,
$x'=p(x)/g$ and $y'=-p(y)/h_0$, so the derivative of
$B(-z)=C(x)+C(y)$ is $c_d p(y)^{d/2}(1-R)/h_0$.
The useful cancellation is

$$
 (\log R)'=
 \frac{(x+y)(A_0^2-B_0^2 z^2)}{g h_0}
 \left(2-\frac{1-z^2}g-\frac{1-z^2}{h_0}\right).             \tag{9}
$$

Indeed before factoring, the derivative is

$$
 -d\left(\frac{x}{g}+\frac{y}{h_0}\right)
 +\frac{2B_0z+Ky}{h_0}-\frac{2B_0z-Kx}g
 +Kz\left(\frac{p(x)}{g^2}-\frac{p(y)}{h_0^2}\right).
$$

Clear $g^2 h_0^2$, substitute $d=B_0-A_0+2$ and expand.
The parenthesis in (9) is strictly positive. Certainly $h_0>1$.
Also $b_1=1$ and $b_1'=d/K<1$ by (8) and reflection. By
convexity $x>z$ and $x'\le(1-x)/(1-z)$, whence
$(1-z^2)/g\le(1+z)/(1+x)<1$.

For $d>2$, $R$ therefore increases strictly from 1 up to
$z=A_0/B_0$ and then decreases strictly to zero. The endpoint
limit follows from the nonzero finite speeds in (8) and
$w(1)=0$. The unique interior crossing of 1 is transverse.
This proves the claims about $z_*$, strict positive curvature
at the minimum, and exclusion of the symmetric pair.

## 3. Ruling out other zonal profiles

Suppose a zonal $f$ minimizes locally and $e$ is a sign change in
$(-1,1)$. Write $y$ for any coordinate orthogonal to the axis.
Replace **one** factor $t-e$ by $t-e+\epsilon y$. The additional
term has mean zero by reflection. The change of sign occurs only
in a thin band at $e$, even if the original root was multiple.
For a crossing from negative to positive the change in area equals

$$
 C\left(e/\sqrt{1+\epsilon^2}\right)-C(e),
$$

by rotation. Reverse the sign of this expression for a downward
crossing. Thus every upward crossing is at $e\ge0$ and every
downward crossing at $e\le0$. Alternation forces either a single
cap, after reflection, or two exterior caps with boundaries
$a\le0\le b$. The same tilt of an endpoint factor $t\mp1$
would remove a small positive patch if $f$ vanished at a pole
inside a positive region. Such a zero is impossible.

Write $f=S G$ with $S=t-b$ or $S=(t-a)(t-b)$ and $G\ge0$ on
$[-1,1]$. A useful consequence of local minimality is

$$
 L(R):=\int_{-1}^1 S R w\le0
 \quad (R\ge0,\ \deg R\le k-\deg S),\qquad L(G)=0.             \tag{10}
$$

Otherwise $S(G+\epsilon R)-\epsilon L(R)$ has mean zero and
strictly smaller positive area for small $\epsilon>0$. It is
negative off the old positive region up to a null set, and
removes a band just inside a boundary.

For a single cap, use the odd Gaussian or even endpoint rule of
§2. If $b$ is less than its largest node, take $R=Q^2$ in
the odd case or $R=(1+t)Q_{-1}^2$ in the even case to contradict
(10). If $b$ exceeds that node, equality in (10) forces $G$ to
vanish at all nodes. Interior zeros cost at least two degrees
and the endpoint costs one, exceeding the degree budget.
At equality $G$ vanishes at all the other nodes and the degree
count determines it up to scale. This gives exactly $f_o$ or
$f_{-1}$.

For two caps, first suppose $k$ is odd. Both endpoints have
$G>0$ by the tilt argument. Factor $G=J^2 R$ with $J$ taking
all interior zeros with half multiplicity and $R>0$ on the closed
interval. Since $k-2$ is odd, $\deg J^2\le k-3$. Thus (10),
applied with both signs of small variations of $R$ by $1,t$,
gives $L(J^2)=L(tJ^2)=0$. Every sufficiently close
$G_*=J^2(R+u+vt)$ still has the same area and mean constraint
and hence gives another local minimum. Vary the two boundaries
with $G_*$ fixed. The area gradient $(w(a),-w(b))$ must be
parallel to the mean gradient

$$
 \left(-\int(t-b)G_* w,\ -\int(t-a)G_* w\right).
$$

The latter never vanishes since the difference of its entries
is positive. As $(u,v)$ varies it fills an open set, by positive
definiteness of the moment matrix of $1,t$ against $J^2w$ and
$a\ne b$. This contradiction rules out two caps in odd degree.

Now suppose $k=2n$ and reflect to arrange $-a\ge b$. Write
$\rho=b_0$. If $-a<\rho$, the rule at $s=0$ gives $L(Q_0^2)>0$.
Otherwise $a=a_s$ for a unique $-1<s\le0$. In the rule for
$D_s$ the leftmost term vanishes. If $b<b_s$, then $L(Q_s^2)>0$.
If $b>b_s$, then $L(G)=0$ forces at least $n$ distinct interior
zeros of $G$, impossible. For $b=b_s$ equality forces
$G$ proportional to $Q_s^2$ by the same count. The profile must
therefore be a local minimum along (1). This proves necessity
in Theorem 1, including low degrees.

## 4. From perturbations to a quadratic form

We now prove sufficiency and the stability estimates. Use $D=U_n$
in the odd case, $D=D_s$ in the even one, and write

$$
 f=S Q^2,\qquad D=S Q.
$$

Call the roots of $Q$ the interior nodes $i$ and the roots of $S$
the ends $e$. An end strictly in $(-1,1)$ is called regular.
Write $L_e=S'(e)$, so $L_b=1$ for a single odd cap, and
$L_b=-L_a=L=b-a$ in even degree. For an interior node put
$M_i=-S(i)>0$. The case $a=-1$ in this section occurs only for
$d=2$.

At a stationary two-cap profile we have

$$
 \frac{w(a)}{\lambda_a Q(a)^2}
 =\frac{w(b)}{\lambda_b Q(b)^2}.                              \tag{11}
$$

Indeed differentiate $\int f_s w=0$, integrating the derivative
by the rule at the current parameter. The only terms are
$\lambda_a L Q(a)^2 a_s'-\lambda_b L Q(b)^2 b_s'$.
Use $B'(s)=0$. At $a=-1$ the same calculation and (8) give

$$
 \frac{\lambda_a Q(a)^2}{\lambda_b Q(b)^2}
 =\frac{1-r}{2}<1\qquad (d=2).                              \tag{12}
$$

### Choosing the comparison profile

For a single cap we prove (2) directly. For two caps we first
prove (3) and then deduce (2) using the strict curvature of $B$.
Rotate a given unit $F$ so the fixed normalized profile (at
$s_0$ for the pair) is a closest point of its orbit. Write
$x=(t,\sqrt{p(t)}\,\omega)$ and use an overbar for probability
average over $\omega\in S^{d-1}$. For the pair only, choose $s$ by $\overline F(b_s)=0$. This is well-defined nearby by the
simple root and $b_s'>0$. In either case scale $F$ by the
positive factor $\|f\|_2$ of the selected profile. We will bound
the excess below by a constant times the **squared norm of the
difference in this alignment**, which implies (2) or (3).

Otherwise we have a sequence of scaled perturbations

$$
 f_j+\epsilon_j H_j,\qquad
 \epsilon_j\downarrow0,\quad \|H_j\|_2=1,\quad
 A(f_j+\epsilon_j H_j)\le A(f_j)+o(\epsilon_j^2).             \tag{13}
$$

Here $f_j$ is fixed or has $s_j\to s_0$. Pass to a subsequence
with $H_j\to H$ in all smooth norms by finite dimensionality.
Equal norms give $H\perp f$ at the limit. Closest rotation at
the original orbit gives orthogonality to its rotation tangents,
since all zonal profiles on this axis are orthogonal to those
tangents. In the moving case $\overline H_j(b_j)=0$ exactly.
Below, unindexed quantities in estimates at stage $j$ use its
current nodes and profile. In limits they use the limiting ones.

### Traces and strips

Put $\epsilon=\epsilon_j$. The regular boundary at $e$ moves
by $-\epsilon H_j(e,\omega)/f'(e)+O(\epsilon^2)$ uniformly,
and contributes

$$
 \epsilon\,\frac{w(e)}{|L_e|Q(e)^2}\overline H_j(e)
 +O(\epsilon^2)                                               \tag{14}
$$

to the area change. Outside disjoint neighborhoods of the nodes
the sign is fixed. All other contributions are nonnegative.
Thus the new positive area there is $O(\epsilon)$.

Call the interior nodes, together with $a=-1$ when present,
the remaining nodes. For these nodes,

$$
 \max_x \|H_j(x,\cdot)\|_\infty=O(\epsilon).                  \tag{15}
$$

For the empty set there is nothing to prove. Otherwise suppose
this maximum $m_j$ satisfies $m_j/\epsilon\to\infty$ along a
subsequence. Divide the traces by $m_j$ and take uniform limits,
possible since the angular degrees are bounded. A positive limit
at an interior node creates on an open angular set a strip of width
$\gg\sqrt{\epsilon m_j}$, impossible. Indeed the old loss is
$O((t-i)^2)$ and the trace error is $O(\epsilon|t-i|)$.

The angular average is a polynomial of degree at most $k$, so
$\sum_x\lambda_x\overline H_j(x)=0$. In the moving case the
$b$ term is zero. Thus if there is no polar node, every limiting
trace at the remaining nodes is nonpositive and some mean is
strictly negative. Formula (14) and the mean identity give a
strictly positive lower bound on the excess divided by
$\epsilon m_j$, a contradiction.

For the polar node set $a=-1$, $d=2$, and use local horizontal
coordinates $y$ with $t=-\sqrt{1-|y|^2}$. Then

$$
 f=-LQ(a)^2 |y|^2/2+O(|y|^4),\qquad
 d\sigma=(1+O(|y|^2))\,dy/(4\pi).
$$

If $H_j(a)/m_j\to u$, rescaling by $y=\sqrt{\epsilon m_j}\,z$
gives a lower bound $w(a)u_+/(LQ(a)^2)$ for the limiting polar
area divided by $\epsilon m_j$, where $u_+=\max(u,0)$.
This follows by integrating on bounded disks and passing to
the limit on the open positive set. By (12) this outweighs
the negative term from (14) if $u>0$. If $u<0$ the regular
term already gives strict gain, and if $u=0$ some interior
trace has negative mean. This proves (15).

It follows from the mean identity that the average at each
regular end is $O(\epsilon)$ and the new positive area away
from the regular boundaries is $O(\epsilon^2)$. The limit
vanishes at all interior nodes, hence

$$
 H=Qh,\qquad \deg h\le k-\deg Q.
$$

Indeed decompose a restriction of degree at most $k$ in real
orthonormal spherical harmonics of $\omega$. A mode of degree
$\ell$ has coefficient $p^{\ell/2}A(t)$ with $\deg A\le k-\ell$
by harmonic decomposition in the horizontal variables. Each $A$
is divisible by $Q$. At the pole $h(a)=0$ when present.

Take limits $g_x$ of $H_j(x,\cdot)/\epsilon$ at the remaining
nodes and of its averages at the regular ends, writing
$\overline g_e=g_e$ there. At $t=i+\epsilon z$ the limiting
profile divided by $\epsilon^2$ is

$$
 -M_i Q'(i)^2 z^2+Q'(i)h(i,\omega)z+g_i(\omega).
$$

It must be nonpositive everywhere, since positivity on an open
set gives area $\gg\epsilon$. Therefore

$$
 g_i\le -h(i,\omega)^2/(4M_i).                                \tag{16}
$$

### Second order at the ends

Put $K_e=Q'(e)/Q(e)+S''(e)/(2L_e)$. At a regular end, the
limit of the area change divided by $\epsilon^2$ is

$$
 \frac{w(e)}{|L_e|Q(e)^2}
 \left[g_e+\frac1{L_e}
 \overline{\left(-h h'+(K_e+\alpha e/p(e))h^2\right)(e)}\right].
                                                               \tag{17}
$$

To check the sign, the displacement is
$-\epsilon H_j/f'+\epsilon^2(H_j H_j'/f'^2-f''H_j^2/(2f'^3))+O(\epsilon^3)$ at each longitude. Integrate the displaced
density with sign $-\operatorname{sgn}(L_e)$. The density term
inside the quadratic coefficient is $-w'/(2w)=\alpha e/p(e)$.

When $a=-1$, put $\beta=\nabla_y h(a)$. Rescale $y=\epsilon z$.
The polynomial divided by $\epsilon^2$ tends to
$-LQ(a)^2|z|^2/2+Q(a)\beta\cdot z+g_a$.
Completing the square gives a lower bound for the polar
contribution of

$$
 \frac{w(a)}{LQ(a)^2}\left(g_a+\frac{|\beta|^2}{2L}\right)_+ .
$$

Divide the total by $w(b)/(\lambda_b |L_b|Q(b)^2)$.
By (12) the polar term in these units is at least
$\lambda_a(g_a+|\beta|^2/(2L))$, including when the bracket
is negative. In the two-regular-end case (11) holds at the
limit, which suffices since the scaled averages are bounded.
The mean identity $\sum_x\lambda_x\overline g_x=0$ and (16)
now imply from (13)

$$
 \begin{aligned}
 0\ge E(h)={}&
 \sum_i\frac{\lambda_i}{4M_i}\overline{h(i)^2}\\
 &+\sum_{e\ {\rm regular}}\frac{\lambda_e}{L_e}
 \overline{\left(-h h'+(K_e+\alpha e/p(e))h^2\right)(e)}
 +E_{\rm pole},\\
 E_{\rm pole}={}&\lambda_a|\beta|^2/(2L)\ \text{if }a=-1,
 \quad 0\ \text{otherwise}.
 \end{aligned}                                                  \tag{18}
$$

## 5. The angular modes

The form (18) splits by orthogonality. The constant angular mode
$h_0$ vanishes at each end by (15), the mean and the alignment
condition. Its energy is nonnegative, with equality only if it
also vanishes at all interior nodes. Since $\deg h_0\le\deg D$,
this makes it a multiple of $D$, giving a multiple of $f$ in $H$.

Fix a normalized harmonic of degree $\ell\ge1$. Write its
coefficient in $h$ as $p^{\ell/2}A$, with
$\deg A\le \deg D-\ell$. Set

$$
 \Lambda_x=\lambda_x p(x)D'(x)^2,\qquad
 v_x=\frac{A(x)}{D'(x)}\quad(\ell=1).
$$

This includes the polar value $v_a$ in degree one, even though
$\Lambda_a=0$. The following two identities apply in all three
cases. Terms with the opposite end $e^*$ are omitted in odd
degree.

$$
 \begin{aligned}
 \frac{\Lambda_i}{M_i}
 &=\sum_{e\ {\rm regular}}\frac{\Lambda_e}{|L_e||e-i|},\\
 \frac{d|e|}{p(e)}\Lambda_e
 &=2\Lambda_e\sum_i\frac1{|e-i|}
  +\frac{\Lambda_e+\Lambda_{e^*}}{|L_e|}
       \quad(e\ {\rm regular}).                              \tag{19}
 \end{aligned}
$$

To prove these, put $J_x=\int f(t)/(t-x)\,w(t)\,dt$ at each
node. Quadrature gives $J_i=0$ and $p(e)J_e=\Lambda_e/L_e$.
For distinct nodes $x,y$,

$$
 \int\frac{p(t)f(t)}{(t-x)(t-y)}w(t)\,dt
 =\frac{p(x)J_x-p(y)J_y}{x-y}
$$

by partial fractions and zero mean. Apply
$\int p R'w=d\int tR w$ to $R=f/(t-x)$ and expand the derivative
using the multiplicities. For $x=i$ the repeated factor contributes
$\int p f/(t-i)^2\, w=-\Lambda_i/M_i$ by quadrature, giving the
first identity. For $x=e$ each interior node occurs twice and
the other end once, giving the second. In the odd case with
$n=1$ the end is zero and both sides vanish.

### Degree one

Lagrange interpolation at all nodes gives

$$
 A'(e)=K_e A(e)+D'(e)\sum_{x\ne e}\frac{v_x}{e-x},
 \qquad K_e=\frac{D''(e)}{2D'(e)} .
$$

The interior diagonal in (18) is $\Lambda_i v_i^2/(4M_i)$.
A regular end contributes

$$
 \frac{\Lambda_e}{|L_e|}
 \left(\frac{d|e|}{2p(e)}v_e^2-
 \sum_{x\ne e}\frac{v_e v_x}{|e-x|}\right).
                                                               \tag{20}
$$

When $a=-1$ take the orthonormal linear harmonics
$\sqrt2\,\omega_j$. The polar term for one component is
$\lambda_a D'(a)^2 v_a^2/L=\Lambda_b v_a^2/(2L^2)$ by (12).
Thus, by (19), the entire mode has energy

$$
 \boxed{\displaystyle
 \sum_{e\ {\rm regular}}\sum_i
 \frac{\Lambda_e}{|L_e||e-i|}(v_i/2-v_e)^2
 +\frac{\Lambda_a+\Lambda_b}{2L^2}(v_a-v_b)^2 .}              \tag{21}
$$

The last term is omitted in odd degree. Equality says precisely
that all end values agree and each interior value is twice
that common value. These are the data of $A=f'/Q=S'Q+2S Q'$
up to a scalar, including the polar node. Interpolation identifies
the whole polynomial. In $H$ this gives exactly a rotation
tangent $\sqrt p\, f'(t)$ times a linear harmonic.

### Higher degrees

For $\ell\ge2$ now put $v_x=p(x)^{(\ell-1)/2}A(x)/D'(x)$.
In particular $v_a=0$ at a polar node, which contributes no
gradient. Every interior node satisfies $p(i)\ge p(e)$ for
either end. In odd degree this follows by symmetry. In even
degree the interior nodes lie strictly between the extreme
zeros of $U_n$, while both ends lie outside them.

In odd degree interpolate as before. In even degree at each
regular $e$ interpolate on the nodes **omitting the other end**,
which the degree bound permits. The diagonal derivative coefficient
becomes $K_e-1/L_e$. In the cross term with $i$ the interpolation
coefficient acquires the factor $(i-e^*)/(e-e^*)$. Consequently,
relative to (20), there is no opposite-end cross term, the
interior cross terms are multiplied by

$$
 \left(\frac{p(e)}{p(i)}\right)^{(\ell-1)/2}
 \begin{cases}
  1 &\text{in odd degree},\\
  (i-e^*)/(e-e^*) &\text{in even degree},
 \end{cases}
$$

and the additional diagonal is

$$
 \frac{\Lambda_e}{|L_e|}
 \left((\ell-1)\frac{|e|}{p(e)}+
       \frac{\mathbf 1_{\{k\ {\rm even}\}}}{|L_e|}\right)v_e^2.
                                                               \tag{22}
$$

The multipliers are in $[0,1]$. The interior diagonal is unchanged.
Replacing all $v$ by their absolute values, restoring the negative
opposite-end terms and using the full cross coefficients can
only decrease the form. Thus it dominates (21) evaluated at
$|v|$, plus (22) summed over regular ends. Equality at zero
forces every regular end value and then every interior value
to vanish. These nodes suffice for interpolation, so $A=0$.
The exceptional odd end $e=0$ occurs only at $k=1$, with no
higher modes.

This proves $E\ge0$. Its kernel in (13) has been removed by
normalization and rotation, contradicting $\|H\|_2=1$.
Thus we have (2) for the single caps and (3) for the pair.
For the latter use $B''(s_0)>0$ and
$\delta_{f_{s_0}}(F)\le\delta_{f_s}(F)+O(|s-s_0|)$ to get (2).
This proves Theorems 1 and 2 apart from sharpness.

### Optimal exponents

Along (1) the distance to the original orbit is comparable to
$|s-s_0|$. Indeed the derivative moves a simple zero and is
zonal, so normalization leaves a nonzero derivative perpendicular
to the rotation tangents. Here we use the elementary distance
formula for a smooth compact orbit, obtained by writing it
locally as a graph over its tangent space.

For either single cap with $n\ge2$ write $f=W(t)(t-b)Q^2$,
where $W=1$ or $1+t$. Replace $Q$ by $Q+u$ and choose $b(u)$
to restore zero mean. By the original quadrature,

$$
 b-b(u)=
 \frac{u^2\sum_i\lambda_i W(i)(b-i)}
      {\int W(Q+u)^2 w}\asymp u^2 .
$$

The derivative $2W(t)(t-b)Q$ is zonal and not proportional
to $f$, so the distance is comparable to $|u|$ and the excess
has order $u^2$. For $d=2$, $k=2$ the same argument is unavailable.
Instead take $f=(1+t)(t-1/3)$ and add $u y_1 y_2$, with $y_1,y_2$
the horizontal coordinates. This preserves mean, keeps the
polynomial negative near the south pole except at the pole
since $|y_1y_2|\le p/2$, and has zero first area variation at
the regular end. Its nonzero degree-two angular component is
transverse to the orbit, so the excess is $O(u^2)$ at distance
comparable to $|u|$.

## 6. Optimizing the two caps

Fix $d>2$ and let $n$ grow. The Jacobi extreme-zero asymptotic
from the [Mehler–Heine formula](https://dlmf.nist.gov/18.11#ii)
gives

$$
 h=1-r\sim 1-\rho\sim \frac{j_{\alpha,1}^2}{2n^2},             \tag{23}
$$

where $j_{\alpha,1}$ is the first positive zero of $J_\alpha$.
The same equivalent holds for the distance of the largest
zero of $U_n$ from 1. Indeed the normalized rescalings at
$\cos(z/n)$ converge locally uniformly to a positive multiple
of $z^{-\alpha}J_\alpha(z)$, which is positive at zero
and changes sign at its first positive zero.

Use $y=1+a_s$ as parameter on $-1\le s\le0$ and write
$b(y)=b_s$. Every minimizer satisfies $y=o(h)$. In fact the
north cap saves at most
$C(r)-C(\rho)=o(h^{\alpha+1})$ by (23), whereas the cost at
the south pole, since $y\le 1-\rho\to0$, is asymptotic to
$c_d2^\alpha y^{\alpha+1}/(\alpha+1)$.

Here are the uniform derivative estimates needed in this range,

$$
 b'(y)\sim h/d,\qquad
 \left|\frac{d}{dy}\log b'(y)\right|=O(1/h)
 \qquad(0\le y=o(h)).                                         \tag{24}
$$

Now primes on $b(y)$ refer to $y$. Since $s=T(-1+y)$,
the positive linear slope and negative residues in §2 give
$0\le T''/T'\le 2/\operatorname{dist}(-1+y,\{U_n=0\})$
on this outer branch. Thus $ds/dy\sim(2n+d)/d$ by (8) and
(23), and $s+1=o(1/n)$. At the right end $p(b)\sim2h$ and
$G_s(b)\sim2(2n+d)$, giving the first estimate by (7).
The logarithmic derivative of $p(b)$ in $y$ is bounded,
and that of $G_s(b)$ is $O(n)$ by its explicit formula.
Together with the bound on $T''/T'$ this proves (24).

At a minimizing point the two marginal areas agree,

$$
 w(-1+y)=w(b(y))b'(y).
$$

Using (24) gives $y\sim Y$, then $b(y)-r\sim(h/d)Y$.
Finally the north cap saves asymptotically
$w(r)(h/d)Y$, while the south cap costs $1/(\alpha+1)$ times
this amount. This proves (5).

### A second term and an explicit parameter

A slightly different scale lets us measure the gain from
optimizing instead of stopping at a first approximation. Put

$$
 Y_0=\frac{p(r)}2(h/d)^{1/\alpha},\qquad q=n^2Y_0,\qquad
 \kappa=\frac{4}{d(d+2)},\qquad M=w(r)(h/d)Y_0 .
$$

Here $Y_0\sim Y$ and $q\to0$. For $0\le u\le (1-\rho)/Y_0$ let
$\mathcal G(u)=(C(r)-B(s))/M$ where $s=T(-1+Y_0u)$.
The maximizer $u_*$ over the whole branch corresponds to $-z_*$.
We have

$$
 \begin{aligned}
 u_* &=1+\kappa q/\alpha+O(q/n+q^2),\\
 \mathcal G(1)&=\frac{\alpha}{\alpha+1}
                 +\frac{\kappa}2 q+O(q/n+q^2),\\
 \mathcal G(u_*)-\mathcal G(1)
   &=\frac{\kappa^2}{2\alpha}q^2+O(q^2/n+q^3).
 \end{aligned}                                                 \tag{25}
$$

The last line also holds with $u_*$ replaced by the explicit
$1+\kappa q/\alpha$. Keeping $p(r)/2$ exact in $Y_0$ matters
when $q$ is smaller than $h$.

To see this, write $\lambda_j=j(j+d-1)$. The Jacobi equation
$pU_j''-dtU_j'+\lambda_j U_j=0$ and its derivative give
$U_j''(1)=\lambda_j(\lambda_j-d)/(d(d+2))$. Differentiate
$U_{n+1}=T U_n$ twice and use oddness of $T$ to obtain

$$
 \frac{T''(-1)}{T'(-1)}
 =\frac{4\lambda_n}{d(d+2)}-\frac{2n}{d+2}
 =\kappa n^2+O(n).
$$

On $0\le y\le 2Y_0$, the pole expansion in §2 gives
$|T'''(-1+y)|/T'(-1+y)=O(n^4)$, since the nearest pole is
at distance $\asymp h$. Thus the logarithmic derivative of
$ds/dy$ equals $\kappa n^2+O(n+n^4y)$. By (7) and the estimates
after (24), the other factors in $w(b)b'(y)$ have logarithmic
derivative $O(n)$ in total. Integrating and exponentiating yields

$$
 \frac{w(b)b'(y)}{w(r)h/d}
 =1+\kappa n^2y+O(ny+n^4y^2).
$$

At $y=Y_0 u$ the south density divided by $w(r)h/d$
is exactly $u^\alpha(1-y/2)^\alpha$. Hence uniformly on $[0,2]$,

$$
 \mathcal G'(u)=1-u^\alpha+\kappa q u+O(q/n+q^2).
$$

Integration up to 1 gives the middle line of (25). By (5),
$u_*\to1$, so the derivative equation first gives $u_*-1=O(q)$
and then the first line. On $|u-1|=O(q)$ the derivative is
$\kappa q-\alpha(u-1)+O(q/n+q^2)$. Its integral from 1 to
either stated parameter gives the last line.

## 7. Comparison with earlier results

* [Andreev and Yudin (2003)](https://www.mathnet.ru/eng/tm419)
  treat homogeneous spherical harmonics, including degree two
  on $S^2$. Allowing lower degrees changes the admissible space.
  See also [Yudin (2004)](https://www.mathnet.ru/eng/mzm554).
* [Deikalova (2006)](https://elar.urfu.ru/handle/10995/24601),
  (2)–(4), (7) and §2.3, considers both the full space and
  the zonal class. Her ambient dimension is $d+1$. She proves
  order $k^{-d}$ for both and uses the odd Gegenbauer cap,
  passing to the preceding odd degree for an even bound.
  She points out that the zonal problem on $S^2$ follows from
  [Arestov and Raevskaya (1997)](https://www.mathnet.ru/eng/mzm1615).
* For the one-variable problem with the same ultraspherical
  weight in the area and the mean,
  [Tikhanovtseva (2010)](https://www.mathnet.ru/eng/timm664)
  solves degree two, including asymmetric exterior intervals
  for $\alpha>0$. [Kuznetsov and Tikhanovtseva (2012)](https://www.mathnet.ru/eng/timm880),
  Theorems 1–3 and Theorem A, give bounds on the number of
  nonnegative intervals of extremizers, solve the cubic problem
  and recall the quadratic result. Their Lemma 3 varies two
  roots in one dimension. [Tikhanovtseva (2014)](https://www.mathnet.ru/eng/timm1049)
  gives order bounds, with the odd construction in §2.
* [Ismoilov (2026), v1, Corollaries 4–5](https://arxiv.org/abs/2606.02299v1)
  determines the centered radius and gives both single-cap
  upper bounds for area. The strict improvement here concerns
  area. Moving the second end creates positive values near the
  opposite pole, consistent with the sharp radius result.

The classification uses perturbations in the full space even
when the candidate is zonal. The two-cap improvement extends
the quadratic phenomenon to every even degree. The rotation
kernel, quantitative stability and asymptotic optimization refer
to this full-space local problem and the family (1).
See the [verification record](SphericalCapsVerification.md)
for proof boundaries and independent tests.
