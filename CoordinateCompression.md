# Sharp moment bounds and dimension reduction for Gaussian quadratic polynomials

**yanshao** · Research manuscript · 2 January 2027

> Project disclosure · 声明：均由gpt6.3astra贡献，未经人工审核，作者仅挂名。
> No human review. yanshao is listed as author in name only.
> Text CC BY 4.0 · Original companion code MIT.

For every centered Gaussian quadratic polynomial there is a unique
law on at most $N$ independent normal coordinates matching its moments
through order $2N+1$. Each nonzero fitted eigenvalue lies between
zero and a distinct original eigenvalue, counted with multiplicity.
This law minimizes the next moment.
A law on $N+1$ coordinates maximizes it. Every value in between
occurs, and the two bounds hold simultaneously for all tests with
nonnegative derivative of order $2N+2$.

We give both extremizers also for an even number of prescribed
moments. At fixed positive variance the sets of admissible moment
vectors are closed balls up to homeomorphism. Each boundary vector
determines the entire law. The proofs use sign changes, a local
variation at a repeated scale and an explicit probability law for
the comparison error. For noncentral gamma inputs we identify the
shape ratios that permit compression uniformly over the input.

## 1. Statements

Let $D>0$. Write $X_D(x,b)$ for the centered variable with log
moment generating function near zero

$$
 K_{D,x,b}(z)=D[-\log(1-xz)-xz]+\frac{bz^2}{1-xz},
 \qquad x\in\mathbb R,\quad b\ge0.                              \tag{1}
$$

For $x\ne0$, mix a rate-one gamma of shape $D+J$ over a Poisson
variable $J$ of mean $b/x^2$, center and multiply by $x$. At zero
use a normal of variance $2b$. We call $(x,b)$ a coordinate. A
central coordinate has $b=0$. In particular $(0,0)$ pads a list.
For a standard normal $Z$, completing the square gives

$$
 \frac{x}{2}(Z^2-1)+aZ\ \stackrel{\rm law}{=}\ X_{1/2}(x,a^2/2).
$$

Diagonalization therefore gives exactly the finite-dimensional
Gaussian problem, allowing a linear term. A prescribed constant
mean can be added back throughout.

Let $\mathcal C_D$ consist of the laws of finite or countable
independent sums $F=\sum_i X_D(x_i,b_i)$ with
$V=\sum_i(Dx_i^2+2b_i)<\infty$. Count nonzero scales **with
multiplicity**, adding one coordinate if the combined normal
variance at zero is positive. Write $d(F)$ for this count. Splitting
a mass $b$ at repeated scales is immaterial. Define

$$
 p_j(F)=\frac{\kappa_{j+2}(F)}{(j+2)!}
       =\sum_i\left(\frac{D x_i^{j+2}}{j+2}+b_i x_i^j\right),
 \qquad j\ge0,\qquad 0^0=1.                                      \tag{2}
$$

In particular $p_0=V/2$. Write $m_k=(p_0,\ldots,p_{k-1})$.
Fixing $m_k$ is equivalent to fixing the moments through degree
$k+1$. The next moment differs from $(k+2)!\,p_k$ by a constant
on this set of laws, called a fiber below.

**Theorem 1 (coordinate compression).** For $N\ge1$ there is
exactly one law $L\in\mathcal C_D$ with $d(L)\le N$ and
$m_{2N}(L)=m_{2N}(F)$. List the positive scales in decreasing order,
and separately the moduli of negative scales in decreasing order.
On each list the $i$th entry for $L$ is at most the $i$th entry
for $F$, with zeros appended. Equivalently one can use distinct
input coordinates, moving their scales on the segments to zero
and adjusting the linear or noncentral parameters.

Matching through degree $2N+2$ in $N$ coordinates is possible
exactly when $d(F)\le N$. In particular a repeated nonzero scale
alone can force the extra coordinate.

More generally the minimum coordinate count for matching $m_k(F)$
is $\min\{d(F),\lceil k/2\rceil\}$. Indeed the first assertion
gives the upper bound. A fit on $j<\lceil k/2\rceil$ coordinates
matches through at least $2j+2$, so the second assertion forces
$d(F)\le j$. For $j=0$ this follows from the variance alone.

For $r\ge3$ write $X\preceq_r Y$ for comparison of expectations
for every $C^{r-2}$ function with convex $(r-2)$nd derivative for
which both expectations are finite. This includes the tests
$(s-t)_+^{r-1}$ for all real $t$.

**Theorem 2 (the two extremizers).** Fix any attainable $m_k$,
$k\ge1$, and put $r=k+2$. The fiber has laws $L,H$ satisfying

$$
 L\preceq_r F\preceq_r H\qquad\text{for every member }F.         \tag{3}
$$

Here is a specification by numbers of coordinates and by central
coordinates that must occur in the list. Each specified position
uses one coordinate. A padding slot $(0,0)$ can fill either sign
requirement, once per position. A normal $(0,b)$ with $b>0$ cannot
fill a central position. Other coordinates are unrestricted.

| Data | Lower law $L$ | Upper law $H$ |
| --- | --- | --- |
| $k=2N$ | $N$ coordinates | $N+1$ coordinates, one central with $x\le0$ and another central with $x\ge0$ |
| $k=2N-1$ | $N$ coordinates, one central with $x\le0$ | $N$ coordinates, one central with $x\ge0$ |

Within the fiber, **each prescription determines a unique law**.
In any comparison of distinct laws in (3), the truncated power
inequality is strict at every strike in the interior of the union
of their supports. A test gives equality precisely if it agrees
there with a polynomial of degree at most $r-1$.

Every value of $p_k$ in $[p_k(L),p_k(H)]$ occurs using at most
$\lfloor k/2\rfloor+1$ coordinates. The diameter in the Zolotarev
metric $\zeta_r$ with tests having $1$-Lipschitz $(r-1)$st
derivative is exactly $p_k(H)-p_k(L)$. In positive diameter only
the unordered pair of endpoints attains it.

**Theorem 3 (moment spaces).** At each fixed $V>0$ the set of
$(p_1,\ldots,p_n)$, $n\ge1$, is homeomorphic to a closed $n$-ball.
A vector is on its boundary exactly when it determines a unique
law. At every interior vector the next coordinate ranges over a
nontrivial interval with continuous endpoints. The homeomorphisms
can be chosen to commute with deletion of the last coordinate.
The space of all laws at this variance, with weak convergence, is
homeomorphic to the closed unit ball of real $\ell^2$ with its
weak topology.

The shape extension and its converse are in §8. All results here
are about one scalar law. The coefficients in a fixed basis and
the allocation of linear terms among repeated eigenvalues need
not be determined.

### A sharp interval for the sixth moment

Take $D=1/2$ and prescribe mean zero and moments of orders
two through five equal to $17/8,0,1251/64,0$. The two lists are

$$
 \begin{aligned}
 L&:\quad (1/2,15/32),\quad(-1/2,15/32),\\
 H&:\quad (1,0),\quad (-1,0),\quad(0,9/16).
 \end{aligned}
$$

Indeed (2) gives $p_0=17/16$, $p_2=1/4$ and both odd entries
zero. Their $p_4$ difference is $27/256$. By Theorem 2 the
sixth moment ranges over the entire interval
$[194175/512,233055/512]$, of length $1215/16$. Every value
is realized in three normal coordinates. Only the lower endpoint
can be realized in two. The upper law uses a linear Gaussian in
addition to its difference of squares.

### Relation to earlier results

[Noncentral compression](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/NoncentralCompression.md)
counts distinct scales after combining terms. Any multiplicity can
then cost one. Its proof supplies the local derivative at a central
term used below. The present count constrains the actual dimension.
[Fourth-order comparisons](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/GammaOrder.md)
already give the two bounds when $k=2$, even with a shape floor,
and the transform argument for cubic calls. We treat all orders
in a fixed shape class. [Gaps for fifth moments](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/GammaFifth.md)
are possible for central sums with variable shapes. Here linear
terms are allowed and the gaps disappear.

## 2. A positive measure for each law

Let $C_x$ have density $|s|$ strictly between $0$ and $x$, zero
elsewhere. Put

$$
 \mu_F=\sum_i(D C_{x_i}+b_i\delta_{x_i}),\qquad
 p_j(F)=\int s^j\,d\mu_F(s),\qquad
 K_F(z)=z^2\int\frac{d\mu_F(s)}{1-zs}.                            \tag{4}
$$

These identities follow from (1) by expansion. They hold on a
common open interval for bounded variance since
$|x_i|\le\sqrt{V/D}$ and the total mass is $V/2$. The independent
partial sums converge in $L^2$. On a smaller interval the same
bound for $2z$ gives uniform integrability of their exponentials,
proving (4) in the limit. There is a uniform two-sided exponential
moment bound for bounded $V$. Compact moment determinacy and (4)
identify laws and measures in both directions. Away from zero,
the density divided by $D|s|$ is a locally finite counting function
on each half-axis. Its jumps recover the multiplicities. The atoms
recover the combined $b$ at each location, including zero. Thus
$d(F)$ really is the minimum number of coordinates for this law.
If $V=0$ all summands vanish, and all the matching and comparison
claims reduce to the point mass at zero.

We will compare $\sigma=\mu_A-\mu_B$ for finite lists, where $B$
has $q$ coordinates including padding. Initially all endpoints
across both lists are distinct and nonzero. Make a word of signs
from the nonzero densities on open intervals split at endpoints
and at zero, and the nonzero atoms, in real order. A change of
sign is a transition between consecutive opposite signs, skipping
all zero pieces.

### The sign count

On each half-axis read from infinity towards zero. At an $A$
endpoint take an up step and at a $B$ endpoint a down step.
An atom, if present, writes the sign of the step. Next write the
sign of the new height, omitting zero. The height starts at zero
and is the density difference divided by $D|s|$. The whole word
is the left word followed by the reversed right word.

On one side let $d$ count down steps, $R$ negative runs and $e$
indicate that the word starts negative. Then $R\le d$. Moreover,
if $R=d$ and $e=0$, every height is nonnegative and **every
down step has an atom**.

To see this, split at returns to zero, keeping an unfinished last
excursion. In a positive excursion only down atoms can be negative.
In a negative excursion the first negative interval starts a run.
An additional run requires an up atom followed by a still negative
height. For a completed excursion of $j$ down steps this permits
at most $1+(j-1)$ runs. In an unfinished negative excursion there
are at most $j-1$ up steps. These bounds add, losing a run at
any negative-to-negative join. For equality starting positive,
a first negative excursion is impossible. Its preceding positive
excursion must have used every down atom and ended with one,
so the join loses a run. This proves the assertion.

Mark at most one down step with missing atom on each side. Let
$a,b\in\{0,1\}$ count marks on the left and right. The number $v$
of sign changes satisfies

$$
                    v\le 2q-a-b.                                \tag{5}
$$

Indeed each nonempty half contributes at most $2R-e$ to this
bound, since we must also subtract the inner end indicator before
adding a possible change at the join. An empty half costs zero.
On a marked side starting positive we lose at least two from
$2d$. A side starting negative loses at least one. At equality
each nonempty side starts negative exactly when marked.
With no marks equality forces nonnegative walks on both sides
and all down atoms present. If the lists have the same length
$q>0$, equality without marks is impossible. Both walks would
finish at zero, hence every nonempty side would face zero with
a negative atom. The join loses a run, or a single nonempty
side loses an end.

When $v=2q-a-b>0$, the rightmost sign of the entire word is
negative exactly when $b=1$. If the right side is empty, use
the leftmost sign and the parity of $v$.

### Passing through collisions

A word with $v$ changes has a separating polynomial of degree $v$.
At every change place a root in the closed gap between the two
pieces. An atom reversing the sign between adjacent intervals
can create a double root. Choose the leading sign to agree with
the rightmost sign. The polynomial times $\sigma$ is a positive
measure, possibly zero.

Perturb arbitrary endpoints independently to distinct nonzero
locations, keeping masses and any designated sides for marks.
All supports lie in one compact interval. If a sequence approaching
the given lists has $v\le j$, normalize the separators to coefficient
norm one and take a convergent subsequence. Its nonzero limit $P$
has degree at most $j$ and $P\sigma\ge0$ by weak convergence.
If $\sigma$ annihilates degrees $0,\ldots,j$, then $P\sigma$
has total mass zero. Hence $\sigma$ is supported on the finite
zero set of $P$, and ordinary interpolation gives $\sigma=0$.

Consequently, if the lists match $m_k$, their measures differ and
(5) bounds $v$ by $k$, all sufficiently small such perturbations
have $v=k$. Put $\epsilon=1$ for a positive rightmost sign and
$\epsilon=-1$ for a negative one. For every smooth $f$ with
$f^{(k)}\ge0$ on the common interval,

$$
                  \epsilon\int f\,d\sigma\ge0.                   \tag{6}
$$

Interpolate $f$ at the $k$ roots for the perturbed pair with
multiplicities. By the Hermite remainder formula the error has
the weak sign of the monic product. Integrate and pass to the
limit. The interpolation polynomials have uniformly bounded
coefficients by the divided difference bounds on the fixed
interval, so their integrals against the perturbed differences
tend to zero. For $f(s)=s^k$ the inequality is strict by the
separator argument with $j=k$. By smoothing, (6) includes
$(s-t)_+^{k-1}$ for $k\ge2$. For $k=1$ it includes the right
tail indicator by bounded pointwise approximation.

## 3. Existence in the smaller dimension

Two $N$-coordinate lists matching $m_{2N}$ agree in law by the
balanced case of (5) and the separator argument. More generally,
if a finite input differs in law from an $N$-coordinate fit,
the fit must be **regular**, meaning distinct scales and positive
masses, with zero allowed as a scale. Indeed a missing atom is
excluded by (5), and a collision allows transfer of the masses
to a single copy so that an atom is missing.

Consider inputs of $M>N$ coordinates with strictly increasing
scales and all masses positive. These parameters form a convex
open set. Every solution is regular since the input has more
than $N$ atoms. For a polynomial $f$, the two differential
columns of its integral for a coordinate $(x,b)$, in $b,x$
order, are

$$
                     f(x),\qquad Dx f(x)+b f'(x).                 \tag{7}
$$

Thus the Jacobian for $m_{2N}$ at a regular $N$-coordinate list
is invertible. A polynomial of degree below $2N$ annihilating
it would have $N$ double zeros. This argument includes $x=0$.

Solvable inputs form an open subset by the inverse function
theorem. The subset is nonempty by adding $M-N$ distinct tiny
coordinates with positive masses to a regular list and using
the same local inverse. It is relatively closed since $p_0$
bounds all parameters of a fit, and any limiting fit at such an
input is regular. Connectedness proves existence. Approximation
covers arbitrary finite lists, with padding for $M\le N$.
For countable input pass to truncations and use compactness of
the bounded output parameters. Formula (4) gives convergence of
all the data. This also proves continuity of the fitted law as a
function of attainable data, by subsequences and uniqueness.

For the regular inputs with $M>N$, equality in the unmarked
bound for small perturbations gives nonnegative heights. Hence
at every distance from zero avoiding endpoints, on each side,
at least as many input as fitted scales lie farther out. This
is the pair of sorted inequalities of Theorem 1. They are closed
under the finite and countable limits just used, with zeros
appended to the lists. A fitted normal may use a spare coordinate.
If the input already has $d(F)\le N$, simply use the exact law.

Here and later the finite comparison (6) extends to all members
of $\mathcal C_D$ without a sign count at infinitely many points.
To compare $F$ with a prescribed finite representative at $m_k$,
replace $F$ by its fits of sizes $j\to\infty$, $2j\ge k$. These
finite lists have exactly the prescribed data. Their measures
converge weakly to $\mu_F$ by (4), bounded support and polynomial
approximation. Pass to the limit in (6) first for smooth tests,
then approximate the truncated powers or the right tail indicator
as in §2. We prove strictness below by a
positive integral, without passing a strict inequality to a limit.

## 4. Finding both endpoints and filling the interval

For $k=2N$ the lower prescription in Theorem 2 gives (6) with
$\epsilon=1$ by (5). For each upper prescription mark the
specified central positions, perturbing zero to its designated
side if needed. Now $2q-a-b=k$ and $\epsilon=-1$. For odd $k$
the lower prescription is the reflection of the upper one and
has $\epsilon=1$. Thus any law of a specified type bounds the
whole fiber in the measure comparison. Two laws of the same
type must agree, by strictness for finite lists.

It remains to find an upper representative. Set
$q=\lfloor k/2\rfloor+1$. The fiber among lists of length $q$
is nonempty by §3. Fit any member of the fiber on $\lceil k/2\rceil$
coordinates, preserving $m_{2\lceil k/2\rceil}$, and pad if needed.
The set of feasible lists is compact by the variance bound. Call an
attainable value $u$ a right endpoint if $(u,u+\delta)$ is
disjoint from the attainable
values on $q$ slots for some $\delta>0$. This includes a global
maximum and the left endpoint of any gap. At such a value
**every representation** is a local maximum. We prove that
for generic data every right endpoint has the upper prescription.

Combine equal scales, delete zero variables and count two free
parameters for each distinct location with positive mass, one
for each nonzero central location. A positive normal is counted
with two, since its scale is free to vary. Hold multiplicities
fixed when moving a combined group. Exclude all data represented
by patterns with fewer than $k$ parameters among $q$ slots. This
exceptional set is null in $\mathbb R^k$ since there are finitely
many patterns, each giving polynomial maps of lower dimension.
Generic attainable vectors are dense among all attainable vectors.
In fact one can perturb any representing $q$-list to distinct
scales and positive masses. There the map to $m_k$ is a submersion
by (7), so its image locally contains an open set.

If the count exceeds $k$, the map to $(m_k,p_k)$ has full rank.
Indeed (7) uses the group shape in place of $D$, requiring double
zeros at positive masses and simple zeros at central locations.
Thus one can increase $p_k$ at fixed $m_k$. These variations lift
continuously to the original coordinates by keeping mass fractions
within each group. A generic right endpoint must therefore have
exactly $k$ parameters.

There are few possibilities. For odd $k=2q-1$ there is one central
location and no loss of slots. For even $k=2q-2$ there are either
two central locations with no loss of slots, or $q-1$ distinct
positive-mass groups. The latter alternative has one redundant
slot. In that case let

$$
                   R(s)=\prod_{i=1}^{q-1}(s-y_i)^2
$$

over the groups. Their $k$ parameters have nonsingular derivative
to $m_k$. The integral of $R$ has zero differential in these
parameters. For a repeated location $y$ we may choose equal
masses $b/2>0$ at that location, since
the right endpoint property depends only on the value. Split
the scales to $y\pm t$. The change of $m_k$ is $O(t^2)$
and the implicit function theorem adjusts the
$k$ group parameters by $O(t^2)$ to restore it. At the unadjusted
point the increase in the integral of $R$ is

$$
              b t^2\prod_{y_i\ne y}(y-y_i)^2+o(t^2).
$$

The segment variation has no quadratic term since $R(y)=R'(y)=0$.
The adjustment has no effect at order two. In this calculation the
two masses are each half the corrected group mass and the two
locations are the corrected group location plus and minus $t$.
This also covers a split at zero. For a zero spare slot
one can use the following simpler observation. Before introducing
the slot, the remaining $q-1=N$ regular coordinates are the
unique lower law. Adding $(t,0)$ at a new scale and adjusting the
regular list via (7) gives different laws in the fiber for all
small nonzero $t$ avoiding the original nonzero scales. They have
$N+1$ active coordinates and the strict lower comparison forces
$p_k$ to increase. Thus neither redundant case is possible.

We now have distinct locations, with one or two nonzero central
ones. Form the monic degree $k$ polynomial $R$ with simple roots
at the central locations and double roots at all the others.
Again the $k$ group parameters correct any small perturbation
of the data and the integral of $R$ is stationary in them.
At a central location $y$, introduce mass $t>0$ and first move
the scale to $y-t/(Dy)$. This perturbation preserves every
integral to first order. On integrating $R$, the segment contributes
$R'(y)t^2/(2Dy)$ to second order and the atom contributes
$-R'(y)t^2/(Dy)$. After correcting $m_k$ by $O(t^2)$ as before,
the change of $p_k$ is therefore

$$
                      -\frac{R'(y)}{2Dy}t^2+o(t^2).              \tag{8}
$$

Here the correcting variables include the original central
locations, with the perturbation composed with those variables.
The other masses stay positive. At a maximum $R'(y)/y>0$.
A lone simple root must be positive. With two, the smaller is
negative and the larger positive. These are just the upper
prescriptions.

All such right endpoints give the same law, which bounds every member
of the full fiber by (5)–(6). For odd $k$, reflection gives a
lower law as well, since it changes $p_k$ to $-p_k$ and preserves
the generic condition. For even $k$ the lower law is available
from §3. A gap in the compact set of $p_k$ values on $q$ slots
would have a left endpoint maximal in a neighborhood of its
value but strictly below the upper endpoint. This contradiction
proves the interval assertion for generic data.

Take a sequence of generic data tending to any given attainable
vector. All prescriptions in the table are
closed with bounded parameters, including the designated zero
slots. Every limiting representative still compares with the
whole new fiber by (5)–(6), and is unique. This proves existence
and continuity of both representatives. Taking the same fraction
of the way along the approximating intervals and extracting
convergent $q$-lists proves the full interval assertion. This
argument only requires convergence of the two extremizers. It
does not require a prescribed member of the limiting fiber to be
approximable in the chosen generic fibers.

## 5. A probability law for the error

In any oriented comparison write $X$ for the smaller and $Y$
for the larger law in (6), so $\tau=\mu_Y-\mu_X$ integrates
tests with nonnegative $k$th derivative nonnegatively. Let

$$
 B(t)=\int\frac{(s-t)_+^{k-1}}{(k-1)!}\,d\tau(s),\qquad
 \Delta=p_k(Y)-p_k(X).
$$

For $k=1$ use $\mathbf1_{s>t}$. This nonnegative function vanishes
off a compact interval by moment matching. Taylor expansion from
a common lower support bound for the measures gives

$$
 \int f\,d\tau=\int f^{(k)}(t) B(t)\,dt,\qquad
                 \Delta=k!\int B(t)\,dt.                         \tag{9}
$$

If $\Delta=0$, this identity for polynomials gives $\tau=0$.
Otherwise let $S$ have density $k! B/\Delta$, and take a rate-one
gamma $G$ of shape $k+1$ independent of $S$. In (9) use
$f(s)=(1-zs)^{-1}$. Formula (4) yields

$$
                K_Y(z)-K_X(z)=\Delta z^r\,\mathbb E e^{zSG},
                \qquad r=k+2.                                    \tag{10}
$$

Let $Y_u$ have log mgf $uK_Y$ for $0\le u\le1$. Use zero at
$u=0$, and multiply shapes, Poisson means and normal variances
by $u$ before centering for $u>0$. Define $X_u$ likewise.
These laws vary weakly continuously by (1), or by their local
mgfs. Take $T$ uniform on $[0,1]$. Given $T$, draw independent
$Y_T,X_{1-T}$, independently of $(S,G)$. Then

$$
 \frac{\mathbb E(Y-t)_+^{r-1}-\mathbb E(X-t)_+^{r-1}}{(r-1)!}
       \,dt
       =\Delta\,\mathcal L(Y_T+X_{1-T}+SG).                       \tag{11}
$$

Indeed the bilateral Laplace transform on the left for small
positive $z$ equals $(e^{K_Y(z)}-e^{K_X(z)})/z^r$, by integrating
the two powers separately. Matching through $r-1$ permits
replacement by left powers, multiplied by $(-1)^r$, at negative
strikes. Both tails decay exponentially. Integrating the derivative
of $\exp(uK_Y+(1-u)K_X)$ and using (10) proves (11) by uniqueness.

Write $D_{X,Y}$ for the continuous density on the left. In
particular $D_{X,Y}\ge0$ everywhere. For any test $g$ of (3)
its distributional $r$th derivative is a positive measure $\eta$,
and

$$
              \mathbb E g(Y)-\mathbb E g(X)=\int D_{X,Y}\,d\eta. \tag{12}
$$

To verify this, integrate the right power kernel over $t\ge0$
against $\eta$ and the left kernel times $(-1)^r$ over $t<0$.
The result differs from $g$ by a polynomial of degree below $r$
by differentiation in distributions. At each real argument only
one half contributes, and only over a bounded interval. Finiteness
of both expectations makes the two parts integrable separately,
so Tonelli and moment matching prove (12).

### Strictness

For a nonconstant law in our class the support is an interval
containing zero in its interior, and the density has a positive
lower bound locally in the interior, up to null sets. The same
holds for its positive fractions with endpoints multiplied by
the fraction. A normal part or two opposite signs give the bound
on every compact interval, by first using those terms and then
restricting the remaining sum to a bounded interval of positive
probability. Each nonzero gamma term has the local bound inside
its half-line by the Poisson event $J=0$. For all positive scales
the lower endpoint is $-\sum_i(Dx_i+b_i/x_i)$, possibly $-\infty$.
For a finite endpoint the lower bound follows by passage to the
limit. At an interior point a finite partial sum already has its
endpoint strictly to the left. Increase that partial sum until the
independent tail has positive probability in a small neighborhood
of zero, using its vanishing variance. The finite convolution gives
the required local bound. Reflection treats negative scales.

For a point $t$ interior to the support of $Y$, split off $Y_{1/2}$
in (11) on $T>1/2$. Its density is bounded below near $t/2$.
As $T$ tends to one, $Y_{T-1/2}+X_{1-T}$ gives positive probability
bounded away from zero to any fixed neighborhood of $t/2$.
Independently $SG$ has positive probability arbitrarily close to
zero. Thus (11) bounds its continuous density below near $t$.
Use $T$ near zero for points interior to the support of $X$.
The intervals overlap around zero. Outside the open union the
density vanishes by moment matching. This proves the strictness
and equality claims by (12). Formula (10) also gives strict
inequalities for cumulants of orders $r+2j$ for every $j\ge0$,
since $S$ has a density. For moments of these orders use (11)–(12).

For any two members $A,B$ of the fiber, the absolute difference
of their truncated powers divided by $(r-1)!$ is bounded by
$D_{L,H}$. For the Lipschitz test class, $g^{(r)}$ has a density
bounded by one in modulus. The integral representation holds by
the same argument, now with absolute polynomial bounds. This
gives the diameter bound $\int D_{L,H}=p_k(H)-p_k(L)$, attained
by $g(t)=t^r/r!$ for the endpoint pair. For any other pair the
kernel bound is strict near zero by the strict comparisons, giving
the asserted uniqueness.

## 6. The residual Gaussian quadrature

For the lower fit of Theorem 1 the signed scale inequalities
give a second error formula. Write its $N$ coordinates, including
padding, as $(y_i,c_i)$, and put

$$
 \nu=\mu_F-D\sum_i C_{y_i},\quad
 P(s)=\prod_i(s-y_i),\quad Q(z)=\prod_i(1-zy_i).
$$

The remaining measure $\nu$ is positive by comparison of the
two counting functions. The rule $\int f\,d\nu=\sum_i c_i f(y_i)$
holds for polynomials of degree below $2N$. Thus the fit supplies
a Gaussian quadrature rule for a measure that itself depends on
the fitted scales. Applying quadrature directly to $\mu_F$ does
not enforce the coordinate constraint. Since

$$
                 \frac{Q(z)^2-z^{2N}P(s)^2}{1-zs}
$$

is polynomial in $s$ of degree below $2N$, (4) gives

$$
 K_F(z)-K_L(z)=\frac{z^{2N+2}}{Q(z)^2}
                \int\frac{P(s)^2}{1-zs}\,d\nu(s),\qquad
 p_{2N}(F)-p_{2N}(L)=\int P^2\,d\nu.                             \tag{13}
$$

Equality forces $\nu$ to live on the zeros of $P$, where the
weights are fixed by interpolation. Thus the measures agree.
This proves the sharp obstruction of Theorem 1 for every input.
For a positive gap the random shift $SG$ of (11) has the same
law as $S' E+\sum_i y_iG_i$, with independent draws from
$P^2\nu/\int P^2\,d\nu$, a rate-one exponential and rate-one
gammas of shape two, respectively, by equality of local mgfs.

### Consequences for total variation

At variance one the fit of Theorem 1 has error at most
$C_D e^{-c_D N}$ in total variation by
[Moment stability, Theorem 1](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/GammaStability.md)
at zero error, with $n=2N-1$. There is also an explicit base
if fewer moments are required. Take $w\in(0,1)$ with
$w^2=((1-w^2)/(1+w^2))^D$ and put
$h=\lfloor N/(1+2Dw^2/(1-w^4))\rfloor$. Keep the $h$ largest
nonzero **individual coordinates** in modulus and apply Theorem 1
to the rest with budget $N-h$. If there are fewer than $h$
nonzero scales with multiplicity, keep the exact law including
any normal. The resulting $N$-coordinate law matches through
$2(N-h)+1$ and has error at most $C_D w^{2N}$.

Indeed the capped remainder proof in
[Noncentral compression, §5](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/NoncentralCompression.md)
requires each of $h$ retained terms to have modulus at least the
maximum remaining modulus and to supply a common convolution
factor of shape $D$. Both conditions hold even with ties. The
remainder fit obeys the cap by Theorem 1. If only a normal
remains the fit is exact. These rate statements use the cited
written estimates. The dimension and order proofs here do not
use them.

## 7. Boundary rigidity and the ball of moments

Fix $V>0$ and write $K_n$ for the attainable $(p_1,\ldots,p_n)$,
with $K_0$ a point. Denote the two continuous next coordinates
over $K_n$ by $\ell_n,u_n$ from Theorem 2 with $k=n+1$.
There is a useful distinction between a singleton fiber and a
nontrivial interval of next coordinates.

First consider $k=2N$. If the lower $N$-list is nonregular, any
different finite representation is impossible by §3. For a
countable input take the finite fits matching more and more
moments as in §3. Hence the fiber is a singleton. If the lower
list is regular, one may add a tiny central coordinate and correct
the others by (7) as in §4. The new law is distinct, giving
positive width. Nonregularity means exactly that some $N$-slot
representation of the lower law has a central position, since at repeated locations
one may transfer all mass to one copy. This is equivalent to the
last prescribed coordinate being an endpoint over the previous
data. In one direction use a central position as the mark of the
appropriate sign for $k-1$. In the other direction the preceding
extremizer fits in $N$ slots and uniqueness in Theorem 1 applies.

Now take $k=2N-1$, $N\ge2$. If the last coordinate is an endpoint
over the previous data, the fiber is a singleton by strictness
of that preceding comparison. Conversely, zero width implies
that the two $N$-slot prescriptions give the same law. With
$d\le N-1$ this law already gives the preceding lower endpoint.
With $d=N$, both marked slots must be nonzero. Their signs are
opposite and they can be realized simultaneously. Indeed the
multiplicities and total masses at each scale are fixed, so the
mass allocations on opposite sides are independent choices.
This gives the preceding upper endpoint. For $k=1$ both central
single-coordinate choices at variance $V$ have different third
moments, so the width is positive.

Thus $K_{n+1}$ is the closed region between the two graphs on
$K_n$, with zero width exactly at the boundary, inductively.
For specificity let $z$ be the point in the closed Euclidean
$n$-ball already corresponding to $p\in K_n$. Use the extra
coordinate

$$
 z_{n+1}=\sqrt{1-\|z\|^2}\,
       \frac{2p_{n+1}-u_n(p)-\ell_n(p)}{u_n(p)-\ell_n(p)}
                                                                    \tag{14}
$$

where the width is positive, and zero otherwise. For $n=0$ use
the empty vector. This is continuous even at the collapsed
intervals by the square-root bound. It gives a bijection onto
the closed ball with continuous inverse by compactness, and the
two graphs together map to the sphere. Indeed over the interior
the strict region is open by continuity, and points on either
graph have exterior points directly above or below. This proves
the finite assertion. The same statements hold in ordinary moment
coordinates by triangularity.

For completeness the fixed-variance law class is compact. Order
nonzero scales by decreasing modulus, pad with zeros and combine
normal mass separately. Take a subsequence converging in each
scale and mass. Fatou bounds the mass used by limiting nonzero
scales by $V/2$. Assign all residual mass to a normal at zero.
Beyond index $j$, all moduli are at most
$\sqrt{V/(D(j+1))}$, so the tails contribute uniformly little
to every positive-degree measure moment. This gives convergence
of (4) on a common interval, hence weak convergence to the stated
law. Conversely the uniform exponential bound gives continuity of
moments for weak convergence. Each compatible family of finite
data is realized by compactness and determines the law by (4).
By (14) these families correspond to sequences of squared norm
at most one. On this ball coordinatewise convergence gives the
weak topology by truncating any test vector in $\ell^2$.
Compactness proves the last assertion of Theorem 3.

## 8. Which input shapes can be allowed?

Keep the output shape fixed at $D$ in every coordinate. Permit
the inputs $X_{\alpha_iD}(x_i,b_i)$ to have varying positive
shape ratios, with $\sum_i(\alpha_iD x_i^2+2b_i)<\infty$. In the
universal fitting question we require the moments being matched
to exist. The sufficient condition below guarantees this even
for countable sums, since it gives $\alpha_i\ge1$. The necessary
condition already follows from single-coordinate examples.

**Theorem 4 (a sharp shape condition).** For a given $N\ge1$,
a set of allowed ratios guarantees an $N$-coordinate fit through
degree $2N+1$ for **every** input if and only if it is contained in

$$
             \{1,2,\ldots,N-1\}\ \cup\ [N,\infty).              \tag{15}
$$

For any such input the fit is unique in law. The fitted scales
satisfy the two sorted bounds when an input of ratio $\alpha$
is counted $\lfloor\alpha\rfloor$ times. The two comparisons in
Theorem 2 for $k=2N$ and $k=2N-1$ bound these inputs as well,
using the same extremizers in $\mathcal C_D$.
For $N\ge2$, a single nonzero scale with nonintegral
$0<\alpha<N$ fails even with any noncentrality.

**Proof.** Split integer ratios into unit steps. On a half-axis
where there are at most $N$ down steps, an input jump of size
$\alpha>N$ makes the height strictly positive from that jump
onwards. Replacing that jump by $N+1$ unit steps at consecutively
ordered nearby locations and its atom by one atom preserves the
original word as a subsequence. Indeed the sign before the block
is unchanged, the atom if present is positive and the final height
is positive. Any later blocks have the same property. This
argument also works for any integer jump by splitting into its
exact number of steps. Omitting intermediate signs cannot increase
variation, and at equality in (5) cannot change the extreme signs.
Each half has at most $N$ down steps in the lower and odd problems,
and also in the even upper problem since a slot is marked on each
side. In the lower equality case the actual heights are nonnegative,
because up to the first large jump they agree at block ends with
the unit walk and afterwards they are positive. The separator and
perturbation arguments apply unchanged.

For finite inputs with a ratio $>N$, first take all scales distinct
and nonzero. Deform the ratios $>N$ from $N+1$ to their given
values, staying above $N$. At the start §3 gives existence.
No $N$-fit can give equality of measures anywhere on the path,
by the density jump at such a scale. Thus all fits are regular
by the preceding count, including after perturbation of any
collisions in the comparison. Openness by (7) and closedness by
bounded variance give existence throughout. If there is no
ratio $>N$, splitting suffices. Take limits as in §3. Nonnegative
heights give domination by the total input shape on each outer
segment. To see the stated bound with individual floors, before
a large jump every input count is integral, and from the first
large jump the available floor count is already at least $N$.
For countable input, apply the two comparisons first to truncations
and pass to the limit by continuity of the representatives. The
odd data are attainable since the even fit exists.

For necessity consider the single input at $x>0$ of nonintegral
ratio $0<\alpha<N$. Compare to $N$ proposed coordinates, perturbing
their endpoints to distinct nonzero locations away from $x$.
The negative half can only write negative signs. On the positive
half let $j$ endpoints be farther out than $x$. If $j\ge\alpha$,
only the input atom can be positive. This permits at most two
changes, and none for a central input. If $j<\alpha$, positive
runs can start at the input or at a subsequent down step leaving
positive height. There are at most $\lceil\alpha\rceil-j$ such
runs. For $j>0$ this gives at most $2N-2$ changes. For $j=0$
the rightmost sign is positive, giving at most $2N-1$. Thus
with central input for all $N$, or arbitrary mass for $N\ge2$,
matching would imply equality of measures by separation. The
nonintegral density jump forbids it. Reflection covers $x<0$.

For $N=1$ a noncentral input can evade this last obstruction.
With $\beta=b/(D x^2)$ the exact single-input condition is

$$
                  \alpha+3\beta\le(\alpha+2\beta)^{3/2}.         \tag{16}
$$

At variance $V$, the third moment of one fitted slot with
$u=y\sqrt{D/V}\in[-1,1]$ is
$V^{3/2}(3u-u^3)/\sqrt D$. Its range proves (16) by (2).
This completes the proof.

## 9. Scope and checks

The proofs are written arguments independent of number-theoretic
hypotheses. The companion [verification record](CoordinateCompressionVerification.md)
describes the literature comparison, [Lean sign-count lemmas](CoordinateCompression.lean)
and [finite checks](CoordinateCompressionChecks.py). No priority
or peer review is claimed.
