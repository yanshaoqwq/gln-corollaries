# Monogenic cubic fields ordered by discriminant

**Abstract.** Assuming ordinary abc over $\mathbf Q$, we obtain the cubic case of the discriminant prediction of Bhargava, Shankar and Wang. For each signature the main term has order $X^{5/6}$ and the error is $O_\varepsilon(X^{2/3+\varepsilon})$. The same error bounds the total number of generator classes in fields with more than one class. With a cutoff on the conjugates of the generators we prove unconditional estimates. We use the integer point theorem of Chan and Koymans for large conjugates.

## 1. The question and the counts

How many cubic fields $K$, up to isomorphism, have $|D_K|<X$ and $\mathcal O_K=\mathbf Z[\theta]$ for some $\theta$? Here $D_K$ is the field discriminant. Different fields with the same discriminant count separately.

In [Remark 5.6, equation (42)](https://arxiv.org/pdf/1611.09806v3#page=26), Bhargava, Shankar and Wang predict the answer $3C_3 X^{5/6}/(2\zeta(2))$ in degree three, with $C_3$ a real area. Two questions intervene between a volume calculation and a field count. How often does a polynomial give the full ring of integers? How much does the count decrease when we forget the choice of generator?

**Earlier results.** [Swaminathan, Theorem 1.8](https://hexagonmath.org/abs/2612.05546) gives the asymptotic for every degree at least three with a power saving. [Le, Theorem B](https://hexagonmath.org/abs/2612.06259) gives the cubic asymptotic with the same constant and the same error exponent as Theorem 1 below. Both preprints appeared before this note. We give another proof. See the [comparison of the counting conventions and cutoffs](RELATED.md#monogenic-cubic-fields).

### Conventions

Use a sign $\sigma\in\{+1,-1\}$ and real $X\ge2$. For fields take $0<\sigma D_K<X$. For polynomials take $0<\sigma\Delta(f)<X$ and write

$$
 f(z)=z^3+az^2+bz+c,\qquad a\in\{-1,0,1\},\qquad b,c\in\mathbf Z.
$$

We call these cubics normalized. Replacing $z$ by $z+k$ adds $3k$ to $a$, so each integral translation class has one such representative. The representatives with $0\le a<3$ in Remark 5.6 are obtained by applying $k=1$ when $a=-1$. If $\alpha_1,\alpha_2,\alpha_3$ are all the complex roots, put

$$
 \Delta(f)=\prod_{i<j}(\alpha_i-\alpha_j)^2,\qquad
 h(f)=\max_{1\le i\le3}|\alpha_i+a/3|.
$$

The centered roots are unchanged by translation. Negating the roots sends $f$ to $-f(-z)$ and preserves $h$. The positive sign means three real roots and the negative sign means one real root and a conjugate pair, since conjugation in the latter case reverses the sign of the Vandermonde determinant. For an algebraic integer $\theta$ of degree three, $h(\theta)$ denotes $h(f)$ for its monic minimal polynomial $f$.

Allow $X^{1/3}\le H\le\infty$, with $H=\infty$ meaning no cutoff. On one representative of each field let $g_H(K)$ count $\theta$ with $\mathbf Z[\theta]=\mathcal O_K$ and $h(\theta)\le H$, modulo $\theta\mapsto\pm\theta+k$ for $k\in\mathbf Z$. We take this quotient **before** identifying classes under field automorphisms. We use the following counts in the indicated sign and discriminant ranges.

* $P_\sigma(X,H)$ counts normalized polynomials with $h(f)\le H$.
* $A_\sigma(X,H)$ counts the irreducible ones among them with $\mathbf Z[\alpha]=\mathcal O_{\mathbf Q(\alpha)}$ for a root $\alpha$. This holds for every root if it holds for one.
* $M_\sigma(X,H)$ counts fields with $g_H(K)\ge1$ and $E_\sigma(X,H)$ counts fields with $g_H(K)\ge2$.
* $G_\sigma(X,H)$ is the sum of $g_H(K)$ over the fields counted by $E_\sigma(X,H)$.

In particular both generators witnessing an exception must meet the cutoff in the same field. Write $C_\sigma$ for the area of $0<\sigma(-4b^3-27c^2)<1$ in the real $(b,c)$ plane. With $\mathrm B$ the beta function, the constants are

$$
 C_+=\frac{2^{1/3}}{15\sqrt3}\mathrm B(1/6,1/2),
 \qquad C_-=\sqrt3\,C_+,\qquad C_3=C_++C_-.
$$

### Results

**Hypothesis for the unrestricted count (ordinary abc).** For each real $\delta>0$ there is a constant $K_\delta$ such that all pairwise coprime positive integers $A,B,C$ with $A+B=C$ satisfy

$$
 C<K_\delta\operatorname{rad}(ABC)^{1+\delta},
$$

where $\operatorname{rad}$ is the product of the distinct prime divisors. We take the [pinned statement of ordinary abc](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ABC/Main.lean#L46-L48) as a hypothesis. We need no effective choice of $K_\delta$.

**Theorem 1.** Assume ordinary abc. For either sign and every $\varepsilon>0$,

$$
 \begin{aligned}
 M_\sigma(X,\infty)&=\frac{3C_\sigma}{2\zeta(2)}X^{5/6}
                  +O_\varepsilon(X^{2/3+\varepsilon}),\\
 2E_\sigma(X,\infty)&\le G_\sigma(X,\infty)\ll_\varepsilon X^{2/3+\varepsilon}.
 \end{aligned}
 \tag{1}
$$

Thus summing over the two signatures gives (42) for $n=3$. Almost every monogenic cubic field of either signature has just one generator class.

**Theorem 2.** Unconditionally, for every $\varepsilon>0$ and uniformly for all **finite** $H\ge X^{1/3}$, put

$$
 R_\varepsilon(X,H)=(XH)^\varepsilon
        \bigl(X^{2/3}+X^{1/6}H^{1/2}\bigr).
$$

Then for each sign,

$$
 \begin{aligned}
 P_\sigma(X,H)&=3C_\sigma X^{5/6}+O_\varepsilon(R_\varepsilon(X,H)),\\
 A_\sigma(X,H)&=\frac{3C_\sigma}{\zeta(2)}X^{5/6}+O_\varepsilon(R_\varepsilon(X,H)),\\
 M_\sigma(X,H)&=\frac{3C_\sigma}{2\zeta(2)}X^{5/6}+O_\varepsilon(R_\varepsilon(X,H)),\\
 2E_\sigma(X,H)&\le G_\sigma(X,H)\ll_\varepsilon R_\varepsilon(X,H).
 \end{aligned}
 \tag{2}
$$

The first line also holds when we require irreducibility. The field main term and error in both theorems hold also for fields with normal closure group $S_3$. Under ordinary abc both polynomial formulas, including the irreducible variant of the first, hold at $H=\infty$ with error $O_\varepsilon(X^{2/3+\varepsilon})$.

For fixed $0<\eta\le1$ and $X^{1/3}\le H\le X^{4/3-\eta}$ the error in (2) is

$$
 O_\varepsilon\bigl(X^{5/6-\min(1/6,\eta/2)+\varepsilon}\bigr)
$$

by using $3\varepsilon/7$ in place of $\varepsilon$, since $XH\le X^{7/3}$. This saves a power for $\varepsilon<\min(1/6,\eta/2)$. Up to $H=X$ we have the full error $O_\varepsilon(X^{2/3+\varepsilon})$. At $H=X^{4/3}$ the estimate alone gives no asymptotic.

The proof first counts polynomials in a common region for all $H$. Section 2 bounds the cost of this change. Sections 3–6 sieve for maximal orders there. Section 7 controls the loss of information when we pass to fields. Only Section 8 uses abc.

### Centered coordinates and volume

Throughout put $U=X^{1/3}$ and use the integers

$$
 x=4(a^2-3b),\qquad y=4(2a^3-9ab+27c).
$$

Expanding after a change of variable gives

$$
 f(z-a/3)=z^3-\frac{x}{12}z+\frac{y}{108},
 \qquad x^3-y^2=432\Delta(f).
 \tag{3}
$$

At fixed $a$ these coordinates determine $b,c$. When $|\Delta(f)|<X$,

$$
 x\ge-432^{1/3}U,\qquad |x|\le36h(f)^2,\qquad
 h(f)\ll\sqrt{\max(x,0)}+\sqrt U.
 \tag{4}
$$

Indeed the sum of pairwise products of centered roots is $-x/12$, and $|y|\le |x|^{3/2}+\sqrt{432X}$. A root of $z^3+pz+q$ has modulus at most $2\max(\sqrt{|p|},|q|^{1/3})$, since beyond this bound the cubic term dominates the other two together.

The affine change from $(b,c)$ to the depressed coefficients $(p,q)=(-x/12,y/108)$ has determinant one. Dilating these coefficients by $X^{1/3}$ and $X^{1/2}$ shows that the full area at each $a$ is $C_\sigma X^{5/6}$. To evaluate it at $X=1$, put $u=-4^{1/3}p$, $v=\sqrt{27}\,q$. At $u^3-v^2=\sigma t$ the two signs of $v$ together contribute $dt/\sqrt{u^3-\sigma t}$ at fixed $u$. Taking $u=t^{1/3}s$ gives

$$
 C_\sigma=\frac{1}{2^{2/3}\sqrt{27}}
 \int_0^1 t^{-1/6}\,dt
 \int_\sigma^\infty\frac{ds}{\sqrt{s^3-\sigma}}.
 \tag{5}
$$

For $\sigma=+1$ the substitution $s^{-3}$ gives $\mathrm B(1/6,1/2)/3$ for the inner integral. For $\sigma=-1$ use $(-s)^3$ on $[-1,0]$ and $s^3/(1+s^3)$ on $[0,\infty)$. The result is
$[\mathrm B(1/3,1/2)+\mathrm B(1/3,1/6)]/3$.
By the beta-gamma identity and $\Gamma(t)\Gamma(1-t)=\pi/\sin(\pi t)$, the ratios of these two summands to the positive integral are $1/\sqrt3$ and $2/\sqrt3$. This gives the stated constants and the value printed after (42),

$$
 C_3=\frac{2^{1/3}(3+\sqrt3)}{45}
       \frac{\Gamma(1/2)\Gamma(1/6)}{\Gamma(2/3)}.
 \tag{6}
$$

## 2. The cost of a cutoff

Keep the discriminant condition and call $x\le U^2$ the core. The part of the real area outside the core is $O(U^2)$ on each slice. For large $U$ and $x>U^2$, differencing the two square roots bounding $|y|$ gives width $O(X/x^{3/2})$, whose integral is $O(X/U)$. The Jacobian from $(b,c)$ to $(x,y)$ is constant. Bounded $U$ follows from (5).

For the integer points we use [Chan and Koymans, Theorem 1.2](https://arxiv.org/pdf/2611.31390v1#page=3). For $X\ge1$, $Z\ge X^{2/3}$ and $\delta>0$ their bound for all integer pairs satisfying

$$
 Z\le x<2Z,\qquad y\ge0,\qquad 0<|x^3-y^2|\le1728X
$$

is

$$
 \ll_\delta Z^\delta\bigl(X^{2/3}+X^{1/6}Z^{1/4}\bigr).
 \tag{7}
$$

By (3) we have $0<|x^3-y^2|<432X$. Thus we can take $(c_4,c_6)=(x,|y|)$ with the same $X$ in (7). Each pair has at most two preimages on a fixed slice. The estimate counts integer pairs before any minimality condition on elliptic curve models.

The symmetric difference between the core and $h\le H$, for finite $H\ge U$, contains at most

$$
 O_\varepsilon\bigl(R_\varepsilon(X,H)\bigr)
 \tag{8}
$$

normalized polynomials. Indeed points outside the core with $h\le H$ have $U^2<x\le36H^2$. Sum (7) starting at $Z=U^2$ and doubling through $36H^2$. Taking $\delta=\varepsilon/4$ leaves room for the logarithm, since $Z^\delta\ll_\varepsilon H^{\varepsilon/2}$. In the other direction (4) forces $c_0 U^2\le x\le U^2$ for an absolute $c_0>0$ when $U$ is large. There are $O(1)$ possible integers $y$ per $x$ in this range by the width bound. For bounded $U$ the core lies in a fixed box. This proves (8).

## 3. Reducibility and the local index

### Reducible polynomials

Even with no height cutoff, the number of normalized reducibles with $0<|\Delta|<X$ is

$$
 O\bigl(\sqrt X\log(2X)\bigr).
 \tag{9}
$$

A reducible monic integral cubic has an integral root. Moving it to zero gives $z(z^2+uz+v)$, so $0<v^2|u^2-4v|<X$. Each pair $(u,v)$ gives just one normalized translate, and multiple choices of root are harmless for an upper bound. When $1\le |v|\le U$ there are $O(1+\sqrt{|v|}+\sqrt X/|v|)$ choices of $u$. When $U<|v|<\sqrt X$ the inequality $|u^2-4v|<X/v^2<|v|$ forces $v>0$. Subtracting square roots gives $O(1+X/v^{5/2})$ choices. Summation proves (9).

### A test at every prime

Let $\alpha$ be a root of an irreducible $f$, let $K=\mathbf Q(\alpha)$ and let $I=[\mathcal O_K:\mathbf Z[\alpha]]$. The coordinate matrix of $1,\alpha,\alpha^2$ in an integral basis has absolute determinant $I$. Taking discriminants gives

$$
 \Delta(f)=I^2D_K.
 \tag{10}
$$

Call a prime $p$ bad for any monic integral cubic $f$ if for some $r\bmod p$,

$$
 f'(r)\equiv0\pmod p,\qquad f(r)\equiv0\pmod{p^2}.
 \tag{11}
$$

The first congruence makes the second independent of the lift. At most one residue satisfies both, since a cubic cannot have two distinct repeated roots. Shifting by $r$ gives $f(z+r)=z^3+Bz^2+Cz+D$ with $p\mid C$ and $p^2\mid D$. The identity

$$
 \Delta(f)=B^2C^2-4C^3-4B^3D+18BCD-27D^2
$$

now gives $p^2\mid\Delta(f)$ even for reducible $f$.

**Local criterion.** For irreducible $f$, (11) holds exactly when $p\mid I$.

Suppose first that (11) holds. Put $\beta=\alpha-r$ and $\gamma=(\beta^2+B\beta+C)/p$. Since

$$
 \beta\gamma=-D/p,\qquad
 \gamma^2=-D(\beta+B)/p^2+(C/p)\gamma,
$$

the integral span of $1,\beta,\gamma$ is closed under multiplication and contains $\mathbf Z[\beta]$ with index $p$. This proves one direction.

Conversely, if $p\mid I$, then $p\mid\Delta(f)$. A multiple irreducible factor over $\mathbf F_p$ must be linear, as finite fields are perfect and $\deg f=3$. Shift this repeated root to zero as above, so initially $p\mid C$ and $p\mid D$. The quotient $\mathcal O_K/\mathbf Z[\beta]$ has an element of order $p$. Hence some $w(\beta)/p$ is integral with $\deg w\le2$ and $w$ nonzero modulo $p$. Multiplying the characteristic equation of this integral element by $p^3$ shows that $w(\beta)^3\in p\mathbf Z[\beta]$.

Thus $w$ is nilpotent in $\mathbf F_p[z]/(z^2(z+B))$. If $p\nmid B$, it vanishes at $0,-B$, so is a nonzero multiple of $z(z+B)$. If $p\mid B$, it has zero constant term and multiplying by $z$ if necessary gives a nonzero multiple of $z^2$. In either case we can multiply by a scalar inverse modulo $p$ and add an element of $\mathbf Z[\beta]$ to obtain an integral $\gamma$ as above. From $\beta\gamma=-D/p$ and $\operatorname{Nm}(\beta)=-D\ne0$ we get $\operatorname{Nm}(\gamma)=D^2/p^3$. Thus $p^2\mid D$, proving (11) even at $2$ and $3$.

For a squarefree positive integer $d$ we impose (11) at every $p\mid d$. The Chinese remainder theorem combines the roots into a unique $r\bmod d$. For each such $r$ the derivative fixes $b\bmod d$ and then the value fixes $c\bmod d^2$ for each actual $b$. In a full box modulo $d^2$ in both coefficients there are therefore $d^2$ admissible pairs out of $d^4$, for every fixed $a$. Our task is to sum these densities in the discriminant region. Compare [Bhargava, Hanke and Shankar, Lemma 4.33 and Proposition 4.34](https://arxiv.org/pdf/2010.15744v1#page=38) at leading coefficient one.

All such $d$ satisfy $d^2\mid\Delta(f)$. In particular, summing absolute Möbius weights over them costs at most $\tau(|\Delta(f)|)$ per polynomial. We use $\tau(n)\ll_\delta n^\delta$ and $A^{\omega(n)}\ll_{A,\delta}n^\delta$ for fixed $A\ge1$, $\delta>0$, where $\omega$ counts distinct prime divisors. For large primes $p$ and integers $j\ge1$, both $j+1$ and $A$ are at most $p^{\delta j}$. At each remaining prime a fixed multiplier suffices. Together with (9) this bounds the entire weighted reducible contribution by $O_\delta(X^{1/2+\delta})$, shrinking the exponent in the divisor bound to absorb the logarithm.

## 4. Intermediate divisors in a narrow strip

In a block with $x\asymp U^2$ there can be $\asymp U^2$ integer rows $b$, each with a bounded interval for $c$ on either branch. An error of one per interval and candidate residue class already makes a direct summation over many $d$ too expensive. We use the curvature of the edge $y=x^{3/2}$ in this range.

Fix $\sqrt U\le T\le U$ and put $Y=U^3/T^3$. Suppose $d\le\sqrt U$ is squarefree and coprime to $6$. A root $r_0$ in (11) gives a root $r/6$ of the depressed cubic modulo $d$, with $r=6r_0+2a$. In fact $x-r^2=-12f'(r_0)$ and $r^3-3rx+2y=216f(r_0)$ for integer lifts with this relation. The derivative and value conditions therefore become

$$
 x\equiv r^2\pmod d,\qquad 2y\equiv3rx-r^3\pmod{d^2}.
 \tag{12}
$$

Division by $2$ and $3$ is legitimate modulo $d^2$ here. Changing a lift of $r$ preserves (12). Reflecting $y$ changes $r$ to $-r$. On $T^2\le x\le4T^2$, (3) gives $\bigl||y|-x^{3/2}\bigr|\le432Y$.

**Strip estimate.** For fixed $A_0>0$, the number of integer pairs in $T^2\le x\le4T^2$, $|y-x^{3/2}|\le A_0Y$ satisfying (12), counted with multiplicity in $r\bmod d$, is

$$
 \ll_{\delta,A_0} U^\delta
 \left(\frac{T^2Y}{d^2}+\frac{U^{3/2}}d+d\right)
 \qquad(\delta>0).
 \tag{13}
$$

### Fourier expansion

Write $e(t)=\exp(2\pi i t)$, $e_q(t)=e(t/q)$ and $\widehat F(\xi)=\int_{\mathbf R}F(t)e(-t\xi)\,dt$. Take a nonnegative smooth $W$ supported in $(1/2,5)$ with $W\ge1$ on $[1,4]$. For the strip use the majorant

$$
 W(x/T^2)\Psi\bigl((y-x^{3/2})/Y\bigr)
$$

extended by zero for $x\le0$. Here $\Psi$ is nonnegative and rapidly decreasing with all derivatives, is at least one on $[-A_0,A_0]$, and has Fourier transform supported in $[-1,1]$. Indeed take four times the squared modulus of the inverse transform of a smooth nonnegative bump of integral one supported sufficiently close to zero. That inverse transform is within $1/2$ of one on the required interval and the Fourier support assertion follows by convolution.

For such functions we use the progression formula

$$
 \sum_{j\equiv a_0\bmod q}F(j)
   =\frac1q\sum_{v\in\mathbf Z}e_q(a_0v)\widehat F(v/q).
$$

To see it, expand $\sum_{n\in\mathbf Z}F(t+nq)$ in its absolutely convergent Fourier series and evaluate at $t=a_0$. Integration over a period gives the coefficients on the right.

For fixed $r$ the pairs in (12) run through $(r^2+du,r^3+3rdu/2)$ modulo $d^2$ with $u\bmod d$, using the modular inverse of $2$. Apply the progression formula in both variables at frequencies $(-m,k)$. The sum over $u$ gives $d$ when $2m\equiv3kr\bmod d$ and zero otherwise. Integrating first in $y$ gives the weighted count

$$
 \frac{Y}{d^3}\sum_{|k|\le K_0}\widehat\Psi(kY/d^2)
 \sum_{m\in\mathbf Z}\ \sum_{\substack{r\bmod d\\2m\equiv3kr\bmod d}}
 e_{d^2}(kr^3-mr^2)\,\mathcal I(m,k),
 \tag{14}
$$

where

$$
 K_0=d^2/Y\le T,\qquad
 \mathcal I(m,k)=\int_{\mathbf R} W(x/T^2)e\bigl((mx-kx^{3/2})/d^2\bigr)\,dx.
$$

Indeed $d^2T^3/U^3\le T^3/U^2\le T$. At $k=0$ we have $m=dh$ and $d$ choices of $r$. Since $T^2/d\ge1$, the rapid decay of $\widehat W$ gives a bound

$$
 \ll \frac{YT^2}{d^2}\sum_{h\in\mathbf Z}(1+|h|T^2/d)^{-2}
 \ll \frac{YT^2}{d^2}.
$$

This suffices if $K_0<1$. Otherwise the nonzero frequencies pair by conjugation and we treat $1\le k\le K_0$.

### The stationary point

Set $g=\gcd(k,d)$. The congruence for $r$ has $g$ solutions if $g\mid m$ and none otherwise. We replace $\mathcal I(m,k)$ by

$$
 \frac{d\sqrt T}{\sqrt k}\,
 w\!\left(\frac m{kT}\right)
 e\!\left(\frac{4m^3}{27k^2d^2}\right)
 \tag{15}
$$

for a fixed smooth compactly supported $w$, at a total cost $O(d)$ in (14).

In fact put $x=T^2u$, $v=m/(kT)$, $\lambda=kT^3/d^2\ge kT$. The phase is $\lambda(vu-u^{3/2})$. For $1/2\le v\le5$ use

$$
 z=(\sqrt u-2v/3)\sqrt{\sqrt u+v/3},\qquad
 vu-u^{3/2}=4v^3/27-z^2,\qquad
 \frac{dz}{du}=\frac{3}{4\sqrt{\sqrt u+v/3}}.
$$

On a fixed compact positive interval containing the support of $W$ and all points $4v^2/9$ in its interior, this coordinate and its inverse have uniformly bounded derivatives of positive order. The transformed amplitude $A_v(z)=W(u)\,du/dz$ extends smoothly by zero and has uniformly bounded support and derivatives. With $c_*=\int_{\mathbf R}e(-z^2)\,dz$ as an improper integral,

$$
 \int A_v(z)e(-\lambda z^2)\,dz
     =c_* A_v(0)\lambda^{-1/2}+O(\lambda^{-1}).
$$

Indeed subtract $A_v(0)$ times a fixed smooth compactly supported cutoff equal to one near zero. The difference is $z$ times a smooth function with uniformly integrable first derivative. One integration by parts bounds its contribution by $O(\lambda^{-1})$. The same bound holds for the part omitted from the full Fresnel integral by integration by parts away from zero.

Thus $w(v)=c_*(4\sqrt v/3)W(4v^2/9)$ on this interval and zero elsewhere, with support strictly inside it. Scaling back gives (15) with error $O(T^2/\lambda)$. Outside the interval the derivative of $vu-u^{3/2}$ has modulus $\gg1+|v|$ on the support. Two integrations by parts give $O(T^2\lambda^{-2}(1+|v|)^{-2})$ there. Since

$$
 g\sum_{j\in\mathbf Z}(1+|gj|/(kT))^{-2}\ll g+kT\ll kT,
$$

the summed error at fixed $k$ is $O(kT^3/\lambda)=O(d^2)$ including root multiplicities. The factor $YK_0/d^3$ now gives $O(d)$.

### Cancellation of the denominator

Write $d=gb_0$, $k=g\ell$, $m=gj$. The residue $r$ is fixed modulo $b_0$ by $2j\equiv3\ell r\bmod b_0$ and free modulo $g$. Here $\gcd(\ell,b_0)=1$ and squarefreeness gives $\gcd(g,b_0)=1$. Combining the phases of (14) and (15) gives $e(P/(Nb_0^2))$, with

$$
 \begin{aligned}
 N&=27g\ell^2,\\
 P&=4j^3+27\ell^2(\ell r^3-jr^2)
    =(2j-3\ell r)^2(j+3\ell r).
 \end{aligned}
$$

In particular $b_0^2\mid P$. Since $\gcd(b_0,N)=1$, choose $u_*b_0^2\equiv1\bmod N$. The phase equals $e_N(u_*P)$. Now changing $r$ by a multiple of $g$ preserves $P\bmod N$, so we can keep $r\bmod g$ fixed as $j$ runs over all integers. This order of cancellation allows common factors of $g$ and $\ell$.

Put $s(\ell)=\prod_{p^a\parallel\ell}p^{\lfloor a/2\rfloor}$. For every integer $v_*$ and every $\rho>0$ we have

$$
 \left|\sum_{j\bmod N}e_N(4u_*j^3+v_*j)\right|
 \ll_\rho g\ell^{1+\rho}s(\ell).
 \tag{16}
$$

To prove this, set $M_0=27g\ell$ and write $j=j_0+M_0z$ with $j_0\bmod M_0$, $z\bmod\ell$. As $N\mid M_0^2$, summation over $z$ gives $\ell$ times the indicator of $12u_*j_0^2+v_*\equiv0\bmod\ell$. Dividing out $\gcd(12,\ell)$ when soluble leaves a square congruence with unit coefficient and at most twelve lifts per solution.

For clarity, a square congruence modulo $p^a$ with zero right side has $p^{\lfloor a/2\rfloor}$ roots. For a nonzero residue, solubility requires an even valuation $2b<a$. Dividing the variable by $p^b$ gives a unit square congruence modulo $p^{a-2b}$, with $p^b$ lifts per unit root. There are at most two unit roots at odd primes by simple lifting. At $2$ divide by one unit root to reduce to $z^2\equiv1\bmod 2^j$. When $j\ge3$, one of $z-1,z+1$ has valuation one and the other is divisible by $2^{j-1}$, giving at most four possibilities, also sufficient for $j\le2$. The Chinese remainder theorem thus gives $O_\rho(\ell^\rho s(\ell))$ possibilities modulo $\ell$. Each has $27g$ lifts modulo $M_0$, proving (16).

Fix a representative of $r\bmod g$ after this reduction. Write $P(j,r)$ for the numerator above. With $D_0=\ell T/N$, summation by progressions gives

$$
 \sum_{j\in\mathbf Z}w\!\left(\frac{j}{\ell T}\right)e_N(u_*P(j,r))
 =D_0\sum_{v\in\mathbf Z}\widehat w(vD_0)
       \sum_{j\bmod N}e_N\bigl(u_*P(j,r)+vj\bigr).
$$

The constant term of $P$ contributes a scalar of modulus one. The inner sum has the form (16) up to this scalar, with $v_*=v-27u_*\ell^2r^2$. The additional factor multiplying the bound in (16) is at most

$$
 D_0\sum_{v\in\mathbf Z}|\widehat w(vD_0)|
 \ll1+D_0\ll T/k,\qquad D_0=\frac{\ell T}{N}=\frac{T}{27k},
$$

using decay of $\widehat w$ and $k\le T$. Including the $g$ choices of $r$ bounds this weighted sum by $O_\rho(gT\ell^\rho s(\ell))$. For $L\ge1$,

$$
 \sum_{\ell\le L}\frac{s(\ell)}{\sqrt\ell}
 \le\sum_{a\le\sqrt L}\ \sum_{b\le L/a^2}\frac1{\sqrt b}
 \ll\sqrt L\log(2L),
$$

since $s(\ell)\le\sum_{a^2\mid\ell}a$. Restoring the factors in (14) and (15) bounds the remaining contribution by

$$
 \begin{aligned}
 &\ll_\rho U^\rho\frac{YT^{3/2}}{d^2}
    \sum_{\substack{g\mid d\\g\le K_0}}\sqrt g
           \sum_{\ell\le K_0/g}\frac{s(\ell)}{\sqrt\ell}\\
 &\ll_\rho U^\rho\tau(d)\log(2K_0)\frac{YT^{3/2}\sqrt{K_0}}{d^2}\\
 &= U^\rho\tau(d)\log(2K_0)\frac{U^{3/2}}d .
 \end{aligned}
$$

Taking $\rho=\delta/4$ and bounding the divisor and logarithmic factors by $O_\delta(U^{\delta/2})$ proves (13).

## 5. Large squarefree divisors of the index

We show that $O_\delta(U^{2+\delta})$ irreducible normalized cubics in the core have an index $I$ divisible by **some** squarefree $d>\sqrt U$. We count their union, including products of small bad primes. Bounding just the individual large prime obstructions would leave out some terms of Möbius inversion.

We use the bound $O(Z)$ for the number of cubic fields with $|D_K|\le Z$, for $Z\ge1$. Indeed [Bhargava, Hanke and Shankar, Proposition 3.34](https://arxiv.org/pdf/2010.15744v1#page=21) bounds the number of cubic orders in $D\le|\Delta|<2D$ with skewness $\gg S$ by $O(D/S)$. The skewness in their [Definition 3.32](https://arxiv.org/pdf/2010.15744v1#page=20) is at least one. Take $S=1$, include all maximal orders and sum over doubling intervals. The same summation gives $\sum_{|D_K|\le Z}|D_K|^{-1/2}\ll\sqrt Z$.

Fix a representative $K$ and write $m_K=|D_K|$. In the free abelian group $\mathcal O_K/\mathbf Z$ of rank two, write the class of the root $\alpha$ as $j$ times a primitive class, with $j\ge1$. Here primitive means that the two integral coordinates in a basis are coprime. The quotient is torsion free since rational algebraic integers are integers. For a lift $\beta$ we have $\alpha=j\beta+c_0$, $c_0\in\mathbf Z$, so the determinant for $1,\alpha,\alpha^2$ relative to $1,\beta,\beta^2$ is $j^3$. Thus $j^3\mid I$. Squarefreeness of $d$ gives $dj^2\mid I$ prime by prime, even if $d$ and $j$ have common factors. By (10),

$$
 m_K=\frac{|\Delta(f)|}{I^2}< Z_j,\qquad Z_j=\frac{U^2}{j^4}.
 \tag{17}
$$

For each class of $\alpha$ there is only one lift with trace in $\{-1,0,1\}$. Counting all these elements of $K$ gives an upper bound for the number of normalized polynomials, since each polynomial defining $K$ has at least one root there.

### A bound for primitive classes

Represent each class by its triple of conjugates minus their mean. These points lie in the real plane of triples with sum zero and the specified conjugation symmetry, with the metric induced by $\mathbf C^3$. Two independent classes span a parallelogram of area at least $\sqrt{m_K/3}$. Indeed adjoining the column $(1,1,1)$ gives a determinant whose absolute value is a positive integral multiple of $\sqrt{m_K}$ by the discriminant identity. Centering leaves the determinant unchanged. The extra column is perpendicular to the plane and has length $\sqrt3$. In the complex signature the Hermitian inner product is real on conjugate triples, so the same volume formula follows from the Gram determinant.

A centered rectangle of sides $L_1,L_2$ in this plane contains

$$
 O(1+L_1L_2/\sqrt{m_K})
$$

primitive classes. There is at most one on each ray from the origin. With more than two rays, central symmetry makes the angle between consecutive rays strictly less than $\pi$. The triangles joining consecutive points to the origin have disjoint interiors inside the rectangle, each of area at least $\sqrt{m_K/3}/2$. The constant covers a single pair of opposite rays.

### Using the small root difference

Take a central piece $x\le16U$ with $T=\sqrt U$. Above it take successive pieces $T^2<x\le4T^2$ for $T=4\sqrt U,8\sqrt U,\ldots$, stopping at $U^2$ and clipping every piece there. On each piece (4) bounds the centered roots by $O(T)$. Outside the central piece the largest difference has size $\gg T$, since $x>T^2$ and each centered root is the mean of its differences from the three roots. A second difference has size $\gg T$ by the triangle inequality. The product of the three absolute differences is $\sqrt{|\Delta|}$, so the remaining one is $O(\sqrt X/T^2)$.

It follows that the primitive class of $\beta$ lies in a union of a bounded number of centered rectangles of side lengths

$$
 O(T/j),\qquad O\bigl(\sqrt X/(jT^2)\bigr).
$$

Indeed conjugate differences scale by $j$ from $\beta$ to $\alpha$. For each possible close pair, a nonzero real or imaginary part of its difference is a real linear functional on the plane. Its norm is bounded below by an absolute constant since there are only two signatures and finitely many pairs. Use this functional for the short side. In the central piece both sides have the same scale and the length bound suffices.

For $Z_j\ge1$ the resulting count at fixed $T,j$, summed over fields using (17), is

$$
 \ll Z_j+\frac{\sqrt X}{j^2T}\sqrt{Z_j}
 \ll \frac{U^2}{j^4},
$$

since $T\ge\sqrt U$. For $Z_j<1$ it is zero. Summing over $j$ and $O(\log(2U))$ pieces proves the union bound.

## 6. Summing the sieve

Work at one $a$ and one sign in one of the pieces of Section 5. Let $V$ denote its area in the $(b,c)$ plane and $L(b)$ the total length of the allowed intervals in $c$, extended by zero off the piece. There are $O(1)$ intervals per row and the range of $b$ has length $O(T^2)$. With $Y=U^3/T^3$,

$$
 \sup L+\operatorname{Var}L\ll Y,\qquad V\ll T^2Y.
 \tag{18}
$$

Indeed the length is $2/108$ times a difference of square roots of $\max(x^3+\lambda X,0)$, taking $\lambda$ at the endpoints of $[-432,0]$ for the positive sign and $[0,432]$ for the negative sign. In the center these square roots are monotone of size $O(\sqrt X)=O(Y)$. Above $16U$, rationalizing shows that their difference decreases and is $O(X/T^3)$. Extending by zero costs at most two more jumps of this size.

For squarefree $d$ let $N_d$ count the normalized polynomials of this piece with all primes dividing $d$ bad, including reducibles. We have

$$
 N_d=\frac{V}{d^2}+O\bigl(T^2+d+Y/d\bigr).
 \tag{19}
$$

Fix $r\bmod d$. On the progression of $b$ specified by the derivative, counting $c$ in the class from (11) gives $L(b)/d^2+O(1)$. The error is at most one **per interval and per candidate residue class**, with endpoints assigned according to the inequalities. There are $O(1+T^2/d)$ rows for this $r$. Also the sum of $L(b)$ over its progression is $V/d+O(Y)$, by comparing each value with the average on the next interval of length $d$ and summing the variation. The $d$ choices of $r$ count disjoint sets, proving (19). In particular $d=1$ gives $V+O(U^2)$.

Set $L_0=U/T$, so $1\le L_0\le\sqrt U$. By (19),

$$
 \begin{aligned}
 \sum_{d\le L_0}\mu(d)N_d
 &=\frac{V}{\zeta(2)}
    +O\bigl(V/L_0+T^2L_0+L_0^2+Y\log(2U)\bigr)\\
 &=\frac{V}{\zeta(2)}+O\bigl(U^2\log(2U)\bigr).
 \end{aligned}
 \tag{20}
$$

We sum only over squarefree integers, using $\sum_d\mu(d)/d^2=\prod_p(1-p^{-2})$. Here $V/L_0\ll U^2$, $T^2L_0=UT\le U^2$ and $Y\le U^{3/2}$.

In the central piece $L_0=\sqrt U$. In every other piece, for $L_0<d\le\sqrt U$ drop the conditions at $2,3$ to get an upper bound. The remaining modulus $d/\gcd(d,6)$ is at least $d/6$. Using (12) and (13) with $A_0=432$ for both signs of $y$, and injectivity of $(b,c)\mapsto(x,y)$, gives

$$
 \sum_{L_0<d\le\sqrt U}N_d
 \ll_\delta U^\delta
 \left(\frac{T^2Y}{L_0}+U^{3/2}\log(2U)+U\right)
 \ll_\delta U^{2+\delta}.
$$

For $d>\sqrt U$, Section 5 counts the union for irreducibles over the whole core. Multiplying by the divisor bound of Section 3 controls the unsigned sum. In detail, for any $\delta>0$ use $\delta/2$ in the union bound and $\delta/6$ on $|\Delta|<U^3$ in the divisor bound. This costs $O_\delta(U^{2+\delta})$. The weighted reducibles in all ranges together cost $O_\delta(X^{1/2+\delta})$.

The full Möbius sum is finite because $d^2\mid\Delta\ne0$. For irreducibles it is precisely the indicator of maximality by Section 3. Removing reducibles and summing (20) with the two bounds just proved gives $1/\zeta(2)$ times the core area up to $O_\varepsilon(X^{2/3+\varepsilon})$ after summing all pieces. For instance one may take $\delta=\varepsilon/2$ in the preceding estimates, using $\log(2U)\ll_\varepsilon U^\varepsilon$ for the number of pieces.

Thus the core counts at fixed $a$ are $C_\sigma X^{5/6}$ for all polynomials and $C_\sigma X^{5/6}/\zeta(2)$ for irreducible maximal ones, each up to $O_\varepsilon(X^{2/3+\varepsilon})$, by (18)–(20) and the area bound in Section 2. Adding the three slices and applying (8) and (9) proves both polynomial assertions in (2). No restriction on square divisors of the field discriminant has been imposed.

## 7. How often do two generators occur?

First impose the core condition $x\le U^2$ on both generators, with $x$ computed separately for each minimal polynomial. Call a normalized irreducible maximal polynomial exceptional if one of its roots $\alpha$ has an inequivalent generator $\beta$ of the same ring within the core. We show that only $O_\varepsilon(X^{1/2+\varepsilon})$ such polynomials occur. We count the first polynomial once even if it has several witnesses. The two generators may have the same minimal polynomial.

### The signed equation

Choose $\beta$ with normalized trace. Since $1,\alpha,\alpha^2$ is an integral basis, write $\beta=r+s\alpha+n\alpha^2$ with $r,s,n\in\mathbf Z$. For $n=0$ the change of basis from $1,\alpha,\alpha^2$ to $1,\beta,\beta^2$ has determinant $s^3$, so $s=\pm1$, contrary to inequivalence. Negating $\beta$ if necessary makes $n>0$.

Order the embeddings simultaneously. For $\{i,j,k\}=\{1,2,3\}$,

$$
 \frac{\beta_i-\beta_j}{\alpha_i-\alpha_j}
  =s+n(\alpha_i+\alpha_j)=s-na-n\alpha_k.
$$

The product of the three difference ratios is the determinant of the change between two integral bases, hence a signed unit. With $m=s-na$ we obtain

$$
 n^3 f(m/n)=m^3+am^2n+bmn^2+cn^3=\epsilon_0,
 \qquad \epsilon_0\in\{1,-1\}.
 \tag{21}
$$

All conjugates of both normalized generators have size $O(U)$ by (4). Since $\prod_i|m/n-\alpha_i|=1/n^3\le1$, at least one factor is at most one, so $|m|\ll nU$. The embedding determinant with columns $1,\alpha,\beta$ has absolute value $n\sqrt{|\Delta(f)|}$ and is $O(U^2)$.

For $n>U^{3/2}$ it follows that $|\Delta(f)|\ll U$. Count all first polynomials in this range at once by the already proved polynomial estimate in (2) with $X'=C U$ and $H'=C'U$. Choose absolute constants covering the discriminants strictly and the heights, with $H'\ge(X')^{1/3}$. With exponent $1/12$ the estimate is $O(U^{5/6})$. There is no sum of this bound over $n$.

### Two successive congruences

Fix $1\le n\le U^{3/2}$, $a$ and the sign $\epsilon_0$. Then

$$
 m^3+am^2n\equiv\epsilon_0\pmod{n^2}.
 \tag{22}
$$

There are $O_\delta(n^\delta)$ possible classes of $m\bmod n^2$ for every $\delta>0$. First $m^3\equiv\epsilon_0\bmod n$ forces $\gcd(m,n)=1$ and has at most three roots per prime power. Away from $3$ each root lifts uniquely because $3m^2$ is a unit. At $3$ change sign to treat $z^3\equiv1\bmod 3^j$. Then $z\equiv1\bmod3$ and $z^2+z+1$ has valuation one, so for $j\ge2$ we need $z\equiv1\bmod 3^{j-1}$. Next, lifting $m_0\bmod n$ to $m_0+kn$ in (22) gives a linear congruence in $k\bmod n$ with coefficient $3m_0^2$. It has at most $\gcd(3,n)\le3$ solutions. Use the divisor estimate of Section 3.

For each **actual** $m$ in one of these classes, (21) modulo $n^3$ fixes $b\bmod n$ after division by $n^2$, because $m$ is a unit modulo $n$. Once $b$ is given, (21) fixes $c$. For $n=1$ these residue conditions are vacuous and the statement about $c$ still holds.

### The discriminant after a rational shift

At $z_0=m/n$, write

$$
 f(z+z_0)=z^3+wz^2+vz+e_0,\qquad
 w=3z_0+a,\quad v=3z_0^2+2az_0+b,\quad e_0=\epsilon_0/n^3.
$$

We have $|w|\ll U$ and $|v|\ll U^2$ since $|z_0|\ll U$ and $|b|\ll U^2$. The discriminant is unchanged and equals

$$
 v^2(w^2-4v)-4w^3e_0+18wve_0-27e_0^2.
$$

Thus $|v|^2|w^2-4v|\ll U^3$. For fixed $w$ the allowed $v$ are covered by at most two intervals of total length

$$
 \ll \frac{U^{3/2}}{\max(\sqrt U,|w|)}.
 \tag{23}
$$

If $|w|\le\sqrt U$, then $|v|>U$ implies $|w^2-4v|\ge3|v|$ and in all cases $|v|\ll U$. For $|w|>\sqrt U$ consider two cases. If $|v|\le w^2/8$, then $|w^2-4v|\ge w^2/2$, so $|v|\ll U^{3/2}/|w|$. If $|v|>w^2/8$, then $|v-w^2/4|\ll U^3/|w|^4\le U^{3/2}/|w|$. The interval near $w^2/4$ is essential.

In a fixed class modulo $n^2$ the values of $w$ have spacing $3n$ and lie in $[-CU,CU]$ for an absolute $C$. There are $O(1+U/n)$ of them. Summing the length bound (23) costs

$$
 \ll U+\frac1n\int_0^{CU}\frac{U^{3/2}}{\max(\sqrt U,t)}\,dt
 \ll U+\frac{U^{3/2}\log(2U)}n
$$

by monotonicity on each half-line. For each $m$, $v$ varies with $b$ in steps of $n$. Allowing for both endpoints and the two intervals, we have at most

$$
 O\left(1+\frac Un+\frac{U^{3/2}\log(2U)}{n^2}\right)
$$

choices of $(m,b,c)$ per class. Sum over classes, both unit signs and all $n\le U^{3/2}$. For $0<\delta<1$ the three sums are respectively

$$
 \ll_\delta U^{3/2+3\delta/2},\qquad
 \ll_\delta U^{1+3\delta/2},\qquad
 \ll_\delta U^{3/2}\log(2U).
$$

Taking $\delta=\min(\varepsilon,1/2)$ and including the large $n$ bound proves the asserted $O_\varepsilon(X^{1/2+\varepsilon})$ estimate.

### Roots, signs and automorphisms

For either finite selection, the core or $h\le H$ with $H<\infty$, abbreviate the counts of maximal irreducible polynomials, represented fields and exceptional fields by $A,M,E$, and the weighted exceptional count by $G$. Let $B$ count exceptional polynomials for this selection. For each represented field $K$ write $g_K$ for its number of selected generator classes and $q_K$ for the number of pairs $\{f(z),-f(-z)\}$ defining $K$ in $A$.

These pairs have size two. A fixed polynomial would have $a=c=0$ and be reducible. Translation normalizes a generator uniquely, and a sign change interchanges the polynomials in its pair. Every pair has a representative root in $K$. Two generator classes give the same pair exactly when an automorphism of $K$ carries one class to the other. Indeed after a possible negation their normalized representatives have the same minimal polynomial, so sending one to the other gives an isomorphism of $K$ to itself. Conversely an automorphism preserves the polynomial. Fixing one polynomial per pair, each class above it can be represented by one of its at most three roots in $K$. Thus $1\le q_K\le g_K\le3q_K$.

Every selected polynomial of a field with $g_K\ge2$ is exceptional. When $g_K=1$, necessarily $q_K=1$. We obtain

$$
 \frac A2=\sum_K q_K,\qquad
 \frac B2=\sum_{g_K\ge2}q_K=\left(\frac A2-M\right)+E,\qquad
 2E\le G\le\frac32 B .
$$

In particular the excess $A/2-M$ and the count $E$ are separately nonnegative and bounded by $B/2$. A given field can contribute differently to these two counts. An irreducible cubic with two roots in $K$ has all three there by their sum. In this case $K$ is cyclic and a nonidentity automorphism sends a generator to an inequivalent one. If two roots differ by an integer, equality of traces makes that integer zero. If their sum is an integer, the third root is rational. Therefore the action on classes is free, $g_K=3q_K$ in a cyclic field and $g_K=q_K$ otherwise. Every represented cyclic field is exceptional, even if it gives just one polynomial pair. All remaining cubic fields have normal closure group $S_3$ by transitivity on the three roots.

For example, $f(z)=z^3+z^2-2z-1$ is irreducible modulo $2$ and has discriminant $49$. The only possible index prime is $7$, and $f(z+2)=z^3+7z^2+14z+7$ excludes it by (11). If $f(\alpha)=0$, substitution using $\alpha^3=-\alpha^2+2\alpha+1$ gives $f(\alpha^2-2)=0$. These two roots give inequivalent generators by linear independence of $1,\alpha,\alpha^2$. Thus a sieve requiring squarefree discriminant would lose this maximal example.

Take $U=6$ in the core. For $\Delta=49$, (3) gives $432\cdot49\le x^3$ and the core condition gives $x\le36$. The only possibilities for $x=4(a^2-3b)$ are $28$ and $36$. The latter would give $y^2=25488$, strictly between $159^2$ and $160^2$. At $x=28$ we have $a=\pm1$, $b=-2$ and $y=\pm28$. Substitution gives just $f(z)$ and $-f(-z)$. Hence this field has $q_K=1$ and $g_K=3$. It contributes one to $E$ and zero to $A/2-M$.

Let $D_0$ count the maximal irreducible pairs in the symmetric difference of the two selections. By (8), $D_0\ll_\varepsilon R_\varepsilon(X,H)$. On adding or removing one pair, only one field is affected. Each of $E$ and $A/2-M$ changes by at most one, even when the pair represents three classes. Hence

$$
 B_{h\le H}\le B_{\mathrm{core}}+4D_0.
$$

This accounts also for a previously unique class that acquires a companion. Combining the core estimate with the identities above and Section 6 proves (2), including the restriction to $S_3$.

## 8. Removing the cutoff

We now assume ordinary abc as stated in Section 1. For $x\le16U$, (4) gives $h\ll\sqrt U$. Otherwise put

$$
 t=\sqrt x,\qquad D=|x^3-y^2|,\qquad G_0=\gcd(x^3,y^2).
$$

Since $x^3>4096X$ and $0<D<432X$, we have $|y|\asymp t^3$ and both powers are positive. For either sign use the triple

$$
 (A,B,C)=\left(\frac{\min(x^3,y^2)}{G_0},\frac{D}{G_0},
                    \frac{\max(x^3,y^2)}{G_0}\right).
$$

It has $A+B=C$ and is pairwise coprime since the first and third terms are coprime. The primes of $AC$ divide $x|y|$, and the middle term contributes at most $D/G_0$ to the radical. Thus

$$
 \frac{t^6}{G_0}\le C
 \ll_\delta \left(x|y|\frac{D}{G_0}\right)^{1+\delta}
 \ll_\delta \left(\frac{t^5 X}{G_0}\right)^{1+\delta},
 \qquad
 t^{1-5\delta}\ll_\delta X^{1+\delta}G_0^{-\delta}.
 \tag{24}
$$

For $\rho>0$ take $\delta=\rho/(6+5\rho)$, so $(1+\delta)/(1-5\delta)=1+\rho$. By (4) every polynomial under consideration has $h\le C_\rho X^{1+\rho}$ for a fixed $C_\rho\ge1$. This covers every generator, including any further generator of a field already counted.

Apply (2) at this single height with exponent $\lambda>0$. The error is

$$
 O_{\rho,\lambda}\left(X^{2/3+\rho/2+(2+\rho)\lambda}\right).
$$

Given $\varepsilon>0$, choose $\rho=\varepsilon$ and $\lambda=\varepsilon/(2(2+\varepsilon))$. This proves Theorem 1 and the unrestricted polynomial estimates. No uniformity in the abc constant as $\delta$ tends to zero is used.

### The height proportion and the remaining tail

The polynomial proportion in Remark 5.6 requires the convention $0<|\Delta|<X$. Otherwise $(z-j)^2(z+2j)=z^3-3j^2z+2j^3$ gives infinitely many normalized polynomials for every $X>0$, while only finitely many have bounded weighted height.

With this convention the positive proportion assertion follows under abc for each sign. Use $a=0$ and $0\le c\le X^{1/2}/20$. For the positive sign take $-1/2\le b/X^{1/3}\le-1/3$ and for the negative sign take $1/3\le b/X^{1/3}\le1/2$. In both rectangles $0<\sigma(-4b^3-27c^2)<X$. They give $\gg X^{5/6}$ polynomials of the [weighted height used by Bhargava, Shankar and Wang](https://arxiv.org/pdf/1611.09806v3#page=1),

$$
 \max\bigl(|a|,|b|^{1/2},|c|^{1/3}\bigr)\ll X^{1/6}.
$$

The unrestricted polynomial count gives the denominator, since the two choices of trace representatives are in bijection by translation. The rectangles already use a representative common to both choices. The same argument works with irreducibility imposed by (9).

Without abc, taking $H=X$ in (2) gives

$$
 M_\sigma(X,\infty)\ge
 \frac{3C_\sigma}{2\zeta(2)}X^{5/6}-O_\varepsilon(X^{2/3+\varepsilon}).
$$

For a matching upper estimate one must control fields for which every generator lies beyond the cutoff. For the unrestricted exceptional count even a field already represented could have a further generator outside the range. The second term in (7) grows with $Z$ and cannot be summed to infinity.

## Lean companion

[MonogenicCubics.lean](MonogenicCubics.lean) formalizes integer calculations in Section 7. Use the formal basis $1,\alpha,\alpha^2$ with $\alpha^3=-a\alpha^2-b\alpha-c$. For $\beta=r+s\alpha+n\alpha^2$ and $m=s-na$, `spans_iff_signed_norm` identifies the spanning condition for $1,\beta,\beta^2$ with the polynomial equality in (21), which also makes sense at $n=0$. Fix $a,m,n,\epsilon_0$ with $n\ne0$ and $\epsilon_0=\pm1$. Given one solution $(b,c)$, `completion_line` describes all others as $(b+nk,c-mk)$ with $k\in\mathbf Z$.

Here is the finite estimate `count_denominator`. Fix $a\in\mathbf Z$, $\epsilon_0=\pm1$ and positive integers $N,R$. Let $L$ be a list of distinct integer triples $(m,b,c)$ satisfying (21) with $n=N$ and

$$
 |\Delta(f)|\le R^6,\qquad |3m+aN|\le NR^2,\qquad
 |3m^2+2amN+bN^2|\le N^2R^4.
$$

If $r_N$ counts $0\le u<N$ with $u^3\equiv\epsilon_0\bmod N$, then

$$
 N^2\,\operatorname{length}(L)\le
 r_N\bigl(2N^2+196NR^2+256(\lfloor\log_2 R\rfloor+2)R^3\bigr).
$$

Given a `PrimePowerProduct` decomposition of $N$ into $t$ pairwise coprime prime powers, `product_root_bound` gives $r_N\le3^t$. The decomposition starts at $1$ and includes a Bézout identity at each step between the previous product and the next prime power.

For the small denominators together, let $r^{\ast}(e)$ be the maximum of $r_N$ for sign $e$ over $1\le N\le R^3$. Put

$$
 S(q)=16q^3+196q^2(3(\lfloor\log_2 q\rfloor+1)+1)
       +768(\lfloor\log_2 q\rfloor+2)q^3.
$$

For fixed $a\in\mathbf Z$ and positive integer $R$, `count_core_polynomials` bounds the length of any list of distinct pairs $(b,c)\in\mathbf Z^2$ with $x\le R^4$, $|\Delta(f)|\le R^6$ and a spanning change $\beta=r+s\alpha+n\alpha^2$ with integral coefficients and $0<|n|\le R^3$. The bound is $(r^{\ast}(1)+r^{\ast}(-1))S(4R)$. No height bound on $\beta$ is needed here. These finite bounds allow singular polynomials and require neither irreducibility nor maximality.

Let $d$ be a positive integer. Given a `PrimePowerProduct` decomposition for every integer from $1$ to $R^3$, `count_core_power` gives the following bound for the length $L_{\rm pair}$ of the same list of pairs.

$$
 L_{\rm pair}^d\le \bigl(2S(4R)\bigr)^d (3^d)^{3^d}R^3.
$$

Taking $R=\lceil\sqrt U\rceil$ covers the small denominators of Section 7. The number field interpretation, the large denominator estimate, the analytic arguments and the passage to asymptotics are written proofs.

Run the [finite checks](verify-cubics.cjs) with `node verify-cubics.cjs`. The script checks [translations and basis determinants](verify-cubics.cjs#L20-L38), [the residues in (11) and (12)](verify-cubics.cjs#L54-L89) and [the phase reduction after (15)](verify-cubics.cjs#L106-L133). These examples give no bounds for the tails of the sums.

## References and scope

* Manjul Bhargava, Arul Shankar and Xiaoheng Wang, [*Squarefree values of polynomial discriminants I*, 1611.09806v3, 31 December 2021](https://arxiv.org/abs/1611.09806v3). [Theorem 1.2](https://arxiv.org/pdf/1611.09806v3#page=2) gives the maximality density in weighted height. [Corollary 1.3](https://arxiv.org/pdf/1611.09806v3#page=3) gives a lower bound for monogenic $S_n$ fields. [Remarks 5.5 and 5.6](https://arxiv.org/pdf/1611.09806v3#page=26) discuss signatures and the predicted discriminant asymptotic.
* Stephanie Chan and Peter Koymans, [*Counting elliptic curves by discriminant*, 2611.31390v1, 23 November 2026](https://arxiv.org/abs/2611.31390v1). We apply [Theorem 1.2](https://arxiv.org/pdf/2611.31390v1#page=3) to the integer pairs [defined on p. 2](https://arxiv.org/pdf/2611.31390v1#page=2). Their Corollary 1.3 counts elliptic curves up to rational isomorphism by minimal discriminant with an additional cutoff on $c_4$. Here the local condition concerns a cubic order.
* Manjul Bhargava, Jonathan Hanke and Arul Shankar, [*The mean number of 2-torsion elements in the class groups of $n$-monogenized cubic fields*, 2010.15744v1, 29 October 2020](https://arxiv.org/abs/2010.15744v1). [Definition 2.5 and Theorem 2.7](https://arxiv.org/pdf/2010.15744v1#page=8) keep a primitive element of index $n$ up to translation and isomorphism. At $n=1$ their [height in (1)](https://arxiv.org/pdf/2010.15744v1#page=3) is $\max(|x/4|^3,y^2/64)$ in our coordinates. Even when $x^3-y^2$ is small, the two terms of that maximum can be large. We use their order bound in Section 5.
* Petros Ploumidis, [*Escape and Non-Escape of Mass for Monogenic Binary Cubic Forms*, 2609.33027v1, 26 September 2026](https://arxiv.org/abs/2609.33027v1). [Theorem 15](https://arxiv.org/pdf/2609.33027v1#page=12) and [Theorem 20](https://arxiv.org/pdf/2609.33027v1#page=17) concern reduced irreducible binary cubics with a fixed primitive solution of $F(u,v)=1$. They give non-escape of mass away from $(\pm1,0)$ and escape of mass at those two solutions. The cusp there belongs to a fundamental domain for forms. Section 2 here concerns $x^3$ close to $y^2$. [Theorem 41 and Remark 42](https://arxiv.org/pdf/2609.33027v1#page=33) report a bound of twelve integral solutions of $F(u,v)=1$ for a fixed irreducible integral binary cubic and explain the extra multiplicity in a fundamental multiset. A uniform bound on fibre size alone does not show how rarely a second class occurs.
* [Ordinary abc, `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ABC/Main.lean#L46-L48), openai/math revision `0364b3e06d1c3b91010358658966a9ae79491f15`. Section 8 assumes the quantified inequality stated in Section 1.
