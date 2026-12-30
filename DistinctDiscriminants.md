# Distinct quadratic discriminants and unramified alternating extensions

## Abstract

Fix $n\ge5$, a finite set $S$ of rational primes and $\varepsilon>0$. We count quadratic fields $K$ of absolute discriminant at most $X$ that admit a Galois extension $L/K$ with group $A_n$ unramified at every finite and infinite place. We also require $L/\mathbf Q$ to be unramified above $S$. For real and imaginary quadratic fields separately we prove the lower bound $\gg_{n,S,\varepsilon} X^{(2n-1)/(n(n-1))-\varepsilon}$. We count each base once, regardless of how many such extensions it admits.

We prove the bound first for distinct squarefree discriminants of monic irreducible polynomials of degree $n$ with any fixed number of real roots allowed by parity. A polynomial with $r$ nonreal pairs gives a real base for even $r$ and an imaginary base for odd $r$. The relative extension is unramified at every finite place. At infinity it ramifies exactly when $r$ is positive and even.

The exponent before the $\varepsilon$ loss is $2/n+1/(n(n-1))$. Kedlaya suggested $2/n$ for distinct values. We let two critical points vary as the roots of a quadratic. Their critical values enter the discriminant through a single product. Assigning primes and signs to the discriminant factors leaves one coordinate to recover. It divides a nonzero difference of two scaled critical values. On a suitable real box each choice of divisor determines at most one polynomial. We handle collisions of critical values modulo primes by averaging over the parameters of the derivative.

## 1. The counting question

How many quadratic fields support at least one unramified alternating extension? At the end of [Kedlaya's 2001 note, p. 3][K01q], the discussion turns explicitly to **distinct values** of the discriminant. Kedlaya suggests an exponent of $2/n$ from varying the rational critical points and raises the possibility of doing better by allowing critical points in a larger field. We address this quantitative question. The conjecture on [p. 1 of the note][K01] about all but finitely many quadratic fields is separate.

Theorem 1 of the note uses “at least” with $O$-notation. We do not use that wording as a quantitative lower bound. Here $A(X)\gg B(X)$ means $A(X)\ge cB(X)$ for some $c>0$ and all sufficiently large $X$.

Write $d_J$ for the signed discriminant of a number field $J$. Its signature lists the number of real embeddings and the number of pairs of nonreal embeddings, in that order. An $A_n$-extension is a Galois extension with group $A_n$. Below it is $L/K$, the normal closure of a non-Galois extension $E/K$ of degree $n$. At a real place, unramified means that every place above it is real. A complex place cannot ramify.

**Theorem 1.** Fix $n\ge5$, a finite set $S$ of rational primes and $\varepsilon>0$. Put

$$
 \alpha_n=\frac{2n-1}{n(n-1)}
          =\frac2n+\frac1{n(n-1)}.
$$

Count quadratic fields $K$ up to isomorphism, with $|d_K|\le X$, subject to both of the following conditions.

- There is an extension $E/K$ of degree $n$ whose normal closure $L/K$ has group $A_n$ and is unramified at every finite and infinite place.
- The field $L$ is Galois over $\mathbf Q$ with group $S_n$ and is unramified over every prime in $S$.

For each sign of $d_K$ separately the count is $\gg_{n,S,\varepsilon} X^{\alpha_n-\varepsilon}$ as $X\to\infty$.

Every subfield of $L$ is then unramified over $\mathbf Q$ at $S$. The exponent $\alpha_n-\varepsilon$ exceeds $2/n$ whenever $0<\varepsilon<1/(n(n-1))$. Choosing $\varepsilon=1/(2n(n-1))$ gives the exponent $2/n+1/(2n(n-1))$, for example $17/40$ in degree five.

We will deduce Theorem 1 from a count with prescribed signature. Fix an integer $0\le r\le\lfloor n/2\rfloor$. Let $\mathcal D_{n,r,S}(X)$ consist of the signed integers $D$ for which

$$
 D=\operatorname{disc}(f),\qquad
 1<|D|\le X,\qquad D\ \text{squarefree},\qquad
 p\nmid D\quad(p\in S)
$$

for some monic irreducible $f\in\mathbf Z[x]$ of degree $n$ with exactly $r$ pairs of nonreal roots. Each integer occurs once in this set.

**Theorem 2.** For every fixed $n,r,S$ as above and every $\varepsilon>0$,

$$
 \#\mathcal D_{n,r,S}(X)
 \gg_{n,r,S,\varepsilon} X^{\alpha_n-\varepsilon}.
 \tag{1}
$$

For each witness $f$, let $M=\mathbf Q(\alpha)$ for one root $\alpha$ of $f$, let $L$ be its splitting field and set $K=\mathbf Q(\sqrt D)$ and $E=MK$. Then $d_M=d_K=D$ and $\operatorname{Gal}(L/\mathbf Q)=S_n$. The extension $E/K$ has degree $n$ and normal closure $L/K$ with group $A_n$. For every $r$, $L/K$ is unramified at all finite places of $K$ and $L/\mathbf Q$ is unramified at $S$. The behavior at infinity depends on $r$.

| Nonreal pairs $r$ of $f$ | Sign of $D$ | $K$ | Signature of $E$ over $\mathbf Q$ | Behavior at infinity in $L/K$ |
|---|---|---|---|---|
| $0$ | $+$ | real | $(2n,0)$ | both split completely |
| positive even | $+$ | real | $(2n-4r,2r)$ | both ramify |
| odd | $-$ | imaginary | $(0,n)$ | the complex place is unramified |

Take $r=0$ for the real count in Theorem 1 and $r=1$ for the imaginary count. Positive even $r$ gives only the finite-place conclusion for $L/K$. We do not add the counts for different $r$, since the sets of bases may overlap. The constants are for fixed $S$ and the assertion imposes no splitting condition at $S$.

**The signature convention matters.** The [abstract of the 2001 note][K01] places the group on the normal closure. Its Theorem 1 speaks of real quadratic fields and allows “exactly $r$ complex embeddings” over the full range above. There is a parity obstruction to a literal reading.

Fix a real place of a base field and extend it to an embedding of the normal closure into $\mathbf C$. The normal closure group of a degree $n$ extension acts faithfully on the $n$ relative embeddings since their images generate the closure. If the group is isomorphic to $A_n$, its image has index two in $S_n$ and hence is $A_n$. Indeed, every nontrivial homomorphism from $S_n$ to a group of order two sends every transposition to the nonidentity since the transpositions are conjugate and generate. Complex conjugation therefore exchanges an even number of pairs. Counted individually, the nonreal embeddings above that place come in multiples of four. Consequently $r=1$ is impossible for a real base whether one counts pairs or individual nonreal embeddings, at one real place or in total. Requiring unramifiedness also at infinity forces every embedding above a real place to be real.

In our construction $M$ has signature $(n-2r,r)$. For real $K$, the number $r$ also counts the nonreal pairs of $E$ above **each** of the two real places. Equality of the two signatures comes from the construction. We do not count independently prescribed signatures at the two places. For imaginary $K$, the absolute number of nonreal pairs of $E$ is always $n$.

### What the earlier bounds count

In the [preprint of his 2012 article, Theorem 1.1 and (1.2)][K12a], Kedlaya uses rational critical points. For $n\ge2$ his theorem gives at least $cX^{1/(n-1)}$ distinct squarefree discriminants of monic irreducible integral polynomials of degree $n$. These discriminants lie in $[-X,X]$ and are prime to every member of a fixed finite set $S$ of primes. His signature parameters are $(n-2r,r)$ in our notation. [Corollary 1.3][K12b] gives the same bound for distinct squarefree discriminants of degree $n$ fields of that signature with normal closure group $S_n$ and the same exclusions. For $n\ge3$, Corollary 1.4 on the same page gives this bound for distinct discriminants of **real quadratic fields** unramified above $S$ and admitting an $A_n$-extension unramified at all finite and infinite places. In each statement $c>0$ depends on $n$ and $S$. [Section 4][K12c] identifies repeated discriminants as a difficulty when several parameters vary.

For fixed $n\ge5$ the exponent in (1) is $1/(n-1)+1/n-\varepsilon$. Thus for $0<\varepsilon<1/n$ it improves the exponent in Theorem 1.1 and, for the real bases obtained with $r=0$, in Corollary 1.4. Our imaginary count uses odd $r$ in (1).

Two comparisons with Bhargava, Shankar and Wang clarify the role of multiplicity.

- For monic integral polynomials $x^n+a_1x^{n-1}+\cdots+a_n$, [I, Theorem 1.1][I] gives positive squarefree density in the height $\max_i |a_i|^{1/i}$. [Theorem 4.1][Iloc] permits [local specifications][Ispec]. Taking $n-2r$ real roots at infinity, $p\nmid D$ at $p\in S$ and $p^2\nmid D$ elsewhere is $2$-acceptable in their terminology. For $n>1$, [Corollary 1.3][Ifld] gives $\gg X^{1/2+1/n}$ isomorphism classes of monogenic degree $n$ fields with normal closure group $S_n$ and absolute discriminant less than $X$. [Remark 5.5][Irem] allows a specified signature and finitely many local conditions compatible with local monogeneity.
- For integral binary forms of degree $n$ ordered by the maximum absolute coefficient, [II, Theorem 1][II] gives positive squarefree density. [Theorem 7.1][IIloc] includes restrictions modulo $p^2$ at the primes dividing a squarefree modulus. [Theorems 3 and 4][IIfld] give the exponent $(n+1)/(2n-2)$ for two counts when $n\ge3$. The first counts degree $n$ fields with normal closure group $S_n$, which the authors note can have squarefree discriminant. The second counts the **total number** of unramified $A_n$-extensions across real quadratic fields of absolute discriminant less than $X$, and likewise across imaginary quadratic fields. The paragraph after Theorem 4 discusses the number of bases separately. Our comparison concerns what is counted and needs no interpretation of “unramified” at the real places in that theorem.

These densities alone give no lower bound for the family used here. Its coefficient of $x$ vanishes and its derivative has a prescribed factorization. Even the restricted monic family in [I, Theorem 5.4][Irem] fixes a different coefficient, that of $x^{n-1}$.

Fix one sign, one discriminant bound and the same ramification conditions throughout. If $m(K)$ counts the permitted $A_n$-extensions of $K$, the extension count is $\sum_K m(K)$ and the base count is $\sum_K \mathbf 1_{m(K)>0}$. A lower bound on the first alone gives no comparable bound on the second. Likewise, distinct degree $n$ fields may have the same discriminant. We therefore control the number of parameter choices for each signed discriminant within one family. The proof is unconditional and uses none of these counting theorems as an input.

### Plan of the proof

We count integer points in a box chosen for the required signature. The dilation in §2 gives volume of order $T^{2n-1}$ at discriminant scale $T^{n(n-1)}$. In §3 we construct the box and bound the number of times any squarefree discriminant can occur in it. Sections 4 and 5 impose local conditions and show that a fixed fraction of the candidates survive. Section 6 combines the two estimates. Section 7 passes from discriminants to fields. The [Lean companion](#lean-companion) covers the finite counting steps specified below.

## 2. Critical values and the size of the family

Write $s=n-5$ and use coordinates $(\mathbf y,b)$ with $\mathbf y=(q,a_1,\ldots,a_s,u,v)$. Define the monic polynomial $F=F_{\mathbf y,b}$ by

$$
 F(x)=b+\int_0^x (nt-q)t
       \left(\prod_{i=1}^s(t-a_i)\right)(t^2+ut+v)\,dt .
$$

An empty product equals one. Write $c=q/n$ and let $z,w$ be the roots of the quadratic. Thus the critical points are $0,c,a_1,\ldots,a_s,z,w$, counted with multiplicity. Put

$$
 F_0=F_{\mathbf y,0},\qquad C=n^n F(c),\qquad
 A_i=F(a_i),\qquad P=F(z)F(w).
$$

Since $n(n-1)$ is even, the resultants of $F,F'$ in the two orders coincide. Evaluating at the roots of $F'$ gives $n^n$ times the product of the critical values. In particular the **signed** discriminant is

$$
 D(\mathbf y,b)=\operatorname{disc}(F)
 =(-1)^{n(n-1)/2}\, b C\left(\prod_{i=1}^s A_i\right)P .
 \tag{2}
$$

For integral parameters giving $F\in\mathbf Z[x]$, all the displayed factors are integers. The power $n^n$ clears the denominator at $c$, and

$$
 P=b^2+\big(F_0(z)+F_0(w)\big)b+F_0(z)F_0(w)
$$

has integral coefficients by symmetry in $z,w$, since $z+w=-u$ and $zw=v$. The quadratic factor of the derivative need not be irreducible. As polynomials in $b$, the factors $b,C,A_i$ are linear with slopes $1,n^n,1$, respectively. Thus $D$ has degree $n-1$ in $b$ with constant leading coefficient $(-1)^{n(n-1)/2}n^n$.

For $T>0$ let $\delta_T$ multiply the coordinates $q,a_i,u$ by $T$, the coordinate $v$ by $T^2$, and $b$ by $H=T^n$. We use the same symbol on the $\mathbf y$ coordinates alone. Substitution in the integral shows that the polynomial at the new point is $H F(x/T)$. All critical points scale by $T$ and all critical values by $H$. Consequently $D$ scales by $H^{n-1}$. Volume scales by

$$
 T^{n-3} T^2 H=T^{2n-1}.
$$

Here is the gain from the quadratic. Two independently chosen integral critical points would contribute $T^2$ to the volume. Their elementary symmetric functions, when allowed to vary independently over integers, contribute $T^3$. The cost is that (2) supplies only the product of the two corresponding values. The proof has two parts. We recover enough information from the other factors to bound the multiplicity of $D$. We then show that the quadratic factor still allows a sieve over the whole range of primes.

## 3. Prescribing the signature and bounding repetitions

### An injective map on a box

Consider the map between real spaces of dimension $n-1$

$$
 \Phi(\mathbf y,b)=(q,b,C,A_1,\ldots,A_s,P).
$$

Symmetry in $z,w$ makes this a polynomial map. Its only output absent from the list of factors in (2) is $q$.

**Lemma 3.** For each $r$ in Theorem 2 there is a bounded open rectangular box $\mathcal B$ of positive volume with the following properties on its closure.

- The critical points are simple and ordered as $0<c<a_1<\cdots<a_s<z<w$, omitting the $a_i$ when $s=0$.
- The critical values are nonzero and pairwise distinct, and $F$ has exactly $n-2r$ real roots.
- The differential of $\Phi$ is invertible and $\Phi$ is injective.

These assertions persist on every $\delta_T\overline{\mathcal B}$.

**Proof.** Start with the monic Chebyshev polynomial $2^{1-n}T_n(x)$, where $T_n(\cos t)=\cos(nt)$. Its $n-1$ interior extrema at $\cos(j\pi/n)$, $1\le j<n$, are simple critical points with alternating positive maxima and negative minima. Add $\lambda x$. For small $\lambda$ the simple critical points persist as real differentiable functions $\xi_j(\lambda)$. At $\lambda=0$ the derivative of the value at $\xi_j(\lambda)$ with respect to $\lambda$ is $\xi_j(0)$, since the derivative in $x$ vanishes there. These slopes are all distinct. For sufficiently small nonzero $\lambda$ the values are therefore pairwise distinct and retain their signs.

Initially each of the $n$ intervals cut out by the critical points contains one real root, by strict monotonicity and the signs at the endpoints, including the limits at infinity. Now add a positive constant, increasing it continuously. There are $\lfloor n/2\rfloor$ minima, since the last critical point is a minimum and the types alternate. They cross zero one at a time. Every crossing removes exactly the two roots on the adjacent intervals, and the maxima stay positive. Stop after $r$ crossings, avoiding the crossing levels themselves. This works also before the first crossing and after the last. A repeated root anywhere would be a zero critical value, so all remaining roots, real or complex, are simple.

Translate the variable to put the leftmost critical point at $0$. Call the second $c$ and the last two $z,w$ in increasing order. Label the intervening ones $a_i$ in order. Taking $q=nc$, $u=-z-w$, $v=zw$ and $b=F(0)$ recovers the integral formula for $F$. When $n=5$ there are four critical points and no intervening $a_i$. The first two assertions hold on an open neighborhood of these parameters by simplicity and strict inequalities.

To arrange the third assertion, consider a variation in the kernel of $\mathrm d\Phi$ and write $G=\delta F$. Monicity gives $\deg G\le n-1$. At any moving critical point $\xi$,

$$
 \delta\big(F(\xi)\big)=G(\xi)+F'(\xi)\delta\xi=G(\xi).
$$

The coordinates $b,C,A_i$ force $G(0)=G(c)=G(a_i)=0$. Also $G'(0)=0$ since every derivative in the family vanishes at $0$, and differentiating $F'(c)=0$ gives $G'(c)=0$ because $\delta q=0$. These zeros with multiplicities account for $4+s=n-1$ degrees. Hence $G$ is a scalar multiple of

$$
 h(x)=x^2(x-c)^2\prod_{i=1}^s(x-a_i).
$$

If $G=\lambda h$, the variation of $P$ is $\lambda J$, where

$$
 J=h(z)F(w)+h(w)F(z).
$$

Both $h(z)$ and $h(w)$ are strictly positive by the chosen ordering. Varying $b$ alone, $J$ is affine with strictly positive slope $h(z)+h(w)$. We can avoid its one zero while retaining the first two assertions. At this choice $\delta P=0$ forces $G=0$. Then every critical point has zero velocity, since $G'(\xi)+F''(\xi)\delta\xi=0$ and $F''(\xi)\ne0$. Thus $q,a_i,u,v$ all have zero variation as well. This proves invertibility.

The inverse function theorem gives an open neighborhood of injectivity. Shrink the neighborhood to preserve the first two assertions and invertibility of the differential. Take a box whose closure lies in this neighborhood. Under $\delta_T$ the output coordinates of $\Phi$ scale by $T$ for $q$, by $H$ for $b,C,A_i$ and by $H^2$ for $P$. These invertible diagonal changes preserve both assertions about $\Phi$. The order and root conditions are preserved by the same change of scale. $\square$

In particular, each polynomial in a dilated box determines its parameters. Its ordered critical points recover $\mathbf y$, and its constant term recovers $b$. The stronger assertion about $\Phi$ will let us start with much less data than a polynomial. We make no global assertion about the fibers of $\Phi$.

### Recovering the missing coordinate

By compactness we can choose $U\ge1$ such that on $\overline{\mathcal B}$ we have

$$
 \max\left\{|b|,|C|,|P|^{1/2},|C-n^n b|,|D|^{1/(n-1)}\right\}\le U,
 \qquad |A_i|\le U\quad(1\le i\le s).
$$

Also $|D|$ has a strictly positive minimum there. From now on take

$$
 T=\left(\frac{X^{1/(n-1)}}{U}\right)^{1/n},
 \qquad H=T^n,\qquad \mathcal B_T=\delta_T\mathcal B .
$$

The same quantities on $\mathcal B_T$ are at most $UH=X^{1/(n-1)}$, and $|D|\asymp H^{n-1}$. In particular $1<|D|\le X$ throughout the box for sufficiently large $X$.

**Lemma 4.** Fix $\varepsilon>0$. Any given squarefree signed value of $D$ occurs at most $O_{n,r,\varepsilon}(X^\varepsilon)$ times among integral tuples in $\mathcal B_T$ for which $F$ has integral coefficients.

**Proof.** In (2) there are $k=s+3=n-2$ labeled nonzero integer factors, including $P$ as one factor. Each prime of $|D|$ occurs in exactly one of them. Writing $\omega(m)$ for the number of distinct prime divisors of $m$, we have at most $2^k k^{\omega(|D|)}$ assignments, allowing every choice of signs. An assignment gives all coordinates of $\Phi$ except $q$.

For a polynomial $F(x)=\sum_{j=0}^n f_j x^j$ under consideration, $f_1=0$. Subtracting the two values at $c$ and $0$ after clearing denominators gives

$$
 0\ne C-n^n b
     =\sum_{j=2}^n f_j n^{n-j} q^j,\qquad
 q^2\mid C-n^n b .
 \tag{3}
$$

Distinctness of the critical values rules out any assignment with $C=n^n b$. The ordering ensures $q>0$. Hence at most $\tau(|C-n^n b|)$ choices are possible, where $\tau$ counts positive divisors. Each surviving choice of $q$ determines the entire output of $\Phi$, and Lemma 3 gives at most one preimage in the box.

For any fixed $\theta>0$, $k^{\omega(m)}\ll_{k,\theta}m^\theta$ and $\tau(m)\ll_\theta m^\theta$ for $m\ge1$. In the first bound only primes with $p^\theta<k$ require an extra factor. In the second, at $p^j$ use $j+1\le 2^j$ for $p^\theta\ge2$ and bound $(j+1)p^{-j\theta}$ by $(1-p^{-\theta})^{-2}$ at each remaining prime. Thus if $\mu_T(D)$ counts the tuples in the lemma, then

$$
 \mu_T(D)\le 2^k k^{\omega(|D|)}
       \max_{1\le m\le UH}\tau(m)
 \ll_{n,\theta} X^\theta (UH)^\theta
 = X^{\theta+\theta/(n-1)}.
 \tag{4}
$$

Take $\theta=(n-1)\varepsilon/n$. $\square$

The bound concerns the chosen family alone. Even though an assignment of the factors in (2) leaves $F(z)$ and $F(w)$ undetermined individually, recovering $q$ suffices by injectivity of $\Phi$.

## 4. Local conditions

### Primes at which critical values can coincide

For the sieve, hold $\mathbf y$ fixed and vary $b$. List the factors $b,C,A_1,\ldots,A_s,P$ as $Q_1,\ldots,Q_k$ in $\mathbf Q[\mathbf y,b]$, viewed as polynomials in $b$. Form a polynomial in the other parameters by setting

$$
 R(\mathbf y)=m\,\operatorname{disc}_b(P)
              \prod_{i<j}\operatorname{Res}_b(Q_i,Q_j)
 \ \in\mathbf Z[\mathbf y],
$$

where the positive integer $m$ clears denominators. Integration, substitution of $q/n$, and symmetric polynomial identities introduce only denominators supported on primes at most $n$, so we choose $m$ with the same restriction.

The roots of the $Q_i$ in the variable $b$ are exactly the numbers $-F_0(\xi)$ at the critical points $\xi$. Differences of critical values are independent of $b$. Lemma 3 therefore gives $R\ne0$ everywhere on the projection of $\overline{\mathcal B}$ to $\mathbf y$. Resultants detect collisions between factors, and the discriminant of $P$ in $b$ detects the collision within $P$. All leading coefficients are constant. Each root scales by $H$ and each pair from different factors contributes one difference. The pair inside $P$ contributes a squared difference. Thus

$$
 R(\delta_T\mathbf y)=T^eR(\mathbf y),\qquad
 e=n\left(\binom{n-1}{2}+1\right).
$$

Write $d=n-2$ for the number of coordinates in $\mathbf y$ and $D_R$ for the ordinary total degree of $R$. Fix an integer $Y>n$ larger than every prime in $S$ and every prime dividing the content of $R$. Take it large enough that

$$
 \frac{(n-1)(1+2^d D_R)}{Y}\le\frac14 .
$$

Then for every prime $p>Y$, $R\bmod p$ is a nonzero polynomial, though it may vanish at some tuples. This distinction will matter in §5.

### Integral coefficients and the small primes

We adapt the integrality conditions of [Kedlaya 2001, p. 2][K01b] to the quadratic factor of our derivative. Let $P_Y=\prod_{p\le Y}p$. Require each $a_i,u,v$ to be divisible by $n!P_Y$ and require $(n-1)\mid q$. Impose, for every $p\le Y$,

$$
 b\equiv1\pmod p,\qquad
 q\equiv
 \begin{cases}
 1\pmod p & \text{if }p\mid n,\\
 0\pmod p & \text{if }p\nmid n .
 \end{cases}
$$

The conditions on $q$ agree at primes of $n-1$ because $\gcd(n,n-1)=1$.

The leading term of $F'$ integrates to $x^n$. Its coefficient of $x^{n-2}$ is $n(u-\sum_i a_i)-q$, divisible by $n-1$. In every lower coefficient, each term contains at least one of the parameters $a_i,u,v$ and so is divisible by $n!$. Thus $F$ has integer coefficients for every integer $b$ once the conditions on $\mathbf y$ hold. In particular the factors $Q_i$ then belong to $\mathbf Z[b]$.

Modulo each $p\le Y$, the derivative reduces to $nx^{n-1}$ if $p\nmid n$, and to $-qx^{n-2}$ if $p\mid n$. In either case it is a nonzero monomial. Since $\bar F(0)=1$, the monic reduction $\bar F$ is separable. Thus $p\nmid D$ even where the degree of the derivative drops. This deals in particular with $2$ and all primes in $S$.

### A prime forcing irreducibility

Choose a prime $\ell>Y$ with $n\mid\ell-1$. To see existence directly, let $\Psi_n$ denote the $n$th cyclotomic polynomial and take a sufficiently large positive multiple $a$ of $P_Y$. Then $\Psi_n(a)>1$, and $\Psi_n(0)=1$ since $n>1$. Every prime divisor $\ell$ of $\Psi_n(a)$ exceeds $Y$. Modulo $\ell$, the polynomial $x^n-1$ is separable, so its cyclotomic factors are pairwise coprime. The order of $a\bmod\ell$ is exactly $n$, since any proper divisor $j$ of $n$ would put $a$ among the roots of $x^j-1$ as well. This proves the claim.

Let $g$ generate $\mathbf F_\ell^\times$ and impose $\mathbf y\equiv0$, $b\equiv-g$ modulo $\ell$. All denominators in the integral formula are units there, so $\bar F=x^n-g$. For any root $\beta$,

$$
 \beta^\ell=g^{(\ell-1)/n}\beta .
$$

The multiplier has order $n$ and is fixed by Frobenius. Hence the orbit of $\beta$ has length $n$ and the reduction is irreducible and separable. This gives both irreducibility over $\mathbf Q$ and $\ell\nmid D$.

By the Chinese remainder theorem we may now fix one residue class per coordinate modulo

$$
 W=n!P_Y\ell .
$$

Indeed $n-1$ divides $n!$, the conditions at primes at most $Y$ are compatible, and $\ell$ is coprime to $n!P_Y$. Each tuple in these classes has all the stated properties. The choices of $Y$, then $\ell$, then $W$ are independent of $X$.

## 5. A squarefree sieve over the box

Call the candidates for $b$ at fixed $\mathbf y$ a line. Sample each coordinate independently and uniformly among the integers in its interval in $\mathcal B_T$ and its fixed class modulo $W$. Let $B$ count the candidates for $b$, let $B_i$ count those for the $i$th coordinate of $\mathbf y$, and put $B_*=\min_i B_i$. A side of original length $l$ and weight $j$ contains at least $lT^j/W-1$ and at most $lT^j/W+1$ candidates, by counting in an open interval of length $lT^j/W$ after rescaling. In particular for large $T$,

$$
 B\gg H/W,\qquad B_*\gg T/W .
$$

For $p\nmid W$ and any $j\ge1$, a given residue class modulo $p^j$ occurs among the $B$ candidates at most $B/p^j+1$ times. Indeed the step $W$ is a unit modulo $p^j$. The same observation applies to each $B_i$.

**Lemma 5.** For all sufficiently large $T$, at least half the tuples in these classes have squarefree $D$.

**Proof.** It suffices to treat $p\nmid W$, hence $p>Y$. For each $\mathbf y$ call such a prime ordinary if $p\nmid R(\mathbf y)$ and exceptional otherwise.

**Ordinary primes.** Fix $\mathbf y$. Modulo such a prime the $Q_i$ retain their degrees, are pairwise coprime and have only simple roots. Indeed $p>Y$ is prime to $n$ and the clearing factor $m$, and every resultant in $R$ as well as the discriminant of $P$ is a unit modulo $p$. If $p^2\mid D$, then $p^2$ divides one individual factor. All factors in (2) are nonzero. If $p^2$ divides a linear factor then $p\le\sqrt{UH}$. If $p^2\mid P$ then $p\le UH$ since $|P|\le (UH)^2$. Thus the common cutoff is $UH$ for large $T$.

There are at most $n-1$ roots in total modulo $p$. Each lifts uniquely to a root modulo $p^2$, since
$Q_i(t+pj)\equiv Q_i(t)+pj Q_i'(t)\pmod{p^2}$ with $Q_i'(t)$ a unit at a root. Summing the proportions of bad classes gives, for every $\mathbf y$, the upper bound

$$
 (n-1)\sum_{Y<p\le UH}\left(\frac1{p^2}+\frac1B\right)
 \le (n-1)\left(\frac1Y+\frac{\pi(UH)}B\right),
$$

where $\pi(x)$ counts primes at most $x$. We used $\sum_{j>Y}j^{-2}\le1/Y$.

**Exceptional primes.** The lifting bound can fail badly. For example, impose $q\equiv0\pmod p$ at a fixed $p\nmid W$. This is compatible with the prescribed classes and occurs for large $T$. By (3), $C\equiv n^n b\pmod p$, so that $b$ and $C$ have a common root and $p\mid R(\mathbf y)$. Every one of the $p$ lifts of $b\equiv0\pmod p$ to a class modulo $p^2$ gives $p^2\mid bC$.

For these primes discard all $b$ with $p\mid D$. Even at a collision the leading coefficient in $b$ is a unit, so at most $n-1$ classes modulo $p$ are discarded. For fixed $\mathbf y$ the proportion discarded in this step is at most

$$
 (n-1)\sum_{\substack{p\nmid W\\p\mid R(\mathbf y)}}
             \left(\frac1p+\frac1B\right).
$$

To control the number of summands take $A\ge2$ bounding $|R|$ on the original closed projection. By the scaling of $R$ in §4, every candidate **integer** vector $\mathbf y$ satisfies

$$
 1\le |R(\mathbf y)|\le AT^e,\qquad
 \omega(|R(\mathbf y)|)\le L_T:=\log_2(AT^e).
$$

Here the lower bound uses both nonvanishing and integrality. For each $\mathbf y$, the exceptional primes above $B_*$ contribute at most $L_T/B_*$ to the sum of reciprocals. All exceptional primes together contribute at most $L_T/B$ in rounding terms inside the sum.

For $p\le B_*$ with $p\nmid W$, average over $\mathbf y$ in the original product of candidate sets, before any deletions. Any specified residue of coordinate $i$ has probability at most $1/p+1/B_i\le2/p$. The nonzero polynomial $R\bmod p$ has at most $D_R p^{d-1}$ zeros in $\mathbf F_p^d$. For completeness, write it as a polynomial of degree $j$ in its last variable. Its leading coefficient has total degree at most $D_R-j$ in the first $d-1$ variables. By induction it vanishes on at most $(D_R-j)p^{d-2}$ tuples, over each of which we allow all $p$ last coordinates. Elsewhere there are at most $j$ choices. This gives the bound starting from the univariate root bound. Independence now gives

$$
 \Pr_{\mathbf y}(p\mid R(\mathbf y))
 \le D_Rp^{d-1}(2/p)^d=\frac{2^d D_R}{p}.
$$

Multiply by $1/p$ and sum to get

$$
 \mathbf E_{\mathbf y}\!
 \sum_{\substack{p\le B_*\\p\nmid W,\ p\mid R(\mathbf y)}}\frac1p
 \le 2^dD_R\sum_{p>Y}\frac1{p^2}
 \le \frac{2^dD_R}{Y}.
$$

This average uses independence of the coordinates of $\mathbf y$. We need no independence across primes and no lower bound for the number of survivors on each line.

For each $T$ only finitely many primes can cause deletions. Ordinary primes causing a deletion are at most $UH$ and exceptional primes divide some nonzero integer of absolute value at most $AT^e$. Adding the uniform estimate for ordinary primes to the average for exceptional primes, we find that the deleted fraction of the box is at most

$$
 \frac{(n-1)(1+2^d D_R)}Y
 +(n-1)\left(
 \frac{\pi(UH)}B+\frac{L_T}{B_*}+\frac{L_T}B
 \right).
 \tag{5}
$$

The first term is at most $1/4$ by the choice of $Y$ in §4. For the next term the elementary bound $\pi(x)\ll x/\log x$ suffices. Indeed the primes in $(m,2m]$ have product dividing $\binom{2m}{m}\le4^m$. Summing logarithms over dyadic intervals gives $\sum_{p\le x}\log p\ll x$, and separating the primes at $\sqrt x$ gives the claimed estimate. The three terms in parentheses in (5) are thus

$$
 O\left(\frac W{\log H}\right),\qquad
 O\left(\frac{W\log T}{T}\right),\qquad
 O\left(\frac{W\log T}{H}\right),
$$

respectively. They tend to zero with $W$ fixed. This proves the lemma. $\square$

### An example of the two kinds of collision

In degree five take $q=4$, $u=-8$, $v=14$. For this example we examine the identities before imposing the congruences of §4. We have

$$
 F(x)=x^5-11x^4+34x^3-28x^2+b,\qquad
 F'(x)=(5x-4)x(x^2-8x+14).
$$

The ordered critical points are $0,4/5,4-\sqrt2,4+\sqrt2$. Reducing $F$ modulo $x^2-8x+14$ gives $b+252-88x$. Hence

$$
 C=3125b-14656,\qquad P=(b-100)^2-2\cdot88^2,\qquad D=bCP .
$$

Here $4^2\mid14656$ as in (3). The critical values in order are $b$, $b-14656/3125$, $b-100+88\sqrt2$, $b-100-88\sqrt2$. Taking $b=1,5,233$ gives respectively five, three and one real root, with discriminant signs $+,-,+$.

- Modulo $7$ we have $C\equiv3(b-4)$ and $P\equiv b(b-4)$. At both $0$ and $4$ two factors vanish. Each of the seven lifts of either class makes $7^2\mid D$, giving fourteen bad classes.
- Modulo $11$ the roots of $b$ and $C$ are $0$ and $4$. Here the collision occurs **within** $P$. Indeed $P\equiv(b-100)^2\pmod{11^2}$, so all eleven lifts of $1$ modulo $11$ are bad. The other two roots each give one bad lift, making thirteen in all.

The degree in $b$ is only four. The example shows why the simple-root argument needs both the pairwise resultants and the discriminant of $P$ in the definition of $R$.

## 6. Counting polynomials and values

For each side the number of candidates is at least $lT^j/(2W)$ once $lT^j\ge2W$. By the volume scaling in §2 and Lemma 5, the number of surviving tuples is at least

$$
 \frac{\operatorname{vol}(\mathcal B)}{2(2W)^{n-1}}\,T^{2n-1}.
$$

These give as many **distinct monic polynomials** by the ordering in Lemma 3. All are irreducible, have the prescribed signature and have squarefree discriminant prime to $S$. To count **distinct signed discriminants**, divide by the multiplicity bound (4) in Lemma 4. Substituting $T=(X^{1/(n-1)}/U)^{1/n}$ gives

$$
 \#\mathcal D_{n,r,S}(X)
 \gg_{n,r,S,\varepsilon} T^{2n-1}X^{-\varepsilon}
 \gg_{n,r,S,\varepsilon}
 X^{(2n-1)/(n(n-1))-\varepsilon}.
$$

This proves (1) for every fixed $\varepsilon>0$. The sieve costs only a constant fraction. The power loss comes from bounding repetitions. No uniformity in a growing set $S$ is asserted.

## 7. The quadratic base and the places of ramification

We prove the remaining assertions of Theorem 2 for **any** witness $f$ to $D\in\mathcal D_{n,r,S}(X)$. Let its roots be $\alpha_1,\ldots,\alpha_n$, let $M=\mathbf Q(\alpha_1)$, and let $L$ be the splitting field. The irreducibility of $f$ makes $G=\operatorname{Gal}(L/\mathbf Q)$ transitive on the roots.

### Two fields with the same signed discriminant

The index formula gives

$$
 D=[\mathcal O_M:\mathbf Z[\alpha_1]]^2 d_M .
$$

Since $D$ is squarefree, $\mathcal O_M=\mathbf Z[\alpha_1]$ and $d_M=D$. Let $\Delta$ be the Vandermonde determinant of the roots. Then $\Delta^2=D$ and $\sigma(\Delta)=\operatorname{sgn}(\sigma)\Delta$ for $\sigma\in G$. In particular complex conjugation takes $\Delta$ to $(-1)^r\Delta$. Thus $\Delta$ is real for even $r$ and purely imaginary for odd $r$, giving

$$
 \operatorname{sgn}(D)=(-1)^r .
$$

Write $\Delta=A-B$ by grouping the terms in its determinant expansion according to parity. Permuting the roots preserves the unordered pair of sums, so $A+B$ and $AB$ are rational algebraic integers. Hence $D=(A+B)^2-4AB$ is $0$ or $1$ modulo $4$. Squarefreeness rules out $0$ modulo $4$, so $D$ is odd and $D\equiv1\pmod4$. As $|D|>1$, the quadratic discriminant formula gives

$$
 K=\mathbf Q(\Delta)=\mathbf Q(\sqrt D),\qquad d_K=D.
 \tag{6}
$$

Thus distinct values in (1) already distinguish the base fields. In particular the sign and the absence of an extra factor of $4$ in (6) are both essential to the stated identification.

### Inertia over the rational primes

Fix a prime of $L$ above $p$. Its inertia group acts trivially on the residue field and can permute roots only within classes of equal reduction. If $p\nmid D$, the product of squared root differences is a unit there, so all roots reduce distinctly and inertia is trivial. This includes $2$ and every prime of $S$.

Suppose $p\mid D$. Then $p$ is odd and $v_p(D)=1$. We give the reduction argument to cover also primes at most $n$. On the free module $\mathbf Z[x]/(f)$ of rank $n$, multiplication by $f'$ has determinant $\prod_i f'(\alpha_i)=\pm D$, as seen after extending scalars to $L$. Its reduction modulo $p$ has nullity exactly one. Indeed it is singular, and nullity at least two would allow invertible row operations modulo $p$ making two rows zero. Lifting the row transformation to an integer matrix of determinant prime to $p$ would then give $p^2\mid D$.

With $g=\gcd(\bar f,\bar f')$, the kernel consists of the multiples of $\bar f/g$ modulo $\bar f$, so $\deg g=1$. Over an algebraic closure of the residue field a root of multiplicity $j\ge2$ contributes at least $j-1$ to $\deg g$, and a simple root contributes zero. Thus there is exactly one double root and all other roots are simple. Inertia can only exchange the two roots above that double root. It is nontrivial because $p$ ramifies in $K$ by (6). Consequently every nontrivial finite inertia group over $\mathbf Q$ is generated by a transposition.

Let $N$ be the subgroup of $G$ generated by the inertia groups at all finite primes of $L$. Conjugation permutes these groups, so $N$ is normal. In the quotient $G/N$ their images are trivial, and $L^N/\mathbf Q$ is unramified at every finite prime. Its absolute discriminant is therefore one. By the Minkowski discriminant bound a field $J$ of degree $m\ge2$ with $t$ pairs of nonreal embeddings satisfies

$$
 |d_J|^{1/2}\ge
 \left(\frac{\pi}{4}\right)^t \frac{m^m}{m!}>1 .
$$

Indeed $t\le m/2$ and $m^m/m!\ge 2^{m-1}$ by taking successive ratios $(1+1/m)^m\ge2$. Thus $L^N=\mathbf Q$ and $G=N$. This step uses only finite inertia, even when $L$ has complex places.

Make a graph on the roots with edges the generating transpositions. The group preserves each component, so transitivity forces the graph to be connected. Conjugating edge transpositions successively along a path yields the transposition of its endpoints. We obtain $G=S_n$.

### The relative extensions

The stabilizer of $\Delta$ is now exactly $A_n$, so $K=L^{A_n}$. Each finite inertia group meets $A_n$ trivially. These intersections are precisely the inertia groups for $L/K$, which is therefore unramified at every finite place. Since inertia over $\mathbf Q$ was trivial at $S$, all the fields involved are unramified there over $\mathbf Q$.

The stabilizer of $\alpha_1$ in $S_n$ is $S_{n-1}$. It follows that

$$
 E=MK=L^{S_{n-1}\cap A_n}=L^{A_{n-1}},\qquad [E:K]=n .
$$

Since $A_n$ acts transitively, the conjugates of $A_{n-1}$ are all point stabilizers. Their intersection is the kernel of the faithful action of $A_n$ on the roots, hence trivial. Therefore the normal closure of $E/K$ is $L$. Since $A_{n-1}$ is nontrivial and its conjugates have trivial intersection, it is not normal in $A_n$. Thus $E/K$ is non-Galois. It inherits finite unramifiedness from $L/K$.

### Inertia at infinity and signatures

If $r=0$, all roots are real and every embedding of $L$ permutes them. Thus $L$ is totally real and the two real places of $K$ split completely. If $r>0$, no embedding of $L$ is real, since its image contains all the roots. At a place of $L$ above infinity, complex conjugation then generates a group of order two over $\mathbf Q$. It is a product of $r$ disjoint transpositions.

For even $r>0$ this element belongs to $A_n$. At both real places of $K$ the completion changes from $\mathbf R$ to $\mathbf C$. The relative inertia group has order two in each case. For odd $r$ the element acts nontrivially on $K$, so the relative group at infinity is trivial. Equivalently, $K$ is imaginary and its complex completion has no proper finite extension.

For real $K$ we have $E=K[x]/(f)$ by the degree calculation. Under either real embedding the polynomial is unchanged, giving $n-2r$ real embeddings and $r$ nonreal pairs above that place. For imaginary $K$, the degree $2n$ field $E$ has no real embedding. This proves the signature table and completes Theorem 2.

Finally choose one witness for each $D$. Different $D$ give different degree $n$ fields by the index formula and different quadratic fields by (6). They also give different splitting fields, since an $S_n$-extension of $\mathbf Q$ has a unique quadratic subfield. Each base counted this way supports at least one of the asserted relative extensions. Taking $r=0$ for the real bases and $r=1$ for the imaginary ones proves Theorem 1. $\square$

## Lean companion

[DistinctDiscriminants.lean](DistinctDiscriminants.lean) uses Lean 4.34.1 and imports only `Init`. The declarations below are in the namespace `DistinctDiscriminants`. They prove finite counting steps in §§3, 5 and 6.

**Multiplicity.** List the surviving points without repetition and write $\mathcal T$ for this list. The row at a point is $(b,C,A_1,\ldots,A_s,P)$, of length $k=n-2$. In `Fits` the product gives $D$ up to sign, the gap $C-n^n b$ is nonzero and the second entry comes from the integer coefficient list with zero linear term. The theorem `square_dvd_gap` proves the divisibility in (3) from that form of the list. The hypothesis `Separates` says that the row together with $q$ determines the point, as supplied by Lemma 3.

Given a list of distinct primes with product $|D|$ (`PrimeList`), `signed_factor_cover` covers the rows by $2^k k^{\omega(|D|)}$ choices. The theorems `row_multiplicity` and `signed_multiplicity` account for repetitions of a row and of a signed value, respectively. Let $A$ bound $k^{\omega(|D|)}$ and let $B_\tau$ bound the number of positive divisors of each absolute gap, both bounds being natural numbers. With these inputs `distinct_discriminants` gives

$$
 \#\mathcal T\le 2^{k+1} A B_\tau\,\#D(\mathcal T),
$$

where the image contains each **signed integer** once. The extra factor of two compared with §3 allows both signs of $q$. The box in Lemma 3 forces $q>0$.

**Sieve.** For increasing indices in $[0,B)$ in a single progression of step $m$, `progression_rounding` bounds their number by $B/m+1$ for $m>0$. The theorem `local_progression_bound` sums over a supplied list of classes. In §5 the steps are $p^2$ for ordinary primes and $p$ for exceptional primes. The input to `exceptional_double_count` bounds the number of exceptional primes per line by $\lfloor L_T\rfloor$ and, for $p\le B_*$, the fraction of lines with $p\mid R(\mathbf y)$ by $2^dD_R/p$. It sums the small-prime costs by prime and the tail and rounding costs by line.

The theorem `sieve_deletions` combines these estimates given local bounds and a prime witnessing each deletion. To match (5), take a positive common multiple $Q$ of $B_*$ and of all $p^2$ in the finite sieve. Use the weights $Q/p$ for exceptional primes, $Q/p^2$ for the small-prime sum up to $B_*$ and zero for that sum beyond $B_*$. Bound the tail weights by $Q/B_*$. For ordinary primes use $B(Q/p^2)+Q$ up to $UH$ and zero beyond it. The argument named `d` in that theorem is the root bound $n-1$, while $d=n-2$ in (5) counts the coordinates of $\mathbf y$.

The polynomial identities used as inputs, the injective box, the local root and incidence bounds, the divisor and prime estimates, the asymptotic lower bounds and all field and ramification arguments are proved in the text. The Lean file does not formalize Theorems 1 and 2.

## References

Page and statement numbers refer to the linked arXiv versions. Dates are the arXiv version dates, which can differ from dates printed beneath the titles.

1. Kiran S. Kedlaya, [*Unramified Alternating Extensions of Quadratic Fields*][K01], arXiv:math/0103234v1, 30 March 2001. See p. 1 for the abstract and Theorem 1, [p. 2][K01b] for integrality and auxiliary primes, and [p. 3][K01q] for the last two paragraphs.
2. Kiran S. Kedlaya, [*A construction of polynomials with squarefree discriminants*](https://doi.org/10.1090/S0002-9939-2012-11231-6), *Proceedings of the American Mathematical Society* **140** (2012), 3025–3033. In arXiv:1103.5728v2, 4 May 2011, see [p. 2][K12a], Theorem 1.1 and (1.2), [p. 3][K12b], Corollaries 1.3 and 1.4, and [p. 8][K12c], §4.
3. Manjul Bhargava, Arul Shankar and Xiaoheng Wang, [*Squarefree values of polynomial discriminants I*][I], arXiv:1611.09806v3, 31 December 2021. See p. 1, Theorem 1.1, [p. 3][Ifld], Corollary 1.3, [pp. 20–21][Ispec], local specifications and [Theorem 4.1][Iloc], and [p. 26][Irem], Theorem 5.4 and Remark 5.5.
4. Manjul Bhargava, Arul Shankar and Xiaoheng Wang, [*Squarefree values of polynomial discriminants II*][II], arXiv:2207.05592v1, 12 July 2022. See p. 1, Theorem 1, [p. 2][IIfld], Theorems 3 and 4 and the paragraph following Theorem 4, and [p. 50][IIloc], Theorem 7.1.

[K01]: https://arxiv.org/pdf/math/0103234v1#page=1
[K01b]: https://arxiv.org/pdf/math/0103234v1#page=2
[K01q]: https://arxiv.org/pdf/math/0103234v1#page=3
[K12a]: https://arxiv.org/pdf/1103.5728v2#page=2
[K12b]: https://arxiv.org/pdf/1103.5728v2#page=3
[K12c]: https://arxiv.org/pdf/1103.5728v2#page=8
[I]: https://arxiv.org/pdf/1611.09806v3#page=1
[Ifld]: https://arxiv.org/pdf/1611.09806v3#page=3
[Ispec]: https://arxiv.org/pdf/1611.09806v3#page=20
[Iloc]: https://arxiv.org/pdf/1611.09806v3#page=21
[Irem]: https://arxiv.org/pdf/1611.09806v3#page=26
[II]: https://arxiv.org/pdf/2207.05592v1#page=1
[IIfld]: https://arxiv.org/pdf/2207.05592v1#page=2
[IIloc]: https://arxiv.org/pdf/2207.05592v1#page=50
