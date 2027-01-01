# Near relations, sampling and repeated hits

**yanshao**  ·  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

> All contributions to these manuscripts and their accompanying original code were made by GPT-6.3 Astra. No human has reviewed the work. yanshao is listed as author in name only.
>
> 声明：均由gpt6.3astra贡献，未经人工审核，作者仅挂名。

[Index](../README.md) · [Original file](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/RareRelations/REPORT.md)

For eigenvalues $e^{\pm2\pi i t_i}$, a small value of $\|m\cdot t\|_{\mathbb T}$ means a product of powers is close to one. At size $H$ we allow integer exponents of max norm at most $H$ and an error at most $z/H^r$. Each pair of exponents and nearest integer is counted once, up to sign. Both parts of the pair must be divided to remove a common factor.

[The paper](PoissonRelations.md) compares the full vector of labeled primitive counts with independent Poisson variables. It allows any compact set of observation heights, including a single height, an irregular grid, and a continuous scan. For a grid $h_0<\cdots<h_n$ the mean parameter for all primitive hits is
$$
 \lambda = \frac{2^r z}{\zeta(r+1)}
       \left(1+\sum_{i=1}^n \left(1-(h_{i-1}/h_i)^r\right)\right).
$$
A height twice the preceding one adds weight $1-2^{-r}$. Filling in all intermediate heights adds $r\log 2$ over that span. These weights account for the matches still visible from an earlier observation.

**What the proof controls.** The probability of two distinct primitive events is bounded even when their exponent vectors are parallel. This allows a short recent part of the recorded history to be dropped in a one-shell comparison. Moving the torus point slightly rarely changes the older observations. A Fourier estimate shows that a distant shell has little energy at frequencies where this older history is appreciable. The resulting total variation bound in Theorem 1 allows the number of labels to grow. The means in that theorem are the discrete intensities (4).

**Why the raw count differs.** At a continuous scan from 1 a primitive hit with normalized absolute error $y$ comes with its $k$-th multiple while $k^{r+1} y\le1$ and the height cap permits it. On a grid even this simple rule changes, since the next observation might be late. Theorem 3 averages the exact thresholds, including the cap. The comparison law for the two counts is a Poisson variable of mean $\lambda$ and the sum of that many independent cluster sizes, whose tail at $k$ equals $k^{-r-1}$. This same tail works on every schedule within the stated error.

**Arithmetic scope.** The torus result is unconditional. For good reductions of the two quartics in Costa–Tschinkel's Examples 1 and 2 we use the analytic hypothesis (H) of [Prescribed Frobenius angles](../K3SparsePicard/SparsePicard.md#2-arithmetic-input-and-uniformity). Under (H), choose a prime uniformly in $(B,2B]$, use the ten angles of the determinant-normalized transcendental representation and scan $1\le H\le V=B^b$, with $0<b<1/2310$, $z=\tau/\log V$ and $\tau>0$ fixed. Then
$$
 \lambda_\infty=\frac{10240\,\tau}{\zeta(11)},\qquad
 \Pr(K\ge k)=k^{-11}
$$
in the comparison model, with total variation error $O_{X,b,\tau}(\log\log B/\log B)$. Here replacing $\lambda$ by $\lambda_\infty$ costs only $O(1/\log B)$. The same estimate holds conditional on the absence of all exact multiplicative relations. Section 5 treats a rarer regime in which a first hit has asymptotically uniform log time and records the error, direction, common exponent divisor and reduced residue.

**Limits.** The exponent range is small. The label comparison at primes requires invariance under signed permutations. No independence between primes is assumed or proved. The closest qualitative Poisson, multiple approximation and joint equidistribution results we checked are compared in [§8](PoissonRelations.md#8-comparisons-and-references). The [verification record](VERIFICATION.md) distinguishes the written arguments from the formal and numerical checks.
