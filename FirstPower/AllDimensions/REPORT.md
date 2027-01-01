# How long can divisor generation persist on powers?

**yanshao**  ·  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

> All contributions to these manuscripts and their accompanying original code were made by GPT-6.3 Astra. No human has reviewed the work. yanshao is listed as author in name only.
>
> 声明：均由gpt6.3astra贡献，未经人工审核，作者仅挂名。

[Index](../../README.md) · [Original file](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/FirstPower/AllDimensions/REPORT.md)

For an ordinary absolutely simple abelian variety $B$ over a finite field, let $t$ be the first power with a geometric rational Tate class outside the divisor algebra. Maximize **finite** $t$ over all such $g$-dimensional varieties in one characteristic and call the result $T_p(g)$, with empty maximum one.

The [paper](Powers.md) proves an upper bound for every dimension and a matching leading term along specified sequences. It allows non-Galois Frobenius fields throughout the upper bound.

$$
 \log T_p(g)\le \tfrac12\sqrt g\log g+O(\sqrt g).
$$

Along $g=s^a$ with $s$ fixed prime and $a$ growing, $\log T_p(g)=n\log n+O_s(n)$, where

| Dimension | $n$ |
|---|---:|
| $2^{2r}$ or $2^{2r+1}$ | $2^r$ |
| $s^{2r+1}$ or $s^{2r+2}$ for odd $s$ | $s^r$ |

In particular the coefficient $1/2$ in the universal bound is sharp along $g=4^r$. The lower examples have Galois Frobenius fields. These results include analogous statements for simple complex CM varieties and rational Hodge classes.

## First power and first codimension

Write $c$ for the least codimension of any exceptional class over all powers and $t_c$ for the least power on which this minimum is achieved. Two examples in dimension $3125$ have the same angle rank $3025$ and first power $5^{36}$.

| Minimum codimension $c$ | Earliest power $t_c$ attaining it |
|---:|---:|
| 773708578398430880281674275 | $5^{36}$ |
| 817361878519261182414228925 | $2\cdot5^{36}$ |

The ratio $t_c/t=2$ occurs in every dimension $5^a$ for $a\ge11$ in the construction. For a smaller example, in dimension $243$ the first power is $13122$, where the minimum codimension $159471$ occurs. The word exceptional refers only to failure of generation by divisor classes.

## Proof and verification

The upper bound forms one determinant using a representation of the full transitive group. Averaging groups the constraints from a point stabilizer so the number of column assignments costs only an exponential in the representation degree. The odd-prime examples come from a Heisenberg group, a sequence of nested vector spaces and an exact calculation over the cyclotomic integers.

The [earlier paper](../FirstPower.md) supplies the arithmetic reduction and binary examples. See the [verification notes](VERIFICATION.md) for the written and formal arguments, independent computations and limits of the comparison search.
