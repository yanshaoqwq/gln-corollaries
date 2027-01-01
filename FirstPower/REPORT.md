# Detecting exceptional classes on powers

**yanshao**  ·  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

> All contributions to these manuscripts and their accompanying original code were made by GPT-6.3 Astra. No human has reviewed the work. yanshao is listed as author in name only.
>
> 声明：均由gpt6.3astra贡献，未经人工审核，作者仅挂名。

[Index](../README.md) · [Original file](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/FirstPower/REPORT.md)

For each prime $p$ there exists an ordinary absolutely simple abelian variety $B$ of dimension 1024 over a finite field of characteristic $p$ such that

- every geometric rational Tate class on $B^k$ is a linear combination of products of divisors for **all** $1\le k<2^{58}$,
- on $B^{2^{58}}$ an exceptional class occurs in codimension $5353251950733595280$, and
- no smaller codimension works on **any** power.

The exponents here come from the integer kernel of a $32$ by $32$ matrix. The [paper](FirstPower.md) also gives dimensions 64 and 256 and a family for every dimension $g=2^a$ with $a\ge24$. It supplies simple complex CM versions for Hodge classes. The construction controls divisor generation. It does not disprove algebraicity of any class.

## Growth

Take $n=2^{\lfloor a/2\rfloor}$. Over all finite fields of a fixed characteristic let $T$ be the latest finite first power among ordinary absolutely simple $g$-folds with Galois Frobenius field. For $a\ge24$,

$$
 n^{n-2}2^{-7n}\le T\le (g/n)^n.
$$

Thus $\log T=n\log n+O(n)$ uniformly in the characteristic. The upper bound uses multiplicities in a transitive Sylow subgroup. Without the Galois condition the order of the logarithm remains $\sqrt g\log g$ and the leading constant is open in this argument.

White already related the Hodge problem to small annihilators. Zarhin established finite detection on the Tate side. Xie studied first codimension on a single ordinary absolutely simple variety in odd prime-power dimension. See [§7](FirstPower.md#7-scope-and-sources) for the comparisons.

The [follow-up](AllDimensions/REPORT.md) supplies the unrestricted leading term, extends the result to odd prime powers and separates the earliest exceptional power from the earliest power attaining the minimum codimension.

## Reproduction

The [checks](VERIFICATION.md) separate the written argument, eight Lean lemmas and exact finite calculations. The code works with signs and integer matrices. The passage to finite fields uses a solvable realization theorem and Honda–Tate theory. No explicit defining equations of the resulting varieties are needed or computed.
