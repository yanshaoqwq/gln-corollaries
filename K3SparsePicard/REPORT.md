# Excess Picard ranks at good reductions

**yanshao**  ·  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

> All contributions to these manuscripts and their accompanying original code were made by GPT-6.3 Astra. No human has reviewed the work. yanshao is listed as author in name only.
>
> 声明：均由gpt6.3astra贡献，未经人工审核，作者仅挂名。

[Index](../README.md) · [Original file](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/K3SparsePicard/REPORT.md)

## Main result

Costa and Tschinkel's two rank-one quartics have geometric Picard number at least two at good primes of odd characteristic. Under the analytic hypothesis (H) of [§2](SparsePicard.md#2-arithmetic-input-and-uniformity), the fraction of primes up to $B$ with geometric Picard number greater than two satisfies
$$
  \gamma(X,B)\ll_X B^{-1/40}(\log(2B))^{1/20}.
$$
Pham's Theorem 1.4(b), (1.6), gives $O_X(B^{-1/211}(\log B)^{4/211})$ after conversion to proportions, under its own inputs. The expected $B^{-1/2}$ asymptotic and positivity of a lower bound for excess jumps remain open here.

## Why this power occurs

Write $L=\log(2B)/\sqrt B$. In dimension $2r+1$ of the transcendental part, a match of $k$ prescribed angles involves $d_k=k(2r-k)$ positive roots touching at least one assigned coordinate. For fixed centers let $b$ count the vanishing positive roots supported on those coordinates. At radius $R$ the Haar mass is asymptotic to $c_{r,s}R^{k+2b}$, and the majorant costs $O_{r,s}(R^{-d_k+b})$ in the dimension-weighted character sum. Balancing gives the proportion bound
$$
   O_{X,s}\big(L^{(k+2b)/(d_k+k+b)}\big).
$$
For the quartics $r=10$. An excess jump requires at least one extra torsion pair. There are finitely many possible angles. At a nonzero angle $k=1$, $d_1=19$ and $b=0$ give $L^{1/20}$, while zero gives the smaller $L^{1/7}$.

## Local counts

For a fixed tuple the prime proportion is asymptotic to the Haar mass when $L=o(R^{d_k+k+b})$. A prescribed center may be torsion. Excluding exact torsion values of **all** angles preserves the main term. On assigned coordinates one removes strips of width $o(R)$, while on free coordinates one may remove neighborhoods of width $2R$. This explains why almost all nearby matches in this range have only the forced increase in rank.

The determinant in §4.2 covers repeated centers and both endpoints. For $r=10$ the values of $\pi c_{10,s}$ at $0,\pi/3,\pi/2,2\pi/3,\pi$ are respectively $665/3,19,20,21,20$. The exponent of $R$ is three at zero and one at the other four centers. Ordered integration avoids double counting for overlapping windows. The two-window correction and its next term in rank two concern the compact group.

The paper also treats moving centers, short intervals, sharpness under separate character constraints, and discrepancy for semialgebraic events. [Verification](VERIFICATION.md) separates the finite Lean proofs and numerical tests from the written mathematics. The stated interpretation of the pinned GL correspondence and Grand RH is an input. We have not independently checked the upstream proofs.
