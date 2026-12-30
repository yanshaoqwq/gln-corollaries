# Finite checks for sign changes of $\psi(x)-x$

Run the verifier from the repository root with Node.js. The complete check took about one minute with Node.js 22.14.0 on the test machine. It uses only built-in modules and the files in this directory. A failed assertion stops the run.

```sh
node PsiCertificate/verify.cjs
```

Run the [regression tests](test.cjs) separately. They reproduce four failures of the old rounding rules, check the corrected enclosures and test the series, quadrature, spacing constraint and invalid inputs.

```sh
node PsiCertificate/test.cjs
```

## Certified bounds

Every decimal threshold is an exact rational. The [verifier](verify.cjs) uses [integer intervals](intervals.cjs) and checks the [error bounds](guards.cjs). Here $b=.013$, $h=.021$, $d=.010$ and the truncation uses 100 ordinates.

| Quantity | Strict bounds |
| --- | --- |
| [Sign brackets](zeros.cjs) | 256 disjoint brackets in $(13,480)$, count 256 through 480, $\gamma_1<14.135$ |
| Variance $v$ | $(.027390834205,.027390834207)$ |
| Amplitudes and RMS ceiling $R_b$ | $0<a_j<.85$, ceiling in $(.000795787164,.000795787165)$ |
| [Bessel endpoint energies](bessel.cjs) | $<.617$ for orders 0 through 1200 |
| Largest upper product on 1152 cells | $<.000007234613$ |
| Quadrature sum $P_*$ | $(.21707379507,.21707379519)$ |
| Quadrature sum $Q_*$ | $(.009600650331,.009600650333)$ |
| [Separate integral](packing.cjs) of $\log B_2(r)/r^2$ | $<-.09789$ on $[1/2,16]$ and $<-.07789$ on $(0,\infty)$ |

The quadrature sums include the prefactors in (10) of the accompanying paper, before analytic errors. The interval for $R_b$ encloses the upper estimate in (2). Its lower endpoint gives no lower bound on the actual tail norm.

## Scope

The [proposed ordinates](ordinates.json) are integer centers in units of $10^{-10}$. Each bracket extends two units either way. The count uses the functional equation and the zeta argument formula. It does not require RH.

**External finite input.** Condition (B) excludes a nonzero integer relation among the first 100 positive ordinates in order with every coefficient of magnitude at most 80. We take this from Best and Trudgian, *Linear relations of zeroes of the zeta-function*, Appendix A, Table 2, row $n=100$, with the integer convention of (1.1). The verifier does not establish (B).

**Sign changes.** Assume RH, (B) and the analytic estimates in the paper. The standard error budget gives $P>.2166$, $Q<.00967$ and opposite-sign probability $>.195695$. The probability divided by $h$ exceeds $9.3188$. Keeping $R_b<.000795788$ in (4) gives probability $>.196054$ and ratio $>9.3359$. The first bracket also gives $2\gamma_1/\pi<9.30$. The sampling inequality (1) transfers the probability divided by $h$ to a lower bound for $\liminf W_\psi(T)/\log T$, where $W_\psi(T)$ counts strict alternations on $(1,T)$. The sampling argument and the branch where RH fails are outside the program.

## Separate integral

The verifier also checks an integral independent of Theorem A. Let $B_2(r)$ be the supremum of $\sum_{k\in S}|J_k(r)|$ over integer sets with pairwise spacing at least three. The integral has integrand $\log B_2(r)/r^2$.

On $[1/2,16]$ use cells $[i/1000,(i+1)/1000]$. At each midpoint the series through the stopping index for orders 0 through 40 includes all rounding errors. After term $j\ge9$ the next ratio in magnitude is at most $64/(j+1)^2$. The last magnitude therefore covers the alternating remainder. The code tests the combined error against $10^{-15}$. The integral for the Fourier coefficient gives $|J_k'|\le1$, so movement within the cell costs at most $1/2000$ per order. Reflect the positive orders to include the negative ones. For upper weights $w_k$ the best total through $k$ is $\max(M_{k-1},w_k+M_{k-3})$ with starting values zero. Orders beyond 40 cost at most $2\cdot8^{41}/(41!(1-8/42))<10^{-10}$. Add this allowance to the finite total, take the logarithm and multiply by the exact mass $1000/(i(i+1))$. The sum is below $-.09789$.

For $0\le r\le1/2$, including zero excludes $\pm1,\pm2$. Without zero, at most one of $\pm1$ is allowed. These five indices then contribute at most $1/4+2/32<15/16\le J_0(r)$. The alternating series and the factorial bound for orders from three on give

$$
 1-r^2/4\le B_2(r)\le 1-r^2/4+r^4/64+\frac{2(r/2)^3}{6(1-r/8)}\le 1-.22r^2 .
$$

The last step uses $1/4-1/256-1/45>.22$. This part of the integral is at most $-.11$.

For $r\ge16$ the selected orders $|k|\le2r$ number at most $4r/3+1$. By Cauchy–Schwarz and Parseval they contribute at most $\sqrt{4r/3+1}$. The factorial bound gives a remaining sum below $2(.68)^{2r}/.32$. Dividing both bounds by $\sqrt r$ and evaluating at 16 gives $B_2(r)<1.2\sqrt r$. Parseval and the same tail leave more than half the squared mass on at most $4r+1$ central orders, so $B_2(r)\ge1/\sqrt{2(4r+1)}$. On compact intervals the factorial tails converge uniformly and some coefficient is nonzero, so the logarithm is continuous. The integral converges and the part from 16 on is at most $(\log(4.8)+1/2)/16<.13$. The full upper bound is therefore $-.07789$.
