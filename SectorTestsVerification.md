# Verification of the sector tests

[SectorTests.md](SectorTests.md) contains two written arguments.
The first gives matching bounds for two infima over entire functions.
The second applies the constructed functions to Dedekind zeta
functions. It uses the classical explicit formula and no Riemann
hypothesis, reciprocity theorem or new conjectural input.

## Points checked in the proof

* The lower bound uses a **single** finite Fourier difference of
  order $2m$. Only the sign on the real line is needed for (6). The two shifted
  sectors in (7) use the sign in the strip $|\Im w|\le R/2$.
  The map to the half-disk starts at $1$. Moving the sides to $2$
  keeps them a fixed distance from the original sides. This lets
  the interior growth estimate use exactly the power $p$.
* In the sector argument the two rotated rays are displaced in
  opposite directions. The lower order term in $H_0$ controls the
  possible negative displacement error of order $v^{q-1}$ even at
  $q\phi=\pi/2$. Only the vertical pieces cancel for the analytic
  even summand. The factor on the remaining vertical integral is
  $\cos(\pi A/2)$, including the differentials.
* Near $q=2m+1$ neither that factor nor the cosine of the first angular
  term has a fixed margin. The sign of the second term in (19)
  controls the remainder uniformly near the boundary. The small
  frequency correction is harmless at prime powers by (13)–(14).
  For $m=1$ its possible cost near frequency zero is included in
  the archimedean estimate.
* The lower bound for the pole value uses the frequency sign on
  a full half-line. The disk estimate is proved at both radii
  $R$ and $R/2$. For fixed $f,R,z$, Gaussian convolution converges
  at $z$ by moving only a compact part of a contour. We do not
  assume inversion at complex arguments for arbitrary $L^1$ data.
* Dilation changes the frequency parameter as well as the argument.
  For the test $h(v)=f(Rv)$, the transform in (23) contributes
  $R^{-1}\widehat f((\log m)/R)$. Both poles have order one and
  $h(i/2)=h(-i/2)$. The digamma interchange uses an absolute
  logarithmic moment. A finite second absolute moment of the
  constructed test would be too strong when $m=1$ and $A<3$.
* Complex points are counted with multiplicity and a positive
  ordinate. Formula (21) does not separate them. The two bounds in Theorem 1
  restrict classes of tests. Neither gives a lower bound on
  the height of a zero.

## Lean replay

[SectorTests.lean](SectorTests.lean) uses Lean 4.34.1 and
[Mathlib at d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).
Set `MATHLIB_ROOT` to this compiled checkout and run from the repository root.

~~~powershell
& .\FirstPower\verify.ps1 -File (Resolve-Path .\SectorTests.lean).Path
~~~

The printed axiom lists for all 19 theorems in `SectorTests`
contain only `propext`, `Classical.choice` and `Quot.sound`.

| Lemmas | What is proved |
|---|---|
| `moment_weight` | Two scalar bounds for $1-\cos x$ on $[0,1]$. |
| `difference_symbol` | The polynomial identity in $e^{iz}$ giving the $2m$-th difference for any natural $m$. |
| `pole_integrand`, `pole_sum` | The complex cosine majorization and the resulting bound for a finite positive sum on the high-frequency side. |
| `disk_injective`, `disk_numerator`, `cayley_gap`, `cayley_ratio` | Injectivity after clearing denominators, the real numerator for the normalized map, and algebraic steps in the half-plane estimate. |
| `rotation`, `vertical_taylor`, `prime_sign` | The exponential pair, the product with a remainder in (18), and the scalar absorption in (14). |
| `critical_factor`, `first_angle`, `inner_angle`, `outer_angle`, `critical_sector` | At $q=3$, for $0\le\delta\le1/4$, a bound of $-\delta^2/3$ after normalizing (19) by $\Gamma(A)|w|^{-A}$ and multiplying by the cosine in (18). The hypotheses on the relative term $t=A(A+1)/(Y|w|^2)$ are $0\le t\le1/16$ and a signed normalized error at least $-t/8$. |
| `chord`, `moving_angle` | The estimate for $d\ge3$, $|q-d|\le1/16$, $A\ge d-1/4$, $2(q-A)\ge\delta$ and $0\le\delta\le1/4$. With $k=1/(2(d+1))$ the real part of the two terms with normalized error is at least $k\delta$ for $0\le t\le k/2$ and error at least $-kt$. |
| `weighted_count` | The scalar rearrangement after absorbing the pole cost and pairing conjugates. |

The standalone Lean file does not formalize the analytic estimates,
the explicit formula or the full theorems. The default Lake targets
cover other modules.

## Numerical checks

[SectorTestsChecks.py](SectorTestsChecks.py) runs without data files.
The environment used CPython 3.12.10, python-flint 0.9.0 and FLINT
3.6.0. Use either of the following invocations after installation.

~~~sh
python -m pip install python-flint==0.9.0
python SectorTestsChecks.py
python -O SectorTestsChecks.py
~~~

All comparisons use Arb or Acb at 224 bits with explicit exceptions.
Both modes gave the same results. The initial tests have $m=1$ and use $r=q-1/2$, $b=\epsilon=2^{-10}$, $a=1/64$ and
$(q,\log S)=(2,4),(3,4),(4,4),(3,16),(3,2^{64})$.
Here the choices of $Y$ are $\log S,\log\log S,1$ for $q=2,3,4$
respectively. The values at $\log S=4$ use the middle row of (11)
at $q=3$ and the outer rows at $q=2,4$, extending these formulas
to a smaller parameter than in the proof.
These are finite tests of the construction. The asymptotic proof
does not require that all properties hold for these particular
values of the constants at finite $S$.

* For the first three pairs, 12 comparisons evaluated the original
  cosine integral up to $2Y$ and separately the two displaced
  paths including straight segments back to $2Y$. The difference
  contained zero with modulus below $2^{-88}$. The change of
  variables at the origin clears the fractional power there.
* There were 1,205 prime frequency sign samples and 10 integrations
  of the archimedean difference on $1\le t\le2$. Each subintegral
  after multiplication by $S^2$ exceeded $10b$. The tests do not
  numerically sum any field's primes or zeros.
* A separate check of (18) used $|w|=B=2^{24}$ and arguments
  $0,\phi/2,\phi$. It integrated the vertical term in the variable
  $v=Bt$ from $2^{-160}$ to $512$, with the factor $B^A$ removed
  from the scaling of the integral, i.e. computing the truncated
  $B^A I_A(w)$. The real part after multiplication by
  $s_0\epsilon\sigma\cos(\pi A/2)$ was below $-2^{-160}$ in all
  15 examples. Before multiplication, the distance to the two
  terms in (19) scaled by $B^A\Gamma(A)$ was below $10^6/(Y^2B^4)$.
  At $q=3$, $\log S=2^{64}$ and angle $\phi$, the real part left
  after subtracting the first term exceeded 50 times the real part
  of the first term.

### Higher orders and the pole

* The additional 32 tests take $m=1,2,3,5$, $\log S=128$,
  $Y=L_m(S)$, and $q-(2m+1)$ in
  $\{-1,-1/64,-1/256,0,1/256,1/64,1,3\}$. They evaluate the
  symbol at $z=(m+i)/7$ and the Fourier difference directly
  from the values of $G$. After multiplication by
  $2^m S^{2m}/(2m)!$ the difference lies within $0.02$ of one.
  The same 32 cases check a point on each of the two upper
  displaced rays ($j=1,2$) and the scaled vertical integral
  at angle $\phi$, with $B=2^{20}$, truncated to
  $2^{-128}\le v\le768$. After division by $\Gamma(A)$
  the truncated value has positive real part and the complex
  error against the two terms is below $10^8/(Y^2 B^4)$.
  These 32 checks only test the indicated finite intervals.
* Three further tests use $m=1,2,3$, $q=2m+1$, $\log S=4$,
  $Y=\log 4$ and $A=2m+3/4$. They check the same difference
  bound and compare $(-1)^m g(iS/2)$ directly with $|g(z)|$
  at $z=0,1+iS/2,3+iS/4,-2+i$. The 12 margins exceed one
  for the integrals cut off at $128$. For $u\ge128$ the
  absolute integrands before division by $\pi$ are bounded
  by $12u^8\exp(-u^2/(2Y)+28u)\le12u^8\exp(-u^2/8)$.
  Indeed $H_0(v)\ge v^2$ on the real line here, $Y<1.4$
  and $S/2<28$. The tail integral is below $2^{-220}$
  by absorbing the polynomial in $\exp(u^2/16)$.
  These comparisons use the original Fourier integral,
  independently of the displaced paths or the Gaussian
  argument for general tests.

### Tail bounds for the first 15 sector checks

Here $1\le Y<45$ and $3/2\le A\le7/2$. In absolute value the
scaled vertical integrand is at most

$$
 v^{A-1}(1+5v^2)\exp(-0.7v),\qquad 0\le v\le aYB.
$$

Indeed $-H_0(ix)\le4x^2$ for $0\le x\le1/64$ by the mean
value theorem, and $\cos\phi\ge1/\sqrt2$.
The parts below $2^{-160}$ and above $512$ together cost
less than $2^{-220}$ by integrating $2v^{1/2}$ at zero and
$6v^5e^{-0.7v}$ at infinity.

For the displaced rays, 24,576 interval evaluations cover
$0\le v\le64$ for $j=1,2$ and $q=2,3,4$. They give
$\Re H_0((ia+v e^{i\phi})/j)>-5000$. For $v\ge64$ put
$x=v/j\ge32$. In each power $k=q,r$ factor out
$x^k e^{ik\phi}$, leaving $(1+D)^{k/2}$ with
$|D|\le 2a/x+1/x^2\le1/(16x)$. The change from one is at
most $3|D|$ by integration along the segment. As
$\cos(r\phi)\ge\sin(\pi/16)>0.19$, the real part of $H_0$
is at least

$$
 0.19 x^r-\tfrac38 x^{q-1}-2\ \ge\ 0.07 x^r.
$$

The lower ray follows by conjugating the envelope. Both rays carry
the factor $e^{-aY\Re w}$, with $a\Re w>180000$. To bound the
remaining polynomial and differential one may use
$10^{16}(1+v^5)$ on both rays together, from $|u|\le45(1+v)$
and (12). Thus after multiplying by $B^A$ their total cost is
at most

$$
 2^{84}10^{16} e^{-170000Y}
 \left(\int_0^{64}(1+v^5)\,dv+
 \int_{64}^\infty (1+v^5)e^{-0.035v}\,dv\right)<2^{-220}.
$$

This justifies the sign comparison for the full integral in those
samples. The tail estimates here are written inequalities. They are
separate from the finite ball arithmetic.



## Literature checked

The comparisons in [§6](SectorTests.md#6-comparisons-and-limitations)
use Odlyzko's survey (Open Problem 6.2), Trudgian and Zuniga-Alterman
(version 2, Theorem 1.2), Zhao (version 2, Example 3), and Hayman's
review of Hall–Hayman. For the last item we used the review's formula
for the region. The explicit formula was checked against the complex
zero arguments, strip hypothesis and normalization in Carneiro and
Finder (version 1, Lemma 5).

On the analysis side we compared the optimization problems in
Gorbachev, Ivanov and Tikhonov (version 1), Carneiro, Ismoilov and
Ramos (version 1), and Gonçalves, Oliveira e Silva and Ramos. We also
checked the scope of [Xu's regularity result](https://arxiv.org/abs/2612.29909v1)
on the sharp constants for real Fourier sign uncertainty.
The complex sign on a sector, the mesh of the difference and the
normalization by growth or pole value are essential to the comparison.

Searches included arXiv, zbMATH, OpenAlex, Crossref, Hexagon,
MathOverflow and GitHub repository descriptions and READMEs.
Search terms included “low zeros”, “bounded root discriminant”,
“butterfly”, “sign uncertainty”, “eventually negative”, “entire
functions”, “sector” and “moment conditions” or related phrases.
Several combinations returned no records, irrelevant results or
incomplete responses. The comparisons concern the sources inspected
and do not establish priority.
