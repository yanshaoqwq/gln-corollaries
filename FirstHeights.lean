import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Local certificates for FirstHeights.md. Hadamard factorization, the infinite
sums, character enumeration and phase counts are outside this file.
-/

noncomputable section
namespace FirstHeights

theorem prime_square (u : ℝ) :
    3/4 - Real.cos u + Real.cos (2*u)/4 = (1-Real.cos u)^2/2 := by
  rw [Real.cos_two_mul]
  ring

def A (t x : ℝ) := 3*t^4 / (x*(x^2+t^2)*(x^2+4*t^2))

theorem partial_fractions (x t : ℝ) (hx : 0 < x) :
    3/(4*x) - x/(x^2+t^2) + x/(4*(x^2+4*t^2)) = A t x := by
  unfold A
  field_simp
  ring

/-- The real numerator divided by x, with X = x^2 and Y = y^2. -/
def B (t X Y : ℝ) :=
  X^2 + (5*t^2-10*Y)*X + 5*Y^2 - 15*t^2*Y + 4*t^4

def D (t x Y : ℝ) := (x^2+Y)*((x^2+Y+t^2)^2-4*t^2*Y)*
    ((x^2+Y+4*t^2)^2-16*t^2*Y)

theorem denominator_pos (x t y : ℝ) (hx : 0 < x) : 0 < D t x (y^2) := by
  have hd : D t x (y^2) = (x^2+y^2)*(x^2+(y-t)^2)*(x^2+(y+t)^2)*
      (x^2+(y-2*t)^2)*(x^2+(y+2*t)^2) := by unfold D; ring
  rw [hd]
  positivity

def P (x y : ℝ) := x/(x^2+y^2)

set_option maxHeartbeats 2000000 in
theorem real_part (x t y : ℝ) (hx : 0 < x) :
    (3/4)*P x y - (P x (y-t)+P x (y+t))/2 +
    (P x (y-2*t)+P x (y+2*t))/8 =
    3*t^4*x*B t (x^2) (y^2) / D t x (y^2) := by
  have hd := denominator_pos x t y hx
  apply (eq_div_iff hd.ne').2
  unfold P
  field_simp
  unfold B D
  ring

theorem below_ten {X Y : ℝ} (hx : 9 ≤ X) (hy : Y ≤ 8) : 0 < B 5 X Y := by
  have h : B 5 X Y = (X-9)^2 + 10*(X-9)*(8-Y) + 63*(X-9) +
      5*(8-Y)^2 + 385*(8-Y) + 306 := by unfold B; ring
  rw [h]
  have := sub_nonneg.mpr hx
  have := sub_nonneg.mpr hy
  positivity

theorem above_ten {X Y : ℝ} (hx : X ≤ 16) (hy : 100 ≤ Y) : 0 < B 5 X Y := by
  have h : B 5 X Y = (16-X)^2 + 10*(16-X)*(Y-100) + 843*(16-X) +
      5*(Y-100)^2 + 465*(Y-100) + 1256 := by unfold B; ring
  rw [h]
  have := sub_nonneg.mpr hx
  have := sub_nonneg.mpr hy
  positivity

theorem below_six {X Y : ℝ} (hx : 4 ≤ X) (hy : Y ≤ 3) : 0 < B 3 X Y := by
  have h : B 3 X Y = (X-4)^2 + 10*(X-4)*(3-Y) + 23*(X-4) +
      5*(3-Y)^2 + 145*(3-Y) + 40 := by unfold B; ring
  rw [h]
  have := sub_nonneg.mpr hx
  have := sub_nonneg.mpr hy
  positivity

/-- Scale all distances by 2, so t becomes 6. Pair the two reflected zeros. -/
def paired (h v : ℝ) :=
  (5+h)*B 6 ((5+h)^2) (144+v)*D 6 (5-h) (144+v) +
  (5-h)*B 6 ((5-h)^2) (144+v)*D 6 (5+h) (144+v)

set_option maxHeartbeats 4000000 in
theorem above_six (h v : ℝ) (hh : 0 ≤ h) (hu : h ≤ 1) (hv : 0 ≤ v) :
    0 < paired h v := by
  have h4 := sub_nonneg.mpr (pow_le_one₀ hh hu : h^4 ≤ 1)
  have h6 := sub_nonneg.mpr (pow_le_one₀ hh hu : h^6 ≤ 1)
  have h14 := sub_nonneg.mpr (pow_le_one₀ hh hu : h^14 ≤ 1)
  have h2 := sub_nonneg.mpr (pow_le_one₀ hh hu : h^2 ≤ 1)
  have cert : paired h v =
      50298628192580 + 2471264328472610*h^2 + 72150386195750*(1-h^4) +
      1342800358870*(1-h^6) + 8891212950*h^8 + 69886310*h^10 + 59550*h^12 +
      50*(1-h^14) +
      v*(350938816829600 + 82654725834500*h^2 + 3091483488150*(1-h^4) +
        35038601000*(1-h^6) + 131501650*h^8 + 790500*h^10 + 550*h^12) +
      v^2*(10324041225290 + 913262592150*h^2 + 48071903100*(1-h^4) +
        311268500*(1-h^6) + 664450*h^8 + 1950*h^10) +
      v^3*(146033791970 + 2268573400*h^2 + 358792300*(1-h^4) +
        1112200*(1-h^6) + 1350*h^8) +
      v^4*(1311312000 + 30384850*(1-h^2) + 1322750*(1-h^4) + 1350*(1-h^6)) +
      v^5*(8057440 + 246300*(1-h^2) + 1950*(1-h^4)) +
      v^6*(30200 + 550*(1-h^2)) + 50*v^7 := by
    unfold paired B D
    ring
  rw [cert]
  positivity

def sixTerms (t x : ℝ) :=
  A t x + A t (x+2) + A t (x+4) + A t (x+6) + A t (x+8) + A t (x+10)

theorem mass_ten :
    3/1000 < sixTerms 5 4 + sixTerms 5 5 - A 5 3 - A 5 4 ∧
    1/10 < sixTerms 5 5 ∧ sixTerms 5 5 < sixTerms 5 4 := by
  norm_num [sixTerms, A]

theorem mass_six :
    1/1000 < 2*sixTerms 3 3 + sixTerms 3 4 - A 3 2 - A 3 3 ∧
    1/16 < sixTerms 3 4 ∧ sixTerms 3 4 < sixTerms 3 3 := by
  norm_num [sixTerms, A]

theorem poisson_pair {x t y : ℝ} (hx : 0 < x) (ht : 0 < t) (hy : 0 ≤ y) :
    P x (y-t) + P x (y+t) ≤ 1/x + 1/(2*t) := by
  unfold P
  apply add_le_add
  · field_simp
    nlinarith [sq_nonneg (y-t)]
  · field_simp
    nlinarith [sq_nonneg (x-t)]

theorem dirichlet_prime {u : ℝ} (hu : 69/100 ≤ u) :
    1 + 4*u + 26*u^2 - 56*u^3 < 0 := by
  have h : 0 ≤ u-69/100 := by linarith
  linarith [sq_nonneg (u-69/100), pow_nonneg h 3]

/-- Numerator of the real part of the test J, with distances scaled by m. -/
def J (m x Y : ℝ) := x*(x^2+Y)^3 + 4*m*(x^2-Y)*(x^2+Y)^2 +
  52*m^2*x*(x^2-3*Y)*(x^2+Y) - 336*m^3*(x^4-6*x^2*Y+Y^2)

theorem J_high (h v : ℝ) (hh : 0 ≤ h) (hu : h ≤ 1) (hv : 0 ≤ v) :
    0 < -J 1 (4-h) (36+v) := by
  have ht (i : ℕ) : 0 ≤ h - h^(i+1) := by
    rw [pow_succ]
    exact sub_nonneg.mpr (mul_le_of_le_one_left hh (pow_le_one₀ hh hu))
  have h2 : 0 ≤ h-h^2 := ht 1
  have h4 : 0 ≤ h-h^4 := ht 3
  have h6 : 0 ≤ h-h^6 := ht 5
  have cert : -J 1 (4-h) (36+v) =
      9216 + 403232*h + 189952*(h-h^2) + 36752*h^3 + 6208*(h-h^4) +
      592*h^5 + 32*(h-h^6) + h^7 +
      v*(30208 + 11280*h + 5376*(h-h^2) + 656*h^3 + 64*(h-h^4) + 3*h^5) +
      v^2*(832 + 32*h + 32*(h-h^2) + 3*h^3) + h*v^3 := by
    unfold J
    ring
  rw [cert]
  positivity

def Jpair (h v : ℝ) := -J 2 (7-h) (1-v)*((7+h)^2+(1-v))^4 -
  J 2 (7+h) (1-v)*((7-h)^2+(1-v))^4

set_option maxHeartbeats 4000000 in
theorem J_low (h v : ℝ) (hh : 0 ≤ h) (hu : h ≤ 1) (hv : 0 ≤ v) (hw : v ≤ 1) :
    0 < Jpair h v := by
  have hp (i j : ℕ) : 0 ≤ 1-h^i*v^j :=
    sub_nonneg.mpr ((mul_le_of_le_one_left (pow_nonneg hv j) (pow_le_one₀ hh hu)).trans
      (pow_le_one₀ hv hw))
  have b0_2 : 0 ≤ 1-v^2 := by simpa using hp 0 2
  have b0_4 : 0 ≤ 1-v^4 := by simpa using hp 0 4
  have b0_5 : 0 ≤ 1-v^5 := by simpa using hp 0 5
  have b0_7 : 0 ≤ 1-v^7 := by simpa using hp 0 7
  have b2_2 : 0 ≤ 1-h^2*v^2 := by simpa using hp 2 2
  have b2_3 : 0 ≤ 1-h^2*v^3 := by simpa using hp 2 3
  have b4_0 : 0 ≤ 1-h^4 := by simpa using hp 4 0
  have b4_1 : 0 ≤ 1-h^4*v := by simpa using hp 4 1
  have b4_3 : 0 ≤ 1-h^4*v^3 := by simpa using hp 4 3
  have b4_4 : 0 ≤ 1-h^4*v^4 := by simpa using hp 4 4
  have b4_5 : 0 ≤ 1-h^4*v^5 := by simpa using hp 4 5
  have b6_1 : 0 ≤ 1-h^6*v := by simpa using hp 6 1
  have b6_2 : 0 ≤ 1-h^6*v^2 := by simpa using hp 6 2
  have b8_0 : 0 ≤ 1-h^8 := by simpa using hp 8 0
  have b8_2 : 0 ≤ 1-h^8*v^2 := by simpa using hp 8 2
  have b10_0 : 0 ≤ 1-h^10 := by simpa using hp 10 0
  have b10_2 : 0 ≤ 1-h^10*v^2 := by simpa using hp 10 2
  have b14_0 : 0 ≤ 1-h^14 := by simpa using hp 14 0
  have cert : Jpair h v =
      4830729862552 + 5125657520000*h^2 + 540729239872*(1-h^4) + 15911781280*h^6 +
      119370576*(1-h^8) + 1133976*(1-h^10) + 13220*h^12 + 2*(1-h^14) + 8322146000000*v +
      2038547379200*h^2*v + 30044606752*(1-h^4*v) + 1742378496*(1-h^6*v) + 26707480*h^8*v +
      23360*h^10*v + 10*h^12*v + 609621880000*(1-v^2) + 16273564192*(1-h^2*v^2) +
      4153032224*h^4*v^2 + 26226896*(1-h^6*v^2) + 212396*(1-h^8*v^2) + 18*(1-h^10*v^2) +
      14503658400*v^3 + 1898675328*(1-h^2*v^3) + 24322800*(1-h^4*v^3) + 351584*h^6*v^3 +
      10*h^8*v^3 + 87123792*(1-v^4) + 26166248*h^2*v^4 + 212276*(1-h^4*v^4) + 10*h^6*v^4 +
      1190056*(1-v^5) + 23264*h^2*v^5 + 18*(1-h^4*v^5) + 13244*v^6 + 10*h^2*v^6 + 2*(1-v^7) := by
    unfold Jpair J
    ring
  rw [cert]
  positivity

/-- The vertical sides of the strip suffice for the upper bound by harmonicity. -/
def margin (Y : ℝ) :=
  9*(9+Y)^4*(16+Y)^4 - 4*(J 1 3 Y*(16+Y)^4 + J 1 4 Y*(9+Y)^4)

theorem J_cap {Y : ℝ} (hy : 0 ≤ Y) : 0 < margin Y := by
  rcases le_total 3 Y with h | h
  · let v := Y - 3
    have hv : 0 ≤ v := sub_nonneg.mpr h
    have cert : margin Y = 9*v^8 + 1120*v^7 + 66806*v^6 + 2091652*v^5 +
        35631049*v^4 + 313045108*v^3 + 48358496*v^2 + 1000000000*(v-2/5)^2 -
        36337024*v + 277999616 := by unfold margin J v; ring
    rw [cert]
    have ht : 0 < 48358496*v^2 + 1000000000*(v-2/5)^2 - 36337024*v + 277999616 := by
      nlinarith [sq_nonneg (v-1/2), sq_nonneg (v-2/5)]
    linarith [pow_nonneg hv 8, pow_nonneg hv 7, pow_nonneg hv 6, pow_nonneg hv 5,
      pow_nonneg hv 4, pow_nonneg hv 3]
  · let v := 3 - Y
    have hv : 0 ≤ v := sub_nonneg.mpr h
    have cert : margin Y = 9*v^8 + (63446+1120*Y)*v^6 + (29356093+2091652*Y)*v^4 +
        (109223172+313045108*Y)*v^2 + 836337024*v + 437999616 := by
      unfold margin J v
      ring
    rw [cert]
    positivity

end FirstHeights

#print axioms FirstHeights.prime_square
#print axioms FirstHeights.partial_fractions
#print axioms FirstHeights.denominator_pos
#print axioms FirstHeights.real_part
#print axioms FirstHeights.below_ten
#print axioms FirstHeights.above_ten
#print axioms FirstHeights.below_six
#print axioms FirstHeights.above_six
#print axioms FirstHeights.mass_ten
#print axioms FirstHeights.mass_six
#print axioms FirstHeights.poisson_pair
#print axioms FirstHeights.dirichlet_prime
#print axioms FirstHeights.J_high
#print axioms FirstHeights.J_low
#print axioms FirstHeights.J_cap
