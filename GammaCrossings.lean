import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Algebraic steps for GammaCrossings.md. In particular each of the four
Wronskians on an open half-line is proved positive for every real tilt.
Analytic continuation, the integral representations and variation
diminution are in the written proof.
-/

noncomputable section
namespace GammaCrossings

section Comparison

/-- The contribution of one variance weight to the transform identity,
with both sides multiplied by (1 - a z)^2. -/
theorem transform (a b e z : ℝ) :
    (1-b*z) * ((1-e)*(1-a*z)+e) - (1-a*z)^2 =
      -z * ((b-a-b*e)*(1-a*z)+e*(b-a)) := by ring

theorem positive_measure {a b e : ℝ} (hb : 0 < b)
    (he : 0 ≤ e) (he' : e < 1/2) (ha : a^2 ≤ b^2*(1-2*e)) :
    0 ≤ b-a-b*e ∧ 0 ≤ e*(b-a) := by
  have h₁ : 0 < b*(1-e) := mul_pos hb (by linarith)
  have h₂ : a ≤ b*(1-e) := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < a+b*(1-e) by linarith),
      sq_nonneg (b*e)]
  constructor
  · linarith
  · exact mul_nonneg he (by nlinarith [mul_nonneg hb.le he])

theorem mass (a b e : ℝ) :
    b-a-b*e + e*(b-a) = b-(1+e)*a := by ring

theorem endpoint_gap (d d₀ l : ℝ) :
    (d+l)^2 - d₀*(d+2*l) = (d-d₀)*(d+2*l) + l^2 := by ring

end Comparison

section Translation

theorem curvature_identity (u v w : ℝ) :
    2*u^3 - (6*u*w - (-2*v)^2) =
      2*(v^2*(v-1) + 3*v*(v-1)*(u-v) + 3*v*(u-v)^2 + (u-v)^3 + 3*u*(v-w)) := by
  ring

theorem curvature {u v w : ℝ} (hv : 1 ≤ v) (hu : v ≤ u) (hw : w ≤ v) :
    0 ≤ 2*u^3 - (6*u*w - (-2*v)^2) := by
  rw [curvature_identity]
  have : 0 < v := by linarith
  have : 0 < u := by linarith
  have := sub_nonneg.mpr hv
  have := sub_nonneg.mpr hu
  have := sub_nonneg.mpr hw
  positivity

theorem strict_curvature {u v w : ℝ} (hv : 1 < v) (hu : v ≤ u) (hw : w ≤ v) :
    0 < 2*u^3 - (6*u*w - (-2*v)^2) := by
  rw [curvature_identity]
  have : 0 < v := by linarith
  have : 0 < u := by linarith
  have := sub_pos.mpr hv
  have := sub_nonneg.mpr hu
  have := sub_nonneg.mpr hw
  positivity

/-- The determinant with rows 1, L, R is the numerator of a
difference of adjacent secant slopes. -/
theorem secant (a b c r s t : ℝ) :
    b*t-c*s-(a*t-c*r)+(a*s-b*r) =
      (b-a)*(t-s)-(c-b)*(s-r) := by ring

/-- Quotient differentiation in the three-translate argument. -/
theorem quotient_determinant (a b c d e f g h i : ℝ) :
    (a*e-b*d)*(a*(a*i-c*g)-2*d*(a*f-c*d)) -
      (a*f-c*d)*(a*(a*h-b*g)-2*d*(a*e-b*d)) =
      a^2*(a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)) := by ring

end Translation

section OneSide

def p (x : ℝ) := x^2-4*x+2
def alpha (x j : ℝ) :=
  x^2*(j+1)*(j+2)-4*x*(j+1)*(j+4)+2*(j+3)*(j+4)
def beta (x j : ℝ) := 2*x*(j+1)*(j+4)-4*(j+3)*(j+4)

/-- The boundary term is present only for the constant coefficient. -/
theorem constant_term (x : ℝ) :
    0 < p x * (x*beta x 0 + 48) - x*(2*x-4)*alpha x 0 := by
  have h : p x * (x*beta x 0 + 48) - x*(2*x-4)*alpha x 0 =
      4*((x^2-5*x+4)^2 + 3*(x-4/3)^2 + 8/3) := by
    unfold p alpha beta
    ring
  rw [h]
  positivity

theorem higher_term {x j : ℝ} (hx : 0 < x) (hj : 1 ≤ j) :
    0 < p x * beta x j - (2*x-4)*alpha x j := by
  have h : p x * beta x j - (2*x-4)*alpha x j =
      4*x*((j-1)*((x-2)^2+2) + 2*(x-7/2)^2 + 11/2) := by
    unfold p alpha beta
    ring
  rw [h]
  have := sub_nonneg.mpr hj
  positivity

end OneSide

section Opposite

/-- (D-q)^2 applied to a polynomial, given its first three entries. -/
def shift (q u v w : ℝ) := w - 2*q*v + q^2*u

def wr (q u v w z r s t y : ℝ) :=
  shift q u v w * shift q s t y - shift q v w z * shift q r s t

def quartic (A B C D E q : ℝ) := A*q^4+B*q^3+C*q^2+D*q+E
def minor (A B C h : ℝ) := 4*A*(C-2*h) - B^2
def gram (A B C D E h : ℝ) :=
  E*minor A B C h - A*D^2 + 2*B*D*h - 4*h^2*(C-2*h)

/-- A sum of two squares and a positive determinant term. -/
theorem quartic_pos (A B C D E h q : ℝ) (ha : 0 < A)
    (hm : 0 < minor A B C h) (hg : 0 < gram A B C D E h) :
    0 < quartic A B C D E q := by
  have e : 4*A*minor A B C h * quartic A B C D E q =
      minor A B C h*(2*A*q^2+B*q+2*h)^2 +
      (minor A B C h*q + 2*(A*D-B*h))^2 + 4*A*gram A B C D E h := by
    unfold gram minor quartic
    ring
  have hz : 0 < 4*A*minor A B C h * quartic A B C D E q := by
    rw [e]
    positivity
  exact pos_of_mul_pos_right hz (by positivity)

set_option maxHeartbeats 2400000 in
/-- 1 added on the negative side, 1 on the positive side. -/
theorem opposite_11 (q : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < wr q (x^2+8*x+20) (2*x+8) 2 0
      (x^3+9*x^2+36*x+60) (3*x^2+18*x+36) (6*x+18) 6 := by
  have e : wr q (x^2+8*x+20) (2*x+8) 2 0
      (x^3+9*x^2+36*x+60) (3*x^2+18*x+36) (6*x+18) 6 =
      1 * quartic (x^4+16*x^3+96*x^2+240*x+240)
        (-8*x^3-96*x^2-384*x-480) (24*x^2+192*x+336)
        (-24*x-96) 12 q := by
    unfold wr shift quartic
    ring
  rw [e]
  apply mul_pos (by norm_num)
  apply quartic_pos _ _ _ _ _ (3*x^2+24*x+40)
  · positivity
  · unfold minor
    ring_nf
    positivity
  · unfold gram minor
    ring_nf
    positivity

set_option maxHeartbeats 2400000 in
/-- 1 added on the negative side, 2 on the positive side. -/
theorem opposite_12 (q : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < wr q (x^2+8*x+20) (2*x+8) 2 0
      (x^4+12*x^3+72*x^2+240*x+360) (4*x^3+36*x^2+144*x+240) (12*x^2+72*x+144) (24*x+72) := by
  have e : wr q (x^2+8*x+20) (2*x+8) 2 0
      (x^4+12*x^3+72*x^2+240*x+360) (4*x^3+36*x^2+144*x+240) (12*x^2+72*x+144) (24*x+72) =
      2 * quartic (x^5+18*x^4+136*x^3+528*x^2+1080*x+960)
        (-10*x^4-144*x^3-816*x^2-2112*x-2160) (36*x^3+384*x^2+1392*x+1728)
        (-48*x^2-336*x-576) (24*x+72) q := by
    unfold wr shift quartic
    ring
  rw [e]
  apply mul_pos (by norm_num)
  apply quartic_pos _ _ _ _ _ (4*x^3+48*x^2+192*x+240)
  · positivity
  · unfold minor
    ring_nf
    positivity
  · unfold gram minor
    ring_nf
    positivity

set_option maxHeartbeats 2400000 in
/-- 2 added on the negative side, 1 on the positive side. -/
theorem opposite_21 (q : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < wr q (x^2+10*x+30) (2*x+10) 2 0
      (x^3+9*x^2+36*x+60) (3*x^2+18*x+36) (6*x+18) 6 := by
  have e : wr q (x^2+10*x+30) (2*x+10) 2 0
      (x^3+9*x^2+36*x+60) (3*x^2+18*x+36) (6*x+18) 6 =
      1 * quartic (x^4+20*x^3+144*x^2+420*x+480)
        (-8*x^3-120*x^2-576*x-840) (24*x^2+240*x+504)
        (-24*x-120) 12 q := by
    unfold wr shift quartic
    ring
  rw [e]
  apply mul_pos (by norm_num)
  apply quartic_pos _ _ _ _ _ (3*x^2+30*x+60)
  · positivity
  · unfold minor
    ring_nf
    positivity
  · unfold gram minor
    ring_nf
    positivity

set_option maxHeartbeats 2400000 in
/-- 2 added on the negative side, 2 on the positive side. -/
theorem opposite_22 (q : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < wr q (x^2+10*x+30) (2*x+10) 2 0
      (x^4+12*x^3+72*x^2+240*x+360) (4*x^3+36*x^2+144*x+240) (12*x^2+72*x+144) (24*x+72) := by
  have e : wr q (x^2+10*x+30) (2*x+10) 2 0
      (x^4+12*x^3+72*x^2+240*x+360) (4*x^3+36*x^2+144*x+240) (12*x^2+72*x+144) (24*x+72) =
      2 * quartic (x^5+21*x^4+180*x^3+780*x^2+1800*x+1800)
        (-10*x^4-168*x^3-1080*x^2-3120*x-3600) (36*x^3+444*x^2+1800*x+2520)
        (-48*x^2-384*x-720) (24*x+72) q := by
    unfold wr shift quartic
    ring
  rw [e]
  apply mul_pos (by norm_num)
  apply quartic_pos _ _ _ _ _ (4*x^3+48*x^2+240*x+360)
  · positivity
  · unfold minor
    ring_nf
    positivity
  · unfold gram minor
    ring_nf
    positivity

end Opposite

section Mixtures

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Two-point inequalities transfer a nonpositive weighted sum at one
point to a strictly negative sum at a second point. -/
theorem transfer_sum (w f g : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hf : ∑ i, w i * f i ≤ 0)
    (hg : ∀ i, f i ≤ 0 → g i < 0)
    (hp : ∀ i j, f i < 0 → 0 < f j → f j*g i < f i*g j) :
    ∑ i, w i*g i < 0 := by
  classical
  obtain ⟨k,hk⟩ : ∃ k, f k ≤ 0 := by
    by_contra! ht
    exact not_lt.mpr hf (Finset.sum_pos (fun i _ => mul_pos (hw i) (ht i))
      Finset.univ_nonempty)
  by_cases hall : ∀ i, g i < 0
  · exact Finset.sum_neg (fun i _ => mul_neg_of_pos_of_neg (hw i) (hall i))
      Finset.univ_nonempty
  push Not at hall
  obtain ⟨l,hl⟩ := hall
  have fl : 0 < f l := by
    by_contra! h
    exact (hg l h).not_ge hl
  let s := Finset.univ.filter fun i => 0 < f i
  have sl : l ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ l, fl⟩
  obtain ⟨j,hj,hm⟩ := Finset.exists_max_image s (fun i => g i / f i) ⟨l,sl⟩
  have fj : 0 < f j := (Finset.mem_filter.mp hj).2
  have hn : 0 ≤ g j / f j := le_trans (div_nonneg hl fl.le) (hm l sl)
  have step : ∀ i, f i ≤ 0 → g i < f i*(g j/f j) := by
    intro i hi
    rcases hi.eq_or_lt with he | hneg
    · rw [he, zero_mul]
      exact hg i hi
    rw [← mul_div_assoc, lt_div_iff₀ fj, mul_comm (g i)]
    exact hp i j hneg fj
  have hsum : ∑ i, w i*g i < (∑ i, w i*f i)*(g j/f j) := by
    rw [Finset.sum_mul]
    apply Finset.sum_lt_sum
    · intro i _
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (hw i).le
      rcases le_or_gt (f i) 0 with h | h
      · exact (step i h).le
      have hi := hm i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      simpa only [mul_comm] using (div_le_iff₀ h).mp hi
    · exact ⟨k, Finset.mem_univ _, by
        rw [mul_assoc]
        exact mul_lt_mul_of_pos_left (step k hk) (hw k)⟩
  exact hsum.trans_le (mul_nonpos_of_nonpos_of_nonneg hf hn)

/-- The closed nonpositive interval has strictly negative interior. -/
def band (g : ℝ → ℝ) : Prop :=
  ∀ x y z : ℝ, x < y → y < z → g x ≤ 0 → g z ≤ 0 → g y < 0

theorem band_between {g : ℝ → ℝ} (h : band g) {x y z : ℝ}
    (hord : (x < y ∧ y < z) ∨ (z < y ∧ y < x))
    (hx : g x ≤ 0) (hz : g z ≤ 0) : g y < 0 := by
  rcases hord with h₁ | h₂
  · exact h x y z h₁.1 h₁.2 hx hz
  · exact h z y x h₂.1 h₂.2 hz hx

theorem towards_anchor (w : ι → ℝ) (g : ι → ℝ → ℝ) (hw : ∀ i, 0 < w i)
    (hg : ∀ i, band (g i))
    (hp : ∀ i j (a b : ℝ), 0 < a → 0 < b → band (fun t => a*g i t+b*g j t))
    {x y c : ℝ} (hc : ∀ i, g i c ≤ 0)
    (hord : (x < y ∧ y < c) ∨ (c < y ∧ y < x)) (hx : ∑ i, w i*g i x ≤ 0) :
    ∑ i, w i*g i y < 0 := by
  apply transfer_sum w (fun i => g i x) (fun i => g i y) hw hx
  · exact fun i hi => band_between (hg i) hord hi (hc i)
  intro i j hi hj
  have hp' := hp i j (g j x) (-g i x) hj (neg_pos.mpr hi)
  have hzero : g j x*g i x + -g i x*g j x ≤ 0 := by
    rw [neg_mul, mul_comm (g i x)]
    linarith
  have hc' := add_nonpos (mul_nonpos_of_nonneg_of_nonpos hj.le (hc i))
    (mul_nonpos_of_nonneg_of_nonpos (neg_pos.mpr hi).le (hc j))
  have he := band_between hp' hord hzero hc'
  linarith

/-- The pair-to-mixture implication for any finite family with a
common strictly negative point. -/
theorem finite_mixture (w : ι → ℝ) (g : ι → ℝ → ℝ) (hw : ∀ i, 0 < w i)
    (hg : ∀ i, band (g i))
    (hp : ∀ i j (a b : ℝ), 0 < a → 0 < b → band (fun t => a*g i t+b*g j t))
    {c : ℝ} (hc : ∀ i, g i c < 0) : band (fun t => ∑ i, w i*g i t) := by
  intro x y z hxy hyz hx hz
  rcases lt_trichotomy y c with h | h | h
  · exact towards_anchor w g hw hg hp (fun i => (hc i).le) (.inl ⟨hxy,h⟩) hx
  · subst y
    exact Finset.sum_neg (fun i _ => mul_neg_of_pos_of_neg (hw i) (hc i))
      Finset.univ_nonempty
  · exact towards_anchor w g hw hg hp (fun i => (hc i).le) (.inr ⟨h,hyz⟩) hz

end Mixtures

#print axioms transform
#print axioms positive_measure
#print axioms mass
#print axioms endpoint_gap
#print axioms curvature_identity
#print axioms curvature
#print axioms strict_curvature
#print axioms secant
#print axioms quotient_determinant
#print axioms constant_term
#print axioms higher_term
#print axioms quartic_pos
#print axioms opposite_11
#print axioms opposite_12
#print axioms opposite_21
#print axioms opposite_22
#print axioms transfer_sum
#print axioms band_between
#print axioms towards_anchor
#print axioms finite_mixture

end GammaCrossings
