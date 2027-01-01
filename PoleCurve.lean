import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Selected proof steps for PoleCurve.md. In the decomposition lemma the
summands include their positive scalar weights. All trigonometric
variables in the phase bounds have the normalization of Sections 3–4.
-/
noncomputable section
open Real
namespace PoleCurve

/-- Passing a linear functional bound to an infinite decomposition. -/
theorem decomposition {ι : Type*} {s : ι → ℝ} {z : ι → ℂ}
    {m S : ℝ} {Z : ℂ} (hm : 0 ≤ m)
    (hs : HasSum s S) (hz : HasSum z Z) (hn : Summable fun i => ‖z i‖)
    (h : ∀ i, m * ‖z i‖ ≤ s i) : m * ‖Z‖ ≤ S := by
  rw [← hz.tsum_eq, ← hs.tsum_eq]
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hn) hm).trans ?_
  rw [← tsum_mul_left]
  exact (hn.mul_left m).tsum_le_tsum h hs.summable

theorem sign_of_interval {s t b q : ℝ} (hs : 0 < s) (hq : 0 < q)
    (ht : t ≠ b) :
    0 < -q * (1+s/(t-b)) ↔ b-s < t ∧ t < b := by
  rw [neg_mul, neg_pos, mul_neg_iff]
  rcases lt_or_gt_of_ne ht with h|h
  · have hn : t - b < 0 := by linarith
    have he : 1 + s/(t-b) < 0 ↔ b-s < t := by
      rw [← lt_sub_iff_add_lt', div_lt_iff_of_neg hn]
      constructor <;> intro hx <;> linarith
    simp [hq, not_lt.mpr hq.le, he, h]
  · have hn : 0 < t-b := by linarith
    have he : 0 < 1+s/(t-b) := by positivity
    simp [not_lt.mpr hq.le, not_lt.mpr he.le, not_lt.mpr h.le]

/-- The critical constant from the two special values in (3). -/
theorem extremal_ratio {c s : ℝ} (hs : 0 < s) :
    -(-2*c*s)/s = 2*c := by
  field_simp

/-- The coefficient recurrence at an interior index. -/
theorem recurrence {a b z : ℝ} (ha : 0 < a) :
    (a/(1+a^2)) * (z / (-a) * (1-b*a^2)) + z*(1-b) +
    (a/(1+a^2)) * (-a*z*(1-b/a^2)) = 0 := by
  field_simp
  ring

/-- The case n = 2. This identity uses the sines of
u, u − t, ..., u − 4t in order. -/
theorem quadratic_expansion (p c v s₀ s₁ s₂ s₃ s₄ : ℝ) :
    p^2*s₀ - 2*p*c*v*s₁ + (c^2+2*p*c^2*(2*v^2-1))*s₂ -
      2*c^3*v*s₃ + c^4*s₄ =
    (p^2*s₀ - 2*p*c*s₁ + (c^2+2*p*c^2)*s₂ - 2*c^3*s₃ + c^4*s₄)
    + 2*c*(1-v)*(p*s₁+c^2*s₃-4*p*c*s₂) + 4*p*c^2*(1-v)^2*s₂ := by
  ring

theorem linear_sines (c r t : ℝ) :
    (1-c^2)*sin (r+t) + c^2*sin (r-t) - 4*(1-c^2)*c*sin r =
    2*(1-c^2)*(cos t - 2*c)*sin r + (1-2*c^2)*sin (t-r) := by
  rw [sin_add, sin_sub, sin_sub]
  ring

theorem triple_angle {h r : ℝ} (hh : 0 ≤ sin h) (hr : sin r ≤ cos (2*h)) :
    3*sin r*sin h ≤ sin (3*h) := by
  have hd : sin (3*h) = (1+2*cos (2*h))*sin h := by
    rw [sin_three_mul, cos_two_mul']
    linarith [congrArg (fun a : ℝ => sin h * a) (sin_sq_add_cos_sq h)]
  rw [hd]
  apply mul_le_mul_of_nonneg_right _ hh
  linarith [sin_le_one r]

theorem linear_bound {c w s j : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1/2)
    (hs : 0 ≤ s) (hh : 0 ≤ j) (hw : 3*c/2 ≤ w+j) {k : ℝ}
    (hk : 3*s*j ≤ k) :
    -(1-c^2)*c*s ≤ 2*(1-c^2)*(w-2*c)*s + (1-2*c^2)*k := by
  have sq : c^2 ≤ 1/4 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hk (show 0 ≤ 1-2*c^2 by linarith)
  have h2 := mul_le_mul_of_nonneg_right hw
    (show 0 ≤ 2*(1-c^2)*s from mul_nonneg (by linarith) hs)
  have h3 := mul_le_mul_of_nonneg_right sq (show 0 ≤ 4*s*j by positivity)
  linarith

theorem centre_imaginary {c u d : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1/2)
    (hd : 0 ≤ d) (hu : 2*d ≤ u) (hu' : u ≤ π/2)
    (hs : 433/500 ≤ sin u) (hπ : π < 22/7) :
    1/4 < (1-c^2)*sin u - c*sin d - c^2*sin (u-2*d) := by
  have h0 : c^2 ≤ 1/4 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left (sin_le hd) hc
  have h2 := mul_le_mul_of_nonneg_left (sin_le (sub_nonneg.mpr hu)) (sq_nonneg c)
  have h3 := mul_le_mul_of_nonneg_right hc' hd
  have h4 := mul_le_mul_of_nonneg_right h0 (sub_nonneg.mpr hu)
  have h5 := mul_le_mul_of_nonneg_left hs (show 0 ≤ 1-c^2 by linarith)
  linarith

theorem centre_positive {c t d p im : ℝ}
    (hc : 0 < c) (hd : 0 < sin d) (ht : 1 ≤ 2*sin t)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hi : 1/4 < im) :
    p*c^2*sin (2*d)/4 < 2*(c*(1-cos d+2*c*sin t*sin d))*im := by
  rw [sin_two_mul]
  have ha := mul_le_mul_of_nonneg_right (cos_le_one d) hp
  have hb := mul_le_mul_of_nonneg_right (show p*cos d ≤ 1 by linarith)
    (show 0 ≤ c^2*sin d by positivity)
  have he := mul_le_mul_of_nonneg_right ht (show 0 ≤ c^2*sin d by positivity)
  have hf := mul_nonneg hc.le (sub_nonneg.mpr (cos_le_one d))
  have hl : c^2*sin d ≤ c*(1-cos d+2*c*sin t*sin d) := by linarith
  have hg := mul_le_mul_of_nonneg_right hl (show 0 ≤ im by linarith)
  have hj := mul_lt_mul_of_pos_left hi (show 0 < c^2*sin d by positivity)
  linarith

theorem phase_positive {c p v s j b : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hv : v ≤ 1) (hs : 0 ≤ s) (hb : -p*c*s ≤ b) (hj : p*c^2*s/4 < j) :
    0 < j + 2*c*(1-v)*b + 4*p*c^2*(1-v)^2*s := by
  have h := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ 2*c*(1-v) from mul_nonneg (by positivity) (by linarith))
  have ht : 0 ≤ p*c^2*s*(2*(1-v)-1/2)^2 := by positivity
  linarith

def D (a : ℝ) := 1+a/2+7*a^2/25

theorem sqrt_minorant {a : ℝ} (ha : 0 ≤ a) (hk : a ≤ 7/15) :
    D a ^ 2 ≤ 1+a+a^2 := by
  have hu : 1/4 + 14/25 + 7*a/25 + 49*a^2/625 ≤ 1 := by nlinarith
  unfold D
  linarith [mul_le_mul_of_nonneg_right hu (sq_nonneg a)]

def tailPoly (a : ℝ) :=
    587*a/1000 + a^2 + 3*a^3/2 + 89*a^4/50 +
    89*a^5/50 + 39*a^6/50 + 7*a^7/25

/-- A rational certificate for (16), including both endpoints. -/
theorem small_frequency {a : ℝ} (ha : 0 ≤ a) (hk : a ≤ 7/15) :
    1/1000 < D a - (1+a^2)*(867/1000+a^3*(1+a)*D a) := by
  have h1 : tailPoly a ≤ tailPoly (7/15) := by
    unfold tailPoly
    gcongr
  have h2 : tailPoly (7/15) ≤ 78/100 := by norm_num [tailPoly]
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) ha
  unfold tailPoly at h3
  unfold D
  linarith

/-- Elimination of the two finite sums in (21) with an explicit error. -/
theorem aggregation {m P r a n e : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1)
    (ha : a ≤ P*r+e) (hn : P ≤ n+P*r-a+2*e) (hc : m*n ≤ a) :
    m*P ≤ P*r+(1+m)*e := by
  linarith [mul_le_mul_of_nonneg_left hn hm,
    mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hm')]

theorem rigidity {m P a n : ℝ} (hm : 0 < m) (hm' : m < 1)
    (ha : a ≤ P*m) (hn : P ≤ n+P*m-a) (hc : m*n ≤ a) :
    a = P*m ∧ n = P := by
  have ht : (1-m)*(P*m-a) ≤ 0 := by
    linarith [mul_le_mul_of_nonneg_left hn hm.le]
  have he : a = P*m := ha.antisymm (by
    by_contra! he
    exact ht.not_gt (mul_pos (by linarith) (by linarith)))
  refine ⟨he, le_antisymm ?_ (by linarith)⟩
  exact le_of_mul_le_mul_left (by linarith : m*n ≤ m*P) hm

#print axioms decomposition
#print axioms sign_of_interval
#print axioms extremal_ratio
#print axioms recurrence
#print axioms quadratic_expansion
#print axioms linear_sines
#print axioms triple_angle
#print axioms linear_bound
#print axioms centre_imaginary
#print axioms centre_positive
#print axioms phase_positive
#print axioms sqrt_minorant
#print axioms small_frequency
#print axioms aggregation
#print axioms rigidity
end PoleCurve
