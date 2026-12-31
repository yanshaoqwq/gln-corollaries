import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Local inequalities for LowDedekindZeros.md. The transforms, explicit formula,
arithmetic hypotheses and asymptotic deductions are outside this file.
-/

noncomputable section
open Real Set
namespace LowDedekindZeros

/-- On the interior of the unit interval this is the square root of H. -/
def h (x : ℝ) := sin (π / 2 * (1 - x)) / (1 - x) / (1 + x)

theorem sine_quotient {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ π) :
    sin v / v ≤ sin u / u := by
  have hv' : 0 < v := hu.trans_le huv
  have hr : u / v ≤ 1 := (div_le_one hv').2 huv
  have q := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0 : ℝ) ∈ Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
    (show v ∈ Icc 0 π from ⟨hv'.le, hv⟩)
    (sub_nonneg.mpr hr) (div_nonneg hu.le hv'.le) (sub_add_cancel 1 (u / v))
  simp only [smul_eq_mul, sin_zero, mul_zero, zero_add, div_mul_cancel₀ _ hv'.ne'] at q
  apply (le_div_iff₀ hu).2
  convert q using 1
  ring

theorem inner_dilation {x a : ℝ} (hx : 0 ≤ x) (hx1 : x < 1)
    (ha : 0 < a) (ha1 : a ≤ 1) :
    a * h (a * x) ^ 2 ≤ 4 * a / (1 + a) ^ 2 * h x ^ 2 := by
  have hax : a * x ≤ x := mul_le_of_le_one_left hx ha1
  have ha0 : 0 ≤ a * x := mul_nonneg ha.le hx
  have hu : 0 < 1 - x := by linarith
  have hv : 0 < 1 - a * x := by linarith
  have p : 0 < π / 2 := pi_div_two_pos
  have hvπ : π / 2 * (1 - a * x) ≤ π := by
    nlinarith [mul_nonneg p.le ha0]
  have s := sine_quotient (mul_pos p hu)
    (mul_le_mul_of_nonneg_left (show 1 - x ≤ 1 - a * x by linarith) p.le) hvπ
  have q : sin (π / 2 * (1 - a * x)) / (1 - a * x) ≤
      sin (π / 2 * (1 - x)) / (1 - x) := by
    apply (div_le_div_iff_of_pos_right p).mp
    rw [div_div, div_div, mul_comm (1 - a * x) (π / 2), mul_comm (1 - x) (π / 2)]
    exact s
  have h0 : 0 ≤ h (a * x) := by
    unfold h
    exact div_nonneg (div_nonneg (sin_nonneg_of_nonneg_of_le_pi
      (mul_pos p hv).le hvπ) hv.le) (by positivity)
  have ht : h (a * x) ≤ 2 / (1 + a) * h x := by
    unfold h
    calc
      _ ≤ sin (π / 2 * (1 - x)) / (1 - x) / (1 + a * x) :=
        div_le_div_of_nonneg_right q (by positivity)
      _ ≤ _ := by
        have he : (1 + a) * (1 + x) ≤ 2 * (1 + a * x) := by
          nlinarith [mul_nonneg (sub_nonneg.mpr ha1) hu.le]
        have hz := sin_nonneg_of_nonneg_of_le_pi (mul_pos p hu).le
          (show π / 2 * (1 - x) ≤ π by nlinarith [mul_nonneg p.le hx])
        have hp := mul_le_mul_of_nonneg_left he hz
        rw [div_mul_eq_mul_div] at hp
        field_simp
        nlinarith only [hp]
  calc
    _ ≤ a * (2 / (1 + a) * h x) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 ht 2) ha.le
    _ = _ := by field_simp; ring

/-- The transform of U without its factor π/4, in the variable w = π(1-v). -/
def profile (w : ℝ) := sin w - w * cos w - sin w ^ 3 / 3

theorem profile_deriv (w : ℝ) :
    HasDerivAt profile (sin w * (w - sin w * cos w)) w := by
  unfold profile
  convert ((hasDerivAt_sin w).sub ((hasDerivAt_id' w).mul (hasDerivAt_cos w))).sub
    (((hasDerivAt_sin w).pow 3).div_const 3) using 1
  ring

theorem profile_monotone : MonotoneOn profile (Icc 0 π) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · unfold profile
    fun_prop
  · exact fun w _ => (profile_deriv w).differentiableAt.differentiableWithinAt
  · intro w hw
    have hx : w ∈ Icc 0 π := interior_subset hw
    have hs := sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2
    rw [(profile_deriv w).deriv]
    exact mul_nonneg hs (sub_nonneg.mpr
      ((mul_le_of_le_one_right hs (cos_le_one w)).trans (sin_le hx.1)))

theorem profile_bounds {w : ℝ} (hw : w ∈ Icc 0 π) :
    0 ≤ profile w ∧ profile w ≤ sin w - w * cos w := by
  constructor
  · have hle := profile_monotone (left_mem_Icc.mpr pi_pos.le) hw hw.1
    simpa [show profile 0 = 0 by simp [profile]] using hle
  · exact sub_le_self _ (div_nonneg
      (pow_nonneg (sin_nonneg_of_nonneg_of_le_pi hw.1 hw.2) 3) (by norm_num))

/-- A uniform prime-frequency sign from a relative gap for the two transforms. -/
theorem prime_sign {k l z η : ℝ} (hl : 0 ≤ l) (hz : z ≤ 1)
    (hgap : η * k ≤ k - l) : z * l - (1 - η) * k ≤ 0 := by
  nlinarith [mul_le_of_le_one_left hl hz]

/-- Positivity needed before localizing the digamma integral. -/
theorem gamma_gap {k₀ k l z η : ℝ} (hk : k ≤ k₀) (hη : 0 ≤ η) :
    k - l + (1 - z) * l ≤ η * k₀ - (z * l - (1 - η) * k) := by
  nlinarith [mul_le_mul_of_nonneg_left hk hη]

theorem cubic_difference (s t : ℝ) :
    (s + t)^3 - 2 * (2*s + t)^3 + (3*s + t)^3 =
      12*s^3 + 6*t*s^2 := by ring

theorem cubic_midpoint {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : 0 ≤ w) (hm : 2 * v ≤ u + w) :
    2 * v^3 ≤ u^3 + w^3 := by
  have hc := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hv) hm 3
  nlinarith only [hc, mul_nonneg (add_nonneg hu hw) (sq_nonneg (u - w))]

theorem cubic_abs (x y : ℝ) : 2 * |x + y|^3 ≤ |2*x|^3 + |2*y|^3 := by
  apply cubic_midpoint (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [abs_add_le x y]

theorem cubic_positive (x y : ℝ) :
    2 * (max (x + y) 0)^3 ≤ (max (2*x) 0)^3 + (max (2*y) 0)^3 := by
  apply cubic_midpoint (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
  rcases le_total (x + y) 0 with h | h
  · rw [max_eq_right h]
    linarith [le_max_right (2*x) (0:ℝ), le_max_right (2*y) (0:ℝ)]
  · rw [max_eq_left h]
    linarith [le_max_left (2*x) (0:ℝ), le_max_left (2*y) (0:ℝ)]

theorem count_transfer {m mass center count total : ℝ}
    (hmain : mass ≤ total) (hzero : total ≤ 2 * m * count - center / 10) :
    mass + center / 10 ≤ 2 * m * count := by linarith

end LowDedekindZeros

#print axioms LowDedekindZeros.sine_quotient
#print axioms LowDedekindZeros.inner_dilation
#print axioms LowDedekindZeros.profile_deriv
#print axioms LowDedekindZeros.profile_monotone
#print axioms LowDedekindZeros.profile_bounds
#print axioms LowDedekindZeros.prime_sign
#print axioms LowDedekindZeros.gamma_gap
#print axioms LowDedekindZeros.cubic_difference
#print axioms LowDedekindZeros.cubic_midpoint
#print axioms LowDedekindZeros.cubic_abs
#print axioms LowDedekindZeros.cubic_positive
#print axioms LowDedekindZeros.count_transfer
