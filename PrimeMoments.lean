import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Integral comparisons for the moving cutoff of PrimeMoments.md.
Analytic number theory and convergence at the edge are separate inputs.
-/

noncomputable section
open MeasureTheory
namespace PrimeMoments

def ramp (H s : ℝ) : ℝ := min 1 (max 0 (s/H - 1))

theorem ramp_nonneg (H s : ℝ) : 0 ≤ ramp H s :=
  le_min zero_le_one (le_max_left _ _)

theorem ramp_vanish {H s : ℝ} (hH : 0 < H) (hs : s ≤ H) : ramp H s = 0 := by
  have h : s/H - 1 ≤ 0 := sub_nonpos.mpr ((div_le_one hH).mpr hs)
  simp [ramp, max_eq_left h]

theorem ramp_order {H U s : ℝ} (hH : 0 < H) (h : H ≤ U) :
    ramp U s ≤ ramp H s := by
  by_cases hs : 0 ≤ s
  · exact min_le_min le_rfl (max_le_max le_rfl (sub_le_sub
      (div_le_div_of_nonneg_left hs hH h) le_rfl))
  · rw [ramp_vanish (hH.trans_le h) (by linarith)]
    exact ramp_nonneg _ _

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The positive comparison applies to vector-valued phases as well. -/
theorem dominated_phase {a : α → ℝ} {u : α → E}
    (ha : Integrable a μ) (hn : ∀ x, 0 ≤ a x) (hu : ∀ x, ‖u x‖ ≤ 1) :
    ‖∫ x, a x • u x ∂μ‖ ≤ ∫ x, a x ∂μ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_of_nonneg (ae_of_all _ (fun x => norm_nonneg _)) ha ?_
  refine ae_of_all _ (fun x => ?_)
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hn x)]
  exact mul_le_of_le_one_right (hn x) (hu x)

/-- Equation (14) for the difference between two positive measures.
Here a is the damped difference of ramps, r the cost at zero and
b the undamped Lebesgue area. -/
theorem discrepancy_difference {a : α → ℝ} {u : α → E}
    (ha : Integrable a μ) (hb : Integrable a ν)
    (hn : ∀ x, 0 ≤ a x) (hu : ∀ x, ‖u x‖ ≤ 1)
    {r b : ℝ} (hzero : (∫ x, a x ∂μ) - (∫ x, a x ∂ν) ≤ r)
    (harea : (∫ x, a x ∂ν) ≤ b) :
    ‖(∫ x, a x • u x ∂μ) - (∫ x, a x • u x ∂ν)‖ ≤ r + 2*b := by
  refine (norm_sub_le _ _).trans ?_
  exact (add_le_add (dominated_phase ha hn hu) (dominated_phase hb hn hu)).trans
    (by linarith)

/-- The sign only starts at H. -/
theorem moving_bound {H U s v : ℝ} (hH : 0 < H) (h : H ≤ U)
    (hv : H ≤ s → v ≤ 0) :
    |ramp U s * v| ≤ -(ramp H s * v) := by
  by_cases hs : H ≤ s
  · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (ramp_nonneg _ _) (hv hs))]
    exact neg_le_neg (mul_le_mul_of_nonpos_right (ramp_order hH h) (hv hs))
  · rw [ramp_vanish (hH.trans_le h) (by linarith), ramp_vanish hH (by linarith)]
    simp

/-- Domination at every observation point by the single sum at the pole.
Take μ to be the prime measure with Abel damping. -/
theorem pole_domination (s v : α → ℝ) (u : α → E)
    {H U : ℝ} (hH : 0 < H) (h : H ≤ U)
    (hv : ∀ x, H ≤ s x → v x ≤ 0) (hu : ∀ x, ‖u x‖ ≤ 1)
    (hi : Integrable (fun x => ramp H (s x) * v x) μ) :
    ‖∫ x, (ramp U (s x) * v x) • u x ∂μ‖ ≤ -(∫ x, ramp H (s x) * v x ∂μ) := by
  rw [← integral_neg]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_of_nonneg (ae_of_all _ (fun x => norm_nonneg _)) hi.neg ?_
  refine ae_of_all _ (fun x => ?_)
  simp only [norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hu x)).trans (moving_bound hH h (hv x))


/-- Positivity of the multiplier used for the single-pole estimate. -/
theorem test_multiplier (x y : ℝ) :
    0 ≤ 1 + Real.cos x ∧
    Real.cos y * (1 + Real.cos x) =
      Real.cos y + Real.cos (y+x)/2 + Real.cos (y-x)/2 := by
  refine ⟨by linarith [Real.neg_one_le_cos x], ?_⟩
  rw [Real.cos_add, Real.cos_sub]
  ring

/-- The sign of the spatial tail permits purely upper error bounds. -/
theorem signed_tail {g a b c r : ℝ} (hg : g ≤ 0)
    (ha : a ≤ r) (hb : b ≤ r) (hc : c ≤ r) :
    -g * (a + b/2 + c/2) ≤ |g| * (2*r) := by
  rw [abs_of_nonpos hg]
  exact mul_le_mul_of_nonneg_left (by linarith) (neg_nonneg.mpr hg)

/-- Both shifted arguments are outside the unit interval on the tail. -/
theorem shifted_tail {x y D : ℝ} (hx : |x| ≤ D-2) (hy : D ≤ |y|) :
    1 ≤ |y+x| ∧ |y+x| ≤ 2*|y| := by
  have h := abs_add_le (y+x) (-x)
  rw [add_neg_cancel_right, abs_neg] at h
  constructor <;> linarith [abs_add_le y x]

/-- Sign of a zero contribution in (20). -/
theorem zero_fraction {σ β t γ : ℝ} (h : β ≤ σ) :
    0 ≤ (σ-β)/((σ-β)^2+(t-γ)^2) :=
  div_nonneg (sub_nonneg.mpr h) (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The exponential rate in (17) is needed only below the crossover. -/
theorem weight_split {L v l b : ℝ} (hv : 0 ≤ v) (hl : 0 ≤ l) (hb : 0 ≤ b)
    (h : l < L → L*v ≤ b) :
    L*v ≤ b + v*l := by
  by_cases hw : l < L
  · exact (h hw).trans (le_add_of_nonneg_right (mul_nonneg hv hl))
  · nlinarith

/-- Combining the two comparisons at the pole and the strip with low terms. -/
theorem recover_both {M S f T a b c : ℝ}
    (hx : M ≤ T + a) (h0 : |T + f| ≤ b) (hl : |S - T| ≤ c) :
    M + f + |S + f| ≤ a + 2*b + c := by
  rw [abs_le] at h0 hl
  rw [← le_sub_iff_add_le', abs_le]
  constructor <;> linarith

/-- The two frequency bands obtained after translating the sinc power. -/
theorem two_bands {s m : ℝ} (hs : |s| ≤ 2*m) :
    m ≤ s+3*m ∧ s+3*m ≤ 5*m ∧ -5*m ≤ s-3*m ∧ s-3*m ≤ -m := by
  rw [abs_le] at hs
  constructor
  · linarith
  exact ⟨by linarith, by linarith, by linarith⟩

end PrimeMoments

#print axioms PrimeMoments.ramp_nonneg
#print axioms PrimeMoments.ramp_vanish
#print axioms PrimeMoments.ramp_order
#print axioms PrimeMoments.dominated_phase
#print axioms PrimeMoments.discrepancy_difference
#print axioms PrimeMoments.moving_bound
#print axioms PrimeMoments.pole_domination
#print axioms PrimeMoments.test_multiplier
#print axioms PrimeMoments.signed_tail
#print axioms PrimeMoments.shifted_tail
#print axioms PrimeMoments.zero_fraction
#print axioms PrimeMoments.weight_split
#print axioms PrimeMoments.recover_both
#print axioms PrimeMoments.two_bands
