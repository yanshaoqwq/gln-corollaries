import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite and scalar arguments from SampledPoles.md, including the ODE
comparison for the edge moment. The harmonic and Fourier integrals,
the prime gap input and the main theorems are not formalized.
-/

noncomputable section
open scoped Real
open Set
namespace SampledPoles

/-- Compare the archimedean kernel against exp(-2t)/t. -/
theorem kernel_lower {t b : ℝ} (ht : 0 < t) (hb : b ≤ 2) :
    Real.exp (-2*t)/t ≤ 2*Real.exp (-b*t)/(1-Real.exp (-2*t)) := by
  have hp : 0 < 1-Real.exp (-2*t) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    linarith
  have ha : Real.exp (-2*t) ≤ Real.exp (-b*t) := by
    rw [Real.exp_le_exp]
    nlinarith
  rw [div_le_div_iff₀ ht hp]
  have hu : 1-Real.exp (-2*t) ≤ 2*t := by linarith [Real.add_one_le_exp (-2*t)]
  nlinarith [mul_le_mul_of_nonneg_right hu (Real.exp_pos (-2*t)).le,
    mul_le_mul_of_nonneg_right ha ht.le]

/-- A relative prime gap below 1/2 gives a log gap. -/
theorem log_gap {x y d : ℝ} (hx : 0 < x) (hd : 0 ≤ d) (hd' : d ≤ 1/2)
    (h : x*(1-d) ≤ y) (h' : y ≤ x) :
    |Real.log x - Real.log y| ≤ 2*d := by
  have hy : 0 < y := lt_of_lt_of_le (mul_pos hx (by linarith)) h
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy h')),
    ← Real.log_div hx.ne' hy.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hx hy)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ hy]
  have h₂ : x ≤ 2*y := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h₂ hd]

/-- Derivative comparison on the closed interval. -/
theorem decreasing {B : ℝ} {f g : ℝ → ℝ}
    (h : ∀ x ∈ Icc 0 B, HasDerivAt f (g x) x)
    (hs : ∀ x ∈ Icc 0 B, g x ≤ 0) :
    AntitoneOn f (Icc 0 B) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 B)
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => hs x (interior_subset hx))

/-- For m(y) the cosine-weighted integral on a horizontal segment,
m'' ≤ k²m and m'(0) = 0 suffice for the edge comparison. -/
theorem edge_comparison {B k : ℝ} {m v a : ℝ → ℝ}
    (hm : ∀ x ∈ Icc 0 B, HasDerivAt m (v x) x)
    (hv : ∀ x ∈ Icc 0 B, HasDerivAt v (a x) x)
    (ha : ∀ x ∈ Icc 0 B, a x ≤ k^2*m x) (h0 : v 0 = 0)
    {y : ℝ} (hy : y ∈ Icc 0 B) :
    m y ≤ m 0 * Real.cosh (k*y) := by
  let c (x : ℝ) := Real.cosh (k*x)
  let s (x : ℝ) := Real.sinh (k*x)
  let w (x : ℝ) := v x * c x - m x * (s x * k)
  have hc : ∀ x, HasDerivAt c (s x * k) x := by
    intro x
    simpa [c, s, Function.comp_def] using! (Real.hasDerivAt_cosh (k*x)).comp x
      ((hasDerivAt_id' x).const_mul k)
  have hs : ∀ x, HasDerivAt s (c x * k) x := by
    intro x
    simpa [c, s, Function.comp_def] using! (Real.hasDerivAt_sinh (k*x)).comp x
      ((hasDerivAt_id' x).const_mul k)
  have hw : ∀ x ∈ Icc 0 B, HasDerivAt w ((a x-k^2*m x)*c x) x := by
    intro x hx
    have hf := ((hv x hx).mul (hc x)).sub ((hm x hx).mul ((hs x).mul_const k))
    convert hf using 1
    ring
  have hzero : (0 : ℝ) ∈ Icc 0 B := ⟨le_rfl, hy.1.trans hy.2⟩
  have hw' : ∀ x ∈ Icc 0 B, w x ≤ 0 := by
    have hmono := decreasing (g := fun x => (a x-k^2*m x)*c x) hw
      (fun x hx => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ha x hx))
        (Real.cosh_pos _).le)
    intro x hx
    have hu := hmono hzero hx hx.1
    simpa [w, c, s, h0] using hu
  have hq : ∀ x ∈ Icc 0 B, HasDerivAt (m / c) (w x / (c x)^2) x := by
    intro x hx
    exact (hm x hx).div (hc x) (Real.cosh_pos _).ne'
  have hmono := decreasing (g := fun x => w x / (c x)^2) hq
    (fun x hx => div_nonpos_of_nonpos_of_nonneg (hw' x hx) (sq_nonneg _))
  have hlast := hmono hzero hy hy.1
  simp [c] at hlast
  exact (div_le_iff₀ (Real.cosh_pos _)).mp hlast

/-- The minimum used in Fourier subtraction. -/
theorem cosine_gap (x y : ℝ) :
    |Real.cos x - Real.cos y| ≤ min 2 |x-y| := by
  apply le_min
  · rw [abs_le]
    constructor <;> linarith [Real.cos_le_one x, Real.neg_one_le_cos x,
      Real.cos_le_one y, Real.neg_one_le_cos y]
  rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h := mul_le_mul (Real.abs_sin_le_one ((x+y)/2))
    (Real.abs_sin_le_abs (x := (x-y)/2)) (abs_nonneg _) zero_le_one
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  linarith

/-- A finite version of (13), retaining the minimum for large x. -/
theorem sample_bound {ι : Type*} (s : Finset ι) (g x y : ι → ℝ)
    (hs : ∑ i ∈ s, g i * Real.cos (y i) ≤ 0) :
    ∑ i ∈ s, g i * Real.cos (x i) ≤ ∑ i ∈ s, |g i| * min 2 |x i-y i| := by
  refine le_trans (b := (∑ i ∈ s, g i * Real.cos (x i)) -
    (∑ i ∈ s, g i * Real.cos (y i))) (by linarith) ?_
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub]
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (cosine_gap _ _) (abs_nonneg _))

/-- Recovery of the total variation from positive mass and signed mass. -/
theorem recover_pole {M P N e h : ℝ} (hM : M ≤ P+N) (hP : 2*P ≤ e*M+h) :
    (1-e)*M ≤ -(P-N)+h := by linarith

/-- Number of boxes needed for the simultaneous translation. -/
theorem boxes {n : ℕ} (code : Fin (6^n+1) → (Fin n → Fin 6)) :
    ∃ i j, i ≠ j ∧ code i = code j := by
  apply Fintype.exists_ne_map_eq_of_card_lt
  simp

/-- The translated multiplier is nonpositive in one box. -/
theorem translate_sign {t a : ℝ} (ht : |t| ≤ π/3) (ha : 0 ≤ a) :
    a*(1-2*Real.cos t) ≤ 0 := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t)
    (show π/3 ≤ π by linarith [Real.pi_pos]) ht
  rw [Real.cos_abs, Real.cos_pi_div_three] at h
  exact mul_nonpos_of_nonneg_of_nonpos ha (by linarith)

/-- Vary the coefficient of the perturbation to hit the exact target. -/
theorem target {a b v : ℝ} (hv : 0 < v) (hab : a ≤ b) :
    0 ≤ (b-a)/v ∧ a+(b-a)/v*v = b := by
  exact ⟨div_nonneg (sub_nonneg.mpr hab) hv.le, by rw [div_mul_cancel₀ _ hv.ne']; ring⟩

end SampledPoles

#print axioms SampledPoles.kernel_lower
#print axioms SampledPoles.log_gap
#print axioms SampledPoles.decreasing
#print axioms SampledPoles.edge_comparison
#print axioms SampledPoles.cosine_gap
#print axioms SampledPoles.sample_bound
#print axioms SampledPoles.recover_pole
#print axioms SampledPoles.boxes
#print axioms SampledPoles.translate_sign
#print axioms SampledPoles.target
