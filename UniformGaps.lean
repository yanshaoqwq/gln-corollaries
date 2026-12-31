import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite estimates used in UniformGaps.md. In particular the choice of scale
allows repetitions and zero distances. The contour argument is on paper.
-/

noncomputable section
open Finset
namespace UniformGaps

/-- Include a disk's factor if the centre's height difference exceeds b/2. -/
def charge (b v : ℝ) : ℝ := if b < 2*v then b/v else 0

theorem total_charge {b v : ℝ} (hb : 0 < b) (n : ℕ) :
    (∑ i ∈ range n, charge (b/2^i) v) ≤ 4 ∧
    (b < 2*v → (∑ i ∈ range n, charge (b/2^i) v) ≤ 2 * (b/v)) := by
  induction n generalizing b with
  | zero =>
    simp only [range_zero, sum_empty]
    refine ⟨by norm_num, fun hv => ?_⟩
    have : 0 < v := by linarith
    positivity
  | succ n ih =>
    rw [sum_range_succ']
    have halving (i : ℕ) : b/2^(i+1) = b/2/2^i := by
      rw [pow_succ]
      ring
    simp_rw [halving]
    rw [pow_zero, div_one]
    obtain ⟨h1,h2⟩ := ih (b := b/2) (by positivity)
    by_cases h : b < 2*v
    · have hv : 0 < v := by linarith
      have h3 := h2 (by linarith)
      rw [charge, ite_eq_left h]
      have h4 : 2 * (b/2/v) = b/v := by ring
      have h5 := (div_lt_iff₀ hv).mpr h
      constructor <;> intros <;> linarith
    · rw [charge, ite_eq_right h]
      exact ⟨by linarith, fun h' => (h h').elim⟩

/-- A single scale controls the aggregate phase cost of a finite family. -/
theorem choose_scale {b : ℝ} (hb : 0 < b) {d : ℕ} (v : Fin d → ℝ) :
    ∃ i ≤ 512*d, (∑ j, charge (b/2^i) (v j)) ≤ 1/128 := by
  by_contra! hyp
  let n := 512*d+1
  have lower : (∑ _i ∈ range n, (1:ℝ)/128) <
      ∑ i ∈ range n, ∑ j, charge (b/2^i) (v j) := by
    refine sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by unfold n; omega)) ?_
    intro i hi
    exact hyp i (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [sum_comm (s := range n) (t := univ)] at lower
  have upper : (∑ j, ∑ i ∈ range n, charge (b/2^i) (v j)) ≤
      ∑ _j : Fin d, (4:ℝ) :=
    sum_le_sum fun j _ => (total_charge (v := v j) hb n).1
  have h := lower.trans_le upper
  simp only [sum_const, card_range, nsmul_eq_mul, card_univ, Fintype.card_fin, n] at h
  push_cast at h
  linarith

/-- Compare squared moduli of numerator and denominator on the strip.
Here y is the imaginary part of the numerator. -/
theorem factor_bound {T x y : ℝ} (hT : 0 ≤ T) (hy : -2*T ≤ y) :
    x^2 + y^2 ≤ x^2 + (y+4*T)^2 := by
  nlinarith [mul_nonneg hT (show 0 ≤ y+2*T by linarith)]

/-- After removal, rotate the quadratic by the combined residual phase. -/
theorem rotated_sign {b x y u : ℝ} (hy : |y| ≤ b) (hu : |u| ≤ 1/2) :
    0 ≤ (x^2 - y^2 + 4*b^2) * Real.cos u - 2*x*y * Real.sin u := by
  have h1 := pow_le_pow_left₀ (abs_nonneg y) hy 2
  rw [sq_abs] at h1
  have h2 : |2*x*y| ≤ x^2 - y^2 + 4*b^2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x+y), sq_nonneg (x-y)]
  have h3 := pow_le_pow_left₀ (abs_nonneg u) hu 2
  rw [sq_abs] at h3
  have hc : 1/2 ≤ Real.cos u := by linarith [Real.one_sub_sq_div_two_le_cos (x := u)]
  have hs : |Real.sin u| ≤ 1/2 := (Real.abs_sin_le_abs (x := u)).trans hu
  apply sub_nonneg.mpr
  calc
    _ ≤ |2*x*y * Real.sin u| := le_abs_self _
    _ = |2*x*y| * |Real.sin u| := abs_mul _ _
    _ ≤ (x^2 - y^2 + 4*b^2) * Real.cos u :=
      mul_le_mul h2 (hs.trans hc) (abs_nonneg _) ((abs_nonneg _).trans h2)

/-- An upper bound for the integrated angular velocity of one factor.
The numerator stays at distance v-b, the denominator at distance 2T. -/
theorem angular_cost {b v T : ℝ} (hb : 0 < b) (hv : b < 2*v)
    (hT : v ≤ T) (h : charge b v ≤ 1/128) :
    b * (1/(v-b) + 1/(2*T)) ≤ 3 * charge b v := by
  rw [charge, ite_eq_left hv] at h ⊢
  have hv0 : 0 < v := by linarith
  have hsep := (div_le_iff₀ hv0).mp h
  have hT0 := hv0.trans_le hT
  have h₁ : 1/(v-b) ≤ 2/v := by
    rw [div_le_div_iff₀ (by linarith) hv0]
    linarith
  have h₂ : 1/(2*T) ≤ 1/v := one_div_le_one_div_of_le hv0 (by linarith)
  calc
    _ ≤ b * (2/v + 1/v) := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hb.le
    _ = _ := by ring

theorem total_phase {d : ℕ} {b u : ℝ} {v : Fin d → ℝ} {a : Fin d → ℝ}
    (h : (∑ j, charge b (v j)) ≤ 1/128)
    (ha : ∀ j, |a j| ≤ 12 * charge b (v j)) (hu : |u| ≤ 1/8) :
    |u + ∑ j, a j| ≤ 1/2 := by
  have hs : |∑ j, a j| ≤ 12 * ∑ j, charge b (v j) := by
    rw [mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ha j)
  linarith [abs_add_le u (∑ j, a j)]

/-- The quadratic is positive on the imaginary-axis interval in the proof
after applying the outer minus sign. -/
theorem bulk_quadratic {T b y : ℝ} (hT : 0 ≤ T) (hb : 0 ≤ b)
    (ht : b ≤ T/16) (hy : T/4 ≤ y) :
    T^2 / 32 ≤ y^2 - 4*b^2 := by
  nlinarith [pow_le_pow_left₀ hb ht 2,
    pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ T/4) hy 2]

/-- The selected scale is bounded below by the stated inner radius. -/
theorem inner_radius {b : ℝ} (hb : 0 ≤ b) {d i : ℕ} (hi : i ≤ 512*d) :
    b/2^(512*d) ≤ b/2^i :=
  div_le_div_of_nonneg_left hb (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi)

/-- A point in a deleted disk and outside the central band forces the
centre's factor to be present. The remaining factors cost at most S. -/
theorem disk_cost {T S b v y distance den : ℝ}
    (hT : 0 < T) (hS : 0 < S) (hy : b < y) (hd : y ≤ v + distance)
    (h₁ : distance ≤ T/S) (h₂ : T/S ≤ b/2)
    (hden : 2*T ≤ den) :
    b < 2*v ∧ S * (distance / den) ≤ 1/2 := by
  constructor
  · linarith
  · have h₃ : 0 < den := by linarith
    rw [← mul_div_assoc, div_le_iff₀ h₃]
    linarith [(le_div_iff₀ hS).mp h₁]

/-- Numerical exponents for the separated set in Theorem 1. -/
theorem packing_cost {L d u a x : ℝ} (hu : 1 ≤ u) (ha : u ≤ a) (hL : 0 < L)
    (hd : 0 ≤ d) (h₁ : 2^17 * L * a ≤ x) (h₂ : 2^17 * d * a ≤ x) :
    256 * (128 * (d + L)) * a ≤ x/2 ∧
    L + 3 * (128 * (d + L)) * u < x/128 := by
  have h₃ := mul_le_mul_of_nonneg_left ha (add_nonneg hd hL.le)
  have h₄ := mul_le_mul_of_nonneg_left (hu.trans ha) hL.le
  constructor <;> linarith

/-- Scalar rearrangement at the end of the contour argument, with
a horizontal error and two different exponential losses. -/
theorem count {W T m R n S I H : ℝ}
    (hT : 0 < T) (ht : T ≤ 1/4)
    (hm : 0 ≤ m*R) (hn : 0 ≤ n*S)
    (hi : 1000000 * W / T^2 ≤ I)
    (hh : H ≤ 100000 * W / T^2 + 100 * (m*R) / T^2)
    (hc : I ≤ H + n*S) :
    W ≤ m*R + n*S := by
  have h₁ : 1000000 * W ≤ 100000 * W + 100 * (m*R) + n*S*T^2 := by
    have h := hi.trans (hc.trans (add_le_add_left hh (n*S)))
    field_simp at h
    linarith
  have h₂ : T^2 ≤ 1 := by nlinarith
  linarith [mul_le_of_le_one_right hn h₂]

end UniformGaps

#print axioms UniformGaps.total_charge
#print axioms UniformGaps.choose_scale
#print axioms UniformGaps.factor_bound
#print axioms UniformGaps.rotated_sign
#print axioms UniformGaps.angular_cost
#print axioms UniformGaps.total_phase
#print axioms UniformGaps.count
#print axioms UniformGaps.bulk_quadratic
#print axioms UniformGaps.inner_radius
#print axioms UniformGaps.disk_cost
#print axioms UniformGaps.packing_cost
