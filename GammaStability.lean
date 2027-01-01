import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Selected results for GammaStability.md. The grid calculations
use a primitive m-th root and an arbitrary initial phase. -/

noncomputable section
namespace GammaStability
open Finset Polynomial Complex

section Grids
variable {m : ℕ} {w : ℂ}

/-- One Fourier mode with exponents a and -b. -/
theorem mode_sum (hw : IsPrimitiveRoot w m) (hm : 0 < m)
    (z : ℂ) (hz : z ≠ 0) {a b : ℕ} (ha : a < m) (hb : b < m) :
    ∑ j ∈ range m, (z*w^j)^a * ((z*w^j)⁻¹)^b =
      if a = b then (m : ℂ) else 0 := by
  have hw0 := hw.ne_zero hm.ne'
  split_ifs with he
  · subst b
    calc
      _ = ∑ _j ∈ range m, (1 : ℂ) := by
        apply sum_congr rfl
        intro j _
        rw [← mul_pow, mul_inv_cancel₀ (mul_ne_zero hz (pow_ne_zero _ hw0)), one_pow]
      _ = _ := by simp
  have hn : w^a / w^b ≠ 1 := fun h =>
    he (hw.pow_inj ha hb ((div_eq_one_iff_eq (pow_ne_zero b hw0)).mp h))
  have hp : (w^a/w^b)^m = 1 := by
    rw [div_pow, pow_right_comm w a m, pow_right_comm w b m, hw.pow_eq_one]
    simp
  have hsum := geom_sum_mul (w^a/w^b) m
  rw [hp, sub_self] at hsum
  have hzero := (mul_eq_zero.mp hsum).resolve_right (sub_ne_zero.mpr hn)
  calc
    _ = ∑ j ∈ range m, z^a / z^b * (w^a/w^b)^j := by
      apply sum_congr rfl
      intro j _
      rw [div_pow, pow_right_comm w a j, pow_right_comm w b j]
      simp only [mul_pow, inv_pow, div_eq_mul_inv, mul_inv_rev]
      ring
    _ = 0 := by rw [← Finset.mul_sum, hzero, mul_zero]

def gridCos (w z : ℂ) (j : ℕ) := (z*w^j+(z*w^j)⁻¹)/2

/-- Every power below m has exactly the same sum for any two phases. -/
theorem grid_match (hw : IsPrimitiveRoot w m) {z v : ℂ} (hz : z ≠ 0)
    (hv : v ≠ 0) {n : ℕ} (hn : n < m) :
    ∑ j ∈ range m, gridCos w z j ^ n = ∑ j ∈ range m, gridCos w v j ^ n := by
  unfold gridCos
  simp only [div_pow, add_pow]
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  congr 1
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [← Finset.sum_mul, ← Finset.sum_mul,
    mode_sum hw (by omega) z hz (by omega) (by omega),
    mode_sum hw (by omega) v hv (by omega) (by omega)]

end Grids

section GridProduct

variable {m : ℕ} {w : ℂ}

theorem one_grid_product (hw : IsPrimitiveRoot w m) (hm : 0 < m)
    (b : ℂ) (hb : b ≠ 0) :
    ∏ j ∈ range m, (1-b*w^j) = 1-b^m := by
  classical
  have hinj : Set.InjOn (fun i : ℕ => w^i) (range m) :=
    fun _ hi _ hj e => hw.pow_inj (mem_range.mp hi) (mem_range.mp hj) e
  have him : (range m).image (fun i : ℕ => w^i) = nthRootsFinset m (1 : ℂ) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      rw [mem_nthRootsFinset hm, pow_right_comm, hw.pow_eq_one, one_pow]
    · rw [card_image_of_injOn hinj, card_range, hw.card_nthRootsFinset]
  have hp := congrArg (eval b⁻¹) (X_pow_sub_one_eq_prod hm hw)
  rw [← him, prod_image hinj] at hp
  simp only [eval_sub, eval_pow, eval_X, eval_one, eval_prod, eval_C] at hp
  calc
    _ = ∏ j ∈ range m, (b*(b⁻¹-w^j)) := by
      apply prod_congr rfl
      intro j _
      rw [mul_sub, mul_inv_cancel₀ hb]
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_range, ← hp, mul_sub,
          ← mul_pow, mul_inv_cancel₀ hb, one_pow, mul_one]

theorem two_factors {z : ℂ} (hz : z ≠ 0) (q : ℂ) :
    (1-I*q*z)*(1-I*q*z⁻¹) = 1-q^2-2*I*q*((z+z⁻¹)/2) := by
  field_simp
  linear_combination q^2*z*I_sq

theorem grid_product (hw : IsPrimitiveRoot w m) (hm : 0 < m) (hf : 4 ∣ m)
    {z q : ℂ} (hz : z ≠ 0) (hq : q ≠ 0) (hs : z^m = 1 ∨ z^m = -1) :
    ∏ j ∈ range m, (1-q^2-2*I*q*gridCos w z j) = (1-q^m*z^m)^2 := by
  have hi : I^m = 1 := by
    obtain ⟨l,hl⟩ := hf
    rw [hl, pow_mul, I_pow_four, one_pow]
  have hz' : (z⁻¹)^m = z^m := by rw [inv_pow]; rcases hs with h|h <;> simp [h]
  have hw' := hw.ne_zero hm.ne'
  calc
    _ = ∏ j ∈ range m, ((1-I*q*z*w^j)*(1-I*q*z⁻¹*(w⁻¹)^j)) := by
      apply prod_congr rfl
      intro j _
      unfold gridCos
      rw [← two_factors (mul_ne_zero hz (pow_ne_zero j hw'))]
      rw [mul_inv_rev, inv_pow]
      ring
    _ = _ := by
      rw [prod_mul_distrib, one_grid_product hw hm _
          (mul_ne_zero (mul_ne_zero I_ne_zero hq) hz),
          one_grid_product hw.inv hm _ (mul_ne_zero (mul_ne_zero I_ne_zero hq)
            (inv_ne_zero hz)), mul_pow, mul_pow, mul_pow, mul_pow, hi, one_mul, hz', sq]

end GridProduct

section Interpolation

/-- The resolvent error can be made a polynomial quotient of the
advertised degree by cancellation at the imaginary pole. -/
theorem cancel_pole {P : Polynomial ℂ} {n : ℕ} (hn : 0 < n)
    (hp : P.natDegree ≤ n) (h : P.eval (-I) = 1) :
    ∃ Q : Polynomial ℂ, Q.natDegree ≤ n-1 ∧
        1-P = (1-C I*X)*Q := by
  have hd : X-C (-I) ∣ 1-P := dvd_iff_isRoot.mpr (by simp [IsRoot, h])
  obtain ⟨R,hR⟩ := hd
  have hr : R.natDegree ≤ n-1 := by
    by_cases hz : R = 0
    · simp [hz]
    have hf : (1-P).natDegree ≤ n :=
      (natDegree_sub_le _ _).trans (by simp [hp])
    rw [hR, natDegree_mul (X_sub_C_ne_zero _) hz, natDegree_X_sub_C] at hf
    omega
  refine ⟨C I*R,(natDegree_mul_le.trans ?_),?_⟩
  · simpa using hr
  · rw [hR, ← mul_assoc]
    have hii : C I * C I = (-1 : Polynomial ℂ) := by
      rw [← map_mul, I_mul_I, map_neg, map_one]
    rw [show (1-C I*X)*C I = X-C (-I) by
      rw [map_neg]
      linear_combination -X*hii]

/-- Double zero at a large scale, as required by the derivative
functional of a noncentral term. -/
theorem double_zero {a : ℂ} {P : Polynomial ℂ} (h : (X-C a)^2 ∣ P) :
    P.eval a = 0 ∧ P.derivative.eval a = 0 := by
  obtain ⟨Q,rfl⟩ := h
  simp [pow_two, derivative_mul]

/-- A normalized linear factor on the small interval. -/
theorem factor_bound {u x a : ℝ} (hx : x^2 ≤ u^2) :
    (x-a)^2 ≤ (1+u^2)*(1+a^2) := by
  nlinarith only [sq_nonneg (1+x*a), mul_le_mul_of_nonneg_right hx
      (show 0 ≤ 1+a^2 by positivity)]

theorem kernel_identity {a t : ℂ} (h : 1-I*t*a ≠ 0) :
    2*(1/(1-I*t*a))+a*(I*t/(1-I*t*a)^2) =
      1/(1-I*t*a)+1/(1-I*t*a)^2 := by
  field_simp
  ring

theorem degree_budget {A B D p h k K n d : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hD : 0 < D) (hp : 0 < p)
    (hk : 0 ≤ k) (hn : 0 < n) (hd : K*d < A)
    (hh : h ≤ d*n) (hcost : k*D*B ≤ 2*p*h)
    (hK : K*(D*B) = 2*p*(A+B)) :
    k < n ∧ k*(A+B) ≤ K*h := by
  have he : k*(A+B) ≤ K*h := by
    apply le_of_mul_le_mul_right _ (mul_pos hD hB)
    linear_combination (A+B)*hcost - h*hK
  have hpos : 0 < K := pos_of_mul_pos_left (hK.symm ▸ (by positivity : 0 < 2*p*(A+B)))
    (mul_pos hD hB).le
  refine ⟨?_,he⟩
  apply lt_of_mul_lt_mul_right _ hA.le
  linarith only [he, mul_nonneg hk hB.le, mul_le_mul_of_nonneg_left hh hpos.le,
     mul_lt_mul_of_pos_right hd hn]

theorem exponent_reserve {A K d n h : ℝ} (hn : 0 ≤ n) (hh : 0 ≤ h)
    (hd : d ≤ A) (hk : K*d ≤ A) (hcap : h ≤ d*n) :
    d*n ≤ n*A-(K-1)*h := by
  rcases le_total K 1 with he|he
  · linarith only [mul_le_mul_of_nonneg_left hd hn,
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) hh]
  · linarith only [mul_le_mul_of_nonneg_left hk hn,
      mul_le_mul_of_nonneg_left hcap (sub_nonneg.mpr he)]

end Interpolation

section Decay

/-- The tangent bound for the logarithm, used with D as the shape floor. -/
theorem log_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log y ≤ Real.log x+(y-x)/x := by
  have H := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at H
  rw [sub_div, div_self hx.ne']
  linarith only [H]

theorem log_lower {v : ℝ} (hv : 0 ≤ v) :
    v/(1+v) ≤ Real.log (1+v) := by
  have H := log_tangent (show 0 < 1+v by positivity) zero_lt_one
  rw [Real.log_one, show (1:ℝ)-(1+v) = -v by ring, neg_div] at H
  linarith

/-- A single noncentral term dominates the decay at the same variance
of a central term of shape D. -/
theorem one_decay {D d l x : ℝ} (hD : 0 < D) (hd : D ≤ d)
    (hl : 0 ≤ l) (hx : 0 ≤ x) :
    D*Real.log (1+(d+2*l)*x/D) ≤ d*Real.log (1+x)+2*l*x/(1+x) := by
  have hd' := hD.trans_le hd
  have ht := log_tangent (by positivity : 0 < 1+x)
    (by positivity : 0 < 1+(d+2*l)*x/D)
  have ht' := mul_le_mul_of_nonneg_left ht hD.le
  have he : D*((1+(d+2*l)*x/D-(1+x))/(1+x)) =
      (d-D)*(x/(1+x))+2*l*x/(1+x) := by
    field_simp
    ring
  rw [mul_add,he] at ht'
  linarith only [ht',mul_le_mul_of_nonneg_left (log_lower hx) (sub_nonneg.mpr hd)]

theorem weight_room {v w l : ℝ} (hv : 0 ≤ v) (hw : w ≤ 1)
    (hl : v+2*l ≤ w) : 2*l ≤ w*(1-v) := by
  linarith only [hl, mul_le_mul_of_nonneg_right hw hv]

theorem log_threshold {D d n t : ℝ} (hD : 0 < D)
    (hl : D/2*Real.log (1+t^2/D) ≤ d*n) :
    t^2 ≤ D*Real.exp (2*d*n/D) := by
  have h : Real.log (1+t^2/D) ≤ 2*d*n/D := by
    rw [le_div_iff₀ hD]
    linarith only [hl]
  have hu := Real.exp_le_exp.mpr h
  rw [Real.exp_log (by positivity : 0 < 1+t^2/D)] at hu
  rw [mul_comm D, ← div_le_iff₀ hD]
  linarith

end Decay

end GammaStability

#print axioms GammaStability.mode_sum
#print axioms GammaStability.grid_match
#print axioms GammaStability.one_grid_product
#print axioms GammaStability.two_factors
#print axioms GammaStability.grid_product
#print axioms GammaStability.cancel_pole
#print axioms GammaStability.double_zero
#print axioms GammaStability.factor_bound
#print axioms GammaStability.kernel_identity
#print axioms GammaStability.degree_budget
#print axioms GammaStability.exponent_reserve
#print axioms GammaStability.log_tangent
#print axioms GammaStability.log_lower
#print axioms GammaStability.one_decay
#print axioms GammaStability.weight_room
#print axioms GammaStability.log_threshold
