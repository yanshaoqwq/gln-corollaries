import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite identities and inequalities for SeparatedDedekind.md.
The complex analytic estimates and the number field input are on paper.
-/

noncomputable section
open Finset
open scoped Real
namespace SeparatedDedekind

/-- The exact geometric truncation in (9), in terms of w and r. -/
def cut (m : ℕ) (w r : ℂ) : ℂ :=
  w + ((1-w^2)/w) * ∑ i ∈ range m, (r/w)^i

theorem cut_identity (m : ℕ) {w r : ℂ} (hw : w ≠ 0) :
    (w-r)*cut m w r = 1-w*r - (1-w^2)*(r/w)^m := by
  have hg := geom_sum_mul (r/w) m
  have h : (w-r)/w = 1-r/w := by field_simp
  unfold cut
  rw [mul_add, ← mul_assoc (w-r) ((1-w^2)/w),
    show (w-r)*((1-w^2)/w) = (1-w^2)*((w-r)/w) by ring, h]
  linear_combination -(1-w^2) * hg

/-- Convex truncations at lengths M+l multiply the error by the weight polynomial. -/
theorem weighted_cut (M : ℕ) {w r : ℂ} (hw : w ≠ 0)
    (s : Finset ℕ) (q : ℕ → ℂ) (hq : ∑ l ∈ s, q l = 1) :
    (w-r)*(∑ l ∈ s, q l * cut (M+l) w r) =
    1-w*r - (1-w^2)*(r/w)^M * (∑ l ∈ s, q l * (r/w)^l) := by
  calc
    _ = ∑ l ∈ s, (q l * (1-w*r) - (1-w^2)*(r/w)^M * (q l * (r/w)^l)) := by
      rw [mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [← mul_assoc, mul_comm (w-r), mul_assoc, cut_identity _ hw, pow_add]
      ring
    _ = _ := by rw [sum_sub_distrib, ← sum_mul, hq, one_mul, ← mul_sum]

/-- Reflection cancels the rational main term after denominators are cleared. -/
theorem reflected_main {x y e : ℂ} (hx : 1+x ≠ 0)
    (hy : 1+y ≠ 0) (he : 1+e ≠ 0) (h : x*y = e^2) :
    let u := (1-x)/(1+x)
    let v := (1-y)/(1+y)
    let r := (1-e)/(1+e)
    (1-u*r)*(v-r) + (1-v*r)*(u-r) = 0 := by
  dsimp only
  field_simp
  linear_combination -8*h

/-- Signs of the three coefficients in (17), with j = a+1. -/
theorem coefficient_signs {θ : ℝ} (hθ : 0 < θ) (hπ : θ < π)
    (a : ℕ) (hl : a*θ ≤ π) (hr : π ≤ ((a:ℝ)+1)*θ) :
    0 < Real.sin θ ∧ 0 ≤ -Real.sin (((a:ℝ)+1)*θ) ∧ 0 ≤ Real.sin (a*θ) := by
  refine ⟨Real.sin_pos_of_pos_of_lt_pi hθ hπ, ?_,
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hl⟩
  rw [← Real.sin_sub_pi]
  apply Real.sin_nonneg_of_nonneg_of_le_pi <;> linarith

/-- Exact zero of (17) in polar coordinates after scaling out the radius. -/
theorem factor_root (θ : ℝ) (a : ℕ) :
    (Real.sin θ : ℂ) - Real.sin (((a:ℝ)+1)*θ) * (Complex.exp (θ * Complex.I))^a
      + Real.sin (a*θ) * (Complex.exp (θ * Complex.I))^(a+1) = 0 := by
  have expForm (l : ℕ) :
      Complex.exp (θ * Complex.I)^l =
        (Real.cos (l*θ) : ℂ) + (Real.sin (l*θ) : ℂ) * Complex.I := by
    rw [← Complex.exp_nat_mul, ← mul_assoc, Complex.exp_mul_I]
    push_cast
    rfl
  rw [expForm, expForm]
  push_cast
  have h : (Real.sin θ : ℂ) =
      Real.sin (((a:ℝ)+1)*θ) * (Real.cos (a*θ) : ℂ) -
      Real.cos (((a:ℝ)+1)*θ) * (Real.sin (a*θ) : ℂ) := by
    have e : Real.sin θ = Real.sin (((a:ℝ)+1)*θ) * Real.cos (a*θ) -
        Real.cos (((a:ℝ)+1)*θ) * Real.sin (a*θ) := by
      rw [← Real.sin_sub, show ((a:ℝ)+1)*θ - a*θ = θ by ring]
    exact_mod_cast e
  push_cast at h
  rw [h]
  ring

/-- Cubing cancels a factor, its first derivative, and its second derivative.
The triples encode value and the next two Taylor coefficients. -/
def jetMul (a b : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (a.1*b.1, a.1*b.2.1 + a.2.1*b.1, a.1*b.2.2 + a.2.1*b.2.1 + a.2.2*b.1)

theorem triple_root (a b : ℂ × ℂ × ℂ) (ha : a.1 = 0) :
    jetMul b (jetMul a (jetMul a a)) = (0,0,0) := by
  simp [jetMul, ha]

/-- D² A_j / A_j, with l=j-1, computed from D A_j / A_j and its derivative. -/
theorem second_ratio (l t : ℝ) (h : 1-t^2 ≠ 0) :
    ((1+2*l*t+t^2)/(1-t^2))^2 +
      (2*l*t*(1+t^2)+4*t^2)/(1-t^2)^2 =
    (1+6*l*t+(4*l^2+6)*t^2+6*l*t^3+t^4)/(1-t^2)^2 := by
  field_simp
  ring

/-- A polynomial with nonnegative coefficients has Euler derivative
at most its degree times its value on the positive axis. -/
theorem euler_bound (d : ℕ) {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    {t : ℝ} (ht : 0 ≤ t) :
    (∑ i ∈ range (d+1), (i:ℝ) * (a i * t^i)) ≤ d * ∑ i ∈ range (d+1), a i * t^i := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)) (mul_nonneg (ha i) (by positivity))

/-- The scalar part of (13), after bounding the numerator's log derivative. -/
theorem third_ratio {l t : ℝ} (hl : 0 ≤ l) (ht : 0 ≤ t) (ht' : t ≤ 1/4) :
    (1+2*l*t+t^2)/(1-t^2) + 4 + 4*t^2/(1-t^2) ≤ 7+3*(l+1)*t := by
  have hsq : t^2 ≤ 1/16 := by nlinarith
  have h : 0 < 1-t^2 := by linarith
  have h₁ : l*t*t^2 ≤ l*t*(1/16) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have h₂ : t*t^2 ≤ t*(1/16) :=
    mul_le_mul_of_nonneg_left hsq ht
  field_simp
  nlinarith [mul_nonneg hl ht]

theorem phase_margin {φ j t : ℝ} (hφ : φ ≤ 1/100) (hj : j*t*φ ≤ 1/100) :
    φ * (7 + 3*j*t) ≤ 1/10 := by linarith

/-- Scalar comparison after the power series phase estimate. -/
theorem one_term {A B C D lam : ℝ} (ha : 0 ≤ A) (hab : A ≤ B) (hc : C ≤ A)
    (hd : B-D ≤ B/10) (hl : 1 ≤ lam) :
    10*A ≤ 128*lam^2*D - C := by
  have h₁ : 0 ≤ D := by linarith
  have h₂ : 1 ≤ lam^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h₂ h₁]

theorem both_sides {a b y : ℝ} (hy : 1/2 ≤ y)
    (ha : -1 + 10*y ≤ a) (hb : -1 ≤ b) : 0 ≤ (a+b)/2 := by linarith

def charge (b v : ℝ) : ℝ := if b < v then b/v else 0

theorem total_charge {b v : ℝ} (hb : 0 < b) (n : ℕ) :
    (∑ i ∈ range n, charge (b/2^i) v) ≤ 2 ∧
    (b < v → (∑ i ∈ range n, charge (b/2^i) v) ≤ 2 * (b/v)) := by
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
    by_cases h : b < v
    · have hv : 0 < v := by linarith
      have h3 := h2 (by linarith)
      rw [charge, ite_eq_left h]
      have h4 : 2 * (b/2/v) = b/v := by ring
      have h5 := (div_lt_one hv).mpr h
      constructor <;> intros <;> linarith
    · rw [charge, ite_eq_right h]
      exact ⟨by linarith, fun h' => (h h').elim⟩

/-- A single scale controls the aggregate phase cost of a finite family. -/
theorem choose_scale {b : ℝ} (hb : 0 < b) {d : ℕ} (v : Fin d → ℝ) :
    ∃ i ≤ 2^19*d, (∑ j, charge (b/2^i) (v j)) ≤ 1/2^18 := by
  by_contra! hyp
  let n := 2^19*d+1
  have lower : (∑ _i ∈ range n, (1:ℝ)/2^18) <
      ∑ i ∈ range n, ∑ j, charge (b/2^i) (v j) := by
    refine sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by unfold n; omega)) ?_
    intro i hi
    exact hyp i (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [sum_comm (s := range n) (t := univ)] at lower
  have upper : (∑ j, ∑ i ∈ range n, charge (b/2^i) (v j)) ≤
      ∑ _j : Fin d, (2:ℝ) :=
    sum_le_sum fun j _ => (total_charge (v := v j) hb n).1
  have h := lower.trans_le upper
  simp only [sum_const, card_range, nsmul_eq_mul, card_univ, Fintype.card_fin, n] at h
  push_cast at h
  linarith

theorem degree_budget {M p cost : ℝ} (hp : 0 < p)
    (hm : M*p ≤ 1/200) (hc : cost*p ≤ 1024/2^18) :
    M + cost < 1/(100*p) := by
  rw [lt_div_iff₀ (by positivity)]
  linarith

theorem gamma_coefficient {x j : ℝ} (hx : 0 < x) (hx' : x ≤ 9/4) (hj : 1 ≤ j) :
    x^2 * (1+x/(2*j)) ≤ 128*(j+1)*(j+2) := by
  have h : x/(2*j) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hx₂ : x^2 ≤ 6 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg x)]

/-- A point in a prescribed disk loses at most one more thousandth. -/
theorem disk_loss {a b L η : ℝ} (ha : -(1/1000) ≤ a)
    (hb : |a-b| ≤ L*η) (he : L*η ≤ 1/1000) : -(1/500) ≤ b := by
  linarith [le_abs_self (a-b)]

theorem final_count {W N L : ℝ} (hN : 0 ≤ N) (hL : 10 ≤ L)
    (h : W/32 ≥ W/2 - L - 12*W/500 - 2*L*N) :
    W ≤ L^2*(1+N) := by
  have h₁ : 10*L ≤ L^2 := by nlinarith
  have h₂ := mul_le_mul_of_nonneg_right h₁ hN
  have h₃ : 0 ≤ L*N := mul_nonneg (by linarith) hN
  linarith

end SeparatedDedekind

#print axioms SeparatedDedekind.cut_identity
#print axioms SeparatedDedekind.weighted_cut
#print axioms SeparatedDedekind.reflected_main
#print axioms SeparatedDedekind.coefficient_signs
#print axioms SeparatedDedekind.factor_root
#print axioms SeparatedDedekind.triple_root
#print axioms SeparatedDedekind.second_ratio
#print axioms SeparatedDedekind.euler_bound
#print axioms SeparatedDedekind.third_ratio
#print axioms SeparatedDedekind.phase_margin
#print axioms SeparatedDedekind.one_term
#print axioms SeparatedDedekind.both_sides
#print axioms SeparatedDedekind.total_charge
#print axioms SeparatedDedekind.choose_scale
#print axioms SeparatedDedekind.degree_budget
#print axioms SeparatedDedekind.gamma_coefficient
#print axioms SeparatedDedekind.disk_loss
#print axioms SeparatedDedekind.final_count
