import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite polynomial arguments for NoncentralCompression.md. -/

noncomputable section
namespace NoncentralCompression
open Finset Polynomial Lagrange
open scoped Classical

variable {s : Finset ℝ} {f : ℝ[X]}

def delta (s : Finset ℝ) (x : ℝ) : ℝ := ∏ y ∈ s.erase x, (x-y)

theorem delta_ne (s : Finset ℝ) (x : ℝ) : delta s x ≠ 0 := by
  exact prod_ne_zero_iff.mpr fun _ hy => sub_ne_zero.mpr (mem_erase.mp hy).1.symm

theorem node_factor (h : ∀ x ∈ s, f.eval x = 0) : nodal s id ∣ f := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert x t hx ih =>
    obtain ⟨g, rfl⟩ := (dvd_iff_isRoot.mpr (show IsRoot f x from h x (by simp)))
    rw [nodal_insert_eq_nodal hx]
    refine mul_dvd_mul_left _ (ih ?_)
    intro y hy
    have H := h y (mem_insert_of_mem hy)
    rw [eval_mul, eval_sub, eval_X, eval_C] at H
    exact (mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr (by rintro rfl; contradiction))

theorem node_slope {g : ℝ[X]} {x : ℝ} (hx : x ∈ s) :
    (derivative (nodal s id * g)).eval x = delta s x * g.eval x := by
  have e : eval x (nodal s (id : ℝ → ℝ)) = 0 := eval_nodal_at_node (v := (id : ℝ → ℝ)) hx
  have d : eval x (derivative (nodal s (id : ℝ → ℝ))) = delta s x := by
    simpa [eval_nodal, delta] using
      (eval_nodal_derivative_eval_node_eq (v := (id : ℝ → ℝ)) hx)
  rw [derivative_mul, eval_add, eval_mul, eval_mul, d, e, zero_mul, add_zero]

theorem short_quotient {g : ℝ[X]}
    (h : (nodal s id * g).degree < ↑(2*s.card)) : g.degree < ↑s.card := by
  by_cases hg : g = 0
  · simp [hg]
  rw [degree_eq_natDegree (mul_ne_zero nodal_ne_zero hg),
    natDegree_mul nodal_ne_zero hg, natDegree_nodal] at h
  rw [degree_eq_natDegree hg]
  have h' : s.card + g.natDegree < 2*s.card := by exact_mod_cast h
  exact_mod_cast (show g.natDegree < s.card by omega)

/-- Independence of the value and derivative functionals at every finite set of nodes. -/
theorem hermite_kernel (hdeg : f.degree < ↑(2*s.card))
    (hv : ∀ x ∈ s, f.eval x = 0) (hd : ∀ x ∈ s, (derivative f).eval x = 0) :
    f = 0 := by
  obtain ⟨g, rfl⟩ := node_factor hv
  have hg : g = 0 := by
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero s (short_quotient hdeg)
    intro x hx
    have H := hd x hx
    rw [node_slope hx] at H
    exact (mul_eq_zero.mp H).resolve_left (delta_ne s x)
  rw [hg, mul_zero]

/-- Top coefficient when all the node values vanish. -/
theorem top_at_zeros (hs : 0 < s.card) (hdeg : f.degree < ↑(2*s.card))
    (hv : ∀ x ∈ s, f.eval x = 0) :
    f.coeff (2*s.card-1) = ∑ x ∈ s, (derivative f).eval x / delta s x ^ 2 := by
  obtain ⟨g, rfl⟩ := node_factor hv
  have hg := short_quotient hdeg
  have hg' : g.natDegree ≤ s.card-1 := by
    by_cases he : g = 0
    · simp [he]
    rw [degree_eq_natDegree he] at hg
    have : g.natDegree < s.card := by exact_mod_cast hg
    omega
  have hmon : (nodal s (id : ℝ → ℝ)).coeff s.card = 1 := by
    simpa using (nodal_monic (s := s) (v := (id : ℝ → ℝ))).coeff_natDegree
  rw [show 2*s.card-1 = s.card+(s.card-1) by omega,
    coeff_mul_add_eq_of_natDegree_le (le_of_eq natDegree_nodal) hg', hmon, one_mul,
    Lagrange.coeff_eq_sum (v := (id : ℝ → ℝ)) ((Set.injOn_id (↑s : Set ℝ))) hg]
  apply sum_congr rfl
  intro x hx
  rw [node_slope hx]
  change g.eval x / delta s x = _
  have := delta_ne s x
  field_simp

def interp (s : Finset ℝ) (f : ℝ[X]) :=
  Lagrange.interpolate s id (fun x => f.eval x)

/-- Hermite leading coefficient from values (via ordinary interpolation) and slopes. -/
theorem hermite_top (hs : 0 < s.card) (hdeg : f.degree < ↑(2*s.card)) :
    f.coeff (2*s.card-1) =
      ∑ x ∈ s, ((derivative f).eval x - (derivative (interp s f)).eval x) / delta s x ^ 2 := by
  have hi : (interp s f).degree < ↑s.card :=
    Lagrange.degree_interpolate_lt _ (Set.injOn_id (↑s : Set ℝ))
  have hv : ∀ x ∈ s, (f - interp s f).eval x = 0 := by
    intro x hx
    rw [eval_sub, sub_eq_zero]
    exact (Lagrange.eval_interpolate_at_node (fun x => f.eval x)
      (Set.injOn_id (↑s : Set ℝ)) hx).symm
  have hsub : (f - interp s f).degree < ↑(2*s.card) := by
    refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt hdeg (hi.trans_le ?_))
    exact_mod_cast (show s.card ≤ 2*s.card by omega)
  have hc : (interp s f).coeff (2*s.card-1) = 0 := by
    apply coeff_eq_zero_of_degree_lt
    exact hi.trans_le (by exact_mod_cast (show s.card ≤ 2*s.card-1 by omega))
  have H := top_at_zeros hs hsub hv
  simpa only [coeff_sub, hc, sub_zero, map_sub, eval_sub] using H

/-- The signed interpolation identity in (7), with all value terms in the
ordinary interpolant of X*f. -/
theorem signed_direction (hs : 0 < s.card) {n : ℕ} (hn : n+2 = 2*s.card)
    (hd : (X*f).degree < ↑(2*s.card)) :
    -f.coeff n = ∑ x ∈ s,
      (((derivative (interp s (X*f))).eval x - f.eval x) / delta s x ^ 2 +
       (-x / delta s x ^ 2) * (derivative f).eval x) := by
  have H := hermite_top hs hd
  rw [show 2*s.card-1 = n+1 by omega, coeff_X_mul] at H
  rw [H, ← sum_neg_distrib]
  apply sum_congr rfl
  intro x _
  rw [derivative_mul, derivative_X, one_mul, eval_add, eval_mul, eval_X]
  ring

theorem inward_slope (s : Finset ℝ) {x : ℝ} (hx : x ≠ 0) :
    x * (-x / delta s x ^ 2) < 0 := by
  rw [← mul_div_assoc, mul_neg, ← sq]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero hx))
    (sq_pos_of_ne_zero (delta_ne s x))

/-- Cancellation at a central scale. The inputs are the value and derivative
of the test polynomial at x. -/
theorem central_first (d x u y : ℝ) :
    -(d*x*u)*y + d*x*u*y = 0 := by ring

theorem central_second (d x u v y z : ℝ) :
    d*u^2/2*(y+x*z) + (v*y-d*x*u^2*z) =
      (v+d*u^2/2)*y - d*x*u^2/2*z := by ring

theorem central_direction (s : Finset ℝ) {d x u : ℝ}
    (hu : d*u^2/2 = 1/delta s x^2) (a y z : ℝ) :
    (a-1/delta s x^2+d*u^2/2)*y - d*x*u^2/2*z =
      a*y+(-x/delta s x^2)*z := by
  rw [show d*x*u^2/2 = x*(d*u^2/2) by ring, hu]
  ring

theorem interior_direction (s : Finset ℝ) {b : ℝ} (hb : 0 < b)
    (d x a y z : ℝ) :
    let u := -x/(b*delta s x^2)
    let v := a-d*x*u
    (v+d*x*u)*y+b*u*z = a*y+(-x/delta s x^2)*z := by
  dsimp
  have := delta_ne s x
  field_simp
  ring

/-- The evaluation and first derivative of a square vanish at every root. -/
theorem square_vanish {x : ℝ} (hx : f.eval x = 0) :
    (f^2).eval x = 0 ∧ (derivative (f^2)).eval x = 0 := by
  simp [pow_two, derivative_mul, hx]

def jet (d x b : ℝ) (f : ℝ[X]) : ℝ :=
  (d*x^2+2*b)*f.eval x + b*x*(derivative f).eval x

theorem jet_pow (d x b : ℝ) (j : ℕ) :
    jet d x b (X^j) = (d*x^2+(j+2:ℝ)*b)*x^j := by
  cases j with
  | zero => simp [jet]
  | succ j =>
    simp only [jet, derivative_X_pow, Nat.add_sub_cancel, eval_mul, eval_C,
      eval_pow, eval_X, Nat.cast_add, Nat.cast_one]
    rw [pow_succ]
    ring

theorem jet_square_zero (d x b : ℝ) (hx : f.eval x = 0) :
    jet d x b (f^2) = 0 := by
  simp [jet, (square_vanish hx).1, (square_vanish hx).2]

theorem nodal_square_degree (s : Finset ℝ) :
    (nodal s (id : ℝ → ℝ) ^ 2).natDegree = 2*s.card := by
  rw [natDegree_pow, natDegree_nodal]

/-- For a central input with more positive-mass locations than the candidate,
the test polynomial distinguishes the two moment functionals. -/
theorem obstruction {t : Finset ℝ} (h : s.card < t.card)
    (w : ℝ → ℝ) (hw : ∀ x ∈ t, 0 < w x) (d b : ℝ → ℝ) :
    let P := (nodal s (id : ℝ → ℝ)) ^ 2
    (∑ x ∈ s, jet (d x) x (b x) P) < ∑ x ∈ t, w x * P.eval x := by
  dsimp only
  have hz : (∑ x ∈ s, jet (d x) x (b x) (nodal s id ^ 2)) = 0 := by
    apply sum_eq_zero
    intro x hx
    exact jet_square_zero _ _ _ (eval_nodal_at_node (v := (id : ℝ → ℝ)) hx)
  rw [hz]
  obtain ⟨x, hxt, hxs⟩ : ∃ x ∈ t, x ∉ s := by
    by_contra! hall
    exact (not_lt_of_ge (card_le_card hall)) h
  apply sum_pos'
  · intro y hy
    rw [eval_pow]
    exact mul_nonneg (hw y hy).le (sq_nonneg _)
  · refine ⟨x, hxt, ?_⟩
    rw [eval_pow]
    refine mul_pos (hw x hxt) (sq_pos_of_ne_zero (eval_nodal_not_at_node ?_))
    intro y hy
    change x ≠ y
    rintro rfl
    exact hxs hy

/-- The divided-change Jacobian needs no derivative at zero. -/
theorem kernel_without_zero_slope (hdeg : (X*f).degree < ↑(2*s.card))
    (hv : ∀ x ∈ s, f.eval x = 0)
    (hd : ∀ x ∈ s, x ≠ 0 → (derivative f).eval x = 0) : f = 0 := by
  apply (mul_eq_zero.mp (hermite_kernel hdeg ?_ ?_)).resolve_left X_ne_zero
  · intro x hx
    rw [eval_mul, hv x hx, mul_zero]
  · intro x hx
    rw [derivative_mul, derivative_X, one_mul, eval_add, eval_mul, eval_X, hv x hx]
    by_cases h : x = 0
    · rw [h, zero_mul, add_zero]
    · rw [hd x hx h, mul_zero, add_zero]

/-- A feasible central speed exists with either sign of the input scale. -/
theorem central_speed (s : Finset ℝ) {x d : ℝ} (hx : x ≠ 0) (hd : 0 < d) :
    ∃ u : ℝ, 0 < d*x*u ∧ d*u^2/2 = 1 / delta s x ^ 2 := by
  have he := delta_ne s x
  let r := Real.sqrt (2/(d*delta s x^2))
  have hp : 0 < r := by unfold r; positivity
  have hs : d*r^2/2 = 1 / delta s x ^ 2 := by
    unfold r
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  rcases hx.lt_or_gt with hn|hn
  · exact ⟨-r, mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hd hn) (neg_neg_of_pos hp),
      by rw [neg_sq, hs]⟩
  · exact ⟨r, mul_pos (mul_pos hd hn) hp, hs⟩

theorem central_jacobian {d x u : ℝ} (h : 0 < d*x*u)
    {y z : ℝ} (hv : y = 0) (hu : d*u*y-d*x*u*z = 0) : y = 0 ∧ z = 0 := by
  rw [hv, mul_zero, zero_sub, neg_eq_zero] at hu
  exact ⟨hv, (mul_eq_zero.mp hu).resolve_left h.ne'⟩

theorem interior_jacobian {d x b : ℝ} (h : 0 < b)
    {y z : ℝ} (hv : y = 0) (hu : d*x*y+b*z = 0) : y = 0 ∧ z = 0 := by
  rw [hv, mul_zero, zero_add] at hu
  exact ⟨hv, (mul_eq_zero.mp hu).resolve_left h.ne'⟩

/-- Algebra in (10) and (11) for the common Fourier variable. -/
theorem frequency {q : ℝ} (h : 0 < q) (hh : q < 1) :
    let y := 2*q/(1-q^2)
    let H := (1-q^2)/(1+q^2)
    y^2 * H = 4*q^2/(1-q^4) ∧ y^2/(1+y^2) ≥ q^2 := by
  dsimp
  have hq : 0 < 1-q^2 := by nlinarith
  constructor
  · rw [show 1-q^4 = (1-q^2)*(1+q^2) by ring]
    field_simp
    ring
  · apply (le_div_iff₀ (by positivity)).mpr
    field_simp
    nlinarith [mul_nonneg hq.le (show 0 ≤ 3+q^2 by positivity)]

theorem stationary {q D : ℝ} (hq : 0 < q) (hu : q < 1) (hd : 0 < D) :
    let a := 1/(1+2*D*q^2/(1-q^4))
    2*(1-a)*(1-q^4) = 4*D*a*q^2 := by
  dsimp
  have h : 0 < 1-q^4 := sub_pos.mpr (pow_lt_one₀ hq.le hu (by decide))
  field_simp
  ring

theorem gaussian_base {r : ℝ} (hr : 0 < r) (he : r^2 = (1-r)/(1+r)) :
    r^3+r^2+r = 1 := by
  have H := (eq_div_iff (by positivity : (1+r:ℝ) ≠ 0)).mp he
  linarith

/-- Polynomial in the time variable for a moving scale and mass, where
g is a primitive of d*X*f. -/
def moving (g f y b : ℝ[X]) := g.comp y + b * f.comp y

theorem moving_first {g y b : ℝ[X]} {d : ℝ} (hg : derivative g = C d * X * f) :
    (derivative (moving g f y b)).eval 0 =
      (d * y.eval 0 * (derivative y).eval 0 + (derivative b).eval 0) * f.eval (y.eval 0)
        + b.eval 0 * (derivative y).eval 0 * (derivative f).eval (y.eval 0) := by
  simp only [moving, map_add, derivative_mul, derivative_comp, hg, eval_add,
    eval_mul, eval_comp, eval_C, eval_X]
  ring

theorem central_path {g : ℝ[X]} {d : ℝ} (hg : derivative g = C d * X * f)
    (x u v : ℝ) :
    let y : ℝ[X] := C x - C u * X
    let b : ℝ[X] := C (d*x*u) * X + C v * (X*X)
    let a := moving g f y b
    (derivative a).eval 0 = 0 ∧
    (derivative (derivative a)).eval 0 / 2 =
      (v+d*u^2/2)*f.eval x - d*x*u^2/2*(derivative f).eval x := by
  dsimp only
  constructor
  · rw [moving_first hg]
    simp [derivative_mul]
  · simp only [moving, map_add, map_sub, derivative_mul, derivative_comp,
      hg, derivative_X, derivative_C, map_zero, eval_add, eval_sub,
      eval_mul, eval_comp, eval_C, eval_X, eval_zero, eval_one, mul_zero, zero_mul,
      sub_zero, one_mul, mul_one, add_zero, zero_add]
    ring

theorem interior_path {g : ℝ[X]} {d : ℝ} (hg : derivative g = C d * X * f)
    (x b u v : ℝ) :
    let y : ℝ[X] := C x + C u * (X*X)
    let m : ℝ[X] := C b + C v * (X*X)
    let a := moving g f y m
    (derivative a).eval 0 = 0 ∧
    (derivative (derivative a)).eval 0 / 2 =
      (v+d*x*u)*f.eval x + b*u*(derivative f).eval x := by
  dsimp only
  constructor
  · rw [moving_first hg]
    simp [derivative_mul]
  · simp only [moving, map_add, derivative_mul, derivative_comp, hg,
      derivative_X, derivative_C, eval_add,
      eval_mul, eval_comp, eval_C, eval_X, eval_one, mul_zero, zero_mul,
      one_mul, mul_one, add_zero, zero_add]
    ring

end NoncentralCompression

#print axioms NoncentralCompression.delta_ne
#print axioms NoncentralCompression.node_factor
#print axioms NoncentralCompression.node_slope
#print axioms NoncentralCompression.short_quotient
#print axioms NoncentralCompression.hermite_kernel
#print axioms NoncentralCompression.top_at_zeros
#print axioms NoncentralCompression.hermite_top
#print axioms NoncentralCompression.signed_direction
#print axioms NoncentralCompression.inward_slope
#print axioms NoncentralCompression.central_first
#print axioms NoncentralCompression.central_second
#print axioms NoncentralCompression.central_direction
#print axioms NoncentralCompression.interior_direction
#print axioms NoncentralCompression.square_vanish
#print axioms NoncentralCompression.jet_pow
#print axioms NoncentralCompression.jet_square_zero
#print axioms NoncentralCompression.nodal_square_degree
#print axioms NoncentralCompression.obstruction
#print axioms NoncentralCompression.kernel_without_zero_slope
#print axioms NoncentralCompression.central_speed
#print axioms NoncentralCompression.central_jacobian
#print axioms NoncentralCompression.interior_jacobian
#print axioms NoncentralCompression.frequency
#print axioms NoncentralCompression.stationary
#print axioms NoncentralCompression.gaussian_base
#print axioms NoncentralCompression.moving_first
#print axioms NoncentralCompression.central_path
#print axioms NoncentralCompression.interior_path
