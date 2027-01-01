import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Selected results for GammaCompression.md. The number of nodes, positions,
shapes and order in the interpolation and descent arguments are arbitrary.
-/

noncomputable section
namespace GammaCompression

section Jacobian

open Matrix

/-- Jacobian of consecutive power sums starting at power b+2. -/
def jac {n : ℕ} (b : ℕ) (c x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  .of fun j i => ((j.val : ℝ)+b+2)*c i*x i^(b+j.val+1)

theorem jac_factor {n : ℕ} (b : ℕ) (c x : Fin n → ℝ) :
    jac b c x = diagonal (fun j => ((j.val : ℝ)+b+2)) *
      (vandermonde x)ᵀ * diagonal (fun i => c i*x i^(b+1)) := by
  ext j i
  simp only [jac, of_apply, mul_diagonal, diagonal_mul, transpose_apply, vandermonde_apply]
  rw [show b+j.val+1 = j.val+(b+1) by omega, pow_add]
  ring

theorem jac_nonsingular {n : ℕ} (b : ℕ) {c x : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hx : ∀ i, x i ≠ 0) (h : Function.Injective x) :
    (jac b c x).det ≠ 0 := by
  rw [jac_factor, det_mul, det_mul, det_transpose, det_diagonal, det_diagonal]
  refine mul_ne_zero (mul_ne_zero ?_ (det_vandermonde_ne_zero_iff.mpr h)) ?_
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => by positivity
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (hc i).ne' (pow_ne_zero _ (hx i))

end Jacobian

section Direction

open Polynomial Finset

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {x c : ι → ℝ}

def denom (s : Finset ι) (x : ι → ℝ) (i : ι) := ∏ j ∈ s.erase i, (x i-x j)

def velocity (s : Finset ι) (c x : ι → ℝ) (i : ι) := -1/(c i*x i*denom s x i)

theorem leading_sum (h : Set.InjOn x s) {j : ℕ} (hj : j < s.card) :
    ∑ i ∈ s, x i^j / denom s x i = if j = s.card-1 then 1 else 0 := by
  have hp : (X^j : Polynomial ℝ).degree < s.card := by
    rw [degree_X_pow]
    exact_mod_cast hj
  have H := Lagrange.coeff_eq_sum h hp
  simpa [denom, coeff_X_pow, eq_comm] using H.symm

/-- Compute the directional derivative of each weighted power sum. -/
theorem along_velocity (h : Set.InjOn x s)
    (hc : ∀ i ∈ s, 0 < c i) (hx : ∀ i ∈ s, x i ≠ 0) {j : ℕ} (hj : j < s.card) :
    HasDerivAt (fun t => ∑ i ∈ s, c i*(x i+t*velocity s c x i)^(j+2))
      (if j = s.card-1 then -((j:ℝ)+2) else 0) 0 := by
  have step (i : ι) (hi : i ∈ s) :
      HasDerivAt (fun t => c i*(x i+t*velocity s c x i)^(j+2))
        (-((j:ℝ)+2)*(x i^j / denom s x i)) 0 := by
    have hp := ((hasDerivAt_id' (0:ℝ)).mul_const (velocity s c x i)).const_add (x i)
    convert (hp.pow (j+2)).const_mul (c i) using 1
    simp only [Nat.cast_add, Nat.cast_ofNat, show j+2-1 = j+1 by omega,
      zero_mul, add_zero, one_mul, pow_succ]
    have hci := (hc i hi).ne'
    have hxi := hx i hi
    have hd : denom s x i ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro l hl
      obtain ⟨hl',hl''⟩ := mem_erase.mp hl
      exact sub_ne_zero.mpr fun e => hl' (h hl'' hi e.symm)
    unfold velocity
    field_simp
  have total := HasDerivAt.fun_sum step
  rw [← Finset.mul_sum, leading_sum h hj] at total
  split_ifs at total ⊢ <;> simpa using total

theorem preserve_powers {n : ℕ} (hs : s.card = n+2) (h : Set.InjOn x s)
    (hc : ∀ i ∈ s, 0 < c i) (hx : ∀ i ∈ s, x i ≠ 0) {j : ℕ} (hj : j ≤ n) :
    HasDerivAt (fun t => ∑ i ∈ s, c i*(x i+t*velocity s c x i)^(j+2)) 0 0 := by
  have H := along_velocity h hc hx (show j < s.card by omega)
  rw [ite_eq_right (show j ≠ s.card-1 by omega)] at H
  exact H

theorem descend_power {n : ℕ} (hs : s.card = n+2) (h : Set.InjOn x s)
    (hc : ∀ i ∈ s, 0 < c i) (hx : ∀ i ∈ s, x i ≠ 0) :
    HasDerivAt (fun t => ∑ i ∈ s, c i*(x i+t*velocity s c x i)^(n+3))
      (-((n:ℝ)+3)) 0 := by
  have H := along_velocity h hc hx (show n+1 < s.card by omega)
  rw [ite_eq_left (show n+1 = s.card-1 by omega)] at H
  push_cast at H
  rw [show (n:ℝ)+1+2 = n+3 by ring] at H
  exact H

theorem positive_cap {i : ι} (hc : 0 < c i) (hx : 0 < x i)
    (hh : ∀ j ∈ s.erase i, x j < x i) : velocity s c x i < 0 := by
  have hd : 0 < denom s x i := Finset.prod_pos fun j hj => sub_pos.mpr (hh j hj)
  exact div_neg_of_neg_of_pos (by norm_num) (mul_pos (mul_pos hc hx) hd)

theorem negative_cap {i : ι} (hi : i ∈ s) (hc : 0 < c i) (hx : x i < 0)
    (hh : ∀ j ∈ s.erase i, x i < x j) {n : ℕ}
    (hs : s.card = n+2) (ho : Odd n) : 0 < velocity s c x i := by
  have he : Even (s.erase i).card := by
    rw [card_erase_of_mem hi, hs, show n+2-1 = n+1 by omega]
    exact ho.add_one
  have hd : 0 < denom s x i := by
    unfold denom
    conv_rhs =>
      arg 2
      ext j
      rw [← neg_sub (x j) (x i)]
    rw [Finset.prod_neg, he.neg_one_pow, one_mul]
    exact Finset.prod_pos fun j hj => sub_pos.mpr (hh j hj)
  exact div_pos_of_neg_of_neg (by norm_num)
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc hx) hd)

end Direction

section Peak

open Set

def H (q : ℝ) : ℝ := (1-q^2)/(1+q^2)

def freq (q : ℝ) : ℝ := 2*q/(1-q^2)

theorem change_variable {q : ℝ} (h : 0 ≤ q) (hu : q < 1) :
    H q ^ 2 * (1+freq q ^ 2) = 1 ∧ 0 < H q ∧ H q ≤ 2*(1-q) := by
  have hp : 0 < 1-q^2 := by nlinarith
  unfold H freq
  refine ⟨?_, div_pos hp (by positivity), ?_⟩
  · field_simp
    ring
  · apply (div_le_iff₀ (by positivity : 0 < 1+q^2)).mpr
    linarith only [mul_nonneg (show 0 ≤ 1-q by linarith)
      (show 0 ≤ 1-q+2*q^2 by nlinarith)]

theorem freq_derivative {q : ℝ} (h : 0 ≤ q) (hu : q < 1) :
    HasDerivAt freq (2*(1+q^2)/(1-q^2)^2) q := by
  have hp : 1-q^2 ≠ 0 := by nlinarith
  have hx := hasDerivAt_id' q
  unfold freq
  convert (hx.const_mul 2).div ((hx.pow 2).const_sub 1) hp using 1
  simp only [Pi.pow_apply]
  ring

theorem substitution {q : ℝ} (h : 0 ≤ q) (hu : q < 1) :
    freq q * H q * (2*(1+q^2)/(1-q^2)^2) = 4*q/(1-q^2)^2 := by
  have hp : 1-q^2 ≠ 0 := by nlinarith
  unfold freq H
  field_simp
  ring

theorem logH_derivative {q : ℝ} (h : 0 ≤ q) (hu : q < 1) :
    HasDerivAt (fun z => Real.log (H z)) (-(4*q)/(1-q^4)) q := by
  have hp : 0 < 1-q^2 := by nlinarith
  have h1 : 1-q^4 = (1-q^2)*(1+q^2) := by ring
  have hx := (hasDerivAt_id' q).pow 2
  unfold H
  convert (((hx.const_sub 1).div (hx.const_add 1)
    (by positivity : 1+q^2 ≠ 0)).log (by positivity : (1-q^2)/(1+q^2) ≠ 0)) using 1
  simp only [Pi.div_apply, Pi.pow_apply]
  rw [h1]
  field_simp
  ring

private theorem compare {a b : ℝ} {f d : ℝ → ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (d x) x)
    (hd : ∀ x ∈ Icc a b, 0 ≤ d x) : f a ≤ f b := by
  have h := monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Icc a b)
    (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hf s (interior_subset hs)).hasDerivWithinAt)
    (fun s hs => hd s (interior_subset hs))
  exact h (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

theorem logH_bound {q : ℝ} (hq : 0 ≤ q) (hu : q < 1) :
    Real.log (H q) ≤ -2*q^2 := by
  have h := compare hq (f := fun z => -(Real.log (H z)+2*z^2))
      (d := fun z => -(-(4*z)/(1-z^4)+4*z)) (by
    intro z hz
    have hl := logH_derivative hz.1 (hz.2.trans_lt hu)
    convert (hl.add (((hasDerivAt_id' z).pow 2).const_mul 2)).neg using 1
    ring) (by
    intro z hz
    have hp : 0 < 1-z^4 := sub_pos.mpr (pow_lt_one₀ hz.1 (hz.2.trans_lt hu) (by decide))
    have h0 := hz.1
    field_simp
    linarith only [show 0 ≤ z^5 by positivity])
  simp [H] at h ⊢
  linarith

def profile (B M q : ℝ) := B*Real.log q+M*Real.log (H q)

theorem profile_derivative (B M : ℝ) {q : ℝ} (hq : 0 < q) (hu : q < 1) :
    HasDerivAt (profile B M) ((B*(1-q^4)-4*M*q^2)/(q*(1-q^4))) q := by
  have hp : 0 < 1-q^4 := sub_pos.mpr (pow_lt_one₀ hq.le hu (by decide))
  unfold profile
  convert ((Real.hasDerivAt_log hq.ne').const_mul B).add
    ((logH_derivative hq.le hu).const_mul M) using 1
  field_simp
  ring

theorem profile_max {B M r q : ℝ} (hB : 0 < B) (hM : 0 < M)
    (hr : 0 < r) (hr' : r < 1) (hq : 0 < q) (hq' : q < 1)
    (hs : B*(1-r^4) = 4*M*r^2) :
    profile B M q ≤ profile B M r := by
  let d := fun z : ℝ => (B*(1-z^4)-4*M*z^2)/(z*(1-z^4))
  have mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
      B*(1-y^4)-4*M*y^2 ≤ B*(1-x^4)-4*M*x^2 := by
    exact sub_le_sub (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (pow_le_pow_left₀ hx hxy 4) _) hB.le)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy 2) (by positivity))
  rcases le_total q r with h|h
  · apply compare h (d := d)
    · exact fun x hx => profile_derivative B M (hq.trans_le hx.1) (hx.2.trans_lt hr')
    · intro x hx
      have hp := hq.trans_le hx.1
      have hp' : 0 < 1-x^4 := sub_pos.mpr (pow_lt_one₀ hp.le (hx.2.trans_lt hr') (by decide))
      exact div_nonneg (by linarith only [hs, mono hp.le hx.2]) (by positivity)
  · apply neg_le_neg_iff.mp
    apply compare h (d := fun x => -d x) (f := fun x => -profile B M x)
    · exact fun x hx => (profile_derivative B M (hr.trans_le hx.1) (hx.2.trans_lt hq')).neg
    · intro x hx
      have hp := hr.trans_le hx.1
      have hp' : 0 < 1-x^4 := sub_pos.mpr (pow_lt_one₀ hp.le (hx.2.trans_lt hq') (by decide))
      exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
        (by linarith only [hs, mono hr.le hx.1]) (by positivity))

theorem peak_value {D A B r : ℝ} (hn : A+B = 1)
    (he : Real.log r = D*Real.log (H r)) :
    profile B (D*A) r = Real.log r := by
  unfold profile
  linear_combination (Real.log r)*hn - A*he

end Peak

section Gram

/-- The rational identity of (21), before summing over atoms. -/
theorem gram_entry {s t a : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (1:ℂ)/((1-Complex.I*s*a)*(1+Complex.I*t*a)) =
    (s/(1-Complex.I*s*a)+t/(1+Complex.I*t*a))/((s:ℂ)+t) := by
  have h1 : (1:ℂ)-Complex.I*s*a ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr
  have h2 : (1:ℂ)+Complex.I*t*a ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr
  have h3 : (s:ℂ)+t ≠ 0 := by exact_mod_cast (show s+t ≠ 0 by positivity)
  generalize hu : (1:ℂ)-Complex.I*s*a = u at h1 ⊢
  generalize hv : (1:ℂ)+Complex.I*t*a = v at h2 ⊢
  field_simp
  rw [← hu, ← hv]
  ring

theorem floor_weight {D m r u : ℝ} (hD : 0 < D) (hm : 0 < m)
    (hr : 0 < r) (h : r^2 ≤ 4*D*m) (hu : 1 ≤ u) :
    1/(4*m) ≤ D*u^2/r^2 := by
  field_simp
  nlinarith only [h, mul_le_mul_of_nonneg_left
    (show (1:ℝ) ≤ u^2 by nlinarith) (show 0 ≤ 4*D*m by positivity)]

/-- The noncentral scale contributes two outer products in addition to
the central part. Its column space uses only two columns. -/
theorem gram_double {s t a : ℝ} (hs : 0 < s) (ht : 0 < t)
    {x y : ℂ} (hx : x = 1/(1-Complex.I*s*a)) (hy : y = 1/(1+Complex.I*t*a)) :
    (s*x^2+t*y^2)/((s:ℂ)+t) = x^2*y+x*y^2-x*y := by
  have hxy : ((s:ℂ)*x+t*y)/((s:ℂ)+t) = x*y := by
    rw [hx, hy, div_mul_div_comm, one_mul, gram_entry hs ht]
    simp only [mul_one_div]
  have h3 : (s:ℂ)+t ≠ 0 := by exact_mod_cast (show s+t ≠ 0 by positivity)
  rw [div_eq_iff h3] at hxy ⊢
  linear_combination (x+y)*hxy

theorem cost_rank {ι κ : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ]
    (v w : κ → ι → ℂ) (A : Matrix ι ι ℂ)
    (hA : ∀ i j, A i j = ∑ a, v a i * w a j) :
    A.rank ≤ Fintype.card κ := by
  let V : Matrix ι κ ℂ := .of fun i a => v a i
  let W : Matrix κ ι ℂ := .of fun a j => w a j
  have hm : A = V * W := by
    ext i j
    exact hA i j
  rw [hm]
  exact (Matrix.rank_mul_le_left _ _).trans V.rank_le_card_width

/-- The rational Markov step on a short interval after dividing by
the local minimum of the denominator. -/
theorem rational_step {m S u v : ℝ} (hm : 1 ≤ m) (hS : 0 ≤ S)
    (hu : u ≤ 16*m^3*3*S) (hv : v ≤ 2*m*S) :
    u+v ≤ 50*m^3*S := by
  have hm' : m ≤ m^3 := by
    nlinarith [mul_nonneg (show 0 ≤ m by linarith) (show 0 ≤ m^2-1 by nlinarith)]
  linarith only [hu, hv, mul_le_mul_of_nonneg_right hm' hS]

theorem lower_bound {C m D S e : ℝ}
    (hc : 0 < C) (hm : 0 < m) (hD : 0 < D)
    (hl : 1/(68*m^2*C^2) ≤ S/D) (hs : S ≤ 800*m^3*e) :
    D/(54400*m^5*C^2) ≤ e := by
  have h := hl.trans (div_le_div_of_nonneg_right hs hD.le)
  field_simp at h ⊢
  linarith only [h]

end Gram

/-- In the explicit two-cap example no integer multiplicity fits the
rescaled small-coordinate bounds with a single location. -/
theorem cap_obstruction {p q x : ℝ} {k : ℕ}
    (hp : 5 ≤ p) (hp' : p ≤ 5 + 49/1000000)
    (hq : 9 - 49/1000 ≤ q) (hq' : q ≤ 9 + 49/1000)
    (h2 : p = k*x^2) (h3 : q = k*x^3) : False := by
  have he : p^3 = (k:ℝ)*q^2 := by rw [h2,h3]; ring
  have pl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5) hp 3
  have pu := pow_le_pow_left₀ (by linarith : 0 ≤ p) hp' 3
  have ql := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9-49/1000) hq 2
  have qu := pow_le_pow_left₀ (by linarith : 0 ≤ q) hq' 2
  rcases le_or_gt k 1 with h|h
  · have hh : (k:ℝ) ≤ 1 := by exact_mod_cast h
    linarith only [he, pl, qu, mul_le_mul_of_nonneg_right hh (sq_nonneg q)]
  · have hh : (2:ℝ) ≤ k := by exact_mod_cast h
    linarith only [he, pu, ql, mul_le_mul_of_nonneg_right hh (sq_nonneg q)]

end GammaCompression

#print axioms GammaCompression.jac_factor
#print axioms GammaCompression.jac_nonsingular
#print axioms GammaCompression.leading_sum
#print axioms GammaCompression.along_velocity
#print axioms GammaCompression.preserve_powers
#print axioms GammaCompression.descend_power
#print axioms GammaCompression.positive_cap
#print axioms GammaCompression.negative_cap
#print axioms GammaCompression.change_variable
#print axioms GammaCompression.freq_derivative
#print axioms GammaCompression.substitution
#print axioms GammaCompression.logH_derivative
#print axioms GammaCompression.logH_bound
#print axioms GammaCompression.profile_derivative
#print axioms GammaCompression.profile_max
#print axioms GammaCompression.peak_value
#print axioms GammaCompression.gram_entry
#print axioms GammaCompression.floor_weight
#print axioms GammaCompression.gram_double
#print axioms GammaCompression.cost_rank
#print axioms GammaCompression.rational_step
#print axioms GammaCompression.lower_bound
#print axioms GammaCompression.cap_obstruction
