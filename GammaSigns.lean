import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
Finite identities and comparison steps for GammaSigns.md.
The conditional moment equations and analytic expansions are inputs.
-/

noncomputable section
namespace GammaSigns

section Slice

theorem two_scales {a b c l : ℝ} (hab : a ≠ b) (h : c = a*l) (k : c = b*l) : c = 0 := by
  have e : (a-b)*l = 0 := by linear_combination k - h
  rw [(mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hab), mul_zero] at h
  exact h

/-- The triangular system (9), including the two marked covariances.
Here x,y,z,t refer to NN, YN, NY, YY in this order. -/
theorem marked_covariances {a b x y z t p q r s : ℝ}
    (hab : a ≠ b) (xa : x = a*p) (xb : x = b*p)
    (ya : y = a*q+x) (yb : y = b*q)
    (za : z = a*r) (zb : z = b*r+x)
    (ta : t = a*s+z) (tb : t = b*s+y) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ t = 0 := by
  have hx := two_scales hab xa xb
  rw [hx, add_zero] at ya zb
  have hy := two_scales hab ya yb
  have hz := two_scales hab za zb
  rw [hz, add_zero] at ta
  rw [hy, add_zero] at tb
  exact ⟨hx, hy, hz, two_scales hab ta tb⟩

variable {ι : Type*} [Fintype ι]

/-- Once groups are uncorrelated, constancy of the linear combination
forces zero variance in each active group. -/
theorem group_rigidity (a V : ι → ℝ) (hv : ∀ i, 0 ≤ V i)
    (hs : ∑ i, (a i)^2*V i = 0) (j : ι) (ha : a j ≠ 0) : V j = 0 := by
  by_contra h
  have hpos : 0 < ∑ i, (a i)^2*V i :=
    Finset.sum_pos' (fun i _ => mul_nonneg (sq_nonneg _) (hv i))
      ⟨j, Finset.mem_univ j, mul_pos (sq_pos_of_ne_zero ha) (lt_of_le_of_ne (hv j) (Ne.symm h))⟩
  exact hpos.ne' hs

theorem singular_contradiction (d l m n : ι → ℝ) (hm : ∀ i, m i = d i+l i)
    (hn : ∀ i, n i = l i)
    (radial : ∑ i, m i = (∑ i, d i) - 1 + ∑ i, n i) : False := by
  simp_rw [hm, hn, Finset.sum_add_distrib] at radial
  linarith

/-- Strict Jensen via the exact tangent error of the reciprocal. -/
theorem reciprocal_error {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    1/y-(x-y)/y^2 < 1/x := by
  have he : 1/x-(1/y-(x-y)/y^2) = (x-y)^2/(x*y^2) := by field_simp; ring
  exact sub_pos.mp (he.symm ▸ div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by positivity))

theorem posterior_shift {d l n : ℝ} (hd : 0 < d) (hl : 0 < l) (hn : 0 ≤ n)
    (hj : l*(d+l)/(d+n) < n) : l < n := by
  have h := (div_lt_iff₀ (show 0 < d+n by positivity)).mp hj
  by_contra! hle
  exact (not_lt.mpr (mul_le_mul hle (by linarith : d+n ≤ d+l) (by positivity) hl.le)) h

theorem group_split {d f v : ℝ} (hd : 0 < d) (hf : 0 < f) (hv : 0 < v) :
    -(d*f)*v < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hd hf)) hv

end Slice

section Stability

theorem gamma_skew_gap (d l : ℝ) :
    (d+2*l)^3-d*(d+3*l)^2 = l^2*(3*d+8*l) := by ring

theorem gamma_fourth_gap (d l : ℝ) :
    (d+2*l)^2-d*(d+4*l) = 4*l^2 := by ring

theorem shift_second {d : ℝ} (hd : 0 < d) (f : ℝ) :
    f/d - f/(d+1) = f/(d*(d+1)) := by field_simp; ring

theorem central_branch {x y : ℝ} (hx : 1 < x) (hy : x < y) :
    y/(y-1)^2 < x/(x-1)^2 := by
  rw [div_lt_div_iff₀ (by exact sq_pos_of_pos (by linarith : 0 < y-1))
    (by exact sq_pos_of_pos (by linarith : 0 < x-1))]
  have h : 1 < x*y := by nlinarith
  linarith [mul_pos (sub_pos.mpr hy) (sub_pos.mpr h)]

theorem score_bounds {x e w : ℝ} (he : 0 ≤ e) (hw : 0 ≤ w)
    (hx : x^2 ≤ w*(1-2*e)) :
    (1+2*e)*x^2 ≤ ((1+e)*x)^2 ∧ ((1+e)*x)^2 ≤ w := by
  constructor
  · linarith [mul_nonneg (sq_nonneg e) (sq_nonneg x)]
  have h : (1+e)^2*(1-2*e) ≤ 1 := by
    linarith [mul_nonneg (sq_nonneg e) (show 0 ≤ 3+2*e by linarith)]
  rw [mul_pow]
  calc
    _ ≤ (1+e)^2*(w*(1-2*e)) := mul_le_mul_of_nonneg_left hx (sq_nonneg _)
    _ = w*((1+e)^2*(1-2*e)) := by ring
    _ ≤ w := by simpa using mul_le_mul_of_nonneg_left h hw

/-- The quadratic bound on the differential remainder in (17). -/
theorem score_gap {x e : ℝ} (he : 0 ≤ e) (hx : x^2 ≤ 1-2*e) :
    (1-x)^2 ≤ 2*(1-(1+e)*x) := by
  have h : x ≤ 1 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left h he]

theorem score_upper_factor (y : ℝ) :
    let e := (1-y^2)/2
    3*(1+2*e)*y^2-2*((1+e)*y)^2-4*(1+e)*y+3 =
      (1-y)^3*(y^3+3*y^2+6*y+6)/2 := by dsimp; ring

theorem score_upper {x e y : ℝ} (he : 0 ≤ e) (hy : 0 ≤ y) (hyy : y ≤ 1)
    (hxy : x ≤ y) (rel : e = (1-y^2)/2) :
    0 ≤ 3*(1+2*e)*x^2-2*((1+e)*x)^2-4*(1+e)*x+3 := by
  have hh : e ≤ 1/2 := by nlinarith
  have hp : 0 ≤ 1+2*e-2*e^2 := by nlinarith
  have l : 0 < 4*(1+e)-(1+2*e-2*e^2)*(x+y) := by
    linarith [mul_le_mul_of_nonneg_left (show x+y ≤ 2 by linarith) hp, sq_nonneg e]
  have h₁ := score_upper_factor y
  dsimp only at h₁
  rw [← rel] at h₁
  have h₂ : 0 ≤ (1-y)^3*(y^3+3*y^2+6*y+6)/2 := by
    have := sub_nonneg.mpr hyy
    positivity
  linarith [mul_nonneg (sub_nonneg.mpr hxy) l.le]

theorem crossing_lower_numerator (s : ℝ) :
    1+2*(s*(3-s^2)/2)^2-3*(1-(1-s^2)^2/2) = -(1-s^2)^3/2 := by ring

theorem crossing_lower_factor {s r : ℝ} (hr : r^2 = 2) :
    -(1-s)*(1+s)^3-4*(s+2)*(2*r-3) =
      (s+1-r)^2*(s^2+2*r*s+5-2*r) := by
  linear_combination (2*r-2*r*s+3*s^2-9)*hr

theorem crossing_lower {s : ℝ} (hs : 0 ≤ s) :
    2*Real.sqrt 2-3 ≤ -(1-s)*(1+s)^3/(4*(s+2)) := by
  have h := crossing_lower_factor (s := s) (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  have h₁ : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h₂ : 0 ≤ s^2+2*Real.sqrt 2*s+5-2*Real.sqrt 2 := by
    linarith [sq_nonneg s, mul_nonneg (Real.sqrt_nonneg 2) hs]
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_nonneg (sq_nonneg (s+1-Real.sqrt 2)) h₂]

theorem distance_upper {u : ℝ} (hu : 0 ≤ u) :
    2-u^2-u^3 ≤ 5*(1-u) := by
  linarith [mul_nonneg (sq_nonneg (1-u)) (by linarith : 0 ≤ u+3)]

theorem upper_crossing_formula {a c : ℝ} (ha : a < 1) :
    3*(1-c)/(4*(1-a))-(1+a)/2 = (1+2*a^2-3*c)/(4*(1-a)) := by
  have h := sub_pos.mpr ha
  field_simp
  ring

theorem correction_coefficient (a c e : ℝ) :
    3*(3/5*(e-1)-5/4*(a*c-1)+35/54*(a^3-1)) =
      (324*e-675*a*c+350*a^3+1)/180 := by ring

theorem lower_crossing_formula {s : ℝ} (hs : 0 ≤ s) (hl : s < 1) :
    -(1-s^2)^3/(8*(1-s*(3-s^2)/2)) = -(1-s)*(1+s)^3/(4*(s+2)) := by
  have hp : 0 < 1-s*(3-s^2)/2 := by
    rw [show 1-s*(3-s^2)/2 = (1-s)^2*(s+2)/2 by ring]
    have h := sub_pos.mpr hl
    positivity
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

theorem opposite_pair {p q : ℝ} (mass : p^2+q^2 = 1) :
    p^3-q^3 = (p-q)*(3-(p-q)^2)/2 ∧
    p^4+q^4 = 1-(1-(p-q)^2)^2/2 := by
  constructor
  · linear_combination 3/2*(p-q)*mass
  · linear_combination (3/2*(p^2+q^2)-2*p*q+1/2)*mass

end Stability

section FiniteMoment

variable {ι : Type*}

theorem remainder_bound (s : Finset ι) (w u v : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hu : ∀ i ∈ s, (u i)^2 ≤ w i)
    (hv : ∀ i ∈ s, v i ≤ (u i)^2) :
    ∑ i ∈ s, w i*v i ≤ (∑ i ∈ s, w i)^2 := by
  rw [sq, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left
    ((hv i hi).trans ((hu i hi).trans (Finset.single_le_sum hw hi))) (hw i hi)

variable [DecidableEq ι]

/-- The finite form of (19). The hypothesis on the signed first moment
is an inequality, so no assumption that a largest atom is unique is needed. -/
theorem moment_envelope (s : Finset ι) (w u v : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hu : ∀ i ∈ s, (u i)^2 ≤ w i)
    (hv : ∀ i ∈ s, v i ≤ (u i)^2) (total : ∑ i ∈ s, w i = 1)
    {p t r : ℝ} (hp : 1/2 ≤ p) (hr : 0 ≤ r)
    (t2 : t^2 = p) (r2 : r^2 = 1-p)
    (ha : |∑ i ∈ s, w i*u i| ≤ p*t-(1-p)*r) :
    ∑ i ∈ s, w i*v i ≤ p^2+(1-p)^2 := by
  by_cases small : ∀ i ∈ s, w i ≤ 1/2
  · calc
      _ ≤ ∑ i ∈ s, w i*(1/2) := Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left
          ((hv i hi).trans ((hu i hi).trans (small i hi))) (hw i hi)
      _ ≤ _ := by rw [← Finset.sum_mul, total]; nlinarith [sq_nonneg (p-1/2)]
  push Not at small
  obtain ⟨i, hi, wi⟩ := small
  let S := s.erase i
  have inc : ∀ j ∈ S, j ∈ s := fun j hj => (Finset.mem_erase.mp hj).2
  have hw' : ∀ j ∈ S, 0 ≤ w j := fun j hj => hw j (inc j hj)
  have rem : ∑ j ∈ S, w j = 1-w i := by
    have h := Finset.add_sum_erase s w hi
    change w i + ∑ j ∈ S, w j = _ at h
    linarith
  have m0 : 0 ≤ 1-w i := rem ▸ Finset.sum_nonneg hw'
  have rest := remainder_bound S w u v hw'
    (fun j hj => hu j (inc j hj)) (fun j hj => hv j (inc j hj))
  rw [rem] at rest
  rw [← Finset.add_sum_erase s _ hi]
  change w i*v i + ∑ j ∈ S, w j*v j ≤ _
  by_cases h : w i ≤ p
  · have z := mul_le_mul_of_nonneg_left ((hv i hi).trans (hu i hi)) (hw i hi)
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ p+w i-1 by linarith)]
  have h' : p ≤ w i := le_of_not_ge h
  have left : |∑ j ∈ S, w j*u j| ≤ (1-p)*r := by
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    calc
      _ ≤ ∑ j ∈ S, w j*r := by
        apply Finset.sum_le_sum
        intro j hj
        have e : w j ≤ 1-w i := rem ▸ Finset.single_le_sum hw' hj
        have f := hu j (inc j hj)
        have k : |u j| ≤ r := by nlinarith [sq_abs (u j)]
        rw [abs_mul, abs_of_nonneg (hw' j hj)]
        exact mul_le_mul_of_nonneg_left k (hw' j hj)
      _ ≤ _ := by
        rw [← Finset.sum_mul, rem]
        exact mul_le_mul_of_nonneg_right (by linarith) hr
  rw [← Finset.add_sum_erase s _ hi] at ha
  change |w i*u i + ∑ j ∈ S, w j*u j| ≤ _ at ha
  have atom : |w i*u i| ≤ p*t := by
    rw [abs_le] at ha left ⊢
    constructor <;> linarith
  have hsq := pow_le_pow_left₀ (abs_nonneg _) atom 2
  rw [sq_abs, mul_pow, mul_pow, t2] at hsq
  have k : w i*v i ≤ p^2 := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < w i)
    linarith [mul_le_mul_of_nonneg_left (hv i hi) (sq_nonneg (w i)),
      mul_le_mul_of_nonneg_left h' (sq_nonneg p)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h') m0]

end FiniteMoment

section Distance

theorem upper_tangent {u v r : ℝ} (hr : r^2 = 3) (rel : u^2+v^2 = 1) :
    v ≤ 2-r*u := by
  nlinarith [sq_nonneg (u-r/2), sq_nonneg (v-1/2)]

theorem sharp_distance_upper {u v r : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hr : r^2 = 3) (hr' : 1 ≤ r) (rel : u^2+v^2 = 1) :
    1-u^3+v^3 ≤ (9+3*r)/8*(2*(1-u)) := by
  have a := upper_tangent hr rel
  have b : (9+3*r)/4-(1+u+u^2+(1+u)*(2-r*u)) = (r-1)*(u-r/2)^2 := by
    linear_combination (u+(1-r)/4)*hr
  have c : 1+u+u^2+(1+u)*v ≤ (9+3*r)/4 := by
    linarith [mul_nonneg (sub_nonneg.mpr hr') (sq_nonneg (u-r/2)),
      mul_le_mul_of_nonneg_left a (show 0 ≤ 1+u by linarith)]
  linarith [mul_le_mul_of_nonneg_left c (sub_nonneg.mpr hu'),
    congrArg (fun w : ℝ => v*w) rel]

theorem sharp_distance_lower {u g : ℝ} (hu : -1 ≤ u)
    (hp : 0 ≤ u → (1-u)^2*(2+u)/2 ≤ g)
    (hn : u ≤ 0 → 1-u ≤ g) : (2*(1-u))^2/8 ≤ g := by
  rcases le_total 0 u with h | h
  · linarith [hp h, mul_nonneg (sq_nonneg (1-u)) (by linarith : 0 ≤ 1+u)]
  · nlinarith [hn h]

theorem negative_cost {s y l : ℝ} (hs : 0 ≤ s) (hy : s ≤ y) (hl : 0 ≤ l) :
    (3*s*(y^2+l)-s^3)/2 ≤ y^3+3*y*l/2 := by
  linarith [mul_nonneg (sq_nonneg (y-s)) (by linarith : 0 ≤ 2*y+s),
    mul_nonneg (sub_nonneg.mpr hy) hl]

theorem negative_residual {s t r : ℝ} (hs : 0 ≤ s) (hr : s ≤ r) (ht : r ≤ t) :
    3*s*(t^2-r^2)/2+r^3 ≤ t^3 := by
  have h : 0 ≤ 2*(t^2+t*r+r^2)-3*s*(t+r) := by
    linarith [sq_nonneg (t-r), mul_nonneg (by linarith : 0 ≤ t+r)
      (by linarith : 0 ≤ t+r-2*s)]
  linarith [mul_nonneg (sub_nonneg.mpr ht) h]

theorem atom_energy {x l w r : ℝ} (hr : 0 ≤ r) (hl : 0 ≤ l)
    (hw : w = x^2+l) (hrw : w ≤ r^2) :
    |x^3+3*x*l/2| ≤ w*r := by
  have he : w^3-(x^3+3*x*l/2)^2 = l^2*(3*x^2+4*l)/4 := by rw [hw]; ring
  have h : (x^3+3*x*l/2)^2 ≤ (w*r)^2 := by
    linarith [mul_le_mul_of_nonneg_left hrw (sq_nonneg w),
      mul_nonneg (sq_nonneg l) (by nlinarith : 0 ≤ 3*x^2+4*l)]
  exact le_of_sq_le_sq (by rw [sq_abs]; exact h) (mul_nonneg (by nlinarith) hr)

end Distance

section Tilt

theorem noncentral_derivative {z v d l : ℂ} (hv : v ≠ 0) (he : v = d+2*l)
    (hz : 1-z ≠ 0) :
    z^2/(1-z)-z/v*(d*z/(1-z)+l*z*(2-z)/(1-z)^2) =
      -l*z^3/(v*(1-z)^2) := by
  field_simp [hv, hz]
  rw [he]
  ring

theorem tilt_convex {t p q r : ℝ} (ht : 4 ≤ |t|) (hp : 1/4 < p)
    (hq : |q| < 1/4) (hr : |r| < 1) : 0 < r-2*t*q+t^2*p := by
  have h₁ := mul_lt_mul_of_pos_left hq (by linarith : 0 < |t|)
  rw [← abs_mul] at h₁
  have h₂ : |t|^2/4 ≥ |t| := by nlinarith
  rw [sq_abs] at h₂
  linarith [(abs_lt.mp h₁).2, (abs_lt.mp hr).1,
    mul_le_mul_of_nonneg_left hp.le (sq_nonneg t)]

end Tilt

#print axioms two_scales
#print axioms marked_covariances
#print axioms group_rigidity
#print axioms singular_contradiction
#print axioms reciprocal_error
#print axioms posterior_shift
#print axioms group_split
#print axioms gamma_skew_gap
#print axioms gamma_fourth_gap
#print axioms shift_second
#print axioms central_branch
#print axioms score_bounds
#print axioms score_gap
#print axioms score_upper_factor
#print axioms score_upper
#print axioms crossing_lower_numerator
#print axioms crossing_lower_factor
#print axioms crossing_lower
#print axioms distance_upper
#print axioms upper_crossing_formula
#print axioms correction_coefficient
#print axioms lower_crossing_formula
#print axioms opposite_pair
#print axioms remainder_bound
#print axioms moment_envelope
#print axioms upper_tangent
#print axioms sharp_distance_upper
#print axioms sharp_distance_lower
#print axioms negative_cost
#print axioms negative_residual
#print axioms atom_energy
#print axioms noncentral_derivative
#print axioms tilt_convex

end GammaSigns
