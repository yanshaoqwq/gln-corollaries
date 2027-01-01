import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
Finite moment and analytic steps in DirichletDepth.md.
The slice identities and the full-support implication are hypotheses.
The gamma and beta density arguments are in the paper.
-/

noncomputable section
namespace DirichletDepth
open Set Filter Topology

section Slice
variable {ι : Type*} [Fintype ι]

/-- First moments from the constrained first variation. -/
theorem first_moment (α m : ι → ℝ) {s : ℝ} (hs : 0 < s)
    (total : ∑ j, α j = s) (mass : ∑ j, m j = 1)
    (crit : ∀ b : ι → ℝ, (∑ j, b j * α j) = 0 → (∑ j, b j * m j) = 0)
    (i : ι) : m i = α i / s := by
  classical
  let b : ι → ℝ := fun j => (if i = j then s else 0) - α i
  have pair (w : ι → ℝ) :
      (∑ j, b j * w j) = s * w i - α i * ∑ j, w j := by
    simp only [b, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib]
    simp [← Finset.mul_sum]
  have ha : ∑ j, b j * α j = 0 := by rw [pair, total]; ring
  have hm := crit b ha
  rw [pair, mass, mul_one] at hm
  exact (eq_div_iff hs.ne').mpr (by linarith)

/-- The cancellation in the two-coordinate tangent field. -/
theorem tangent (a b x y : ℝ) : a * (x * y * b) + b * (x * y * (-a)) = 0 := by
  ring

/-- The radial integration identity leaves the coefficient s. -/
theorem radial_step {A B s h h₁ h₂ : ℝ} (hp : 0 < h)
    (radial : h₁ - h₂ = s * h)
    (divergence : A * h + B * (h₁ - h₂) = 0) : A + s * B = 0 := by
  rw [radial] at divergence
  apply (mul_eq_zero.mp (show (A + s * B) * h = 0 by
    linear_combination divergence)).resolve_right hp.ne'

/-- Distinct coefficients give zero covariance under (4) and (5). -/
theorem mixed_moment {s a b p q x y z : ℝ} (hs : 0 < s) (hne : a ≠ b)
    (hx : x = p / s) (hy : y = q / s)
    (slice : s * (a-b) * z = a * q * x - b * p * y) : z = x*y := by
  have px : p = s * x := by rw [hx, mul_div_cancel₀ _ hs.ne']
  have qy : q = s * y := by rw [hy, mul_div_cancel₀ _ hs.ne']
  rw [px, qy] at slice
  apply mul_left_cancel₀ (mul_ne_zero hs.ne' (sub_ne_zero.mpr hne))
  linear_combination slice

/-- A row of mixed moments determines the diagonal by the simplex identity. -/
theorem diagonal_moment (m : ι → ℝ) (G : ι → ι → ℝ)
    (mass : ∑ j, m j = 1) (i : ι) (row : ∑ j, G i j = m i)
    (off : ∀ j, j ≠ i → G i j = m i * m j) :
    G i i = m i * m i := by
  have h : ∑ j, (G i j - m i * m j) = 0 := by
    rw [Finset.sum_sub_distrib, row, ← Finset.mul_sum, mass, mul_one, sub_self]
  rw [Finset.sum_eq_single i (fun j _ hji => sub_eq_zero.mpr (off j hji))
    (by simp)] at h
  exact sub_eq_zero.mp h

/-- The closed cut contains a point supported on two opposite vertices. -/
theorem edge_point (a : ι → ℝ) {i j k : ι} (hi : 0 < a i) (hj : a j < 0)
    (hki : k ≠ i) (hkj : k ≠ j) :
    ∃ x : ι → ℝ, (∀ l, 0 ≤ x l) ∧ (∑ l, x l) = 1 ∧
      (∑ l, a l * x l) = 0 ∧ x k = 0 := by
  classical
  let u := -a j / (a i - a j)
  let v := a i / (a i - a j)
  have h : 0 < a i - a j := by linarith
  have hu : 0 < u := div_pos (neg_pos.mpr hj) h
  have hv : 0 < v := div_pos hi h
  have total : u + v = 1 := by unfold u v; field_simp; ring
  have centered : a i * u + a j * v = 0 := by unfold u v; field_simp; ring
  refine ⟨fun l => (if i = l then u else 0) + (if j = l then v else 0),
    ?_, ?_, ?_, ?_⟩
  · intro l
    exact add_nonneg (ite_nonneg hu.le le_rfl) (ite_nonneg hv.le le_rfl)
  · simp [Finset.sum_add_distrib, total]
  · simp [mul_add, mul_ite, Finset.sum_add_distrib, centered]
  · simp [Ne.symm hki, Ne.symm hkj]

/-- Apply to the Dirichlet law of the group masses. The last input, support,
says that zero variance makes a coordinate constant on the closed slice. -/
theorem two_groups (α a m : ι → ℝ) (G : ι → ι → ℝ) {s : ℝ}
    (hs : 0 < s) (hα : ∀ k, 0 < α k) (total : ∑ j, α j = s)
    (distinct : Function.Injective a) (mass : ∑ j, m j = 1)
    (crit : ∀ b : ι → ℝ, (∑ j, b j * α j) = 0 → (∑ j, b j * m j) = 0)
    (row : ∀ k, ∑ l, G k l = m k)
    (slice : ∀ k l, k ≠ l →
      s * (a k - a l) * G k l = a k * α l * m k - a l * α k * m l)
    (support : ∀ k, G k k = m k * m k → ∀ x : ι → ℝ,
      (∀ l, 0 ≤ x l) → (∑ l, x l) = 1 → (∑ l, a l * x l) = 0 → x k = m k)
    {i j : ι} (hi : 0 < a i) (hj : a j < 0) (k : ι) : k = i ∨ k = j := by
  have mean := first_moment α m hs total mass crit
  have diag : G k k = m k * m k := by
    apply diagonal_moment m G mass k (row k)
    intro l hl
    exact mixed_moment hs (distinct.ne hl.symm) (mean k) (mean l) (slice k l hl.symm)
  by_contra! h
  obtain ⟨x, hx, hx1, hx0, hxk⟩ := edge_point a hi hj h.1 h.2
  have e := support k diag x hx hx1 hx0
  rw [hxk, mean] at e
  exact (div_pos (hα k) hs).ne e

end Slice

section Variation

theorem beta_score {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    let u := p / (p+q)
    (p-1)/u - (q-1)/(1-u) = (2*u-1)/(u*(1-u)) := by
  dsimp
  rw [show 1-p/(p+q) = q/(p+q) by field_simp; ring]
  field_simp
  ring

/-- Formula (6) after independence has removed the mixed term. -/
theorem hessian {u : ℝ} (hu : 0 < u) (hv : u < 1) (f L M : ℝ) :
    -(f * ((2*u-1)/(u*(1-u)))) * (u^2*L+(1-u)^2*M) -
        2*f*(u*L-(1-u)*M) =
      f * (-(u/(1-u))*L + (1-u)/u*M) := by
  have h : 0 < 1-u := sub_pos.mpr hv
  field_simp
  ring

theorem positive_block {u f L : ℝ} (hu : 0 < u) (hv : u < 1) (hf : 0 < f)
    (hL : 0 < L) : f * (-(u/(1-u))*L + (1-u)/u*0) < 0 := by
  rw [mul_zero, add_zero, neg_mul, mul_neg]
  exact neg_neg_of_pos (mul_pos hf (mul_pos (div_pos hu (sub_pos.mpr hv)) hL))

theorem negative_block {u f M : ℝ} (hu : 0 < u) (hv : u < 1) (hf : 0 < f)
    (hM : 0 < M) : 0 < f * (-(u/(1-u))*0 + (1-u)/u*M) := by
  rw [mul_zero, zero_add]
  exact mul_pos hf (mul_pos (div_pos (sub_pos.mpr hv) hu) hM)

/-- The merging path stays centered. -/
theorem path_centered {q r : ℝ} (hq : 0 < q) (hr : 0 < r) (p t : ℝ) :
    p + q*(-(p/(q+r))*(1+t*r/q)) + r*(-(p/(q+r))*(1-t)) = 0 := by
  field_simp
  ring

theorem path_distinct {p q r t : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (ht : t ∈ Ioo (0 : ℝ) 1) :
    -(p/(q+r))*(1+t*r/q) < -(p/(q+r))*(1-t) ∧ -(p/(q+r))*(1-t) < 0 := by
  have hk : -(p/(q+r)) < 0 := neg_neg_of_pos (by positivity)
  have ht0 := ht.1
  have hrq : 0 < t*r/q := by positivity
  exact ⟨mul_lt_mul_of_neg_left (by linarith) hk,
    mul_neg_of_neg_of_pos hk (sub_pos.mpr ht.2)⟩

/-- A nonzero continuous interior derivative and a positive second
derivative at a stationary left endpoint imply strict monotonicity
up to and including the possibly singular right endpoint. -/
theorem path_increasing {P : ℝ → ℝ} {c : ℝ}
    (hp : ContinuousOn P (Icc 0 1)) (hd : ContinuousOn (deriv P) (Ioo 0 1))
    (hne : ∀ t ∈ Ioo (0 : ℝ) 1, deriv P t ≠ 0)
    (h0 : deriv P 0 = 0) (h2 : HasDerivAt (deriv P) c 0) (hc : 0 < c) :
    StrictMonoOn P (Icc 0 1) := by
  have hm : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨u, hu, hpos⟩ :=
    (hm.and (h2.tendsto_slope_zero_right.eventually (lt_mem_nhds hc))).exists
  simp only [zero_add, h0, sub_zero, smul_eq_mul] at hpos
  have hu' : 0 < deriv P u := pos_of_mul_pos_right hpos (inv_pos.mpr hu.1).le
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) hp
  rw [interior_Icc]
  intro t ht
  by_contra! hn
  obtain ⟨v, hv, he⟩ :=
    isPreconnected_Ioo.intermediate_value ht hu hd (show (0 : ℝ) ∈
      Icc (deriv P t) (deriv P u) from ⟨hn, hu'.le⟩)
  exact hne v hv he

end Variation

section Comparisons

/-- The comparison of two candidate vertices using monotonicity
in the two beta parameters. -/
theorem vertex_comparison (B : ℝ → ℝ → ℝ)
    (inc : ∀ x y z, 0 < x → x < y → 0 < z → B x z < B y z)
    (symm : ∀ x y, 0 < x → 0 < y → B x y = 1 - B y x)
    {s p r : ℝ} (hp : 0 < p) (h : p < r) (hr : r < s) :
    B p (s - p) < B r (s - r) := by
  have hsr := sub_pos.mpr hr
  have hsp := sub_pos.mpr (lt_trans h hr)
  have hpr := lt_trans hp h
  apply lt_trans (inc p r (s-p) hp h hsp)
  rw [symm r (s-p) hpr hsp, symm r (s-r) hpr hsr]
  exact sub_lt_sub_left (inc (s-r) (s-p) r hsr (by linarith) hpr) 1

/-- Exact equality condition for a remaining single positive vertex
on a prescribed closed sign pattern. -/
theorem face_comparison (B : ℝ → ℝ → ℝ)
    (inc : ∀ x y z, 0 < x → x < y → 0 < z → B x z < B y z)
    (dec : ∀ x y z, 0 < x → x < y → 0 < z → B z y < B z x)
    {p q m s : ℝ} (hm : 0 < m) (hp : m ≤ p) (hq : 0 < q) (hs : q ≤ s) :
    B m s ≤ B p q ∧ (B m s = B p q ↔ m = p ∧ q = s) := by
  have a : B m s ≤ B m q := by
    rcases hs.eq_or_lt with h | h
    · rw [h]
    · exact (dec q s m hq h hm).le
  have b : B m q ≤ B p q := by
    rcases hp.eq_or_lt with h | h
    · rw [h]
    · exact (inc m p q hm h hq).le
  refine ⟨a.trans b, ?_⟩
  constructor
  · intro e
    constructor
    · exact hp.eq_of_not_lt (fun h => (a.trans_lt (inc m p q hm h hq)).ne e)
    · exact hs.eq_of_not_lt (fun h => ((dec q s m hq h hm).trans_le b).ne e)
  · rintro ⟨rfl,rfl⟩
    rfl

end Comparisons

section Location
variable {ι : Type*} [Fintype ι]

/-- The coefficient of the weighted square in (8) from the score. -/
theorem tilt_coefficient {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    let u := p / (p+q)
    ((1-u) - (2*u-1)/(u*(1-u))*(1-u)^2/2)/(q*(q+1)) = 1/(2*p*(q+1)) := by
  dsimp
  rw [show 1-p/(p+q) = q/(p+q) by field_simp; ring]
  field_simp
  ring

def tilt (w z : ι → ℝ) (C q t : ℝ) (j : ι) : ℝ :=
  C * (z j / w j + t / q)

theorem tilt_constraint (w z : ι → ℝ) {C q t : ℝ}
    (hw : ∀ j, 0 < w j) (hq : 0 < q)
    (total : ∑ j, w j = q) (hz : ∑ j, z j = -t) :
    ∑ j, w j * tilt w z C q t j = 0 := by
  have point : ∀ j, w j * tilt w z C q t j = C * z j + (C*t/q) * w j := by
    intro j
    have hj := hw j
    unfold tilt
    field_simp
  simp only [point, Finset.sum_add_distrib, ← Finset.mul_sum, total, hz]
  field_simp
  ring

/-- Complete the square with t the displacement of the distinguished
coordinate, C = p(q+1), w the remaining shapes and z their displacements. -/
theorem tilt_identity (w z b : ι → ℝ) {C q t : ℝ}
    (hw : ∀ j, 0 < w j) (hq : 0 < q)
    (total : ∑ j, w j = q) (hz : ∑ j, z j = -t)
    (hb : ∑ j, w j * b j = 0) :
    (∑ j, (w j * b j ^ 2 - 2 * C * z j * b j)) +
      C ^ 2 * ((∑ j, z j ^ 2 / w j) - t ^ 2 / q) =
    ∑ j, w j * (b j - tilt w z C q t j) ^ 2 := by
  have point : ∀ j, w j * (b j - tilt w z C q t j) ^ 2 =
      (w j * b j ^ 2 - 2 * C * z j * b j) + C ^ 2 * (z j ^ 2 / w j)
      - (2*C*t/q) * (w j * b j) + (2*C^2*t/q) * z j + (C*t/q)^2 * w j := by
    intro j
    have hj := hw j
    unfold tilt
    field_simp
    ring
  simp only [point]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hb, hz, total]
  field_simp
  ring

theorem tilt_strict (w z b : ι → ℝ) {C q t : ℝ}
    (hw : ∀ j, 0 < w j) (hq : 0 < q)
    (total : ∑ j, w j = q) (hz : ∑ j, z j = -t)
    (hb : ∑ j, w j * b j = 0) (hne : b ≠ tilt w z C q t) :
    -(C ^ 2 * ((∑ j, z j ^ 2 / w j) - t ^ 2 / q)) <
      ∑ j, (w j * b j ^ 2 - 2 * C * z j * b j) := by
  rw [neg_lt_iff_pos_add, tilt_identity w z b hw hq total hz hb]
  apply Finset.sum_pos' (fun j _ => mul_nonneg (hw j).le (sq_nonneg _))
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  exact ⟨j, Finset.mem_univ j, mul_pos (hw j) (sq_pos_of_ne_zero (sub_ne_zero.mpr hj))⟩

theorem tilt_value (w z : ι → ℝ) {C q t : ℝ}
    (hw : ∀ j, 0 < w j) (hq : 0 < q)
    (total : ∑ j, w j = q) (hz : ∑ j, z j = -t) :
    (∑ j, (w j * (tilt w z C q t j) ^ 2 - 2 * C * z j * tilt w z C q t j)) =
      -(C ^ 2 * ((∑ j, z j ^ 2 / w j) - t ^ 2 / q)) := by
  have h := tilt_identity (C := C) w z (tilt w z C q t) hw hq total hz
    (tilt_constraint w z hw hq total hz)
  simpa [eq_neg_iff_add_eq_zero] using h

/-- The linearization of the equations for the deepest point
at equal parameters is injective on the tangent space. -/
theorem depth_differential (z : ι → ℝ) {f : ℝ} (hf : 0 < f) (n : ι)
    (hz : ∑ j, z j = 0) (he : ∀ j, -f * (z j - z n) = 0) :
    ∀ j, z j = 0 := by
  have same (j : ι) : z j = z n :=
    sub_eq_zero.mp ((mul_eq_zero.mp (he j)).resolve_left (neg_ne_zero.mpr hf.ne'))
  have hsum : (∑ _j : ι, z n) = 0 := (Finset.sum_congr rfl (fun j _ => same j)).symm.trans hz
  have hp : (0 : ℝ) < ∑ _j : ι, (1 : ℝ) :=
    Finset.sum_pos' (fun _ _ => zero_le_one) ⟨n, Finset.mem_univ n, zero_lt_one⟩
  have hm : (∑ _j : ι, (1 : ℝ)) * z n = 0 := by
    rw [Finset.sum_mul]
    simpa only [one_mul] using hsum
  exact fun j => (same j).trans ((mul_eq_zero.mp hm).resolve_left hp.ne')

end Location

#print axioms first_moment
#print axioms tangent
#print axioms radial_step
#print axioms mixed_moment
#print axioms diagonal_moment
#print axioms edge_point
#print axioms two_groups
#print axioms beta_score
#print axioms hessian
#print axioms positive_block
#print axioms negative_block
#print axioms path_centered
#print axioms path_distinct
#print axioms path_increasing
#print axioms vertex_comparison
#print axioms face_comparison
#print axioms tilt_coefficient
#print axioms tilt_constraint
#print axioms tilt_identity
#print axioms tilt_strict
#print axioms tilt_value
#print axioms depth_differential

end DirichletDepth
