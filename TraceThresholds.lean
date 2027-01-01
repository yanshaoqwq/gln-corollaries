import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
Calculus, moment inequalities and transfer steps for TraceThresholds.md.
The convolution identities for the probability densities, the bell-shape
input and the analytic limiting arguments are given in the paper.
-/

noncomputable section
namespace TraceThresholds

section Example

/-- Formula (2) on the positive half-line, extended by the formula. -/
def density (x : ℝ) : ℝ :=
  Real.exp (-x) / 3 * (x^3 - 3*x^2 + 6*x - 6 + 6*Real.exp (-x))

def slope (x : ℝ) : ℝ :=
  Real.exp (-x) / 3 * (-x^3 + 6*x^2 - 12*x + 12 - 12*Real.exp (-x))

def curvature (x : ℝ) : ℝ :=
  Real.exp (-x) / 3 * (x^3 - 9*x^2 + 24*x - 24 + 24*Real.exp (-x))

theorem density_slope (x : ℝ) : HasDerivAt density (slope x) x := by
  have h := hasDerivAt_id' x
  have e : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-x) * (-1)) x := h.neg.exp
  have p := (((((h.pow 3).sub ((h.pow 2).const_mul 3)).add
    (h.const_mul 6)).sub_const 6).add (e.const_mul 6))
  apply ((e.div_const 3).mul p).congr_deriv
  simp only [slope, Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
  ring

theorem slope_curvature (x : ℝ) : HasDerivAt slope (curvature x) x := by
  have h := hasDerivAt_id' x
  have e : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-x) * (-1)) x := h.neg.exp
  have p := (((((h.pow 3).neg.add ((h.pow 2).const_mul 6)).sub
    (h.const_mul 12)).add_const 12).sub (e.const_mul 12))
  apply ((e.div_const 3).mul p).congr_deriv
  simp only [curvature, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.pow_apply]
  ring

theorem exp_lower {x : ℝ} (hx : 0 ≤ x) :
    (1 + x/16)^16 ≤ Real.exp x := by
  calc
    _ ≤ Real.exp (x/16) ^ 16 := by
      gcongr
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num; ring_nf

theorem mode_counterexample : 0 < deriv density (7/2) := by
  have h : 96/5 < Real.exp (7/2) :=
    lt_of_lt_of_le (by norm_num) (exp_lower (x := 7/2) (by norm_num))
  have hi : Real.exp (-(7/2)) < 5/96 := by
    rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
    linarith
  rw [(density_slope _).deriv]
  unfold slope
  exact mul_pos (by positivity) (by linarith)

theorem inflection_counterexample :
    1 + Real.sqrt ((3/2)^2 + 1) < 16/3 - 5/2 ∧
      deriv (deriv density) (16/3) < 0 := by
  have h : 81 < Real.exp (16/3) :=
    lt_of_lt_of_le (by norm_num) (exp_lower (x := 16/3) (by norm_num))
  have hi : Real.exp (-(16/3)) < 1/81 := by
    rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
    linarith
  constructor
  · have q : Real.sqrt ((3/2)^2 + 1) < 11/6 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  · have he : deriv density = slope := funext fun x => (density_slope x).deriv
    rw [he, (slope_curvature _).deriv]
    unfold curvature
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

end Example

section Density

variable {ι : Type*} [Fintype ι]

/-- From the first derivative equation at a mode. -/
theorem mode_deficits (d p : ι → ℝ) {P σ r : ℝ}
    (hP : 0 < P) (hr : r ≤ 0) (hd : ∀ i, 0 ≤ d i)
    (hm : ∀ i, p i ≤ P)
    (eqn : P = (∑ i, d i * (P - p i)) - σ^2 * r) :
    (∀ i, 0 ≤ d i * (1 - p i/P)) ∧
    (∑ i, d i * (1 - p i/P)) ≤ 1 := by
  constructor
  · intro i
    exact mul_nonneg (hd i) (sub_nonneg.mpr ((div_le_one hP).mpr (hm i)))
  · apply le_of_mul_le_mul_right _ hP
    rw [Finset.sum_mul]
    have eq (i : ι) : d i * (1-p i/P)*P = d i*(P-p i) := by field_simp
    simp_rw [eq]
    linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg σ) hr]

/-- At the most negative slope the division reverses both inequalities. -/
theorem slope_deficits (d p : ι → ℝ) {P σ r : ℝ}
    (hP : P < 0) (hr : 0 ≤ r) (hd : ∀ i, 0 ≤ d i)
    (hm : ∀ i, P ≤ p i)
    (eqn : 2*P = (∑ i, d i * (P - p i)) - σ^2 * r) :
    (∀ i, 0 ≤ d i * (1 - p i/P)) ∧
    (∑ i, d i * (1 - p i/P)) ≤ 2 := by
  constructor
  · intro i
    apply mul_nonneg (hd i)
    rw [sub_nonneg, div_le_iff_of_neg hP, one_mul]
    exact hm i
  · apply le_of_mul_le_mul_right _ (neg_pos.mpr hP)
    rw [Finset.sum_mul]
    have eq (i : ι) : d i * (1-p i/P)*(-P) = -(d i*(P-p i)) := by
      have hn := hP.ne
      field_simp
    simp_rw [eq]
    rw [Finset.sum_neg_distrib]
    linarith [mul_nonneg (sq_nonneg σ) hr]

/-- The weighted identity (7). Here w is the shape times the deficit. -/
theorem inflection_identity (w a : ι → ℝ) {u y V : ℝ}
    (e₁ : y = u + ∑ i, w i * a i)
    (e₂ : u*y = V - ∑ i, w i * (a i)^2) :
    u^2 + ∑ i, w i * (a i * (u+a i)) = V := by
  have split (i : ι) : w i * (a i * (u+a i)) = u*(w i*a i) + w i*(a i)^2 := by
    ring
  simp_rw [split]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [e₁] at e₂
  linarith

theorem mode_interval (w a : ι → ℝ) {h M x : ℝ}
    (hh : 0 ≤ h) (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ h)
    (hs : ∑ i, w i ≤ 1) (eqn : M-x = ∑ i, w i*a i) : M-h ≤ x ∧ x ≤ M := by
  have h₁ : 0 ≤ ∑ i, w i*a i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (ha i).1
  have h₂ : (∑ i, w i*a i) ≤ (∑ i, w i) * h := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha i).2 (hw i)
  constructor <;> linarith [mul_le_mul_of_nonneg_right hs hh]

theorem positive_curvature (w a : ι → ℝ) {u V : ℝ}
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i)
    (eqn : u^2 + ∑ i, w i * (a i * (u+a i)) = V) : u ≤ Real.sqrt V := by
  rcases le_total u 0 with hu | hu
  · exact hu.trans (Real.sqrt_nonneg _)
  have h : 0 ≤ ∑ i, w i * (a i * (u+a i)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (mul_nonneg (ha i) (add_nonneg hu (ha i)))
  exact (Real.le_sqrt hu (by linarith [sq_nonneg u])).mpr (by linarith)

/-- Bound before adding the two exponential means, with a variance allowance. -/
theorem signed_curvature (w a : ι → ℝ) {u V h v : ℝ}
    (hh : 0 ≤ h) (hv : 0 ≤ v) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 2)
    (ha : ∀ i, -h ≤ a i) (hV : V ≤ v + 2*h^2)
    (eqn : u^2 + ∑ i, w i * (a i * (u+a i)) = V) :
    u ≤ h + Real.sqrt (v+h^2) := by
  rcases le_total u (2*h) with hu | hu
  · have h₁ := (Real.le_sqrt hh (by positivity : 0 ≤ v+h^2)).mpr (by linarith)
    linarith
  have lo : (∑ i, w i) * (-(h*(u-h))) ≤ ∑ i, w i * (a i * (u+a i)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hw i)
    linarith [mul_nonneg (show 0 ≤ a i+h by linarith [ha i])
      (show 0 ≤ u+a i-h by linarith [ha i])]
  have hi := mul_le_mul_of_nonpos_right hs
    (neg_nonpos.mpr (mul_nonneg hh (show 0 ≤ u-h by linarith)))
  have h₁ : (u-h)^2 ≤ v+h^2 := by linarith
  have h₂ := (Real.le_sqrt (by linarith : 0 ≤ u-h) (by positivity : 0 ≤ v+h^2)).mpr h₁
  linarith

theorem donor_mode (w c : ι → ℝ) {m x a b : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, b ≤ c i) (hs : ∑ i, w i = 1)
    (eqn : m+a+b-x = ∑ i, w i*c i) : x ≤ m+a := by
  have h : (∑ i, w i) * b ≤ ∑ i, w i*c i := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc i) (hw i)
  rw [hs] at h
  linarith

/-- The key sharper inflection bound for a smallest positive donor. -/
theorem donor_curvature (w c : ι → ℝ) {x m v a b : ℝ}
    (hv : 0 ≤ v) (hb : 0 ≤ b) (hab : b ≤ a)
    (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, b ≤ c i) (hs : ∑ i, w i = 2)
    (eqn : (x-(m+a+b))^2 + ∑ i, w i * (c i * (x-(m+a+b)+c i)) = v+a^2+b^2) :
    x-m ≤ a+Real.sqrt (v+a^2) := by
  let u := x-(m+a+b)
  have eu : x-m = a+(u+b) := by dsimp [u]; ring
  rw [eu, add_le_add_iff_left]
  rcases le_total u 0 with hu | hu
  · have h := (Real.le_sqrt (hb.trans hab) (by positivity : 0 ≤ v+a^2)).mpr (by linarith)
    linarith
  have lo : (∑ i, w i) * (b*(u+b)) ≤ ∑ i, w i * (c i * (u+c i)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hw i)
    exact mul_le_mul (hc i) (add_le_add_right (hc i) _) (add_nonneg hu hb) (hb.trans (hc i))
  rw [hs] at lo
  change u^2 + ∑ i, w i * (c i * (u+c i)) = _ at eqn
  exact (Real.le_sqrt (add_nonneg hu hb) (by positivity)).mpr (by linarith)

end Density

section Transfers

/-- Compare the two log-transform derivatives in the complex plane. -/
theorem mean_transfer {a b z : ℂ} (ha : 1-a*z ≠ 0) (hb : 1-b*z ≠ 0) :
    z/(1-a*z) - z/(1-b*z) = (a-b)*z^2/((1-a*z)*(1-b*z)) := by
  have ha' : 1-z*a ≠ 0 := by rwa [mul_comm z a]
  have hb' : 1-z*b ≠ 0 := by rwa [mul_comm z b]
  field_simp [ha, hb, ha', hb']
  ring

theorem variance_transfer {a b z : ℂ} (ha : 1-a*z ≠ 0) (hb : 1-b*z ≠ 0) :
    z^2/2 * (1/(1-a*z) - 1/(1-b*z)) = (a-b)*z^3/(2*(1-a*z)*(1-b*z)) := by
  have ha' : 1-z*a ≠ 0 := by rwa [mul_comm z a]
  have hb' : 1-z*b ≠ 0 := by rwa [mul_comm z b]
  field_simp [ha, hb, ha', hb']
  ring

/-- The two signs in (8) both give a nonpositive cdf derivative. -/
theorem transfer_signs {a b d p q : ℝ} (hd : 0 ≤ d) (hab : b ≤ a)
    (hp : p ≤ 0) (hq : 0 ≤ q) :
    d*(a-b)*p ≤ 0 ∧ -(d/2)*(a-b)*q ≤ 0 := by
  have e := sub_nonneg.mpr hab
  exact ⟨mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hd e) hp,
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) e) hq⟩

/-- The same filling step works on positive scales and on squared scales. -/
theorem fill_step {A B H : ℝ} (hB : 0 < B) (hBA : B ≤ A) (hA : A < H) :
    let s := min B (H-A)
    0 < s ∧ 0 ≤ B-s ∧ B-s ≤ A+s ∧ A+s ≤ H ∧
      A+s+(B-s) = A+B ∧ (B-s = 0 ∨ A+s = H) := by
  dsimp
  rcases le_total B (H-A) with e | e
  · rw [min_eq_left e]
    exact ⟨hB, by linarith, by linarith, by linarith, by ring, Or.inl (by ring)⟩
  · rw [min_eq_right e]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by ring, Or.inr (by ring)⟩

theorem increasing_threshold {v a h : ℝ} (ha : 0 ≤ a) (hh : a ≤ h) :
    a + Real.sqrt (v+a^2) ≤ h + Real.sqrt (v+h^2) := by
  gcongr

/-- The threshold for arbitrarily small positive recipients, after (7). -/
theorem signed_step {a b ε u v h t : ℝ} (ha : a ≤ ε) (hb : b ≤ 0)
    (hu : u ≤ h + Real.sqrt (v+h^2)) (ht : ε+h+Real.sqrt (v+h^2) < t) :
    a+b+u < t := by
  linarith

/-- Split a negative scale into enough small nonnegative recipients. -/
theorem small_recipients {B ε : ℝ} (hB : 0 ≤ B) (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ a : ℝ, 0 ≤ a ∧ a < ε ∧ (n : ℝ) * a^2 = B := by
  obtain ⟨n, hn⟩ := exists_nat_gt (B/ε^2)
  have h : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  have hp : 0 ≤ B/(n : ℝ) := by positivity
  refine ⟨n, by exact_mod_cast h, Real.sqrt (B/n), Real.sqrt_nonneg _, ?_, ?_⟩
  · rw [Real.sqrt_lt' he, div_lt_iff₀ h, mul_comm]
    exact (div_lt_iff₀ (sq_pos_of_pos he)).mp hn
  · rw [Real.sq_sqrt hp, mul_div_cancel₀ _ h.ne']

/-- Scaling for a Gaussian trace estimator with n probes. -/
theorem trace_parameters {n L S : ℝ} (hn : 0 < n) (hL : 0 < L) :
    let h := 2*L/n
    let v := 2*S^2/n
    (n/2)*h^2 = 2*L^2/n ∧ v/h^2 = n*(S^2/L^2)/2 ∧ v/h = S^2/L := by
  dsimp
  constructor
  · field_simp
  constructor <;> field_simp

/-- The shift computation in (9) and the two extremal families. -/
theorem two_shifts (R : ℝ) :
    -(2*(-1)+(R/3)*3) = 2-R ∧ -(2*(-2)+(R/3)*6)/2 = 2-R := by
  constructor <;> ring

theorem sharp_families {k : ℝ} (hk : 0 < k) :
    (2+k^3*(1/k)^3)/(2+k^3*(1/k)^2) = 3/(2+k) ∧
    2-(2-k)/(2+k) = 3-4/(2+k) := by
  constructor <;> field_simp <;> ring

end Transfers

section FiniteCompression
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def inside (H : ℝ) (x : ι → ℝ) : Finset ι :=
  Finset.univ.filter (fun i => 0 < x i ∧ x i < H)

def pour (H : ℝ) (x : ι → ℝ) (i j : ι) : ι → ℝ :=
  let s := min (x i) (H-x j)
  fun k => x k + (if k = j then s else 0) - (if k = i then s else 0)

omit [DecidableEq ι] in
theorem inside_iff {H : ℝ} {x : ι → ℝ} {i : ι} :
    i ∈ inside H x ↔ 0 < x i ∧ x i < H := by simp [inside]

theorem pour_step {H : ℝ} {x : ι → ℝ} (hx : ∀ k, 0 ≤ x k ∧ x k ≤ H)
    {i j : ι} (hne : i ≠ j) (hi : 0 < x i) (hij : x i ≤ x j) (hj : x j < H) :
    let y := pour H x i j
    (∀ k, 0 ≤ y k ∧ y k ≤ H) ∧ (∑ k, y k) = (∑ k, x k) ∧
      (inside H y).card < (inside H x).card := by
  let s := min (x i) (H-x j)
  let y := pour H x i j
  have yi : y i = x i-s := by simp [y, pour, hne, s]
  have yj : y j = x j+s := by simp [y, pour, hne.symm, s]
  have other (k : ι) (ki : k ≠ i) (kj : k ≠ j) : y k = x k := by
    simp [y, pour, ki, kj]
  obtain ⟨_, h₁, h₂, h₃, _, last⟩ := fill_step hi hij hj
  have ii : i ∈ inside H x := inside_iff.mpr ⟨hi, hij.trans_lt hj⟩
  have jj : j ∈ inside H x := inside_iff.mpr ⟨hi.trans_le hij, hj⟩
  refine ⟨?_, ?_, ?_⟩
  · intro k
    change 0 ≤ y k ∧ y k ≤ H
    by_cases ki : k = i
    · subst k
      rw [yi]
      exact ⟨h₁, h₂.trans h₃⟩
    by_cases kj : k = j
    · subst k
      rw [yj]
      exact ⟨h₁.trans h₂, h₃⟩
    rw [other k ki kj]
    exact hx k
  · simp [pour, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  · apply Finset.card_lt_card
    change inside H y ⊂ inside H x
    constructor
    · intro k hk
      by_cases ki : k = i
      · exact ki.symm ▸ ii
      by_cases kj : k = j
      · exact kj.symm ▸ jj
      rw [inside_iff, other k ki kj] at hk
      exact inside_iff.mpr hk
    · intro back
      rcases last with lo | hi'
      · have h := (inside_iff.mp (back ii)).1
        rw [yi, lo] at h
        exact lt_irrefl _ h
      · have h := (inside_iff.mp (back jj)).2
        rw [yj, hi'] at h
        exact lt_irrefl _ h

/-- A functional increasing under transfers out of a smallest positive entry
is bounded by its value on a vector with at most one unfilled positive entry.
Use either the scales or their squares as x. -/
theorem compress (H : ℝ) (F : (ι → ℝ) → ℝ)
    (step : ∀ x, (∀ k, 0 ≤ x k ∧ x k ≤ H) → ∀ i j, i ≠ j →
      0 < x i → x j < H → 0 < x j → (∀ k, 0 < x k → x i ≤ x k) →
      F x ≤ F (pour H x i j))
    (x : ι → ℝ) (hx : ∀ k, 0 ≤ x k ∧ x k ≤ H) :
    ∃ y : ι → ℝ, (∀ k, 0 ≤ y k ∧ y k ≤ H) ∧ (∑ k, y k) = (∑ k, x k) ∧
      (inside H y).card ≤ 1 ∧ F x ≤ F y := by
  suffices aux : ∀ n : ℕ, ∀ z : ι → ℝ, (∀ k, 0 ≤ z k ∧ z k ≤ H) →
      (inside H z).card ≤ n →
      ∃ y : ι → ℝ, (∀ k, 0 ≤ y k ∧ y k ≤ H) ∧ (∑ k, y k) = (∑ k, z k) ∧
        (inside H y).card ≤ 1 ∧ F z ≤ F y from aux _ x hx le_rfl
  intro n
  induction n with
  | zero =>
    intro z hz h
    exact ⟨z, hz, rfl, h.trans (Nat.zero_le _), le_rfl⟩
  | succ n ih =>
    intro z hz h
    by_cases done : (inside H z).card ≤ 1
    · exact ⟨z, hz, rfl, done, le_rfl⟩
    have hiCount : 1 < (inside H z).card := lt_of_not_ge done
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (inside H z) z
      (Finset.card_pos.mp (lt_trans Nat.zero_lt_one hiCount))
    obtain ⟨j, hj, hne⟩ : ∃ j ∈ inside H z, i ≠ j := by
      by_contra! h'
      exact done (Finset.card_le_one.mpr fun k hk l hl => (h' k hk).symm.trans (h' l hl))
    have lo := inside_iff.mp hi
    have pair := inside_iff.mp hj
    have least (k : ι) (hk : 0 < z k) : z i ≤ z k := by
      rcases lt_or_ge (z k) H with a | a
      · exact hmin k (inside_iff.mpr ⟨hk, a⟩)
      · exact lo.2.le.trans a
    have he := step z hz i j hne lo.1 pair.2 pair.1 least
    obtain ⟨hy, hsum, dec⟩ := pour_step hz hne lo.1 (hmin j hj) pair.2
    obtain ⟨v, hv, hs, hc, hf⟩ := ih _ hy (Nat.le_of_lt_succ (dec.trans_le h))
    exact ⟨v, hv, hs.trans hsum, hc, he.trans hf⟩

end FiniteCompression

#print axioms density_slope
#print axioms slope_curvature
#print axioms exp_lower
#print axioms mode_counterexample
#print axioms inflection_counterexample
#print axioms mode_deficits
#print axioms slope_deficits
#print axioms inflection_identity
#print axioms mode_interval
#print axioms positive_curvature
#print axioms signed_curvature
#print axioms donor_mode
#print axioms donor_curvature
#print axioms mean_transfer
#print axioms variance_transfer
#print axioms transfer_signs
#print axioms fill_step
#print axioms increasing_threshold
#print axioms signed_step
#print axioms small_recipients
#print axioms trace_parameters
#print axioms two_shifts
#print axioms sharp_families
#print axioms inside_iff
#print axioms pour_step
#print axioms compress

end TraceThresholds
