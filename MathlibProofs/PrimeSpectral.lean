import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# Spectral bounds for finite weighted samples

The complex inner product here is linear in its second slot. A row is stored
as its Riesz vector. Thus the paper's form B(x,y) is ⟪y, L x⟫.
The only spectral decomposition used below is Mathlib's finite-dimensional
spectral theorem.
-/

noncomputable section

open scoped InnerProductSpace ComplexConjugate
open Finset InnerProductSpace

namespace PrimeSpectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Quadratic form, equal to the Rayleigh quotient on the unit sphere. -/
def form (T : H →ₗ[ℂ] H) (x : H) : ℝ := (⟪x, T x⟫_ℂ).re

def residual (T : H →ₗ[ℂ] H) (x : H) : H := T x - (form T x : ℂ) • x

section Spectrum

variable [FiniteDimensional ℂ H] {T : H →ₗ[ℂ] H} {n : ℕ}
  (h : T.IsSymmetric) (hn : Module.finrank ℂ H = n + 1)

/-- The eigenvalues in Mathlib are in descending order, with multiplicities. -/
def least : ℝ := h.eigenvalues hn (Fin.last n)

def weight (x : H) (i : Fin (n + 1)) : ℝ := ‖⟪h.eigenvectorBasis hn i, x⟫_ℂ‖ ^ 2

theorem weight_nonneg (x : H) (i : Fin (n + 1)) : 0 ≤ weight h hn x i :=
  sq_nonneg _

theorem sum_weight (x : H) : ∑ i, weight h hn x i = ‖x‖ ^ 2 :=
  (h.eigenvectorBasis hn).sum_sq_norm_inner_right x

theorem coeff_apply (x : H) (i : Fin (n + 1)) :
    ⟪h.eigenvectorBasis hn i, T x⟫_ℂ =
      (h.eigenvalues hn i : ℂ) * ⟪h.eigenvectorBasis hn i, x⟫_ℂ := by
  rw [← h _ _, h.apply_eigenvectorBasis hn i, inner_smul_left]
  simp

theorem inner_spectral (x : H) :
    ⟪x, T x⟫_ℂ = ((∑ i, h.eigenvalues hn i * weight h hn x i : ℝ) : ℂ) := by
  rw [← (h.eigenvectorBasis hn).sum_inner_mul_inner x (T x), Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [coeff_apply h hn, ← inner_conj_symm x (h.eigenvectorBasis hn i),
    Complex.ofReal_mul, weight, Complex.ofReal_pow, ← Complex.mul_conj']
  ring

theorem form_spectral (x : H) :
    form T x = ∑ i, h.eigenvalues hn i * weight h hn x i := by
  rw [form, inner_spectral h hn, Complex.ofReal_re]

theorem residual_spectral (x : H) :
    ‖residual T x‖ ^ 2 = ∑ i, (h.eigenvalues hn i - form T x) ^ 2 * weight h hn x i := by
  rw [← (h.eigenvectorBasis hn).sum_sq_norm_inner_right]
  apply sum_congr rfl
  intro i _
  rw [residual, inner_sub_right, inner_smul_right, coeff_apply h hn, ← sub_mul,
    ← Complex.ofReal_sub, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rfl

theorem least_le (x : H) (hx : ‖x‖ = 1) : least h hn ≤ form T x := by
  have hw : ∑ i, weight h hn x i = 1 := by rw [sum_weight, hx, one_pow]
  calc
    least h hn = ∑ i, least h hn * weight h hn x i := by rw [← mul_sum, hw, mul_one]
    _ ≤ form T x := by
      rw [form_spectral h hn]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (h.eigenvalues_antitone hn (Fin.le_last i)) (weight_nonneg h hn x i)

theorem form_basis (i : Fin (n + 1)) :
    form T (h.eigenvectorBasis hn i) = h.eigenvalues hn i := by
  rw [form, h.apply_eigenvectorBasis hn i, inner_smul_right, inner_self_eq_norm_sq_to_K,
    (h.eigenvectorBasis hn).norm_eq_one]
  simp

theorem least_isLeast :
    IsLeast {r : ℝ | ∃ x : H, ‖x‖ = 1 ∧ form T x = r} (least h hn) := by
  refine ⟨⟨h.eigenvectorBasis hn (Fin.last n), (h.eigenvectorBasis hn).norm_eq_one _,
    form_basis h hn _⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact least_le h hn x hx

theorem one_column (h1 : Module.finrank ℂ H = 1) (x : H) (hx : ‖x‖ = 1) :
    form T x = least h (n := 0) h1 := by
  have hw := sum_weight h (n := 0) h1 x
  rw [Fin.sum_univ_one, hx, one_pow] at hw
  rw [form_spectral h (n := 0) h1, Fin.sum_univ_one, hw, mul_one]
  rfl

/-- Identity before the sign argument in Temple's inequality. -/
theorem temple_identity (x : H) (hx : ‖x‖ = 1) (g : ℝ) :
    ‖residual T x‖ ^ 2 =
      (∑ i, (h.eigenvalues hn i - least h hn) * (h.eigenvalues hn i - g) * weight h hn x i) +
        (form T x - least h hn) * (g - form T x) := by
  let l := least h hn
  let ρ := form T x
  calc
    _ = (∑ i, (h.eigenvalues hn i - l) * (h.eigenvalues hn i - g) * weight h hn x i) +
          (l + g - 2 * ρ) * (∑ i, h.eigenvalues hn i * weight h hn x i) +
          (ρ ^ 2 - l * g) * (∑ i, weight h hn x i) := by
      rw [residual_spectral h hn, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      dsimp only [ρ]
      ring
    _ = _ := by
      rw [← form_spectral h hn, sum_weight, hx]
      dsimp only [ρ, l]
      ring

/-- A general residual bound from a cutoff for all but the bottom index.
The weighted polynomial is nonnegative even if the cutoff lies below the minimum. -/
theorem temple (x : H) (hx : ‖x‖ = 1) {g : ℝ}
    (hcut : ∀ i, i ≠ Fin.last n → g ≤ h.eigenvalues hn i) :
    (form T x - least h hn) * (g - form T x) ≤ ‖residual T x‖ ^ 2 := by
  rw [temple_identity h hn x hx g]
  apply le_add_of_nonneg_left
  apply sum_nonneg
  intro i _
  by_cases hi : i = Fin.last n
  · simp [hi, least]
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (h.eigenvalues_antitone hn (Fin.le_last i)))
    (sub_nonneg.mpr (hcut i hi))) (weight_nonneg h hn x i)

end Spectrum

/-- Finite weighted samples. The indexing type itself need not be finite. -/
structure Window (ι H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  p : ι → ℝ
  row : ι → H
  nonneg : ∀ v, 0 ≤ p v

namespace Window

variable {ι : Type*} (W : Window ι H)

def eval (x : H) (v : ι) : ℂ := ⟪W.row v, x⟫_ℂ

def mass (U : Finset ι) : ℝ := ∑ v ∈ U, W.p v

def cross (U : Finset ι) (f g : ι → ℂ) : ℂ :=
  ∑ v ∈ U, (W.p v : ℂ) * f v * conj (g v)

def energy (U : Finset ι) (f : ι → ℂ) : ℝ := ∑ v ∈ U, W.p v * ‖f v‖ ^ 2

def gram (U : Finset ι) : H →ₗ[ℂ] H :=
  ∑ v ∈ U, (W.p v : ℂ) • (rankOne ℂ (W.row v) (W.row v)).toLinearMap

theorem mass_nonneg (U : Finset ι) : 0 ≤ W.mass U :=
  sum_nonneg fun v _ => W.nonneg v

theorem energy_nonneg (U : Finset ι) (f : ι → ℂ) : 0 ≤ W.energy U f :=
  sum_nonneg fun v _ => mul_nonneg (W.nonneg v) (sq_nonneg _)

theorem cross_self (U : Finset ι) (f : ι → ℂ) :
    W.cross U f f = (W.energy U f : ℂ) := by
  rw [cross, energy, Complex.ofReal_sum]
  apply sum_congr rfl
  intro v _
  rw [mul_assoc, Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]

theorem inner_gram (U : Finset ι) (x y : H) :
    ⟪y, W.gram U x⟫_ℂ = W.cross U (W.eval x) (W.eval y) := by
  simp only [gram, LinearMap.sum_apply, LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe, rankOne_apply, inner_sum, inner_smul_right,
    cross, eval, inner_conj_symm, mul_assoc]

theorem symmetric (U : Finset ι) : (W.gram U).IsSymmetric := by
  intro x y
  rw [← inner_conj_symm, W.inner_gram, W.inner_gram, cross, cross, map_sum]
  apply sum_congr rfl
  intro v _
  simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  ring

theorem form_gram (U : Finset ι) (x : H) :
    form (W.gram U) x = W.energy U (W.eval x) := by
  rw [form, W.inner_gram, cross_self, Complex.ofReal_re]

theorem form_nonneg (U : Finset ι) (x : H) : 0 ≤ form (W.gram U) x := by
  rw [W.form_gram]
  exact W.energy_nonneg _ _

variable [FiniteDimensional ℂ H]

theorem trace_gram (U : Finset ι) :
    LinearMap.trace ℂ H (W.gram U) = ((∑ v ∈ U, W.p v * ‖W.row v‖ ^ 2 : ℝ) : ℂ) := by
  rw [gram, map_sum, Complex.ofReal_sum]
  apply sum_congr rfl
  intro v _
  rw [map_smul, smul_eq_mul, trace_rankOne, inner_self_eq_norm_sq_to_K,
    Complex.ofReal_mul, Complex.ofReal_pow]
  rfl

theorem trace_budget (E : Finset ι) {D : ℝ} (hD : ∀ v ∈ E, ‖W.row v‖ ^ 2 ≤ D) :
    (LinearMap.trace ℂ H (W.gram E)).re ≤ D * W.mass E := by
  rw [W.trace_gram, Complex.ofReal_re, mass, mul_sum]
  apply sum_le_sum
  intro v hv
  rw [mul_comm D]
  exact mul_le_mul_of_nonneg_left (hD v hv) (W.nonneg v)

/-- Every pair of orthonormal basis vectors shares the same trace budget.
We can use a basis of the *surviving* operator without diagonalizing the deletion. -/
theorem pair_le_trace {κ : Type*} [Fintype κ] (E : Finset ι)
    (b : OrthonormalBasis κ ℂ H) {i j : κ} (hij : i ≠ j) :
    form (W.gram E) (b i) + form (W.gram E) (b j) ≤
      (LinearMap.trace ℂ H (W.gram E)).re := by
  classical
  rw [LinearMap.trace_eq_sum_inner _ b, Complex.re_sum]
  let f := fun k => form (W.gram E) (b k)
  change f i + f j ≤ ∑ k, f k
  rw [← sum_pair hij]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => W.form_nonneg E (b k)

variable [DecidableEq ι] {P E : Finset ι} {D e₀ σ : ℝ}

/-- Only the lower half of the unit-vector near-isometry is needed. -/
structure Budget (P E : Finset ι) (D e₀ σ : ℝ) : Prop where
  subset : E ⊆ P
  row_bound : ∀ v ∈ E, ‖W.row v‖ ^ 2 ≤ D
  lower : ∀ x : H, ‖x‖ = 1 → 1 - e₀ ≤ W.energy P (W.eval x)
  erased : D * W.mass E ≤ 1 + σ

/-- With an orthonormal coordinate system, the observations are obtained
by the paper's linear combination of the column values. -/
theorem eval_coordinates {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℂ H)
    (x : H) (v : ι) : W.eval x v = ∑ i, b.repr x i * W.eval (b i) v := by
  conv_lhs => rw [← b.sum_repr x]
  simp only [eval, inner_sum, inner_smul_right]

/-- From columnwise degree bounds and the first estimate in (12). -/
theorem budget_of_columns {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℂ H)
    (d : κ → ℝ) (hE : E ⊆ P)
    (hcol : ∀ v ∈ E, ∀ i, ‖W.eval (b i) v‖ ≤ d i)
    (hnear : ∀ x : H, |W.energy P (W.eval x) - ‖x‖ ^ 2| ≤ e₀ * ‖x‖ ^ 2)
    (herase : (∑ i, d i ^ 2) * W.mass E ≤ 1 + σ) :
    W.Budget P E (∑ i, d i ^ 2) e₀ σ := by
  refine ⟨hE, ?_, ?_, herase⟩
  · intro v hv
    rw [← b.sum_sq_norm_inner_left]
    exact sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hcol v hv i) _
  · intro x hx
    have h := (abs_le.mp (hnear x)).1
    rw [hx, one_pow, mul_one] at h
    linarith

theorem split_energy (hE : E ⊆ P) (x : H) :
    form (W.gram (P \ E)) x + form (W.gram E) x = W.energy P (W.eval x) := by
  rw [W.form_gram, W.form_gram]
  exact sum_sdiff hE

variable {W} {n : ℕ} (hn : Module.finrank ℂ H = n + 1)

theorem Budget.trace (B : W.Budget P E D e₀ σ) :
    (LinearMap.trace ℂ H (W.gram E)).re ≤ 1 + σ :=
  (W.trace_budget E B.row_bound).trans B.erased

/-- General cutoff, valid even without a smallness condition. -/
theorem Budget.cutoff (B : W.Budget P E D e₀ σ)
    (i : Fin (n + 1)) (hi : i ≠ Fin.last n) :
    1 - e₀ - (1 + σ) / 2 ≤ (W.symmetric (P \ E)).eigenvalues hn i := by
  let h := W.symmetric (P \ E)
  let b := h.eigenvectorBasis hn
  have total := (W.pair_le_trace E b hi).trans B.trace
  have low (k : Fin (n + 1)) :
      1 - e₀ ≤ h.eigenvalues hn k + form (W.gram E) (b k) := by
    have hk := B.lower (b k) (b.norm_eq_one k)
    rw [← W.split_energy B.subset, form_basis h hn] at hk
    exact hk
  change _ ≤ h.eigenvalues hn i
  linarith only [total, low i, low (Fin.last n), h.eigenvalues_antitone hn (Fin.le_last i)]

/-- All indices except the last, so this counts multiplicity. -/
theorem Budget.gap (B : W.Budget P E D e₀ σ)
    (hsmall : e₀ + σ ≤ 1 / 100000000) (hs : 0 ≤ σ)
    (i : Fin (n + 1)) (hi : i ≠ Fin.last n) :
    1 / 3 ≤ (W.symmetric (P \ E)).eigenvalues hn i := by
  refine le_trans ?_ (B.cutoff hn i hi)
  linarith

/-- For every unit vector with energy at most the cutoff. -/
theorem Budget.temple_third (B : W.Budget P E D e₀ σ)
    (hsmall : e₀ + σ ≤ 1 / 100000000) (hs : 0 ≤ σ)
    (x : H) (hx : ‖x‖ = 1) (hr : form (W.gram (P \ E)) x ≤ 1 / 3) :
    let ρ := form (W.gram (P \ E)) x
    let ℓ := least (W.symmetric (P \ E)) hn
    0 ≤ (ρ - ℓ) * (1 / 3 - ρ) ∧
      (ρ - ℓ) * (1 / 3 - ρ) ≤ ‖residual (W.gram (P \ E)) x‖ ^ 2 :=
  ⟨mul_nonneg (sub_nonneg.mpr (least_le (W.symmetric (P \ E)) hn x hx)) (sub_nonneg.mpr hr),
    temple (W.symmetric (P \ E)) hn x hx (B.gap hn hsmall hs)⟩

end Window

/-- For a unit vector the residual is orthogonal to the vector. It suffices to test
against perpendicular unit vectors. The zero residual needs no test vector. -/
theorem residual_le_of_tests {T : H →ₗ[ℂ] H} (x : H) (hx : ‖x‖ = 1)
    (hreal : ⟪x, T x⟫_ℂ = (form T x : ℂ)) {b : ℝ} (hb : 0 ≤ b)
    (htest : ∀ y : H, ‖y‖ = 1 → ⟪x, y⟫_ℂ = 0 → ‖⟪y, T x⟫_ℂ‖ ≤ b) :
    ‖residual T x‖ ≤ b := by
  let u := residual T x
  have hu : ⟪x, u⟫_ℂ = 0 := by
    rw [show u = T x - (form T x : ℂ) • x from rfl, inner_sub_right, hreal,
      inner_smul_right, inner_self_eq_norm_sq_to_K, hx]
    simp
  change ‖u‖ ≤ b
  by_cases hz : u = 0
  · simpa [hz] using hb
  let y := (‖u‖⁻¹ : ℂ) • u
  have hy : ‖y‖ = 1 := norm_smul_inv_norm hz
  have hxy : ⟪x, y⟫_ℂ = 0 := by rw [inner_smul_right, hu, mul_zero]
  have hyx : ⟪y, x⟫_ℂ = 0 := by rw [← inner_conj_symm, hxy, map_zero]
  have htest' : ‖⟪y, u⟫_ℂ‖ ≤ b := by
    change ‖⟪y, T x - (form T x : ℂ) • x⟫_ℂ‖ ≤ b
    rw [inner_sub_right, inner_smul_right, hyx, mul_zero, sub_zero]
    exact htest y hy hxy
  have heq : ⟪y, u⟫_ℂ = (‖u‖ : ℂ) := by
    rw [inner_smul_left, map_inv₀, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
    have hne : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    change (‖u‖ : ℂ)⁻¹ * (‖u‖ : ℂ) ^ 2 = _
    rw [sq, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  rw [heq, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at htest'
  exact htest'

/-- The numerical passage from Temple's bound to (24). -/
theorem quadratic_arithmetic {ρ ℓ m t v e₀ η R : ℝ}
    (hm : 0 ≤ m) (ht : 0 ≤ t) (hv : 0 ≤ v) (he : 0 ≤ e₀) (hη : 0 ≤ η)
    (hQ : m + t ≤ 1 / 1000) (hρ : ρ ≤ 3 * (m + t) / 2)
    (hle : ℓ ≤ ρ) (hT : (ρ - ℓ) * (1 / 3 - ρ) ≤ R ^ 2)
    (hR : 0 ≤ R) (hbound : R ≤ t * Real.sqrt v + m * (4 * e₀ + 2 * η)) :
    0 ≤ ρ - ℓ ∧ ρ - ℓ ≤ 8 * v * t ^ 2 + 128 * (e₀ + η) ^ 2 * m ^ 2 := by
  have hgap : 1 / 4 < 1 / 3 - ρ := by linarith
  have h1 := mul_le_mul_of_nonneg_left hgap.le (sub_nonneg.mpr hle)
  have h2 : R ≤ t * Real.sqrt v + 4 * (e₀ + η) * m := by
    nlinarith only [hbound, mul_nonneg hm hη]
  have h3 := pow_le_pow_left₀ hR h2 2
  have h4 := sq_nonneg (t * Real.sqrt v - 4 * (e₀ + η) * m)
  have h5 := congrArg (fun q : ℝ => t ^ 2 * q) (Real.sq_sqrt hv)
  exact ⟨sub_nonneg.mpr hle, by nlinarith only [h1, hT, h3, h4, h5]⟩

namespace Window

variable {ι : Type*} [DecidableEq ι] {W : Window ι H}
  {P E C : Finset ι} {D e₀ σ m t v η : ℝ} {n : ℕ}

theorem Budget.quadratic [FiniteDimensional ℂ H] (hn : Module.finrank ℂ H = n + 1)
    (B : W.Budget P E D e₀ σ) (hs : 0 ≤ σ) (hsmall : e₀ + σ ≤ 1 / 100000000)
    (x : H) (hx : ‖x‖ = 1)
    (hm : 0 ≤ m) (ht : 0 ≤ t) (hv : 0 ≤ v) (he : 0 ≤ e₀) (hη : 0 ≤ η)
    (hQ : m + t ≤ 1 / 1000)
    (hρ : W.energy (P \ E) (W.eval x) ≤ 3 * (m + t) / 2)
    (hR : ‖residual (W.gram (P \ E)) x‖ ≤ t * Real.sqrt v + m * (4 * e₀ + 2 * η)) :
    let ρ := W.energy (P \ E) (W.eval x)
    let ℓ := least (W.symmetric (P \ E)) hn
    0 ≤ ρ - ℓ ∧ ρ - ℓ ≤ 8 * v * t ^ 2 + 128 * (e₀ + η) ^ 2 * m ^ 2 := by
  rw [← W.form_gram] at hρ ⊢
  exact quadratic_arithmetic hm ht hv he hη hQ hρ (least_le (W.symmetric (P \ E)) hn x hx)
    (temple (W.symmetric (P \ E)) hn x hx (B.gap hn hsmall hs)) (norm_nonneg _) hR

/-- The variational definition, independent of any enumeration of eigenvalues. -/
def minimum (W : Window ι H) (U : Finset ι) : ℝ :=
  sInf {r : ℝ | ∃ x : H, ‖x‖ = 1 ∧ W.energy U (W.eval x) = r}

theorem minimum_eq [FiniteDimensional ℂ H] (W : Window ι H) (U : Finset ι)
    (hn : Module.finrank ℂ H = n + 1) :
    W.minimum U = least (W.symmetric U) hn := by
  have h := least_isLeast (W.symmetric U) hn
  simp_rw [W.form_gram] at h
  exact h.isGLB.csInf_eq ⟨_, h.1⟩

theorem minimum_attained [FiniteDimensional ℂ H] (W : Window ι H) (U : Finset ι)
    (hn : Module.finrank ℂ H = n + 1) :
    IsLeast {r : ℝ | ∃ x : H, ‖x‖ = 1 ∧ W.energy U (W.eval x) = r} (W.minimum U) := by
  rw [W.minimum_eq U hn]
  simpa only [W.form_gram] using least_isLeast (W.symmetric U) hn

theorem one_column_energy [FiniteDimensional ℂ H] (W : Window ι H) (U : Finset ι)
    (h1 : Module.finrank ℂ H = 1) (x : H) (hx : ‖x‖ = 1) :
    W.energy U (W.eval x) = W.minimum U := by
  rw [← W.form_gram, W.minimum_eq U (n := 0) h1]
  exact one_column (W.symmetric U) h1 x hx

/-- Second-largest deleted eigenvalue bound, using the same pair argument. -/
theorem Budget.deleted [FiniteDimensional ℂ H] (hn : Module.finrank ℂ H = n + 1)
    (B : W.Budget P E D e₀ σ) (i : Fin (n + 1)) (hi : i ≠ 0) :
    (W.symmetric E).eigenvalues hn i ≤ (1 + σ) / 2 := by
  have ht := (W.pair_le_trace E ((W.symmetric E).eigenvectorBasis hn) hi).trans B.trace
  rw [form_basis, form_basis] at ht
  linarith only [ht, (W.symmetric E).eigenvalues_antitone hn (Fin.zero_le i)]

/-- When the minimum is small, its eigenspace has dimension one. -/
theorem Budget.simple [FiniteDimensional ℂ H] (hn : Module.finrank ℂ H = n + 1)
    (B : W.Budget P E D e₀ σ) (hs : 0 ≤ σ) (hsmall : e₀ + σ ≤ 1 / 100000000)
    (hl : W.minimum (P \ E) < 1 / 3) :
    Module.finrank ℂ (Module.End.eigenspace (W.gram (P \ E)) (W.minimum (P \ E) : ℂ)) = 1 := by
  classical
  let h := W.symmetric (P \ E)
  rw [← h.card_filter_eigenvalues_eq hn, Finset.card_eq_one]
  refine ⟨Fin.last n, ?_⟩
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  change ((h.eigenvalues hn i : ℂ) = (W.minimum (P \ E) : ℂ)) ↔ i = Fin.last n
  rw [Complex.ofReal_inj]
  constructor
  · intro hi
    by_contra hne
    exact (not_le.mpr hl) (le_trans (B.gap hn hsmall hs i hne) hi.le)
  · rintro rfl
    exact (W.minimum_eq _ hn).symm

theorem cross_bound (W : Window ι H) (U : Finset ι) (f g : ι → ℂ)
    {b : ℝ} (h : ∀ v ∈ U, ‖f v‖ * ‖g v‖ ≤ b) :
    ‖W.cross U f g‖ ≤ W.mass U * b := by
  rw [cross, mass, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i hi
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (W.nonneg i),
    RCLike.norm_conj, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i hi) (W.nonneg i)

variable {f r : ι → ℂ} {x : H} {M J : ℝ}

/-- Sample-level data of the projected line. The functions f and r are the
evaluations of the completed unit vector and its missing part, respectively.
The inequalities on mixed moments are for the full sample. -/
structure Projected (W : Window ι H) (P E C : Finset ι) (x : H) (f r : ι → ℂ)
    (M J D m e₀ : ℝ) : Prop where
  subset : C ⊆ P
  Mpos : 0 < M
  Jle : J ≤ D
  missing : m = 1 - J / M
  unit : ‖x‖ = 1
  projection : ∀ i ∈ P, (Real.sqrt (1 - m) : ℂ) * W.eval x i = f i - r i
  on_coset : ∀ i ∈ C, ‖f i‖ ^ 2 = M
  off_coset : ∀ i ∈ P, i ∉ C → f i = 0
  aligned : ∀ i ∈ C, r i = (m : ℂ) * f i
  row_r : ∀ i ∈ E \ C, ‖r i‖ ≤ m * Real.sqrt M
  row_perp : ∀ y : H, ‖y‖ = 1 → ⟪x, y⟫_ℂ = 0 → ∀ i ∈ C,
    ‖W.eval y i‖ ≤ Real.sqrt (D - J)
  full_f : |W.energy P f - 1| ≤ e₀
  full_r : |W.energy P r - m| ≤ 25 / 4 * e₀ * m ^ 2
  mixed_f : ∀ y : H, ‖y‖ = 1 → ⟪x, y⟫_ℂ = 0 → ‖W.cross P f (W.eval y)‖ ≤ 5 / 4 * e₀
  mixed_r : ∀ y : H, ‖y‖ = 1 → ⟪x, y⟫_ℂ = 0 → ‖W.cross P r (W.eval y)‖ ≤ 5 / 2 * e₀ * m

/-- The part of the missing sample supported away from the coset. -/
def outside (m : ℝ) (f r : ι → ℂ) (i : ι) : ℂ := r i - (m : ℂ) * f i

namespace Projected

variable (A : W.Projected P E C x f r M J D m e₀)
include A

theorem vanish (i : ι) (hi : i ∈ C) : outside m f r i = 0 := by
  rw [outside, A.aligned i hi, sub_self]

theorem full_mass : W.energy P f = M * W.mass C := by
  rw [energy, mass, mul_sum, ← sum_subset A.subset (f := fun i => W.p i * ‖f i‖ ^ 2)
    (fun i hi hC => by simp [A.off_coset i hi hC])]
  exact sum_congr rfl fun i hi => by rw [A.on_coset i hi, mul_comm]

theorem surviving_mass : W.energy (P \ E) f = M * W.mass (C \ E) := by
  have sub : C \ E ⊆ P \ E := Finset.sdiff_subset_sdiff_left E A.subset
  rw [energy, mass, mul_sum, ← sum_subset sub (f := fun i => W.p i * ‖f i‖ ^ 2)
    (fun i hi hC => by
      rw [A.off_coset i (mem_sdiff.mp hi).1
        (fun h => hC (mem_sdiff.mpr ⟨h, (mem_sdiff.mp hi).2⟩))]
      simp)]
  exact sum_congr rfl fun i hi => by rw [A.on_coset i (mem_sdiff.mp hi).1, mul_comm]

theorem energy_split (hE : E ⊆ P) (hm : m ≤ 1) :
    (1 - m) * W.energy (P \ E) (W.eval x) =
    (1 - m) ^ 2 * (M * W.mass (C \ E)) + W.energy P r -
      m ^ 2 * W.energy P f - W.energy (E \ C) r := by
  have hp : (1 - m) * W.energy (P \ E) (W.eval x) =
      (1 - m) ^ 2 * W.energy (P \ E) f + W.energy (P \ E) (outside m f r) := by
    simp only [energy, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have heq := congrArg norm (A.projection i (mem_sdiff.mp hi).1)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at heq
    have hn := congrArg (fun a : ℝ => a ^ 2) heq
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hm)] at hn
    by_cases hc : i ∈ C
    · rw [A.aligned i hc, ← one_sub_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hm), mul_pow] at hn
      rw [A.vanish i hc, norm_zero]
      linarith only [congrArg (fun z : ℝ => W.p i * z) hn]
    · have hf := A.off_coset i (mem_sdiff.mp hi).1 hc
      simp only [hf, zero_sub, norm_neg] at hn
      simp only [outside, hf, mul_zero, sub_zero, norm_zero]
      linarith only [congrArg (fun z : ℝ => W.p i * z) hn]
  have hf : W.energy P r = m ^ 2 * W.energy P f + W.energy P (outside m f r) := by
    simp only [energy, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    by_cases hc : i ∈ C
    · rw [A.vanish i hc, norm_zero, A.aligned i hc, norm_mul, mul_pow,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    · simp [outside, A.off_coset i hi hc]
  have hu : W.energy E (outside m f r) = W.energy (E \ C) r := by
    rw [energy, energy, ← sum_subset (Finset.sdiff_subset (s := E) (t := C))
      (f := fun i => W.p i * ‖outside m f r i‖ ^ 2)
      (fun i hi hC => by
        have hc : i ∈ C := by by_contra h; exact hC (mem_sdiff.mpr ⟨hi, h⟩)
        simp [A.vanish i hc])]
    apply sum_congr rfl
    intro i hi
    simp [outside, A.off_coset i (hE (mem_sdiff.mp hi).1) (mem_sdiff.mp hi).2]
  have hs : W.energy (P \ E) (outside m f r) + W.energy E (outside m f r) =
      W.energy P (outside m f r) := sum_sdiff hE
  rw [A.surviving_mass] at hp
  linarith only [hp, hf, hu, hs]

theorem mixed_split (hE : E ⊆ P) (y : H) :
    (Real.sqrt (1 - m) : ℂ) * ⟪y, W.gram (P \ E) x⟫_ℂ =
    ((1 - m : ℝ) : ℂ) * W.cross (C \ E) f (W.eval y) +
      (m : ℂ) * W.cross P f (W.eval y) - W.cross P r (W.eval y) +
        W.cross (E \ C) r (W.eval y) := by
  let g := W.eval y
  let k := outside m f r
  have H₁ : (Real.sqrt (1 - m) : ℂ) * W.cross (P \ E) (W.eval x) g =
      ((1 - m : ℝ) : ℂ) * W.cross (P \ E) f g - W.cross (P \ E) k g := by
    simp only [cross, mul_sum, ← sum_sub_distrib, Complex.ofReal_sub, Complex.ofReal_one]
    apply sum_congr rfl
    intro i hi
    dsimp only [k, outside]
    rw [← mul_assoc, mul_left_comm (Real.sqrt (1 - m) : ℂ) (W.p i : ℂ),
      A.projection i (mem_sdiff.mp hi).1]
    ring
  have H₂ : W.cross (P \ E) f g = W.cross (C \ E) f g := by
    apply Eq.symm
    apply sum_subset (Finset.sdiff_subset_sdiff_left E A.subset)
    intro i hi hC
    have hc : i ∉ C := fun h => hC (mem_sdiff.mpr ⟨h, (mem_sdiff.mp hi).2⟩)
    simp [A.off_coset i (mem_sdiff.mp hi).1 hc]
  have H₃ : W.cross E k g = W.cross (E \ C) r g := by
    rw [cross, cross, ← sum_subset (Finset.sdiff_subset (s := E) (t := C))
      (f := fun i => (W.p i : ℂ) * k i * conj (g i))
      (fun i hi hC => by
        have hc : i ∈ C := by by_contra h; exact hC (mem_sdiff.mpr ⟨hi, h⟩)
        simp [k, A.vanish i hc])]
    apply sum_congr rfl
    intro i hi
    simp [k, outside, A.off_coset i (hE (mem_sdiff.mp hi).1) (mem_sdiff.mp hi).2]
  have H₄ : W.cross P k g = W.cross P r g - (m : ℂ) * W.cross P f g := by
    simp only [cross, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    dsimp only [k, outside]
    ring
  have H₅ : W.cross (P \ E) k g + W.cross E k g = W.cross P k g := sum_sdiff hE
  rw [H₃, H₄] at H₅
  rw [H₂, eq_sub_of_add_eq H₅] at H₁
  rw [W.inner_gram, H₁]
  dsimp only [g]
  ring

/-- A coarse bound on D/M suffices for the last simplification of the residual.
It follows already from the mass of the coset and the erasure budget. -/
theorem degree_le (B : W.Budget P E D e₀ σ) (hs : 0 ≤ σ)
    (hsmall : e₀ + σ ≤ 1 / 100000000) (hm : 0 ≤ m)
    (hQ : m + M * W.mass (C \ E) ≤ 1 / 1000) : D ≤ 2 * M := by
  have hsub : C \ (C \ E) ⊆ E := by
    intro i hi
    by_contra h
    exact (mem_sdiff.mp hi).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1, h⟩)
  have hle : W.mass (C \ (C \ E)) ≤ W.mass E :=
    sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => W.nonneg i
  have hmass : W.mass (C \ (C \ E)) + W.mass (C \ E) = W.mass C :=
    sum_sdiff Finset.sdiff_subset
  have hfull := (abs_le.mp A.full_f).1
  rw [A.full_mass] at hfull
  have hl : 9 / 10 ≤ M * W.mass E := by
    linarith only [hsmall, hs, hm, hQ, hfull,
      mul_le_mul_of_nonneg_left hle A.Mpos.le,
      congrArg (fun u : ℝ => M * u) hmass]
  by_contra! hd
  have hD := mul_le_mul_of_nonneg_right hd.le (W.mass_nonneg E)
  have he := (abs_nonneg _).trans A.full_f
  linarith only [B.erased, hl, hD, hsmall, he]

theorem coset_cross (y : H) (hy : ‖y‖ = 1) (hxy : ⟪x, y⟫_ℂ = 0) :
    ‖W.cross (C \ E) f (W.eval y)‖ ≤
      (M * W.mass (C \ E)) * Real.sqrt ((D - J) / M) := by
  have hM := A.Mpos
  calc
    _ ≤ W.mass (C \ E) * (Real.sqrt M * Real.sqrt (D - J)) := by
      apply W.cross_bound
      intro i hi
      have hc := (mem_sdiff.mp hi).1
      have hf : ‖f i‖ = Real.sqrt M := by
        rw [← A.on_coset i hc, Real.sqrt_sq (norm_nonneg _)]
      rw [hf]
      exact mul_le_mul_of_nonneg_left (A.row_perp y hy hxy i hc) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_div' _ hM.le]
      have hp : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
      field_simp
      rw [Real.sq_sqrt hM.le, mul_right_comm]

theorem other_cross (B : W.Budget P E D e₀ σ) (hm : 0 ≤ m)
    (hD : D ≤ 2 * M) (y : H) (hy : ‖y‖ = 1) :
    ‖W.cross (E \ C) r (W.eval y)‖ ≤ m * (3 / 2 * (M * W.mass (E \ C))) := by
  have hM := A.Mpos
  calc
    _ ≤ W.mass (E \ C) * (m * Real.sqrt M * (3 / 2 * Real.sqrt M)) := by
      apply W.cross_bound
      intro i hi
      have hrow : ‖W.row i‖ ≤ 3 / 2 * Real.sqrt M := by
        have h := B.row_bound i (mem_sdiff.mp hi).1
        nlinarith only [h, hD, hM, Real.sq_sqrt hM.le, Real.sqrt_nonneg M]
      have hval := norm_inner_le_norm (𝕜 := ℂ) (W.row i) y
      rw [hy, mul_one] at hval
      exact mul_le_mul (A.row_r i hi) (hval.trans hrow) (norm_nonneg _) (by positivity)
    _ = _ := by
      linarith only [congrArg (fun z : ℝ => W.mass (E \ C) * m * z) (Real.sq_sqrt hM.le)]

omit A in
private theorem simplify_test {q b c : ℝ}
    (hm : 0 ≤ m) (hm' : m ≤ 1 / 1000) (he : 0 ≤ e₀) (hη : 0 ≤ η)
    (hb : 0 ≤ b) (hq : q = Real.sqrt (1 - m))
    (hh : q * c ≤ (1 - m) * b + m * (5 / 4 * e₀) + 5 / 2 * e₀ * m +
      m * (3 / 2 * η)) :
    c ≤ b + m * (4 * e₀ + 2 * η) := by
  have hq' : 1 - m ≤ q := by
    rw [hq]
    nlinarith only [Real.sq_sqrt (show 0 ≤ 1 - m by linarith), Real.sqrt_nonneg (1 - m),
      hm, hm']
  have hp : 15 / 16 ≤ q := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < q by linarith)
  linarith only [hh, mul_le_mul_of_nonneg_right hq' hb,
    mul_le_mul_of_nonneg_right hp (mul_nonneg hm he),
    mul_le_mul_of_nonneg_right hp (mul_nonneg hm hη), mul_nonneg hm hη]

theorem test (B : W.Budget P E D e₀ σ) (hm : 0 ≤ m) (hm' : m ≤ 1 / 1000)
    (hD : D ≤ 2 * M) (y : H) (hy : ‖y‖ = 1) (hxy : ⟪x, y⟫_ℂ = 0) :
    ‖⟪y, W.gram (P \ E) x⟫_ℂ‖ ≤
      (M * W.mass (C \ E)) * Real.sqrt ((D - J) / M) +
        m * (4 * e₀ + 2 * (M * W.mass (E \ C))) := by
  have hM := A.Mpos
  have hη := mul_nonneg hM.le (W.mass_nonneg (E \ C))
  have ht := mul_nonneg hM.le (W.mass_nonneg (C \ E))
  have he := (abs_nonneg _).trans A.full_f
  have h1 : 0 ≤ 1 - m := by linarith
  apply simplify_test hm hm' he hη (mul_nonneg ht (Real.sqrt_nonneg _)) rfl
  rw [← Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Complex.norm_real, ← norm_mul,
    A.mixed_split B.subset y]
  refine (norm_add_le _ _).trans (add_le_add ?_ (A.other_cross B hm hD y hy))
  refine (norm_sub_le _ _).trans (add_le_add ?_ (A.mixed_r y hy hxy))
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1]
    exact mul_le_mul_of_nonneg_left (A.coset_cross y hy hxy) h1
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hm]
    exact mul_le_mul_of_nonneg_left (A.mixed_f y hy hxy) hm

/-- The residual estimate in §6.4, also valid for a zero-dimensional complement. -/
theorem residual_bound (B : W.Budget P E D e₀ σ) (hs : 0 ≤ σ)
    (hsmall : e₀ + σ ≤ 1 / 100000000) (hm : 0 ≤ m)
    (hQ : m + M * W.mass (C \ E) ≤ 1 / 1000) :
    ‖residual (W.gram (P \ E)) x‖ ≤
      (M * W.mass (C \ E)) * Real.sqrt ((D - J) / M) +
        m * (4 * e₀ + 2 * (M * W.mass (E \ C))) := by
  have hM := A.Mpos
  have hη := mul_nonneg hM.le (W.mass_nonneg (E \ C))
  have ht := mul_nonneg hM.le (W.mass_nonneg (C \ E))
  have he := (abs_nonneg _).trans A.full_f
  have hr : ⟪x, W.gram (P \ E) x⟫_ℂ = (form (W.gram (P \ E)) x : ℂ) := by
    rw [W.inner_gram, cross_self, W.form_gram]
  exact residual_le_of_tests x A.unit hr (by positivity)
    (A.test B hm (by linarith) (A.degree_le B hs hsmall hm hQ))

/-- The cancellation of the coset contribution in (23). -/
theorem projected_energy (hE : E ⊆ P) (hm' : m ≤ 1 / 1000) :
    |W.energy (P \ E) (W.eval x) -
      (m + (1 - m) * (M * W.mass (C \ E)) - W.energy (E \ C) r / (1 - m))| ≤
        8 * e₀ * m ^ 2 := by
  have hpos : 0 < 1 - m := by linarith
  have h1 := A.energy_split hE (by linarith)
  have h2 := mul_div_cancel₀ (W.energy (E \ C) r) hpos.ne'
  have he := (abs_nonneg _).trans A.full_f
  have h3 : 29 / 4 * e₀ * m ^ 2 ≤ (1 - m) * (8 * e₀ * m ^ 2) := by
    linarith only [mul_le_mul_of_nonneg_right
      (show (29 : ℝ) / 4 ≤ (1 - m) * 8 by linarith) (mul_nonneg he (sq_nonneg m))]
  have hf := abs_le.mp A.full_f
  have hr := abs_le.mp A.full_r
  have hu := mul_le_mul_of_nonneg_left hf.2 (sq_nonneg m)
  have hl := mul_le_mul_of_nonneg_left hf.1 (sq_nonneg m)
  apply abs_le.mpr
  constructor <;> apply le_of_mul_le_mul_left _ hpos <;>
    linarith only [h1, h2, h3, hu, hl, hr.1, hr.2]

theorem rayleigh_bound (hE : E ⊆ P) (he : e₀ ≤ 1 / 100000000)
    (hm : 0 ≤ m) (hQ : m + M * W.mass (C \ E) ≤ 1 / 1000) :
    W.energy (P \ E) (W.eval x) ≤ 3 * (m + M * W.mass (C \ E)) / 2 := by
  have ht := mul_nonneg A.Mpos.le (W.mass_nonneg (C \ E))
  have hm' : m ≤ 1 / 1000 := by linarith
  have hU := div_nonneg (W.energy_nonneg (E \ C) r) (show 0 ≤ 1 - m by linarith)
  have herr := mul_le_mul_of_nonneg_right he (sq_nonneg m)
  have hρ := (abs_le.mp (A.projected_energy hE hm')).2
  linarith only [hρ, hU, herr, mul_le_mul_of_nonneg_left hm' hm, mul_nonneg hm ht, hm, ht]

/-- Estimate (24) for the actual variational minimum. No eigenvalues, test bounds
on the surviving operator or Rayleigh bounds are supplied by the caller. -/
theorem quadratic_estimate [FiniteDimensional ℂ H] (hn : Module.finrank ℂ H = n + 1)
    (B : W.Budget P E D e₀ σ) (hs : 0 ≤ σ)
    (hsmall : e₀ + σ ≤ 1 / 100000000) (hm : 0 ≤ m)
    (hQ : m + M * W.mass (C \ E) ≤ 1 / 1000) :
    let t := M * W.mass (C \ E)
    let η := M * W.mass (E \ C)
    let v₀ := (D - J) / M
    let ρ := W.energy (P \ E) (W.eval x)
    let ℓ := W.minimum (P \ E)
    0 ≤ ρ - ℓ ∧ ρ - ℓ ≤ 8 * v₀ * t ^ 2 + 128 * (e₀ + η) ^ 2 * m ^ 2 := by
  rw [W.minimum_eq _ hn]
  exact B.quadratic hn hs hsmall x A.unit hm
    (mul_nonneg A.Mpos.le (W.mass_nonneg _)) (div_nonneg (sub_nonneg.mpr A.Jle) A.Mpos.le)
    ((abs_nonneg _).trans A.full_f) (mul_nonneg A.Mpos.le (W.mass_nonneg _)) hQ
    (A.rayleigh_bound B.subset (by linarith) hm hQ) (A.residual_bound B hs hsmall hm hQ)

end Projected

end Window

end PrimeSpectral
