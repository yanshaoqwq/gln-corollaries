import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite steps for the unconditional shrinking interval proof.
The analytic continuation, the Hadamard identity, the Cauchy integrals
and the number field estimates are written arguments.
-/

noncomputable section
open Finset
namespace StripZeros

/-- Coefficients of the k-th power, computed by convolution. -/
def powerCoeff (u : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => if j = 0 then 1 else 0
  | k + 1, j => ∑ i ∈ range (j+1), u i * powerCoeff u k (j-i)

theorem power_nonneg {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j) (k j : ℕ) :
    0 ≤ powerCoeff u k j := by
  induction k generalizing j with
  | zero => by_cases hj : j = 0 <;> simp [powerCoeff, hj]
  | succ k ih =>
      rw [powerCoeff]
      exact sum_nonneg fun i _ => mul_nonneg (hu i) (ih _)

theorem power_vanish {u : ℕ → ℝ} (hu : u 0 = 0) {k j : ℕ} (h : j < k) :
    powerCoeff u k j = 0 := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
      rw [powerCoeff]
      refine sum_eq_zero fun i hi_mem => ?_
      have hi_le : i ≤ j := by
        simpa [mem_range] using hi_mem
      by_cases hi : i = 0
      · simp [hi, hu]
      · rw [ih (show j - i < k by omega), mul_zero]

/-- The constant term of u is zero, so only k ≤ j matters even
when the outer series has uncontrolled coefficients above the cutoff. -/
theorem compose_nonneg {u g : ℕ → ℝ} {j d n : ℕ}
    (hu : ∀ i, 0 ≤ u i) (hu0 : u 0 = 0) (hg : ∀ i < d, 0 ≤ g i) (hj : j < d) :
    0 ≤ ∑ k ∈ range n, g k * powerCoeff u k j := by
  refine sum_nonneg fun k _ => ?_
  rcases lt_or_ge j k with h | h
  · rw [power_vanish hu0 h, mul_zero]
  · exact mul_nonneg (hg k (h.trans_lt hj)) (power_nonneg hu k j)

/-- Sum of the m partial sums of orders m through 2m-1.
Divide by m to get the linear taper. -/
def block (a : ℕ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ range m, ∑ j ∈ range (m+i+1), a j * x^j

theorem block_mono {a : ℕ → ℝ} {m : ℕ} {x y : ℝ}
    (ha : ∀ j < 2*m, 0 ≤ a j) (hx : 0 ≤ x) (hxy : x ≤ y) :
    block a m x ≤ block a m y := by
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  rw [mem_range] at hi hj
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy j) (ha j (by omega))

theorem block_zero (a : ℕ → ℝ) (m : ℕ) : block a m 0 = m * a 0 := by
  simp [block, sum_range_succ', zero_pow]

/-- Exact polynomial identity behind the Cauchy remainder kernel. -/
theorem taper_identity (m : ℕ) (z : ℂ) :
    (1-z)^2 * (∑ i ∈ range m, ∑ j ∈ range (m+i+1), z^j) =
      (m : ℂ) * (1-z) - z^(m+1) * (1-z^m) := by
  have aux (n : ℕ) : (1-z) * (∑ j ∈ range n, z^j) = 1-z^n := by
    have h := geom_sum_mul z n
    linear_combination -h
  rw [sq, mul_assoc, mul_sum]
  simp_rw [aux, show ∀ i : ℕ, m+i+1 = (m+1)+i from fun i => by omega,
    pow_add z (m+1), sum_sub_distrib, ← mul_sum]
  rw [sum_const, card_range, nsmul_eq_mul]
  linear_combination -(z^(m+1)) * aux m

/-- The contribution from small heights in the first 2m coefficients. -/
theorem phase_bound {q T t : ℝ} (hq : 0 < q) (hT : 0 < T)
    (ht : |t| ≤ T / q) {x : ℝ} (hx : T ≤ x)
    {k : ℝ} (hk : 0 ≤ k) (hkq : k ≤ q) :
    |k * Real.arctan (t/x)| ≤ 1 := by
  have hx' := hT.trans_le hx
  rw [abs_mul, abs_of_nonneg hk]
  calc
    _ ≤ q * |t / x| := mul_le_mul hkq Real.abs_arctan_le_abs (abs_nonneg _) hq.le
    _ = q * (|t| / x) := by rw [abs_div, abs_of_pos hx']
    _ ≤ 1 := by
      rw [← mul_div_assoc, div_le_iff₀ hx', one_mul, mul_comm]
      exact ((le_div_iff₀ hq).mp ht).trans hx

theorem phase_cos {v : ℝ} (hv : |v| ≤ 1) : 1 / 2 ≤ Real.cos v := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs] at hs
  linarith [Real.one_sub_sq_div_two_le_cos (x := v)]

/-- Absorb the analytic tail using m(1-r) ≥ 30 log(1/T). -/
theorem damping {T r : ℝ} {m : ℕ} (hT : 0 < T) (hr : 0 ≤ r)
    (hm : 30 * Real.log (1 / T) ≤ (m : ℝ) * (1-r)) :
    r^m ≤ T^30 := by
  have hr' : r ≤ Real.exp (r-1) := by linarith [Real.add_one_le_exp (r-1)]
  rw [one_div, Real.log_inv] at hm
  calc
    r^m ≤ Real.exp (r-1)^m := pow_le_pow_left₀ hr hr' m
    _ = Real.exp ((m : ℝ) * (r-1)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp ((30 : ℕ) * Real.log T) := by
      apply Real.exp_le_exp.mpr
      push_cast
      linarith
    _ = T^30 := by rw [Real.exp_nat_mul, Real.exp_log hT]

theorem tail_bound {T W y r : ℝ} {m : ℕ}
    (hT : 0 < T) (hW : 0 ≤ W) (hy : 0 ≤ y) (hyr : y ≤ r) (hr : r < 1)
    (hden : 1 ≤ (m : ℝ) * (1-r)) (hpow : r^m ≤ T^30) :
    (36 * W / T^6) * (2 * y^(m+1) / ((m : ℝ) * (1-y^2))) ≤ 72 * W * T^24 := by
  have hy1 : y ≤ 1 := hyr.trans hr.le
  have hs : y^2 ≤ r := by nlinarith
  have hd : 1 ≤ (m : ℝ) * (1-y^2) := hden.trans
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hp : y^(m+1) ≤ T^30 := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (pow_nonneg hy _) hy1).trans
      ((pow_le_pow_left₀ hy hyr m).trans hpow)
  calc
    _ ≤ (36 * W / T^6) * (2 * T^30) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (div_le_self (by positivity) hd).trans (by linarith)
    _ = _ := by field_simp <;> ring

/-- Monotonicity of the good polynomial transfers the vanishing at r
to bounds at every point of the segment. -/
theorem central_transfer {p e f : ℝ → ℝ} {X η r x : ℝ}
    (hx : 0 ≤ x) (hxr : x ≤ r)
    (hp : MonotoneOn p (Set.Icc 0 r)) (hp0 : 0 ≤ p 0)
    (he : ∀ t ∈ Set.Icc 0 r, |e t| ≤ X)
    (ht : ∀ t ∈ Set.Icc 0 r, |f t - (p t + e t)| ≤ η)
    (hf : f r = 0) :
    p 0 ≤ X + η ∧ |f x| ≤ 2 * (X + η) := by
  have hr := hx.trans hxr
  have h0 : (0 : ℝ) ∈ Set.Icc 0 r := ⟨le_rfl, hr⟩
  have h1 : x ∈ Set.Icc 0 r := ⟨hx, hxr⟩
  have h2 : r ∈ Set.Icc 0 r := ⟨hr, le_rfl⟩
  have hpr : p r ≤ X + η := by
    linarith [(abs_le.mp (he r h2)).1, (abs_le.mp (ht r h2)).1]
  have hpx := hp h1 h2 hxr
  have hpz := hp h0 h1 hx
  obtain ⟨hel, heu⟩ := abs_le.mp (he x h1)
  obtain ⟨htl, htu⟩ := abs_le.mp (ht x h1)
  exact ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem recovery {n d J X η f g l : ℝ}
    (hn : n ≤ 16*J) (hJ : J ≤ X + η)
    (hη : 0 ≤ η) (hX : 0 ≤ X) (hl : 0 ≤ l) (hl' : l ≤ 1)
    (hf : d / 2 - 64 * J - X ≤ f) (hg : g ≤ 40 * J + X)
    (ht : f ≤ l * g + 2 * (X + η)) :
    n + d ≤ 232 * (X + η) := by
  have hlg : l * g ≤ 40 * (X + η) + X :=
    (mul_le_mul_of_nonneg_left (show g ≤ 40 * (X + η) + X by linarith) hl).trans
      (mul_le_of_le_one_left (by positivity) hl')
  linarith

theorem count_bound {W N T : ℝ} {m : ℕ}
    (hW : 0 ≤ W) (hT : 0 < T) (hT' : T ≤ 1/4)
    (hw : W ≤ 232 * (128 * (1 + N) / T^3 * 4^m + 72 * W * T^24)) :
    W * T^3 ≤ 65536 * 4^m * (1+N) := by
  have hpow := pow_le_pow_left₀ hT.le hT' 24
  have hh := mul_le_mul_of_nonneg_left hpow hW
  have hsmall : 256 * (72 * W * T^24) ≤ W / 2 := by linarith
  have h : W ≤ 512 * (128 * (1 + N) / T^3 * 4^m) := by linarith
  field_simp at h
  linarith

end StripZeros

#print axioms StripZeros.power_nonneg
#print axioms StripZeros.power_vanish
#print axioms StripZeros.compose_nonneg
#print axioms StripZeros.block_mono
#print axioms StripZeros.block_zero
#print axioms StripZeros.taper_identity
#print axioms StripZeros.phase_bound
#print axioms StripZeros.phase_cos
#print axioms StripZeros.damping
#print axioms StripZeros.tail_bound
#print axioms StripZeros.central_transfer
#print axioms StripZeros.recovery
#print axioms StripZeros.count_bound
