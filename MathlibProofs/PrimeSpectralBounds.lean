import PrimeSpectral

/-!
# From the projected line to the small score estimate

These corollaries check the passage from (23) and (24) to (25) and the
inequality in (4b) of the paper. The score here is for one supplied line.
Identification with the minimum over triples is a separate question.
-/

open Finset

namespace PrimeSpectral.Window.Projected

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [DecidableEq ι]
  {W : Window ι H} {P E C : Finset ι} {x : H} {f r : ι → ℂ}
  {M J D m e₀ σ : ℝ} (A : W.Projected P E C x f r M J D m e₀)

include A

/-- The energy removed away from the coset is at most η m². -/
theorem outside_energy :
    W.energy (E \ C) r ≤ (M * W.mass (E \ C)) * m ^ 2 := by
  rw [energy, mass, mul_sum, sum_mul]
  refine sum_le_sum fun i hi => ?_
  have h := pow_le_pow_left₀ (norm_nonneg _) (A.row_r i hi) 2
  rw [mul_pow, Real.sq_sqrt A.Mpos.le] at h
  exact (mul_le_mul_of_nonneg_left h (W.nonneg i)).trans_eq (by ring)

variable (B : W.Budget P E D e₀ σ) (hs : 0 ≤ σ)
  (hsmall : e₀ + σ ≤ 1 / 100000000) (hm : 0 ≤ m)
  (hQ : m + M * W.mass (C \ E) ≤ 1 / 1000)

include B hs hsmall hm hQ

/-- The bounds needed from (14) at the projected line. The erasure
budget controls D times the mass, whereas η uses M times the mass. -/
theorem erasure_bounds :
    let d := e₀ + σ + (m + M * W.mass (C \ E))
    (999 / 1000) * (M * W.mass (E \ C)) ≤ d ∧ (D - J) / M ≤ 3 * d := by
  let t := M * W.mass (C \ E)
  let η := M * W.mass (E \ C)
  let z := D / M
  change m + t ≤ 1 / 1000 at hQ
  have he := (abs_nonneg _).trans A.full_f
  have ht : 0 ≤ t := mul_nonneg A.Mpos.le (W.mass_nonneg _)
  have hη : 0 ≤ η := mul_nonneg A.Mpos.le (W.mass_nonneg _)
  have hz : 1 - m ≤ z := by
    rw [A.missing, sub_sub_cancel]
    exact div_le_div_of_nonneg_right A.Jle A.Mpos.le
  have hzmin : 999 / 1000 ≤ z := by linarith only [hz, hQ, ht]
  have hz₀ : 0 ≤ z := by linarith only [hzmin]
  have hbase : 1 / 2 ≤ 1 - e₀ - t := by linarith only [hQ, hsmall, hm, hs]
  have hmass : 1 - e₀ - t + η ≤ M * W.mass E := by
    have hdiff : W.mass (E \ C) - W.mass (C \ E) = W.mass E - W.mass C :=
      Finset.sum_sdiff_sub_sum_sdiff
    have hfull := (abs_le.mp A.full_f).1
    rw [A.full_mass] at hfull
    dsimp only [t, η]
    linarith only [hfull, congrArg (fun a : ℝ => M * a) hdiff]
  have herase : z * (1 - e₀ - t + η) ≤ 1 + σ := by
    refine (mul_le_mul_of_nonneg_left hmass hz₀).trans ?_
    rw [← mul_assoc, show z * M = D from div_mul_cancel₀ D A.Mpos.ne']
    exact B.erased
  set d := e₀ + σ + (m + t) with hd'
  have hd : 0 ≤ d := add_nonneg (add_nonneg he hs) (add_nonneg hm ht)
  have hzη : z * η ≤ d := by
    linarith only [herase, hd', mul_le_mul_of_nonneg_right hz
      (show 0 ≤ 1 - e₀ - t by linarith), mul_nonneg hm (add_nonneg he ht)]
  have hz' : z ≤ 1 + 2 * d := by
    apply le_of_mul_le_mul_right _ (show 0 < 1 - e₀ - t by linarith)
    linarith only [herase, hd', hm, mul_nonneg hz₀ hη,
      mul_le_mul_of_nonneg_left hbase hd]
  change 999 / 1000 * η ≤ d ∧ (D - J) / M ≤ 3 * d
  constructor
  · exact (mul_le_mul_of_nonneg_right hzmin hη).trans hzη
  · rw [sub_div]
    change z - J / M ≤ 3 * d
    linarith only [A.missing, hz', he, hs, ht, hd']

variable [FiniteDimensional ℂ H] {n : ℕ} (hn : Module.finrank ℂ H = n + 1)
include hn

/-- The asymmetric bounds (25) for the minimum over all observed unit vectors. -/
theorem minimum_error :
    let t := M * W.mass (C \ E)
    let η := M * W.mass (E \ C)
    let v₀ := (D - J) / M
    let δ := W.minimum (P \ E) - (m + t - m * t)
    (-(9 * e₀ + 2 * η) * m ^ 2 - 8 * v₀ * t ^ 2 ≤ δ) ∧ δ ≤ 8 * e₀ * m ^ 2 := by
  have ht := mul_nonneg A.Mpos.le (W.mass_nonneg (C \ E))
  have hm' : m ≤ 1 / 1000 := by linarith
  have hp : 0 < 1 - m := by linarith
  let η := M * W.mass (E \ C)
  have hη : 0 ≤ η := mul_nonneg A.Mpos.le (W.mass_nonneg _)
  have he := (abs_nonneg _).trans A.full_f
  have hsize : 128 * (e₀ + η) ≤ 1 / 4 := by
    dsimp only [η]
    linarith only [(A.erasure_bounds B hs hsmall hm hQ).1, hs, hsmall, hQ]
  have hcoef : 8 * e₀ + (10 / 9) * η + 128 * (e₀ + η) ^ 2 ≤ 9 * e₀ + 2 * η := by
    linarith only [he, hη, mul_le_mul_of_nonneg_right hsize (add_nonneg he hη)]
  have hU : W.energy (E \ C) r / (1 - m) ≤ 10 / 9 * η * m ^ 2 := by
    apply (div_le_iff₀ hp).mpr
    refine A.outside_energy.trans ?_
    change η * m ^ 2 ≤ _
    linarith only [mul_le_mul_of_nonneg_left (show 9 / 10 ≤ 1 - m by linarith)
      (mul_nonneg hη (sq_nonneg m))]
  have hU₀ := div_nonneg (W.energy_nonneg (E \ C) r) hp.le
  have hρ := abs_le.mp (A.projected_energy B.subset hm')
  have hℓ := A.quadratic_estimate hn B hs hsmall hm hQ
  dsimp only [η] at hU hcoef
  constructor
  · linarith only [hρ.1, hℓ.2, hU, mul_le_mul_of_nonneg_right hcoef (sq_nonneg m)]
  · linarith only [hρ.2, hℓ.1, hU₀]

/-- The bound in (4b), for the score of the supplied candidate. -/
theorem small_score :
    let t := M * W.mass (C \ E)
    let q := m + t
    |W.minimum (P \ E) - (q - m * t)| ≤ 24 * (e₀ + σ + q) * q ^ 2 := by
  let t := M * W.mass (C \ E)
  let d := e₀ + σ + (m + t)
  have ht : 0 ≤ t := mul_nonneg A.Mpos.le (W.mass_nonneg _)
  have he := (abs_nonneg _).trans A.full_f
  have hd : 0 ≤ d := add_nonneg (add_nonneg he hs) (add_nonneg hm ht)
  have hbounds := A.erasure_bounds B hs hsmall hm hQ
  have hc : 9 * e₀ + 2 * (M * W.mass (E \ C)) ≤ 12 * d := by
    dsimp only [d, t]
    linarith only [hbounds.1, he, hs, hm, ht]
  have hv : (D - J) / M ≤ 3 * d := hbounds.2
  have hlow : 8 * e₀ ≤ 24 * d := by
    dsimp only [d]
    linarith
  have hsum : 24 * d * m ^ 2 + 24 * d * t ^ 2 ≤ 24 * d * (m + t) ^ 2 := by
    linarith only [mul_nonneg hd (mul_nonneg hm ht)]
  have herr := A.minimum_error B hs hsmall hm hQ hn
  change |W.minimum (P \ E) - (m + t - m * t)| ≤ 24 * d * (m + t) ^ 2
  apply abs_le.mpr
  constructor
  · linarith only [herr.1, hsum, mul_le_mul_of_nonneg_right hc (sq_nonneg m),
      mul_le_mul_of_nonneg_right hv (sq_nonneg t), mul_nonneg hd (sq_nonneg m)]
  · linarith only [herr.2, hsum, mul_le_mul_of_nonneg_right hlow (sq_nonneg m),
      mul_nonneg hd (sq_nonneg t)]

/-- The numerical comparison following (4b), including zero score. -/
theorem score_error :
    let q := m + M * W.mass (C \ E)
    |W.minimum (P \ E) - q| ≤ 11 / 40 * q ^ 2 := by
  let t := M * W.mass (C \ E)
  have ht : 0 ≤ t := mul_nonneg A.Mpos.le (W.mass_nonneg _)
  have hc : 1 / 4 + 24 * (e₀ + σ + (m + t)) ≤ 11 / 40 := by
    linarith only [hsmall, hQ]
  have h := abs_le.mp (A.small_score B hs hsmall hm hQ hn)
  have h' := mul_le_mul_of_nonneg_right hc (sq_nonneg (m + t))
  change |W.minimum (P \ E) - (m + t)| ≤ 11 / 40 * (m + t) ^ 2
  apply abs_le.mpr
  constructor
  · linarith only [h.1, h', sq_nonneg (m - t)]
  · linarith only [h.2, h', sq_nonneg (m + t), mul_nonneg hm ht]

/-- The balance formula for a positive score in the same small range. -/
theorem balance (hq : 0 < m + M * W.mass (C \ E)) :
    let t := M * W.mass (C \ E)
    let q := m + t
    let ℓ := W.minimum (P \ E)
    |(q - ℓ) / q ^ 2 - (1 / 4 - (m - t) ^ 2 / (4 * q ^ 2))| ≤
      24 * (e₀ + σ + q) := by
  intro t q ℓ
  have hp : 0 < q ^ 2 := pow_pos hq _
  have h : (q - ℓ) / q ^ 2 - (1 / 4 - (m - t) ^ 2 / (4 * q ^ 2)) =
      -(ℓ - (q - m * t)) / q ^ 2 := by
    have hq' : 0 < q := hq
    field_simp
    dsimp only [q]
    ring
  rw [h, abs_div, abs_neg, abs_of_pos hp]
  exact (div_le_iff₀ hp).mpr (A.small_score B hs hsmall hm hQ hn)

/-- For the supplied small candidate, vanishing is a statement about mass.
A set inclusion would also need positive weights. -/
theorem minimum_zero_iff :
    W.minimum (P \ E) = 0 ↔ m = 0 ∧ W.mass (C \ E) = 0 := by
  let t := M * W.mass (C \ E)
  have ht : 0 ≤ t := mul_nonneg A.Mpos.le (W.mass_nonneg _)
  have hbound := A.score_error B hs hsmall hm hQ hn
  constructor
  · intro hz
    have hsq := mul_le_mul_of_nonneg_left hQ (add_nonneg hm ht)
    have hzero : m + t ≤ 0 := by linarith only [(abs_le.mp hbound).1, hz, hsq]
    have ht₀ : M * W.mass (C \ E) = 0 := by linarith only [hm, ht, hzero]
    exact ⟨by linarith only [hm, ht, hzero], (mul_eq_zero.mp ht₀).resolve_left A.Mpos.ne'⟩
  · rintro ⟨hm₀, ht₀⟩
    simpa [hm₀, ht₀] using hbound

/-- In particular, a complete observed block with no other columns gives ℓ = t. -/
theorem complete_block (hJ : J = M) (hD : D = M) :
    W.minimum (P \ E) = M * W.mass (C \ E) := by
  have hm₀ : m = 0 := by rw [A.missing, hJ, div_self A.Mpos.ne', sub_self]
  have h := A.minimum_error B hs hsmall hm hQ hn
  simp [hm₀, hJ, hD] at h
  linarith

end PrimeSpectral.Window.Projected

#print axioms PrimeSpectral.Window.Projected.outside_energy
#print axioms PrimeSpectral.Window.Projected.erasure_bounds
#print axioms PrimeSpectral.Window.Projected.minimum_error
#print axioms PrimeSpectral.Window.Projected.small_score
#print axioms PrimeSpectral.Window.Projected.score_error
#print axioms PrimeSpectral.Window.Projected.balance
#print axioms PrimeSpectral.Window.Projected.minimum_zero_iff
#print axioms PrimeSpectral.Window.Projected.complete_block
