import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Projection, lattice sums and the packet calculations for MissingSigns.md.
The unit-period theorem uses Mathlib Poisson summation.
-/

noncomputable section
open MeasureTheory Set
open scoped Pointwise ENNReal
namespace MissingSigns

/-- Meeting almost every coset of Lℤ costs at least L in Lebesgue measure. -/
theorem covering_length {S Z : Set ℝ} {L : ℝ} (hL : 0 < L) (hZ : volume Z = 0)
    (hc : ∀ x ∈ Ioc (0 : ℝ) L \ Z, ∃ n : ℤ, x + n • L ∈ S) :
    ENNReal.ofReal L ≤ volume S := by
  have hd : IsAddFundamentalDomain (AddSubgroup.zmultiples L)
      (Ioc (0 : ℝ) L) volume := by
    simpa using isAddFundamentalDomain_Ioc hL 0 volume
  let E := fun g : AddSubgroup.zmultiples L => (g +ᵥ S) ∩ Ioc (0 : ℝ) L
  have hs : Ioc (0 : ℝ) L \ Z ⊆ ⋃ g, E g := by
    intro x hx
    obtain ⟨n, hn⟩ := hc x hx
    let g : AddSubgroup.zmultiples L :=
      ⟨-(n • L), AddSubgroup.mem_zmultiples_iff.mpr ⟨-n, neg_smul n L⟩⟩
    refine mem_iUnion.mpr ⟨g, mem_vadd_set.mpr ⟨_, hn, ?_⟩, hx.1⟩
    change -(n • L) + (x + n • L) = x
    rw [add_comm x, neg_add_cancel_left]
  calc
    ENNReal.ofReal L = volume (Ioc (0 : ℝ) L \ Z) := by
      rw [measure_sdiff_null hZ, Real.volume_Ioc, sub_zero]
    _ ≤ volume (⋃ g, E g) := measure_mono hs
    _ ≤ ∑' g, volume (E g) := measure_iUnion_le E
    _ = volume S := (hd.measure_eq_tsum S).symm

theorem missing_residue {u : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hs : volume {x | 0 < u x} < ENNReal.ofReal L) :
    ∃ x ∈ Ioc (0 : ℝ) L, ∀ n : ℤ, u (x + n • L) ≤ 0 := by
  by_contra! h
  exact hs.not_ge (covering_length hL (measure_empty (μ := volume))
    (fun x hx => h x hx.1))

theorem nonpositive_term {u : ℤ → ℝ} {a : ℝ}
    (hs : HasSum u a) (hn : ∀ i, u i ≤ 0) (i : ℤ) :
    a ≤ u i := by
  have h := hs.neg.summable.sum_le_tsum {i}
    (fun j _ => neg_nonneg.mpr (hn j))
  rw [hs.neg.tsum_eq, Finset.sum_singleton] at h
  exact neg_le_neg_iff.mp h

/-- The sharp lower bound allowing a disconnected positivity set. -/
theorem sign_length {u : ℝ → ℝ} {L a : ℝ} (hL : 0 < L)
    (hz : volume {x | u x = 0} = 0)
    (hp : ∀ x : ℝ, HasSum (fun n : ℤ => u (x + n • L)) a)
    (ha : 0 ≤ a) :
    ENNReal.ofReal L ≤ volume {x | 0 < u x} := by
  refine covering_length hL hz ?_
  intro x hx
  by_contra! h
  have hn : ∀ n : ℤ, u (x + n • L) ≤ 0 := fun n => le_of_not_gt (h n)
  have h0 := nonpositive_term (hp x) hn 0
  have he := le_antisymm (hn 0) (ha.trans h0)
  simp only [zero_smul, add_zero] at he
  exact hx.2 he

theorem boundary_lattice {u : ℤ → ℝ}
    (hs : HasSum u 0) (hn : ∀ i, u i ≤ 0) : ∀ i, u i = 0 :=
  fun i => le_antisymm (hn i) (nonpositive_term hs hn i)

/-- Independent equations for a folded transform, from two translates
or value and derivative samples. -/
theorem folded_unique {a b x y : ℂ} (hne : a ≠ b)
    (h : x + y = 0) (k : a*x + b*y = 0) : x = 0 ∧ y = 0 := by
  have hp : (a-b)*x = 0 := by
    calc
      _ = (a*x+b*y) - b*(x+y) := by ring
      _ = 0 := by rw [h, k]; ring
  have hx := (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hne)
  exact ⟨hx, by simpa [hx] using h⟩

/-- Both adjacent samples count towards the deficit. -/
theorem two_endpoints {u : ℤ → ℝ} {a c l r δ : ℝ}
    (hs : HasSum u a) (hn : ∀ i, u i ≤ 0)
    (hc : 0 ≤ c) (hδ : δ ≤ l+r)
    (h0 : u 0 ≤ -c*l) (h1 : u 1 ≤ -c*r) :
    a ≤ -c*δ := by
  have h := hs.neg.summable.sum_le_tsum {0,1}
    (fun j _ => neg_nonneg.mpr (hn j))
  rw [hs.neg.tsum_eq, Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)] at h
  linarith [mul_le_mul_of_nonneg_left hδ hc]

/-- On either side of the threshold, the two linear terms add to c*h.
Here h is the signed excess of the central length and e controls the
errors in the two derivatives after the length estimates. -/
theorem signed_slope {u : ℤ → ℝ} {a c e h δ v : ℝ}
    (hs : HasSum u a) (hn : ∀ i ∉ ({0,1} : Finset ℤ), u i ≤ 0)
    (he : 0 ≤ e) (hec : e ≤ c) (hh : h ≤ -δ)
    (h0 : u 0 ≤ c*v + e*(|δ|+|h|)/2)
    (h1 : u 1 ≤ c*(h-v) + e*(|δ|+|h|)/2) :
    a ≤ -c*δ + 2*e*|δ| := by
  have hs' := hs.neg.summable.sum_le_tsum {0,1}
    (fun j hj => neg_nonneg.mpr (hn j hj))
  rw [hs.neg.tsum_eq, Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)] at hs'
  have ha : |h| ≤ |δ| + (-δ-h) := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self δ, neg_le_abs δ]
  linarith [mul_le_mul_of_nonneg_left ha he,
    mul_le_mul_of_nonneg_right hec (sub_nonneg.mpr hh)]

#print axioms signed_slope

theorem slope_constant {A : ℝ} (hA : 0 < A) :
    (2 * Real.pi / A) * (A^2 / 4) / Real.pi = A / 2 := by
  have := Real.pi_pos
  field_simp
  ring

theorem central_value {A τ δ : ℝ} (hτ : 0 < τ) :
    (((τ - δ/2)^2 - τ^2)*A)/(2*τ) = -A*δ/2 + A*δ^2/(8*τ) := by
  field_simp
  ring

theorem packet_sign {s t h : ℝ} (ht : 0 ≤ t) (hs : t ≤ |s|) :
    (t^2-s^2)*h^2 ≤ 0 := by
  apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  nlinarith [sq_abs s, mul_le_mul_of_nonneg_left hs ht,
    mul_le_mul_of_nonneg_right hs (abs_nonneg s)]

theorem gaussian_decay {d u : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1) :
    -d + (d^2 - u^2)/4 ≤ -(3*d + u^2)/4 := by
  nlinarith

open TopologicalSpace ContinuousMap
open scoped FourierTransform

/-- Poisson summation at unit period. Vanishing at the nonzero integer
frequencies includes both endpoints of the normalized band. -/
theorem unit_period {f : C(ℝ, ℂ)}
    (hc : ∀ K : Compacts ℝ, Summable fun n : ℤ =>
      ‖(f.comp (ContinuousMap.addRight n)).restrict K‖)
    (hz : ∀ n : ℤ, n ≠ 0 → 𝓕 (f : ℝ → ℂ) n = 0) (x : ℝ) :
    HasSum (fun n : ℤ => (f (x + n)).re) (∫ t, f t).re := by
  have ht : Summable (fun n : ℤ => 𝓕 (f : ℝ → ℂ) n) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    exact hz n (by simpa using hn)
  have hs : Summable (fun n : ℤ => f (x+n)) :=
    (ContinuousMap.hasSum_apply (summable_of_locally_summable_norm hc).hasSum x).summable
  have he : ∑' n : ℤ, f (x+n) = ∫ t, f t := by
    rw [Real.tsum_eq_tsum_fourier hc ht, tsum_eq_single (0 : ℤ)]
    · simp [Real.fourier_real_eq_integral_exp_smul]
    · intro n hn
      rw [hz n hn, zero_mul]
  rw [← he]
  exact Complex.hasSum_re hs.hasSum

/-- The positivity-set inequality from transform data. -/
theorem fourier_sign_length {f : C(ℝ, ℂ)}
    (hc : ∀ K : Compacts ℝ, Summable fun n : ℤ =>
      ‖(f.comp (ContinuousMap.addRight n)).restrict K‖)
    (hz : ∀ n : ℤ, n ≠ 0 → 𝓕 (f : ℝ → ℂ) n = 0)
    (hn : volume {x | (f x).re = 0} = 0)
    (ha : 0 ≤ (∫ t, f t).re) :
    1 ≤ volume {x | 0 < (f x).re} := by
  have hp : ∀ x : ℝ, HasSum (fun n : ℤ => (f (x + n • (1:ℝ))).re) (∫ t, f t).re :=
    fun x => by simpa only [zsmul_eq_mul, mul_one] using unit_period hc hz x
  simpa using sign_length (u := fun x => (f x).re) zero_lt_one hn hp ha

#print axioms fourier_sign_length

#print axioms sign_length
#print axioms missing_residue
#print axioms boundary_lattice
#print axioms folded_unique
#print axioms two_endpoints
#print axioms slope_constant
#print axioms central_value
#print axioms packet_sign
#print axioms gaussian_decay
end MissingSigns
