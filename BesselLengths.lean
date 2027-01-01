import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Proof steps for BesselLengths.md. The basis expansion, existence of the
phase and analytic estimates in that paper are external to this file.
We work with real weights on arbitrary index types in the summation lemmas.
-/
noncomputable section
open Real
namespace BesselLengths

/-- The pointwise spectral separation in (13). -/
theorem separation {d L D : ℝ} (hL : 0 < L) (hd : L ≤ d) (hD : d ≤ D) :
    L / (D*(D+L)) ≤ 1/d - 1/(d+L) := by
  have hp := hL.trans_le hd
  have hq := hp.trans_le hD
  calc
    _ ≤ L/(d*(d+L)) := by
      apply div_le_div_of_nonneg_left hL.le (by positivity)
      gcongr
    _ = _ := by field_simp; ring

/-- A countable, or more generally summable, version of (13).
The index type here omits the zero of the function at the right endpoint. -/
theorem spectral {ι : Type*} {w r : ι → ℝ} (i : ι) {R L d D : ℝ}
    (hL : 0 < L) (hd : L ≤ d) (hD : d ≤ D)
    (hw : HasSum w 1) (hn : ∀ j, 0 ≤ w j)
    (hR : HasSum (fun j => w j * r j) R) (hi : r i = 1/d)
    (hr : ∀ j, j ≠ i → r j ≤ 1/(d+L)) :
    L/(D*(D+L)) * (1-w i) ≤ 1/d - R := by
  classical
  have hwi : w i ≤ 1 := by
    refine hasSum_le ?_ (hasSum_ite_eq i (w i)) hw
    intro j
    by_cases h : j = i
    · subst j; simp
    · simp [h, hn j]
  have hu := (hw.mul_right (1/(d+L))).add
    (hasSum_ite_eq i (w i * (1/d - 1/(d+L))))
  have hb : R ≤ 1*(1/(d+L)) + w i*(1/d-1/(d+L)) := by
    refine hasSum_le ?_ hR hu
    intro j
    by_cases h : j = i
    · subst j
      simp only [ite_true, hi]
      exact le_of_eq (by ring)
    · simpa only [ite_eq_right h, add_zero] using
        (mul_le_mul_of_nonneg_left (hr j h) (hn j))
  have hc := mul_le_mul_of_nonneg_right (separation hL hd hD) (sub_nonneg.mpr hwi)
  linarith

/-- The weighted endpoint sum enforces the lower bound in (14). -/
theorem length_bound {ι : Type*} {r R : ι → ℝ} {s I L : ℝ}
    (hL : 0 < L) (hs : HasSum r s) (hn : ∀ j, 0 ≤ r j)
    (hi : HasSum (fun j => r j * R j) I) (hI : 1 ≤ I)
    (hr : ∀ j, R j ≤ 1/L) : L ≤ s := by
  have hu : I ≤ s*(1/L) := hasSum_le
    (fun j => mul_le_mul_of_nonneg_left (hr j) (hn j)) hi (hs.mul_right (1/L))
  have : 1 ≤ s/L := by simpa [div_eq_mul_inv] using hI.trans hu
  simpa using (le_div_iff₀ hL).mp this

/-- Selection of a single right endpoint in Section 5. -/
theorem select_endpoint {ι : Type*} [Nonempty ι] {r R : ι → ℝ} {s I : ℝ}
    (hs : HasSum r s) (hp : 0 < s) (hn : ∀ j, 0 < r j)
    (hi : HasSum (fun j => r j * R j) I) (hI : 1 ≤ I) :
    ∃ j, 1/s ≤ R j := by
  by_contra h
  have ht (j : ι) : r j * R j < r j * (1/s) :=
    mul_lt_mul_of_pos_left (lt_of_not_ge (fun hj => h ⟨j, hj⟩)) (hn j)
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hu := hs.mul_right (1/s)
  have hc := hi.summable.tsum_lt_tsum (fun j => (ht j).le) (ht i) hu.summable
  rw [hi.tsum_eq, hu.tsum_eq] at hc
  have he : s*(1/s) = 1 := by field_simp
  linarith

/-- Upper bound on the sum of deficits in (17). -/
theorem deficit {ι : Type*} {r R : ι → ℝ} {ε I L : ℝ}
    (hL : 0 < L) (hs : HasSum r (L+ε))
    (hi : HasSum (fun j => r j * R j) I) (hI : 1 ≤ I) :
    ∃ t, HasSum (fun j => r j * (1/L - R j)) t ∧ t ≤ ε/L := by
  refine ⟨(L+ε)*(1/L)-I, ?_, ?_⟩
  · simpa only [mul_sub] using (hs.mul_right (1/L)).sub hi
  · have he : (L+ε)*(1/L) = 1+ε/L := by field_simp
    linarith

/-- Once all the other endpoints have a uniform positive deficit,
the remaining residue mass is controlled by the excess. -/
theorem other_residues {ι : Type*} (i : ι) {r Δ : ι → ℝ} {s T c : ℝ}
    (hs : HasSum r s) (hn : ∀ j, 0 ≤ r j)
    (ht : HasSum (fun j => r j * Δ j) T)
    (hi : 0 ≤ Δ i) (hd : ∀ j, j ≠ i → c ≤ Δ j) :
    (s-r i)*c ≤ T := by
  classical
  refine hasSum_le ?_ ((hs.sub (hasSum_ite_eq i (r i))).mul_right c) ht
  intro j
  by_cases h : j = i
  · subst j; simpa using mul_nonneg (hn i) hi
  · simpa only [ite_eq_right h, sub_zero] using mul_le_mul_of_nonneg_left (hd j h) (hn j)

/-- The kernel-line estimate after a rotation making the scalar product
nonnegative real. The scalar t denotes its modulus. -/
theorem kernel_distance {t c δ : ℝ} (ht : 0 ≤ t) (hi : t ≤ 1) (hc : 0 < c)
    (h : c*(1-t^2) ≤ δ) : 2-2*t ≤ 2*δ/c := by
  rw [le_div_iff₀ hc]
  nlinarith [mul_nonneg hc.le (mul_nonneg ht (sub_nonneg.mpr hi))]

/-- The cancellation against the endpoint kernel in Section 5. -/
theorem no_other_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U a b x : E} (hu : inner ℂ U b = 0) (ha : inner ℂ a b = 0)
    (h : ‖U-a‖ * ‖x-b‖ < ‖inner ℂ a x‖) :
    inner ℂ U x ≠ 0 := by
  intro hz
  have hn := norm_inner_le_norm (𝕜 := ℂ) (U-a) (x-b)
  rw [inner_sub_left, inner_sub_right, inner_sub_right, hz, hu, ha] at hn
  simp only [sub_zero, zero_sub, norm_neg] at hn
  exact (not_lt.mpr hn) h

/-- Location of the recovered left endpoint when the other fractions
in (8) have sum e there. -/
theorem recover_left {a u b r e δ : ℝ}
    (he : (b-u)*(1+e) = r) (hr : |r-(b-a)| ≤ δ)
    (hu : |(b-u)*e| ≤ δ) : |u-a| ≤ 2*δ := by
  rw [abs_le] at hr hu ⊢
  constructor <;> linarith

/-- Computing the derivative of the gap from equal phases modulo π.
Differentiability of the inverse phase map is an input. -/
theorem gap_derivative {φ a : ℝ → ℝ} {b m v : ℝ}
    (he : ∀ t, φ (a t) = φ t - π)
    (ha : HasDerivAt a v b)
    (hx : HasDerivAt φ (1-m*sin (2*φ (a b))/a b) (a b))
    (hy : HasDerivAt φ (1-m*sin (2*φ b)/b) b)
    (hp : 0 < 1-m*sin (2*φ (a b))/a b) :
    HasDerivAt (fun t => t - a t)
      ((-m*sin (2*φ b)*(1/a b - 1/b))/(1-m*sin (2*φ (a b))/a b)) b := by
  have hf : φ ∘ a = fun t => φ t - π := funext he
  have hd := hx.comp b ha
  rw [hf] at hd
  have hm := hd.unique (hy.sub_const π)
  have hs : sin (2*φ (a b)) = sin (2*φ b) := by
    rw [he, mul_sub, sin_sub_two_pi]
  have hq : (1-v) = (-m*sin (2*φ b)*(1/a b - 1/b)) /
      (1-m*sin (2*φ (a b))/a b) := by
    rw [eq_div_iff hp.ne']
    rw [hs] at hm ⊢
    simp only [div_eq_mul_inv] at hm ⊢
    linarith
  rw [← hq]
  exact (hasDerivAt_id' b).fun_sub ha

theorem gap_sign_same_side {a b m s h : ℝ}
    (ha : 0 < a) (hb : a < b) (hh : 0 < h) (hp : 0 < m*s) :
    (-m*s*(1/a-1/b))/h < 0 := by
  rw [neg_mul, neg_mul, neg_div, neg_lt_zero]
  exact div_pos (mul_pos hp (sub_pos.mpr (one_div_lt_one_div_of_lt ha hb))) hh

theorem gap_sign_crossing {a b m s h : ℝ}
    (ha : a < 0) (hb : 0 < b) (hh : 0 < h) (hp : 0 < m*s) :
    0 < (-m*s*(1/a-1/b))/h := by
  rw [neg_mul, neg_mul, ← mul_neg, neg_sub]
  exact div_pos (mul_pos hp (sub_pos.mpr
    ((one_div_neg.mpr ha).trans (one_div_pos.mpr hb)))) hh

/-- The Wronskian for two translated arches in Section 4. -/
theorem wronskian {u v f g : ℝ → ℝ} {t P Q : ℝ}
    (hu : HasDerivAt u (f t) t) (hv : HasDerivAt v (g t) t)
    (hf : HasDerivAt f (-P*u t) t) (hg : HasDerivAt g (-Q*v t) t) :
    HasDerivAt (fun x => f x * v x - u x * g x) ((Q-P)*u t*v t) t := by
  have he : (Q-P)*u t*v t = (-P*u t*v t+f t*g t) -
      (f t*g t+u t*(-Q*v t)) := by ring
  rw [he]
  exact (hf.fun_mul hv).fun_sub (hu.fun_mul hg)

/-- Polar-coordinate calculation in (10). -/
theorem phase_speed {A B m x : ℝ} (hp : 0 < A^2+B^2) :
    (A*(A-2*m*B/x)-B*(-B))/(A^2+B^2) =
    1-m/x*(2*A*B/(A^2+B^2)) := by
  rw [div_eq_iff hp.ne']
  simp only [div_eq_mul_inv]
  have hn := mul_inv_cancel₀ hp.ne'
  linear_combination 2*m*x⁻¹*A*B * hn

/-- The oscillation in (20) is bounded below by the value at an A-node. -/
theorem lower_envelope {m : ℝ} (hm : 1 < m) (φ : ℝ) :
    π*m*(m-1)/2 ≤ π*m*(m+cos (2*φ))/2 := by
  have hp : 0 < m := by linarith
  have h : m-1 ≤ m+cos (2*φ) := by linarith [neg_one_le_cos (2*φ)]
  gcongr

theorem perturbation {t : ℝ} (ht : t^2 < 1) :
    π*(1+t^2)/(1-t^2)-π = 2*π*t^2/(1-t^2) := by
  have hp : 0 < 1-t^2 := sub_pos.mpr ht
  field_simp
  ring

#print axioms separation
#print axioms spectral
#print axioms length_bound
#print axioms select_endpoint
#print axioms deficit
#print axioms other_residues
#print axioms kernel_distance
#print axioms no_other_zero
#print axioms recover_left
#print axioms gap_derivative
#print axioms gap_sign_same_side
#print axioms gap_sign_crossing
#print axioms wronskian
#print axioms phase_speed
#print axioms lower_envelope
#print axioms perturbation

end BesselLengths
