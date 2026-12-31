import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Pointwise estimates for Butterfly.md. The Cauchy transform, estimates of
integrals and the zero-counting theorems are proved in the paper.
-/

noncomputable section
namespace Butterfly

/-- The boundary at angle θ in the hyperbolic coordinates of §3. -/
theorem boundary (u θ : ℝ) (hc : Real.cos θ ≠ 0) :
    (Real.cosh u * Real.sin θ)^2 =
      Real.sin θ ^ 2 + (Real.sinh u * Real.cos θ)^2 * Real.tan θ ^ 2 := by
  rw [Real.tan_eq_sin_div_cos, mul_pow, Real.cosh_sq]
  field_simp
  ring

/-- The gap in the angle gives the strict comparison with the straight wing.
Here a is the absolute angular coordinate and t is tanh of the radial one. -/
theorem straight_wing {θ a t : ℝ} (hc : 0 < Real.cos θ)
    (h : (1-t) * Real.sin θ * Real.cos a < Real.sin (θ-a)) :
    Real.sin a < Real.tan θ * (t * Real.cos a) := by
  rw [Real.sin_sub] at h
  rw [Real.tan_eq_sin_div_cos, div_mul_eq_mul_div, lt_div_iff₀ hc]
  linarith

/-- A reflected half-plane factor is contractive, including at its zero. -/
theorem factor (z a : ℂ) (hz : 0 < z.re) (ha : 0 < a.re) :
    ‖(z-a) / (z + (starRingEnd ℂ) a)‖ ≤ 1 := by
  have hp : 0 < (z + (starRingEnd ℂ) a).re := by
    simpa using add_pos hz ha
  have hne : z + (starRingEnd ℂ) a ≠ 0 := by
    intro h
    simp [h] at hp
  rw [norm_div, div_le_one (norm_pos_iff.mpr hne)]
  have hsq : Complex.normSq (z + (starRingEnd ℂ) a) - Complex.normSq (z-a) =
      4*z.re*a.re := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hsq
  nlinarith [norm_nonneg (z-a), norm_nonneg (z + (starRingEnd ℂ) a), mul_pos hz ha]

/-- Discount at the centre controls a translated exponential weight. -/
theorem translation (u a : ℝ) :
    Real.exp (-|u-a|) ≤ 2 * Real.cosh u * Real.exp (-|a|) := by
  have h : Real.exp |u| ≤ 2 * Real.cosh u := by
    rw [Real.cosh_eq]
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
      linarith [Real.exp_pos (-u)]
    · rw [abs_of_nonpos hu]
      linarith [Real.exp_pos u]
  apply le_trans _ (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
  rw [← Real.exp_add, Real.exp_le_exp]
  have ht : |a| ≤ |u| + |u-a| := by
    simpa [abs_sub_comm a u] using abs_sub_le u 0 (u-a)
  linarith

/-- Lower bound for the real part of the exponent on the transition
in (17), where a and b are the two hyperbolic cosines. -/
theorem transition {a b v t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hba : b ≤ a) (hv : |v| ≤ 3/4) :
    19/32 * a ≤ a * Real.cos v - b * Real.cos t / 8 := by
  have hs := pow_le_pow_left₀ (abs_nonneg v) hv 2
  rw [sq_abs] at hs
  have hc : 23/32 ≤ Real.cos v := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := v)]
  linarith [mul_le_mul_of_nonneg_left hc ha,
    mul_le_mul_of_nonneg_left (Real.cos_le_one t) hb]

/-- Lower bound on the main segment used in (22). -/
theorem bulk {v t : ℝ} (hv : |v| ≤ 1/4) :
    27/32 ≤ Real.cos v - Real.cos t / 8 := by
  have hs := pow_le_pow_left₀ (abs_nonneg v) hv 2
  rw [sq_abs] at hs
  linarith [Real.one_sub_sq_div_two_le_cos (x := v), Real.cos_le_one t]

/-- The angular power in the first line of (15) remains strictly inside
a half-plane, uniformly for a fixed real p. -/
theorem angle_margin {p : ℝ} (hp : 1 < p) :
    (1+1/(8*p)) * (Real.pi/2 - 1/(2*p)) < Real.pi/2 := by
  have hp0 : 0 < p := by linarith
  field_simp
  nlinarith [mul_lt_mul_of_pos_right Real.pi_lt_four hp0]

/-- The real-part inequality for the rational background on the whole
vertical strip. The denominator is the product of two squared norms. -/
theorem rational_estimate {x y k : ℝ} (hy : 0 ≤ y) (hk : 0 ≤ k)
    (hk1 : k ≤ 1) (hx : k*x^2 ≤ 1/4) :
    1 / (4*(1+x^2+y^2)) ≤
    ((1+y)*(1+k*y)-k*x^2) /
      (((1+y)^2+x^2)*((1+k*y)^2+(k*x)^2)) := by
  let A := (1+y)*(1+k*y)
  let R := 1+x^2+y^2
  have hA : 1 ≤ A := by
    unfold A
    nlinarith [mul_nonneg hk hy, mul_nonneg hy (mul_nonneg hk hy)]
  have hR : 0 < R := by unfold R; positivity
  have h₁ : (1+y)^2+x^2 ≤ 2*R := by
    unfold R
    nlinarith [sq_nonneg (y-1), sq_nonneg x]
  have h₂ : (1+k*y)^2 ≤ A := by
    unfold A
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have h₃ : (k*x)^2 ≤ 1/4 := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right (show k^2 ≤ k by nlinarith) (sq_nonneg x)).trans hx
  have h₄ : (1+k*y)^2+(k*x)^2 ≤ 5/4*A := by linarith
  have h₅ : 0 < (1+y)^2+x^2 := by positivity
  have h₆ : 0 < (1+k*y)^2+(k*x)^2 := by positivity
  have h₇ := mul_le_mul h₁ h₄ h₆.le (show 0 ≤ 2*R by positivity)
  rw [div_le_div_iff₀ (by positivity) (mul_pos h₅ h₆)]
  change 1 * _ ≤ (A - k*x^2) * (4*R)
  linarith [mul_le_mul_of_nonneg_right (show 5/2*A ≤ 4*(A-k*x^2) by linarith) hR.le]

/-- Evaluate the reciprocal in (15) as a complex number before taking
the real part. -/
theorem background {x y k : ℝ} (hy : 0 ≤ y) (hk : 0 ≤ k)
    (hk1 : k ≤ 1) (hx : k*x^2 ≤ 1/4) :
    1 / (4*(1+x^2+y^2)) ≤
    (1 / ((⟨1+y,-x⟩ : ℂ) * (⟨1+k*y,-(k*x)⟩ : ℂ))).re := by
  apply (rational_estimate hy hk hk1 hx).trans
  apply le_of_eq
  rw [Complex.div_re, Complex.one_re, Complex.one_im, zero_mul, zero_div, add_zero,
    one_mul, Complex.normSq_mul, Complex.mul_re, Complex.normSq_apply, Complex.normSq_apply]
  dsimp
  ring

/-- Taking the odd part of a logarithmic derivative removes any additive
constant. This identity also works when the pole lies at the origin. -/
theorem odd_kernel {z a c : ℂ} (h₁ : z ≠ a) (h₂ : z ≠ -a) :
    ((c + 1/(z-a)) - (c + 1/(-z-a)))/2 = z / (z^2 - a^2) := by
  have ha : z-a ≠ 0 := sub_ne_zero.mpr h₁
  have hb : z+a ≠ 0 := by
    rw [← sub_neg_eq_add]
    exact sub_ne_zero.mpr h₂
  rw [show -z-a = -(z+a) by ring, sq_sub_sq]
  field_simp
  ring

/-- Pointwise bound for the far part of (8), before integration. -/
theorem far_pair {z a : ℂ} (ha : 0 < ‖a‖) (hz : ‖z‖ ≤ ‖a‖/2) :
    ‖z / (z^2 - a^2)‖ ≤ 4 * ‖z‖ / ‖a‖^2 := by
  have h₁ : ‖a‖/2 ≤ ‖z-a‖ := by
    rw [norm_sub_rev]
    linarith [norm_sub_norm_le a z]
  have h₂ : ‖a‖/2 ≤ ‖z+a‖ := by
    rw [add_comm, ← sub_neg_eq_add]
    linarith [norm_sub_norm_le a (-z), norm_neg z]
  rw [sq_sub_sq, norm_div, norm_mul]
  have h₃ := mul_le_mul h₂ h₁ (by positivity) (norm_nonneg _)
  have h₄ : 0 < ‖z+a‖ * ‖z-a‖ := lt_of_lt_of_le (by positivity) h₃
  rw [div_le_div_iff₀ h₄ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left h₃ (norm_nonneg z)]

/-- Exponents after the cutoff, the correction, the quadratic, and the
positive interval, assuming the logarithmic loss on that interval is small. -/
theorem gains {B d : ℝ} (hB : 0 < B) (hd : d ≤ B/32) :
    B/16 - B/8 = -B/16 ∧
    7*B/8 - B/2 < B/2 ∧
    7*B/8 - B/8 - 3*B/16 < 5*B/8 ∧
    5*B/8 < 27*B/32 - B/8 - d := by
  constructor
  · ring
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The error proportional to the full pole sum cancels against the
allowance, even when this sum is arbitrarily large. -/
theorem absorb {g m e h s n k c : ℝ} (hs : 0 ≤ s) (he : e ≤ c/2)
    (hg : h + g ≤ k + m + e*(h+s)) (hk : k ≤ n - c/2*s)
    (hh : e*h ≤ h) : g ≤ n + m := by
  linarith [mul_le_mul_of_nonneg_right he hs]

/-- The sign needed in the enlarged central band in §7. Here u is the
sum of the two phases, q is the real part of the rotated correction,
and r bounds the modulus of the quadratic from below. -/
theorem band {q r b δ u : ℝ} (hb : 0 ≤ b) (hu : |u| ≤ 1/4)
    (hq : q ≤ b*δ^2/8) (hr : δ^2/2 ≤ r) :
    q - b*r*Real.cos u ≤ 0 := by
  have hs := pow_le_pow_left₀ (abs_nonneg u) hu 2
  rw [sq_abs] at hs
  have hc : 1/2 ≤ Real.cos u := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := u)]
  have hr0 : 0 ≤ r := le_trans (by positivity) hr
  linarith [mul_le_mul_of_nonneg_left hc (mul_nonneg hb hr0),
    mul_le_mul_of_nonneg_left hr hb, mul_nonneg hb (sq_nonneg δ)]

end Butterfly

#print axioms Butterfly.boundary
#print axioms Butterfly.straight_wing
#print axioms Butterfly.factor
#print axioms Butterfly.translation
#print axioms Butterfly.transition
#print axioms Butterfly.bulk
#print axioms Butterfly.angle_margin
#print axioms Butterfly.rational_estimate
#print axioms Butterfly.background
#print axioms Butterfly.odd_kernel
#print axioms Butterfly.far_pair
#print axioms Butterfly.gains
#print axioms Butterfly.absorb
#print axioms Butterfly.band
