import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Pointwise estimates and identities for SectorTests.md. In particular
the critical sign calculation includes the second term of (19).
The analytic theorems are proved on paper.
-/

noncomputable section
open scoped Real
namespace SectorTests

/-- The weight in the second moment argument on [0,1]. -/
theorem moment_weight {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1) :
    x^2/4 ≤ 1 - Real.cos x ∧ 1 - Real.cos x ≤ x^2/2 := by
  constructor
  · have h₁ := Real.sin_ge_sub_cube (show 0 ≤ x/2 by positivity)
    have h₂ : 0 ≤ x^2 * (1-x) := mul_nonneg (sq_nonneg x) (by linarith)
    have h₃ : 0 ≤ x * (1-x) := mul_nonneg hx (by linarith)
    have h₄ : 2*x/5 ≤ Real.sin (x/2) := by nlinarith
    rw [show Real.cos x = 1 - 2*Real.sin (x/2)^2 by
      have he := Real.cos_two_mul' (x/2)
      rw [show 2*(x/2) = x by ring] at he
      linarith [Real.sin_sq_add_cos_sq (x/2)]]
    nlinarith [pow_le_pow_left₀ (show 0 ≤ 2*x/5 by positivity) h₄ 2]
  · linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

/-- Symbol for the Fourier difference of arbitrary even order. -/
theorem difference_symbol (z : ℂ) (m : ℕ) :
    (2 * Complex.exp (z * Complex.I))^m * (1 - Complex.cos z)^m =
    (-1 : ℂ)^m * (Complex.exp (z * Complex.I) - 1)^(2*m) := by
  have he : Complex.exp (z * Complex.I) * Complex.exp (-z * Complex.I) = 1 := by
    rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
  rw [← mul_pow, pow_mul, ← mul_pow]
  congr 1
  unfold Complex.cos
  linear_combination -he

/-- Pointwise estimate on the part of the Fourier integral with a fixed sign. -/
theorem pole_integrand {z : ℂ} {u b : ℝ} (hu : 0 ≤ u) (hz : |z.im| ≤ b) :
    ‖Complex.cos (u * z)‖ ≤ Real.cosh (u*b) := by
  have h := mul_le_mul_of_nonneg_left hz hu
  have h' : |((u : ℂ)*z).im| ≤ |u*b| := by
    simpa [Complex.mul_im, abs_mul, abs_of_nonneg hu,
      abs_of_nonneg ((abs_nonneg _).trans hz)] using h
  refine le_trans ?_ (Real.cosh_le_cosh.mpr h')
  generalize (u : ℂ) * z = w
  rw [Complex.cos, norm_div, Complex.norm_ofNat, Real.cosh_eq]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine le_trans (norm_add_le _ _) ?_
  simp [Complex.norm_exp, Complex.mul_re, add_comm]

/-- A finite positive sum version of the pole estimate. -/
theorem pole_sum {ι : Type*} (s : Finset ι) (a u : ι → ℝ) {z : ℂ} {b : ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hu : ∀ i ∈ s, 0 ≤ u i) (hz : |z.im| ≤ b) :
    ‖∑ i ∈ s, (a i : ℂ) * Complex.cos (u i * z)‖ ≤
      ∑ i ∈ s, a i * Real.cosh (u i*b) := by
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha i hi)]
  exact mul_le_mul_of_nonneg_left (pole_integrand (hu i hi) hz) (ha i hi)

/-- The half-disk map has at most one preimage inside the disk. -/
theorem disk_injective {s t L : ℂ}
    (hs : ‖s‖ < ‖L‖) (ht : ‖t‖ < ‖L‖)
    (h : s * (L^2-t^2) = t * (L^2-s^2)) : s = t := by
  have h₁ : (s-t)*(L^2+s*t) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h₁ with e | e
  · exact sub_eq_zero.mp e
  · have e' : s*t = -(L^2) := by linear_combination e
    have h₂ : ‖s*t‖ < ‖L‖^2 := by
      rw [norm_mul, pow_two]
      exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hs.le ht (norm_nonneg _)
        ((norm_nonneg _).trans_lt hs)
    rw [e', norm_neg, norm_pow] at h₂
    exact (lt_irrefl _ h₂).elim

/-- Real numerator for the normalized map z/(1-z²). -/
theorem disk_numerator (z : ℂ) :
    (z * (starRingEnd ℂ) (1-z^2)).re = z.re*(1-Complex.normSq z) := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, Complex.normSq_apply,
    pow_two, Complex.mul_im]
  ring

/-- The half-plane Cayley transform bound used in (8). -/
theorem cayley_gap (z : ℂ) (a : ℝ) :
    ‖z + a‖^2 - ‖z - a‖^2 = 4*z.re*a := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem cayley_ratio {b : ℝ} (hb : 0 ≤ b) (hu : b < 1) :
    (1+b)/(1-b) ≤ 4/(1-b^2) := by
  have h : 0 < 1-b^2 := by nlinarith
  rw [div_le_div_iff₀ (by linarith : 0 < 1-b) h]
  have h₂ : 0 ≤ (1-b)^2 * (3+b) := by positivity
  linarith

/-- The two vertical paths produce a cosine, including the differential. -/
theorem rotation (A : ℝ) :
    (Complex.exp ((π*A/2 : ℝ) * Complex.I) +
      Complex.exp (-((π*A/2 : ℝ) : ℂ) * Complex.I))/2 =
      (Real.cos (π*A/2) : ℂ) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    Complex.ofReal_cos]
  ring

/-- The polynomial factor in (12) reverses the sign of the linear term
in v = t²/Y, even in the presence of a remainder e. -/
theorem vertical_taylor (v d e : ℝ) :
    (1-d*v)*(1+(d-1)*v+e) = 1-v + ((1-d*v)*e-d*(d-1)*v^2) := by
  ring

/-- The negative quadratic part absorbs the positive frequency correction. -/
theorem prime_sign {u b e d : ℝ} (he : 0 ≤ e) (hb : b ≤ u^2/4)
    (hd : d ≤ u^2*e/4) :
    (b-u^2)*e+d ≤ -(u^2*e)/2 := by
  linarith [mul_le_mul_of_nonneg_right hb he]

/-- Sign and size of the coefficient of the vertical integral at q=3. -/
theorem critical_factor {δ : ℝ} (h : 0 ≤ δ) (h' : δ ≤ 1/4) :
    Real.cos (π*(3-δ)/2) ≤ -δ := by
  rw [show π*(3-δ)/2 = π/2-π/2*δ+π by ring,
    Real.cos_add_pi, Real.cos_pi_div_two_sub]
  exact neg_le_neg (Real.le_sin_mul h (by linarith))

/-- Sharp angular range for the first term, keeping δ in the lower bound. -/
theorem first_angle {δ ψ : ℝ} (h : 0 ≤ δ) (h' : δ ≤ 1/4)
    (hψ : 0 ≤ ψ) (hu : ψ ≤ π/6) :
    δ/3 ≤ Real.cos ((3-δ)*ψ) := by
  have hd : 0 ≤ 3-δ := by linarith
  have hm := mul_le_mul_of_nonneg_left hu hd
  apply le_trans _ (Real.cos_le_cos_of_nonneg_of_le_pi
    (mul_nonneg hd hψ) (show (3-δ)*(π/6) ≤ π by
      nlinarith [Real.pi_pos, mul_nonneg h Real.pi_pos.le]) hm)
  rw [show (3-δ)*(π/6) = π/2-π/2*(δ/3) by ring, Real.cos_pi_div_two_sub]
  exact Real.le_sin_mul (by linarith) (by linarith)

/-- Away from the edge, the first term alone has a fixed margin. -/
theorem inner_angle {δ ψ : ℝ} (h : 0 ≤ δ) (h' : δ ≤ 1/4)
    (hψ : 0 ≤ ψ) (hu : ψ ≤ π/8) :
    1/4 ≤ Real.cos ((3-δ)*ψ) := by
  have h₁ : (3-δ)*ψ ≤ 3*π/8 := by nlinarith
  apply le_trans _ (Real.cos_le_cos_of_nonneg_of_le_pi
    (mul_nonneg (by linarith : 0 ≤ 3-δ) hψ)
    (by linarith [Real.pi_pos] : 3*π/8 ≤ π) h₁)
  rw [show 3*π/8 = π/2-π/2*(1/4) by ring, Real.cos_pi_div_two_sub]
  exact Real.le_sin_mul (by norm_num) (by norm_num)

/-- Near the edge the second cosine has the opposite sign. -/
theorem outer_angle {δ ψ : ℝ} (h : 0 ≤ δ) (h' : δ ≤ 1/4)
    (hl : π/8 ≤ ψ) (hu : ψ ≤ π/6) :
    Real.cos ((5-δ)*ψ) ≤ -3/16 := by
  have hψ : 0 ≤ ψ := by linarith [Real.pi_pos]
  have h₁ : 19*π/32 ≤ (5-δ)*ψ := by nlinarith
  have h₂ : (5-δ)*ψ ≤ π := by nlinarith [Real.pi_pos]
  apply le_trans (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h₂ h₁)
  rw [show 19*π/32 = π/2+π/2*(3/16) by ring, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
  linarith [Real.le_sin_mul (show (0:ℝ) ≤ 3/16 by norm_num)
    (by norm_num : (3:ℝ)/16 ≤ 1)]

/-- Bound for (19) at q=3 after dividing by Γ(A)|w|⁻ᴬ. Here t is
A(A+1)/(Y|w|²), and e bounds the signed normalized remainder. -/
theorem critical_sector {δ ψ t e : ℝ} (h : 0 ≤ δ) (h' : δ ≤ 1/4)
    (hψ : 0 ≤ ψ) (hu : ψ ≤ π/6) (ht : 0 ≤ t) (ht' : t ≤ 1/16)
    (he : -t/8 ≤ e) :
    Real.cos (π*(3-δ)/2) *
      (Real.cos ((3-δ)*ψ) - t*Real.cos ((5-δ)*ψ) + e) ≤ -δ^2/3 := by
  have hm : δ/3 ≤ Real.cos ((3-δ)*ψ) - t*Real.cos ((5-δ)*ψ) + e := by
    rcases le_total ψ (π/8) with hl | hl
    · linarith [inner_angle h h' hψ hl, mul_le_mul_of_nonneg_left
        (Real.cos_le_one ((5-δ)*ψ)) ht]
    · linarith [first_angle h h' hψ hu,
        mul_le_mul_of_nonneg_left (outer_angle h h' hl hu) ht]
  have hc := critical_factor h h'
  have hn := le_trans (show 0 ≤ δ/3 by positivity) hm
  linarith [mul_le_mul_of_nonneg_right hc hn, mul_le_mul_of_nonneg_left hm h]

/-- A cosine bound with the argument measured in units of π/2. -/
theorem chord {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (h : x+c ≤ 1) :
    c ≤ Real.cos (π/2*x) := by
  have h₁ := Real.le_sin_mul (show 0 ≤ 1-x by linarith)
    (show 1-x ≤ 1 by linarith)
  rw [show π/2*(1-x) = π/2-π/2*x by ring, Real.sin_pi_div_two_sub] at h₁
  linarith

/-- Uniform angular estimate in the transition region in all orders.
Here x = 2|arg w|/π, k = 1/(2(d+1)). The signed error must be ≥ -k*t. -/
theorem moving_angle {d q A δ x k t e : ℝ}
    (hd : 3 ≤ d) (hq : d-1/16 ≤ q) (hq' : q ≤ d+1/16)
    (ha : d-1/4 ≤ A)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/4) (hgap : δ/2 ≤ q-A)
    (hx : 0 ≤ x) (hx' : q*x ≤ 1)
    (hk : 0 ≤ k) (hk' : 2*(d+1)*k = 1)
    (ht : 0 ≤ t) (ht' : t ≤ k/2) (he : -k*t ≤ e) :
    k*δ ≤ Real.cos (π/2*(A*x)) - t*Real.cos (π/2*((A+2)*x)) + e := by
  have hA : 0 ≤ A := by linarith
  have hq0 : 0 < q := by linarith
  have hD : 0 < d+1 := by linarith
  rcases le_total ((d+1)*x) 1 with h | h
  · have hi : A*x + k ≤ 1 := by
      apply le_of_mul_le_mul_left _ hD
      nlinarith [mul_le_mul_of_nonneg_left h hA]
    have hc := chord (mul_nonneg hA hx) hk hi
    have ht1 := mul_le_mul_of_nonneg_left (Real.cos_le_one (π/2*((A+2)*x))) ht
    have hk2 : k ≤ 1/2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hk2 ht,
      mul_le_mul_of_nonneg_left hδ' hk]
  · have hi : A*x + k*δ ≤ 1 := by
      apply le_of_mul_le_mul_left _ hq0
      have hqk : q*k ≤ 1/2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hx' hA,
        mul_le_mul_of_nonneg_right hqk hδ]
    have hc := chord (mul_nonneg hA hx) (mul_nonneg hk hδ) hi
    have hl : 1 + k ≤ (A+2)*x := by
      apply le_of_mul_le_mul_left _ hD
      nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ A+2 by linarith)]
    have hr : (A+2)*x ≤ 2 := by nlinarith
    have hb := chord (sub_nonneg.mpr hr) hk (by linarith)
    rw [show π/2*(2-(A+2)*x) = π-π/2*((A+2)*x) by ring,
      Real.cos_pi_sub] at hb
    linarith [mul_le_mul_of_nonneg_left hb ht]

/-- A weighted count after the real zeros and exterior points are discarded. -/
theorem weighted_count {m a p u n : ℝ} (ha : 0 < a)
    (hmain : a*m ≤ p+u) (hp : p ≤ a*m/2) (hu : u ≤ 2*n) :
    m ≤ 4*n/a := by
  rw [le_div_iff₀ ha]
  linarith

end SectorTests

#print axioms SectorTests.moment_weight
#print axioms SectorTests.disk_injective
#print axioms SectorTests.disk_numerator
#print axioms SectorTests.cayley_gap
#print axioms SectorTests.cayley_ratio
#print axioms SectorTests.rotation
#print axioms SectorTests.vertical_taylor
#print axioms SectorTests.prime_sign
#print axioms SectorTests.critical_factor
#print axioms SectorTests.first_angle
#print axioms SectorTests.inner_angle
#print axioms SectorTests.outer_angle
#print axioms SectorTests.critical_sector
#print axioms SectorTests.difference_symbol
#print axioms SectorTests.pole_integrand
#print axioms SectorTests.pole_sum
#print axioms SectorTests.chord
#print axioms SectorTests.moving_angle
#print axioms SectorTests.weighted_count
