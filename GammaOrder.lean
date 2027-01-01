import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Finite comparisons for GammaOrder.md. The call functions are supplied
as explicit real functions. Probability, passage to countable sums
and interpolation of infinitely divisible laws are in the paper.
-/

noncomputable section
namespace GammaOrder
open Set

def skew (u : ℝ) := u * (3-u^2)/2
def low (u : ℝ) := 1-(1-u^2)^2
def high (u : ℝ) := 1-(1-u^2)^2/2

/-- Positive-scale formula for the excess over a nonnegative strike. -/
def call (t x c : ℝ) :=
  (c*(2+2*(t/x)+(t/x)^2)-t*(1+t/x))*Real.exp (-(t/x))

def slope (t u : ℝ) :=
  (2+2*(t/u)+(t/u)^2+(t/u)^3/3)*Real.exp (-(t/u))

def excess (t x c : ℝ) := if 0 < x then call t x c else 0

theorem erlang_identity (x e v : ℝ) :
    (1-2*e)*x*(2+v)+2*e*x*(3+2*v+v^2/2) =
    x*(1+e)*(2+2*v+v^2)-x*v*(1+v) := by ring

theorem skew_deriv (x : ℝ) : HasDerivAt skew (3*(1-x^2)/2) x := by
  have h := hasDerivAt_id' x
  unfold skew
  convert (h.mul ((h.pow 2).const_sub 3)).div_const 2 using 1
  simp only [Pi.pow_apply]
  ring

theorem call_deriv {c : ℝ → ℝ} {x d : ℝ} (hx : 0 < x) (hc : HasDerivAt c d x)
    (t : ℝ) : HasDerivAt (fun s => call t s (c s))
      ((d*(2+2*(t/x)+(t/x)^2)+(c x/x-1)*(t/x)^3)*Real.exp (-(t/x))) x := by
  have v := (hasDerivAt_const x t).div (hasDerivAt_id' x) hx.ne'
  unfold call
  convert ((hc.mul (((v.const_mul 2).const_add 2).add (v.pow 2))).sub
    ((v.const_add 1).const_mul t)).mul v.neg.exp using 1
  simp only [Pi.pow_apply, Pi.div_apply, Pi.neg_apply, Pi.add_apply, Pi.mul_apply,
    Pi.sub_apply]
  field_simp
  ring_nf
  field_simp
  ring

theorem boundary_deriv {x : ℝ} (hx : 0 < x) (t : ℝ) :
    HasDerivAt (fun u => call t u (skew u)) (3*(1-x^2)/2 * slope t x) x := by
  convert call_deriv hx (skew_deriv x) t using 1
  unfold skew slope
  field_simp
  ring

theorem slope_deriv {x : ℝ} (hx : 0 < x) (t : ℝ) :
    HasDerivAt (slope t) ((t/x)^4/(3*x)*Real.exp (-(t/x))) x := by
  have v := (hasDerivAt_const x t).div (hasDerivAt_id' x) hx.ne'
  unfold slope
  convert ((((v.const_mul 2).const_add 2).add (v.pow 2)).add
    ((v.pow 3).div_const 3)).mul v.neg.exp using 1
  simp only [Pi.pow_apply, Pi.div_apply, Pi.neg_apply, Pi.add_apply]
  field_simp
  ring_nf
  field_simp
  ring

private theorem compare {a b : ℝ} {f d : ℝ → ℝ} (hab : a ≤ b)
    (hf : ∀ s ∈ Icc a b, HasDerivAt f (d s) s)
    (hd : ∀ s ∈ Icc a b, 0 ≤ d s) : f a ≤ f b := by
  have h := monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Icc a b)
    (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hf s (interior_subset hs)).hasDerivWithinAt)
    (fun s hs => hd s (interior_subset hs))
  exact h (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

theorem slope_mono (t : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    slope t a ≤ slope t b := by
  apply compare hab (d := fun s => (t/s)^4/(3*s)*Real.exp (-(t/s)))
  · exact fun s hs => slope_deriv (ha.trans_le hs.1) t
  · intro s hs
    have : 0 < s := ha.trans_le hs.1
    positivity

theorem fixed_mean {a b c t : ℝ} (ht : 0 ≤ t) (ha : 0 < a)
    (hab : a ≤ b) (hbc : b ≤ c) : call t a c ≤ call t b c := by
  apply compare hab (d := fun s => (0*(2+2*(t/s)+(t/s)^2)+
    (c/s-1)*(t/s)^3)*Real.exp (-(t/s)))
  · exact fun s hs => call_deriv (ha.trans_le hs.1) (hasDerivAt_const s c) t
  · intro s hs
    have h : 0 < s := ha.trans_le hs.1
    have : 0 ≤ c/s-1 := sub_nonneg.mpr ((one_le_div h).mpr (hs.2.trans hbc))
    positivity

/-- Supporting line, parametrized without differentiating the inverse
of skew at an endpoint. -/
theorem boundary_support (t : ℝ) {u y : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (hy : 0 < y) (hy' : y ≤ 1) :
    call t y (skew y)+(skew u-skew y)*slope t y ≤ call t u (skew u) := by
  let g := fun s => call t s (skew s) - skew s*slope t y
  let d := fun s => 3*(1-s^2)/2 * (slope t s-slope t y)
  have hd : ∀ s, 0 < s → HasDerivAt g (d s) s := by
    intro s hs
    unfold g d
    convert (boundary_deriv hs t).sub ((skew_deriv s).mul_const (slope t y)) using 1
    ring
  have hn : ∀ s : ℝ, 0 < s → s ≤ 1 → 0 ≤ 3*(1-s^2)/2 := by
    intro s hs hs'
    nlinarith
  suffices g y ≤ g u by unfold g at this; linarith
  rcases le_total y u with h | h
  · apply compare h (d := d) (fun s hs => hd s (hy.trans_le hs.1))
    intro s hs
    exact mul_nonneg (hn s (hy.trans_le hs.1) (hs.2.trans hu'))
      (sub_nonneg.mpr (slope_mono t hy hs.1))
  · apply neg_le_neg_iff.mp
    apply compare h (f := fun s => -g s) (d := fun s => -d s)
      (fun s hs => (hd s (hu.trans_le hs.1)).neg)
    intro s hs
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (hn s (hu.trans_le hs.1) (hs.2.trans hy'))
      (sub_nonpos.mpr (slope_mono t (hu.trans_le hs.1) hs.2)))

theorem skew_range {x c : ℝ} (hx : 0 < x)
    (hc : x ≤ c) (hc' : c ≤ skew x) :
    ∃ u : ℝ, 0 < u ∧ u ≤ x ∧ skew u = c := by
  have hc0 : 0 < c := hx.trans_le hc
  have h0 : skew 0 = 0 := by norm_num [skew]
  have hcont : ContinuousOn skew (Icc 0 x) :=
    fun s _ => (skew_deriv s).continuousAt.continuousWithinAt
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc hx.le hcont
    (show c ∈ Icc (skew 0) (skew x) from ⟨h0.symm ▸ hc0.le, hc'⟩)
  refine ⟨u, lt_of_le_of_ne hu.1 ?_, hu.2, hu'⟩
  intro e
  rw [← e, h0] at hu'
  linarith

theorem intercept {t y : ℝ} (ht : 0 ≤ t) (hy : 0 < y) (hy' : y ≤ 1)
    {c : ℝ} (hc : c ≤ 0) :
    call t y (skew y)+(c-skew y)*slope t y ≤ 0 := by
  have hy2 : 0 ≤ skew y := by
    unfold skew
    exact div_nonneg (mul_nonneg hy.le (by nlinarith)) (by norm_num)
  have hv : 0 ≤ t/y := div_nonneg ht hy.le
  have hd : 0 ≤ slope t y := by unfold slope; positivity
  have h : 0 ≤ (t*(1+t/y)+skew y*(t/y)^3/3)*Real.exp (-(t/y)) := by positivity
  have h0 : call t y (skew y)-skew y*slope t y =
      -((t*(1+t/y)+skew y*(t/y)^3/3)*Real.exp (-(t/y))) := by
    unfold call slope
    ring
  linarith [mul_nonpos_of_nonpos_of_nonneg hc hd]

theorem lower_line {x c t y : ℝ} (ht : 0 ≤ t) (hy : 0 < y) (hy' : y ≤ 1)
    (hx : x ≤ 1) (hc : 0 < x → x ≤ c ∧ c ≤ skew x) (hn : x ≤ 0 → c ≤ 0) :
    call t y (skew y)+(c-skew y)*slope t y ≤ excess t x c := by
  unfold excess
  split
  next hx0 =>
    obtain ⟨u, hu, hux, huc⟩ := skew_range hx0 (hc hx0).1 (hc hx0).2
    have h := boundary_support t hu (hux.trans hx) hy hy'
    rw [huc] at h
    exact h.trans (fixed_mean ht hu hux (hc hx0).1)
  next hx0 => exact intercept ht hy hy' (hn (le_of_not_gt hx0))

theorem central_call {x : ℝ} (hx : 0 < x) (t : ℝ) :
    call t x x = x*((2+t/x)*Real.exp (-(t/x))) := by
  unfold call
  field_simp
  ring

theorem ratio_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (2+b)*Real.exp (-b) ≤ (2+a)*Real.exp (-a) := by
  apply neg_le_neg_iff.mp
  apply compare hab (f := fun s => -((2+s)*Real.exp (-s)))
    (d := fun s => (1+s)*Real.exp (-s))
  · intro s _
    have h := hasDerivAt_id' s
    convert ((h.const_add 2).mul h.neg.exp).neg using 1
    simp only [Pi.neg_apply]
    ring
  · intro s hs
    have : 0 ≤ s := ha.trans hs.1
    positivity

theorem excess_nonneg {t x c : ℝ} (ht : 0 ≤ t) (hc : 0 < x → x ≤ c) :
    0 ≤ excess t x c := by
  unfold excess
  split
  next hx =>
    rw [show call t x c = call t x x +
        (c-x)*(2+2*(t/x)+(t/x)^2)*Real.exp (-(t/x)) from by unfold call; ring,
      central_call hx]
    have : 0 ≤ c-x := sub_nonneg.mpr (hc hx)
    positivity
  next => exact le_rfl

theorem upper_line {t x c A B : ℝ} (ht : 0 ≤ t)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < x → x ≤ c) (hL : -B ≤ c) (hR : c ≤ A) :
    (A+B)*excess t x c ≤ (c+B)*excess t A A := by
  by_cases hx : 0 < x
  · have hc' := hc hx
    have hc0 := hx.trans_le hc'
    have hA0 := hc0.trans_le hR
    have h1 := fixed_mean ht hx hc' le_rfl
    rw [central_call hc0] at h1
    have h2 := ratio_mono (div_nonneg ht hA) (div_le_div_of_nonneg_left ht hc0 hR)
    rw [excess, ite_eq_left hx, excess, ite_eq_left hA0, central_call hA0]
    calc
      _ ≤ (A+B)*(c*((2+t/A)*Real.exp (-(t/A)))) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hc0.le))
          (by positivity)
      _ ≤ _ := by
        have hh : 0 ≤ (2+t/A)*Real.exp (-(t/A)) := by positivity
        linarith only [mul_nonneg (mul_nonneg hB (sub_nonneg.mpr hR)) hh]
  · rw [show excess t x c = 0 from ite_eq_right hx, mul_zero]
    exact mul_nonneg (by linarith) (excess_nonneg ht fun _ => le_rfl)

section Sums
variable {ι : Type*} [DecidableEq ι]

theorem locate_right (s : Finset ι) (w c : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hc : ∀ i ∈ s, (c i)^2 ≤ w i)
    (total : ∑ i ∈ s, w i = 1)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hcircle : A^2+B^2 = 1)
    (mean : ∑ i ∈ s, w i*c i = A^3-B^3) (i : ι) (hi : i ∈ s) : c i ≤ A := by
  by_contra! h
  have hwi : A^2 < w i :=
    lt_of_lt_of_le (by nlinarith : A^2 < (c i)^2) (hc i hi)
  let S := s.erase i
  have inc : ∀ j ∈ S, j ∈ s := fun j hj => (Finset.mem_erase.mp hj).2
  have hw' : ∀ j ∈ S, 0 ≤ w j := fun j hj => hw j (inc j hj)
  have rem : ∑ j ∈ S, w j = 1-w i := by
    have r := Finset.add_sum_erase s w hi
    change w i + ∑ j ∈ S, w j = _ at r
    linarith
  have rest : -(B^3) ≤ ∑ j ∈ S, w j*c j := by
    calc
      _ ≤ (∑ j ∈ S, w j)*(-B) := by
        rw [rem]
        nlinarith [mul_nonneg hB (show 0 ≤ B^2-(1-w i) by linarith)]
      _ ≤ _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro j hj
        have hle : w j ≤ 1-w i := rem ▸ Finset.single_le_sum hw' hj
        have hcj := hc j (inc j hj)
        apply mul_le_mul_of_nonneg_left _ (hw' j hj)
        by_contra! hneg
        nlinarith
  rw [← Finset.add_sum_erase s _ hi] at mean
  change w i*c i + ∑ j ∈ S, w j*c j = _ at mean
  nlinarith [mul_pos (sub_pos.mpr hwi) (hA.trans_lt h),
    mul_nonneg (sq_nonneg A) (sub_nonneg.mpr h.le)]

theorem locate (s : Finset ι) (w c : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hc : ∀ i ∈ s, (c i)^2 ≤ w i)
    (total : ∑ i ∈ s, w i = 1)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hcircle : A^2+B^2 = 1)
    (mean : ∑ i ∈ s, w i*c i = A^3-B^3) (i : ι) (hi : i ∈ s) :
    -B ≤ c i ∧ c i ≤ A := by
  refine ⟨?_, locate_right s w c hw hc total hA hB hcircle mean i hi⟩
  have he : ∑ j ∈ s, w j*(-c j) = B^3-A^3 := by
    simp only [mul_neg, Finset.sum_neg_distrib, mean]
    ring
  have h := locate_right s w (fun j => -c j) hw
    (fun j hj => by simpa only [neg_sq] using hc j hj)
    total hB hA (by linarith) he i hi
  change -c i ≤ B at h
  linarith

/-- Sharp bounds on both positive-strike calls of the canonical laws,
including zero and negative skewness. Apply again after reflection. -/
theorem sandwich (s : Finset ι) (w x c : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hc : ∀ i ∈ s, (c i)^2 ≤ w i)
    (hx : ∀ i ∈ s, x i ≤ 1)
    (hp : ∀ i ∈ s, 0 < x i → x i ≤ c i ∧ c i ≤ skew (x i))
    (hn : ∀ i ∈ s, x i ≤ 0 → c i ≤ 0)
    (total : ∑ i ∈ s, w i = 1)
    {A B y t : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hcircle : A^2+B^2 = 1)
    (hy : y ≤ 1) (hskew : skew y = A^3-B^3)
    (mean : ∑ i ∈ s, w i*c i = skew y) (ht : 0 ≤ t) :
    excess t y (skew y) ≤ ∑ i ∈ s, w i*excess t (x i) (c i) ∧
    ∑ i ∈ s, w i*excess t (x i) (c i) ≤ A^2 * excess t A A := by
  constructor
  · by_cases h : 0 < y
    · rw [excess, ite_eq_left h]
      calc
        _ = ∑ i ∈ s, w i*(call t y (skew y)+(c i-skew y)*slope t y) := by
          simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul,
            mul_sub, Finset.sum_sub_distrib, mean, total]
          ring
        _ ≤ _ := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
          (lower_line ht h hy (hx i hi) (hp i hi) (hn i hi)) (hw i hi)
    · rw [excess, ite_eq_right h]
      exact Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi)
        (excess_nonneg ht fun h' => (hp i hi h').1)
  · have pos : 0 < A+B := by nlinarith
    apply le_of_mul_le_mul_left _ pos
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ s, w i*((c i+B)*excess t A A) := by
        apply Finset.sum_le_sum
        intro i hi
        have hb := locate s w c hw hc total hA hB hcircle (mean.trans hskew) i hi
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left
          (upper_line ht hA hB (fun h => (hp i hi h).1) hb.1 hb.2) (hw i hi)
      _ = _ := by
        simp only [← mul_assoc, ← Finset.sum_mul, mul_add, Finset.sum_add_distrib,
          mean, total, hskew]
        linear_combination -B*excess t A A*hcircle

end Sums

theorem weights {w x e : ℝ} (hw : 0 ≤ w) (he : 0 ≤ e)
    (hd : x^2 ≤ w*(1-2*e)) :
    (x*(1+e))^2 ≤ w := by
  have h := mul_le_mul_of_nonneg_right hd (sq_nonneg (1+e))
  nlinarith [mul_nonneg (mul_nonneg hw (sq_nonneg e)) (show 0 ≤ 3+2*e by linarith)]

theorem scales {x w e : ℝ} (hw : w ≤ 1) (hx : 0 < x) (he : 0 ≤ e)
    (he' : e < 1/2) (hd : x^2 ≤ w*(1-2*e)) :
    x ≤ x*(1+e) ∧ x*(1+e) ≤ skew x := by
  have h := hd.trans (mul_le_mul_of_nonneg_right hw (show 0 ≤ 1-2*e by linarith))
  unfold skew
  constructor
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left h hx.le]

theorem endpoints {A B : ℝ} (h : A^2+B^2 = 1) :
    skew (A-B) = A^3-B^3 ∧ high (A-B) = A^4+B^4 := by
  unfold skew high
  constructor
  · linear_combination -3/2*(A-B)*h
  · linear_combination (-1/2 - 3/2*(A^2+B^2)+2*A*B)*h

theorem lower_gap (x u y : ℝ) :
    x*(2*skew u-x)-low y-8*y/3*(skew u-skew y) =
      (x-u)*(2*skew u-x-u)+(u-y)^2*(2-u^2-2*u*y/3-y^2/3) := by
  unfold low skew
  ring

theorem upper_gap {A B : ℝ} (h : A^2+B^2 = 1) (x c : ℝ) :
    high (A-B)+(A-B)*(c-skew (A-B))-x*(2*c-x) =
      (A-c)*(c+B)+(c-x)^2 := by
  rw [(endpoints h).1, (endpoints h).2]
  linear_combination A*B*h

theorem width (y : ℝ) : high y-low y = (1-y^2)^2/2 := by
  unfold high low
  ring

theorem path_moment {p r k : ℝ} (h : r*(3*p-r^2)/2 = k) :
    r*(2*k-p*r) = p^2-(p-r^2)^2 := by
  linear_combination -2*r*h

/-- A polynomial certificate for the uniform constant 8/9 in (13). -/
theorem lower_remainder {x u y : ℝ} (hu : u^2 ≤ 1) (hy : y^2 ≤ 1)
    (h : 0 ≤ (x-u)*(skew u-x)) :
    (x-u)^2 + 8/9*(skew u-skew y)^2 ≤
    x*(2*skew u-x)-low y-8*y/3*(skew u-skew y) := by
  have hc : 0 ≤ 2*(1-u^2)+(1-y^2) := by linarith
  have hr : 0 ≤ 2*((x-u)*(skew u-x)) +
      (u-y)^2/9*((2*(1-u^2)+(1-y^2))*((u+y)^2+2*y^2) + (y*(u-y))^2) := by
    positivity
  unfold skew low at *
  linarith only [hr]

def pathCall (t p k x : ℝ) :=
  (k*(2+2*(t/x)+(t/x)^2)-p*t*(1+t/x))*Real.exp (-(t/x))

/-- Differentiation on an interior branch, with the two identities from
the implicit equation supplied at the point of differentiation. -/
theorem path_deriv {p k r : ℝ → ℝ} {q d l : ℝ} (t : ℝ)
    (hp : HasDerivAt p (-1) q) (hk : HasDerivAt k d q) (hr : HasDerivAt r l q)
    (hx : 0 < r q) (hc : r q*(3*p q-r q^2)/2 = k q)
    (he : 3*(p q-r q^2)*l = 2*d+3*r q) :
    HasDerivAt (fun u => pathCall t (p u) (k u) (r u))
      ((d*(2+2*(t/r q)+(t/r q)^2+(t/r q)^3/3)+
        t*(1+t/r q+(t/r q)^2/2))*Real.exp (-(t/r q))) q := by
  have v := (hasDerivAt_const q t).div hr hx.ne'
  unfold pathCall
  convert ((hk.mul (((v.const_mul 2).const_add 2).add (v.pow 2))).sub
    ((hp.mul_const t).mul (v.const_add 1))).mul v.neg.exp using 1
  simp only [Pi.pow_apply, Pi.div_apply, Pi.neg_apply, Pi.add_apply, Pi.mul_apply,
    Pi.sub_apply]
  rw [← hc]
  field_simp
  ring_nf
  field_simp
  linear_combination -t^3 * he

theorem path_positive {d x t : ℝ} (hd : 0 < d) (hx : 0 < x) (ht : 0 ≤ t) :
    0 < (d*(2+2*(t/x)+(t/x)^2+(t/x)^3/3)+t*(1+t/x+(t/x)^2/2))*
      Real.exp (-(t/x)) := by
  positivity

theorem fit_one {D x m : ℝ} (hD : 0 < D) (hx : 0 < x) :
    (D ≤ D/x^2*(3-2*m/x) ↔ m ≤ skew x) ∧
    (0 ≤ D/x^2*(m/x-1) ↔ x ≤ m) ∧ x*(2*m-x) = m^2-(m-x)^2 := by
  unfold skew
  refine ⟨?_, ?_, by ring⟩
  · field_simp
    constructor <;> intro h <;> linarith
  · have hpos : 0 < D/x^2 := by positivity
    rw [mul_nonneg_iff_of_pos_left hpos, sub_nonneg, one_le_div hx]

theorem central_branch {a m s p : ℝ}
    (hp : p+s^2 = 1) (hm : p*a-s^3 = m) :
    p*(p*a^2+s^4-m^2) = s^2*(m+s)^2 := by
  rw [← hm]
  linear_combination (s^4-(p*a-s^3)^2)*hp

/-- The chord test for two distributions of the same mean on nested
intervals. The function is supplied only at the four nodes. -/
theorem nested_chords {x y a b p q f g l u : ℝ}
    (hab : a < b) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hm : p*x+(1-p)*y = q*a+(1-q)*b)
    (hf : (b-a)*f ≤ (b-x)*l+(x-a)*u)
    (hg : (b-a)*g ≤ (b-y)*l+(y-a)*u) :
    p*f+(1-p)*g ≤ q*l+(1-q)*u := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  have h1 := mul_le_mul_of_nonneg_left hf hp
  have h2 := mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hp')
  linear_combination h1 + h2 + (u-l)*hm

end GammaOrder

#print axioms GammaOrder.erlang_identity
#print axioms GammaOrder.skew_deriv
#print axioms GammaOrder.call_deriv
#print axioms GammaOrder.boundary_deriv
#print axioms GammaOrder.slope_deriv
#print axioms GammaOrder.slope_mono
#print axioms GammaOrder.fixed_mean
#print axioms GammaOrder.boundary_support
#print axioms GammaOrder.skew_range
#print axioms GammaOrder.intercept
#print axioms GammaOrder.lower_line
#print axioms GammaOrder.central_call
#print axioms GammaOrder.ratio_mono
#print axioms GammaOrder.excess_nonneg
#print axioms GammaOrder.upper_line
#print axioms GammaOrder.locate_right
#print axioms GammaOrder.locate
#print axioms GammaOrder.sandwich
#print axioms GammaOrder.weights
#print axioms GammaOrder.scales
#print axioms GammaOrder.endpoints
#print axioms GammaOrder.lower_gap
#print axioms GammaOrder.upper_gap
#print axioms GammaOrder.width
#print axioms GammaOrder.path_moment
#print axioms GammaOrder.lower_remainder
#print axioms GammaOrder.path_deriv
#print axioms GammaOrder.path_positive
#print axioms GammaOrder.fit_one
#print axioms GammaOrder.central_branch
#print axioms GammaOrder.nested_chords
