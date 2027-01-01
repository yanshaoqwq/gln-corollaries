import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Selected finite results for GammaFifth.md. In particular, isolated_value
proves a gap for arbitrary finite input data, directly from the weights
and the two moment equations. It does not invoke the path construction.
-/

noncomputable section
namespace GammaFifth

section Sums

variable {ι : Type*} {S : Finset ι} {w x : ι → ℝ}

structure Data (S : Finset ι) (w x : ι → ℝ) (m h : ℝ) : Prop where
  floor : ∀ i ∈ S, (x i)^2 ≤ w i
  mass : ∑ i ∈ S, w i = 1
  first : ∑ i ∈ S, w i * x i = m
  second : ∑ i ∈ S, w i * (x i)^2 = h

def third (S : Finset ι) (w x : ι → ℝ) : ℝ := ∑ i ∈ S, w i * (x i)^3

variable {m h : ℝ}

theorem Data.pos (d : Data S w x m h) (i : ι) (hi : i ∈ S) : 0 ≤ w i :=
  (sq_nonneg _).trans (d.floor i hi)

theorem Data.square (d : Data S w x m h) (u : ℝ) :
    ∑ i ∈ S, w i * (x i - u)^2 = h - 2*m*u + u^2 := by
  calc
    _ = ∑ i ∈ S, (w i*(x i)^2 - w i*x i*(2*u) + w i*u^2) := by
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, d.second, d.first, d.mass]
      ring

theorem Data.atom_bound [DecidableEq ι] (d : Data S w x m h) (i : ι) (hi : i ∈ S) :
    w i * (x i - m)^2 ≤ (1-w i)*(h-m^2) := by
  have hw : w i ≤ 1 := (Finset.single_le_sum d.pos hi).trans_eq d.mass
  have hs (u : ℝ) : w i * (x i - u)^2 ≤ h - 2*m*u + u^2 := by
    rw [← d.square u]
    exact Finset.single_le_sum (f := fun j => w j * (x j - u)^2)
      (fun j hj => mul_nonneg (d.pos j hj) (sq_nonneg _)) hi
  rcases hw.eq_or_lt with he | hl
  · have hm : m = x i := by
      have hh := Finset.add_sum_erase S w hi
      have hr : ∑ j ∈ S.erase i, w j = 0 := by linarith [d.mass]
      have hzero (j : ι) (hj : j ∈ S.erase i) : w j = 0 := by
        have hn (k : ι) (hk : k ∈ S.erase i) : 0 ≤ w k := d.pos k (Finset.mem_erase.mp hk).2
        exact le_antisymm ((Finset.single_le_sum hn hj).trans_eq hr) (hn j hj)
      rw [← d.first, ← Finset.add_sum_erase S _ hi, he]
      rw [Finset.sum_eq_zero (fun j hj => by rw [hzero j hj, zero_mul])]
      ring
    rw [hm, he]
    ring_nf
    exact le_rfl
  · have hh := hs ((m-w i*x i)/(1-w i))
    have ht := sub_pos.mpr hl
    field_simp at hh
    apply le_of_mul_le_mul_left _ ht
    linarith only [hh]

theorem Data.exclusion [DecidableEq ι] (d : Data S w x m h) (i : ι) (hi : i ∈ S) :
    (x i)^2 * (x i - m)^2 ≤ (1-(x i)^2)*(h-m^2) := by
  have hv : 0 ≤ h - m^2 := by
    have hs := d.square m
    have hh := Finset.sum_nonneg (s := S) (f := fun j => w j * (x j - m)^2)
      (fun j hj => mul_nonneg (d.pos j hj) (sq_nonneg _))
    linarith
  exact (mul_le_mul_of_nonneg_right (d.floor i hi) (sq_nonneg _)).trans
    ((d.atom_bound i hi).trans (mul_le_mul_of_nonneg_right (by linarith [d.floor i hi]) hv))

theorem Data.cubic (d : Data S w x m h) (u v : ℝ) :
    ∑ i ∈ S, w i * (v-x i) * (x i-u)^2 =
       (v+2*u)*h - (2*v*u+u^2)*m + v*u^2 - third S w x := by
  calc
    _ = ∑ i ∈ S, (w i*(x i)^2*(v+2*u) - w i*x i*(2*v*u+u^2)
        + w i*(v*u^2) - w i*(x i)^3) := by
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      unfold third
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, d.second, d.first, d.mass]
      ring

theorem Data.upper (d : Data S w x m h) (u v : ℝ) (cap : ∀ i ∈ S, x i ≤ v) :
    third S w x ≤ (v+2*u)*h - (2*v*u+u^2)*m + v*u^2 := by
  have H := Finset.sum_nonneg (s := S) (f := fun i => w i * (v-x i) * (x i-u)^2)
    (fun i hi => mul_nonneg (mul_nonneg (d.pos i hi) (sub_nonneg.mpr (cap i hi)))
        (sq_nonneg _))
  rw [d.cubic] at H
  exact sub_nonneg.mp H

theorem Data.lower (d : Data S w x m h) (u v : ℝ) (cap : ∀ i ∈ S, v ≤ x i) :
    (v+2*u)*h - (2*v*u+u^2)*m + v*u^2 ≤ third S w x := by
  have H := Finset.sum_nonpos (s := S) (f := fun i => w i * (v-x i) * (x i-u)^2)
    (fun i hi => mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (d.pos i hi) (sub_nonpos.mpr (cap i hi)))
        (sq_nonneg _))
  rw [d.cubic] at H
  exact sub_nonpos.mp H

theorem Data.bilinear (d : Data S w x m h) (u v : ℝ) :
    ∑ i ∈ S, w i * ((x i-u)*(x i-v)) = h - m*(u+v) + u*v := by
  calc
    _ = ∑ i ∈ S, (w i*(x i)^2 - w i*x i*(u+v) + w i*(u*v)) := by
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, d.second, d.first, d.mass]
      ring


end Sums

section Gap

private theorem scale_range {y : ℝ}
    (hy : y^2 * (y-91/125)^2 ≤ (1-y^2)*(337/625-(91/125)^2)) :
    y ≤ 1/5 ∨ (3/5 ≤ y ∧ y ≤ 4/5) := by
  by_cases h : y ≤ 1/5
  · exact Or.inl h
  have hp : 0 < 625*y^2 - 35*y - 12 := by nlinarith
  have hs : (5*y-3)*(5*y-4)*(625*y^2 - 35*y - 12) ≤ 0 := by
    linarith only [hy]
  have hu : (5*y-3)*(5*y-4) ≤ 0 := nonpos_of_mul_nonpos_left hs hp
  right
  constructor <;> nlinarith

private theorem budget {u w : ℝ} (hw : u^2 ≤ w) (hl : 3/5 ≤ u) (hu : u ≤ 4/5) :
    144/875 ≤ w*(37/35-u) := by
  have h1 := mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ 37/35-u by linarith)
  have h2 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu))
    (show 0 ≤ u+12/35 by linarith)
  linarith only [h1,h2]

private theorem budget_strict {u w : ℝ} (hw : u^2 ≤ w) (hl : 3/5 < u) (hu : u < 4/5) :
    144/875 < w*(37/35-u) := by
  have h1 := mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ 37/35-u by linarith)
  have h2 := mul_pos (mul_pos (sub_pos.mpr hl) (sub_pos.mpr hu))
    (show 0 < u+12/35 by linarith)
  linarith only [h1,h2]

variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {w x : ι → ℝ}
variable (d : Data S w x (91/125) (337/625))

include d in
theorem large_unique (i : ι) (hi : i ∈ S) (hl : 3/5 < x i) (hu : x i < 4/5)
    (j : ι) (hj : j ∈ S) (hne : j ≠ i) : x j ≤ 1/5 := by
  let f (k : ι) := w k*(37/35-x k)
  have hn (k : ι) (hk : k ∈ S) : 0 ≤ f k := by
    apply mul_nonneg (d.pos k hk)
    rcases scale_range (d.exclusion k hk) with h | h <;> linarith
  have hsum : ∑ k ∈ S, f k = 288/875 := by
    unfold f
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, d.mass, d.first]
    norm_num
  have hr := Finset.single_le_sum (s := S.erase i) (f := f)
    (fun k hk => hn k (Finset.mem_erase.mp hk).2) (Finset.mem_erase.mpr ⟨hne,hj⟩)
  have htotal := Finset.add_sum_erase S f hi
  rcases scale_range (d.exclusion j hj) with h | h
  · exact h
  have hi' : 144/875 < f i := budget_strict (d.floor i hi) hl hu
  have hj' : 144/875 ≤ f j := budget (d.floor j hj) h.1 h.2
  linarith only [hr, htotal, hsum, hi', hj']

include d in
theorem large_cap (i : ι) (hi : i ∈ S) (hu : x i < 4/5) : x i ≤ 41/55 := by
  by_contra! h
  have hnon := Finset.sum_nonneg (s := S) (f := fun j => w j*((x j-1/5)*(x j-x i)))
    (by
      intro j hj
      apply mul_nonneg (d.pos j hj)
      by_cases he : j = i
      · rw [he, sub_self, mul_zero]
      have hsmall := large_unique d i hi (by linarith) hu j hj he
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
  rw [d.bilinear] at hnon
  linarith

include d in
theorem at_cap (i : ι) (hi : i ∈ S) (he : x i = 4/5) :
    third S w x = 1267/3125 := by
  have hs := d.square (3/5)
  rw [← Finset.add_sum_erase S _ hi, he] at hs
  have hw := d.floor i hi
  rw [he] at hw
  have hr : ∑ j ∈ S.erase i, w j*(x j - 3/5)^2 ≤ 0 := by linarith
  have hzero : ∑ j ∈ S, w j*(4/5-x j)*(x j-3/5)^2 = 0 := by
    rw [← Finset.add_sum_erase S _ hi, he, sub_self, mul_zero, zero_mul, zero_add]
    apply Finset.sum_eq_zero
    intro j hj
    have hz : w j * (x j-3/5)^2 = 0 := by
      have hn (k : ι) (hk : k ∈ S.erase i) : 0 ≤ w k*(x k-3/5)^2 :=
        mul_nonneg (d.pos k (Finset.mem_erase.mp hk).2) (sq_nonneg _)
      exact le_antisymm ((Finset.single_le_sum hn hj).trans hr) (hn j hj)
    rw [mul_right_comm, hz, zero_mul]
  rw [d.cubic] at hzero
  linarith

/- At the example (20) a direct finite proof excludes an open interval
of length 144/34375 just below the top value. -/
include d in
theorem isolated_value :
    third S w x ≤ 13793/34375 ∨ third S w x = 1267/3125 := by
  by_cases hh : ∃ i ∈ S, x i = 4/5
  · obtain ⟨i, hi, he⟩ := hh
    exact Or.inr (at_cap d i hi he)
  left
  have cap (i : ι) (hi : i ∈ S) : x i ≤ 41/55 := by
    have hne : x i ≠ 4/5 := fun h => hh ⟨i,hi,h⟩
    rcases scale_range (d.exclusion i hi) with h | h
    · linarith
    exact large_cap d i hi (lt_of_le_of_ne h.2 hne)
  linarith only [d.upper (1/5) (41/55) cap]

theorem isolated_fit :
    (3/5:ℝ)^2 + (4/5)^2 = 1 ∧
    (3/5:ℝ)^3 + (4/5)^3 = 91/125 ∧
    (3/5:ℝ)^4 + (4/5)^4 = 337/625 ∧
    (3/5:ℝ)^5 + (4/5)^5 = 1267/3125 ∧
    (1267/3125:ℝ) - 13793/34375 = 144/34375 := by norm_num

end Gap

section Path

open Set

/- The remaining mass test preceding (11). -/
def remMean (y a : ℝ) := (1-a^2)*y + a^3

theorem rem_max {a b r y : ℝ} (ha : 0 ≤ a) (har : a ≤ r) (hrb : r ≤ b) :
    remMean y r ≤ max (remMean y a) (remMean y b) := by
  have hr := ha.trans har
  have hb := hr.trans hrb
  unfold remMean
  rcases le_total (3*r) (2*y) with h|h
  · apply le_max_of_le_left
    have ht : 0 ≤ (r+a)*y-(r^2+r*a+a^2) := by
      nlinarith only [mul_nonneg (add_nonneg hr ha) (sub_nonneg.mpr h),
        mul_nonneg (sub_nonneg.mpr har) (show 0 ≤ r+2*a by linarith)]
    linarith only [mul_nonneg (sub_nonneg.mpr har) ht]
  · apply le_max_of_le_right
    have ht : 0 ≤ b^2+b*r+r^2-(b+r)*y := by
      nlinarith only [mul_nonneg (add_nonneg hb hr) (sub_nonneg.mpr h),
        mul_nonneg (sub_nonneg.mpr hrb) (show 0 ≤ 2*b+r by linarith)]
    linarith only [mul_nonneg (sub_nonneg.mpr hrb) ht]

theorem jump_identity {c q m s : ℝ} (hc : 0 < c) (hq : 0 < q)
    (hn : c^2+q^2 = 1) (hy : m+s*c/q = q) :
    c*(m-c)/q-s = (m-c^3-q^3)/(c*q) := by
  field_simp at hy ⊢
  linear_combination m * hn - q * hy

theorem residual_variance (m h z : ℝ) :
    (1-z^2)*(h-z^4) - (m-z^3)^2 = (1-z^2)*(h-m^2)-z^2*(z-m)^2 := by ring

/- Differentiate on an interval where both defining constraints hold.
The equations here use their derivatives divided by two and three. -/
theorem fourth_derivative {A B z dA dB : ℝ}
    (hm : z+A*dA+B*dB = 0) (hf : z^2+A^2*dA-B^2*dB = 0) :
    4*z^3+4*A^3*dA+4*B^3*dB = 4*z*(z-A)*(z+B) := by
  linear_combination 4*A*B*hm + 4*(A-B)*hf

theorem path_equations {z v e w dv de : ℝ}
    (hm : 3*z^2-3*v^2*dv-2*(z+v*dv)*e+w*de = 0)
    (hh : 4*z^3+4*v^3*dv-2*(z+v*dv)*e^2+2*w*e*de = 0) :
    v*(v+e)*(2*v+e)*dv = z*(e-z)*(2*z-e) ∧
    w*de = z*(2*e-3*z)+v*(2*e+3*v)*dv := by
  constructor
  · linear_combination hh/2 - e*hm
  · linear_combination hm

theorem path_bounds {z v e w dv de : ℝ}
    (hv : 0 < v) (he : 0 < e) (hz : e ≤ 2*z) (hze : z < e)
    (hw : e^2 ≤ w)
    (hdv : v*(v+e)*(2*v+e)*dv = z*(e-z)*(2*z-e))
    (hde : w*de = z*(2*e-3*z)+v*(2*e+3*v)*dv) :
    0 ≤ dv ∧ de ≤ 1/4 := by
  have hzp : 0 < z := by linarith
  have hp : 0 < v*(v+e)*(2*v+e) := by positivity
  have hnn := nonneg_of_mul_nonneg_right
    (hdv.ge.trans' (mul_nonneg (mul_nonneg hzp.le (sub_nonneg.mpr hze.le))
      (sub_nonneg.mpr hz))) hp
  refine ⟨hnn, ?_⟩
  have ht : w*e*de ≤ z^2*(3*e-4*z) := by
    have h := mul_nonneg (show 0 ≤ (4*v+3*e)*v^2 by positivity) hnn
    linarith only [h, hdv, congrArg (fun u => e*u) hde]
  have hwp : 0 < w := (sq_pos_of_pos he).trans_le hw
  apply le_of_mul_le_mul_left _ (mul_pos hwp he)
  linarith only [ht, mul_nonneg (sq_nonneg (2*z-e)) (show 0 ≤ 4*z+e by positivity),
    mul_le_mul_of_nonneg_right hw he.le]

def critical (v e : ℝ) := e*(5*v+3*e)/(5*(2*v+e))

theorem fifth_derivative {z v e w dv de : ℝ}
    (hv : 0 < v) (he : 0 < e)
    (hdv : v*(v+e)*(2*v+e)*dv = z*(e-z)*(2*z-e))
    (hde : w*de = z*(2*e-3*z)+v*(2*e+3*v)*dv) :
    5*z^4-5*v^4*dv-2*(z+v*dv)*e^3+3*w*e^2*de =
    5*z*(z-e)*(z+v)*(z-critical v e) := by
  have hp : 2*v+e ≠ 0 := by positivity
  unfold critical
  field_simp
  linear_combination (-5*v^2+5*v*e+4*e^2)*hdv + (2*v+e)*3*e^2*hde

theorem critical_derivative {v e : ℝ → ℝ} {z dv de : ℝ}
    (hv : 0 < v z) (he : 0 < e z) (hdv : HasDerivAt v dv z)
    (hde : HasDerivAt e de z) :
    HasDerivAt (fun t => critical (v t) (e t))
      (((10*v z^2+12*v z*e z+3*e z^2)*de-e z^2*dv)/(5*(2*v z+e z)^2)) z := by
  have hp : 5*(2*v z+e z) ≠ 0 := by positivity
  unfold critical
  convert (hde.mul ((hdv.const_mul 5).add (hde.const_mul 3))).div
    (((hdv.const_mul 2).add hde).const_mul 5) hp using 1
  simp only [Pi.add_apply, Pi.mul_apply]
  field_simp
  ring

theorem critical_bound {v e dv de : ℝ} (hv : 0 < v) (he : 0 < e)
    (hdv : 0 ≤ dv) (hde : de ≤ 1/4) :
    ((10*v^2+12*v*e+3*e^2)*de-e^2*dv)/(5*(2*v+e)^2) ≤ 3/20 := by
  apply (div_le_iff₀ (by positivity : 0 < 5*(2*v+e)^2)).mpr
  linarith only [mul_le_mul_of_nonneg_left hde
    (show 0 ≤ 10*v^2+12*v*e+3*e^2 by positivity),
    mul_nonneg (sq_nonneg e) hdv, sq_nonneg v]

/- Endpoints need only continuity, even if v' is unbounded. -/
theorem endpoint_min {a b : ℝ} {Q C W dC : ℝ → ℝ}
    (hq : ContinuousOn Q (Icc a b)) (hc : ContinuousOn C (Icc a b))
    (hdq : ∀ x ∈ Ioo a b, HasDerivAt Q (W x*(C x-x)) x)
    (hdc : ∀ x ∈ Ioo a b, HasDerivAt C (dC x) x)
    (hw : ∀ x ∈ Ioo a b, 0 ≤ W x) (hd : ∀ x ∈ Ioo a b, dC x ≤ 3/20)
    {z : ℝ} (hz : z ∈ Icc a b) : min (Q a) (Q b) ≤ Q z := by
  have mono : MonotoneOn (fun x => x-C x) (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => 1-dC x)
      (convex_Icc a b) (continuousOn_id.sub hc)
    · rw [interior_Icc]
      exact fun x hx => ((hasDerivAt_id' x).sub (hdc x hx)).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun x hx => by linarith [hd x hx]
  rcases le_total z (C z) with h|h
  · have sub : Icc a z ⊆ Icc a b := Icc_subset_Icc le_rfl hz.2
    have hm : MonotoneOn Q (Icc a z) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => W x*(C x-x))
        (convex_Icc a z) (hq.mono sub)
      · rw [interior_Icc]
        exact fun x hx => (hdq x ⟨hx.1, hx.2.trans_le hz.2⟩).hasDerivWithinAt
      · rw [interior_Icc]
        intro x hx
        have hcomp : x-C x ≤ z-C z := mono (sub (Ioo_subset_Icc_self hx)) hz hx.2.le
        exact mul_nonneg (hw x ⟨hx.1, hx.2.trans_le hz.2⟩) (by linarith)
    exact min_le_of_left_le (hm (left_mem_Icc.mpr hz.1) (right_mem_Icc.mpr hz.1) hz.1)
  · have sub : Icc z b ⊆ Icc a b := Icc_subset_Icc hz.1 le_rfl
    have hm : MonotoneOn (fun x => -Q x) (Icc z b) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => -(W x*(C x-x)))
        (convex_Icc z b) (hq.neg.mono sub)
      · rw [interior_Icc]
        exact fun x hx => (hdq x ⟨hz.1.trans_lt hx.1, hx.2⟩).neg.hasDerivWithinAt
      · rw [interior_Icc]
        intro x hx
        have hcomp : z-C z ≤ x-C x := mono hz (sub (Ioo_subset_Icc_self hx)) hx.1.le
        exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
          (hw x ⟨hz.1.trans_lt hx.1, hx.2⟩) (by linarith))
    exact min_le_of_right_le (neg_le_neg_iff.mp
      (hm (left_mem_Icc.mpr hz.2) (right_mem_Icc.mpr hz.2) hz.2))

end Path

section Cost

variable {ι : Type*} {S : Finset ι} {w x : ι → ℝ} {m h : ℝ}

/- (27), using the two consequences of matching through degree three
obtained by integrating (X-b)^2 and (X-a)(X-b)^2. -/
theorem Data.penalty (d : Data S w x m h) (a b l r p : ℝ)
    (hs : h-2*m*b+b^2 = p*(b-a)^2)
    (ht : third S w x = (a+2*b)*h-(2*a*b+b^2)*m+a*b^2) :
    (∑ i ∈ S, w i*(x i-a)^2*(x i-b)^2) - (a-l)*(r-a)*p*(b-a)^2 =
    ∑ i ∈ S, w i*((x i-l)*(x i-r))*(x i-b)^2 := by
  have hsum : (∑ i ∈ S, w i*(x i-a)^2*(x i-b)^2) =
      ∑ i ∈ S, (w i*((x i-l)*(x i-r))*(x i-b)^2 +
        w i*(a-x i)*(x i-b)^2*(2*a-l-r) +
        w i*(x i-b)^2*((a-l)*(r-a))) := by
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, d.cubic, d.square, hs, ht]
  ring

theorem Data.strict_penalty (d : Data S w x m h) (a b l r p : ℝ)
    (hs : h-2*m*b+b^2 = p*(b-a)^2)
    (ht : third S w x = (a+2*b)*h-(2*a*b+b^2)*m+a*b^2)
    (hv : 0 < h-m^2) (hg : ∀ i ∈ S, 0 < (x i-l)*(x i-r)) :
    (a-l)*(r-a)*p*(b-a)^2 < ∑ i ∈ S, w i*(x i-a)^2*(x i-b)^2 := by
  apply sub_pos.mp
  rw [d.penalty a b l r p hs ht]
  have hpos : 0 < ∑ i ∈ S, w i*(x i-b)^2 := by
    rw [d.square]
    nlinarith [sq_nonneg (m-b)]
  have hsome : ∃ i ∈ S, 0 < w i*(x i-b)^2 := by
    by_contra! hn
    exact (not_le.mpr hpos) (Finset.sum_nonpos hn)
  obtain ⟨i, hi, hip⟩ := hsome
  apply Finset.sum_pos'
  · exact fun j hj => mul_nonneg (mul_nonneg (d.pos j hj) (hg j hj).le) (sq_nonneg _)
  · refine ⟨i,hi,?_⟩
    rw [mul_right_comm]
    exact mul_pos hip (hg i hi)

def powerSum (u v w : ℝ) (n : ℕ) := u^n+v^n+w^n

theorem gauss_polynomial (u v w x : ℝ) :
    let S := powerSum u v w
    u^2*v^2*(u-v)^2*(x-u)*(x-v) +
    u^2*w^2*(u-w)^2*(x-u)*(x-w) +
    v^2*w^2*(v-w)^2*(x-v)*(x-w) =
    (S 2*S 4-S 3^2)*x^2-(S 2*S 5-S 3*S 4)*x+S 3*S 5-S 4^2 := by
  dsimp [powerSum]
  ring

theorem triple_moments :
    powerSum 1 4 5 2 = 42 ∧ powerSum 1 4 5 3 = 190 ∧
    powerSum 1 4 5 4 = 882 ∧ powerSum 1 4 5 5 = 4150 := by
  norm_num [powerSum]

private theorem impossible_small {u v a b : ℝ} (huv : u ≤ v)
    (ha : u^2 ≤ a) (hb : v^2 ≤ b)
    (h0 : a+b = 42) (h1 : a*u+b*v = 190)
    (h2 : a*u^2+b*v^2 = 882) (h3 : a*u^3+b*v^3 = 4150) : False := by
  have hb0 := (sq_nonneg v).trans hb
  have hmean : 42*u ≤ 190 := by
    rw [← h1, ← h0, add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left huv hb0) _
  have H : 882-190*(u+v)+42*u*v = 0 := by rw [← h2, ← h1, ← h0]; ring
  have K : 4150-882*(u+v)+190*u*v = 0 := by rw [← h3, ← h2, ← h1]; ring
  have hroot : 59*u^2-420*u+661 = 0 := by
    linear_combination ((190-42*u)*K-(882-190*u)*H)/16
  have hl : 23/10 < u := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 420-59*(u+23/10) by linarith)]
  have hr : u < 12/5 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 420-59*(u+12/5) by linarith)]
  have hweight : a*((190-42*u)^2+944) = 42*944 := by
    have E : b*(v-u)^2 = 882-2*190*u+42*u^2 := by rw [← h2, ← h1, ← h0]; ring
    have F : b*(v-u) = 190-42*u := by rw [← h1, ← h0]; ring
    have J : b*(882-2*190*u+42*u^2) = (190-42*u)^2 := by rw [← E, ← F]; ring
    linear_combination ((190-42*u)^2+944)*h0 - 42*J
  have ha' : 9/2 < a := by nlinarith
  have hh : (446/5)^2+944 < (190-42*u)^2+944 := by
    have ht : 446/5 < 190-42*u := by linarith
    nlinarith
  linarith only [mul_lt_mul_of_pos_left hh (show (0:ℝ) < 9/2 by norm_num), hweight,
    mul_lt_mul_of_pos_right ha' (show 0 < (190-42*u)^2+944 by positivity)]

/- Includes a normal term (node zero) and also fits with one zero weight. -/
theorem no_two_terms {u v a b : ℝ} (ha : u^2 ≤ a) (hb : v^2 ≤ b)
    (h0 : a+b = 42) (h1 : a*u+b*v = 190)
    (h2 : a*u^2+b*v^2 = 882) (h3 : a*u^3+b*v^3 = 4150) : False := by
  rcases le_total u v with hl|hr
  · exact impossible_small hl ha hb h0 h1 h2 h3
  · exact impossible_small hr hb ha (by linarith) (by linarith) (by linarith) (by linarith)

end Cost

end GammaFifth

#print axioms GammaFifth.Data.pos
#print axioms GammaFifth.Data.square
#print axioms GammaFifth.Data.atom_bound
#print axioms GammaFifth.Data.exclusion
#print axioms GammaFifth.Data.cubic
#print axioms GammaFifth.Data.upper
#print axioms GammaFifth.Data.lower
#print axioms GammaFifth.Data.bilinear
#print axioms GammaFifth.large_unique
#print axioms GammaFifth.large_cap
#print axioms GammaFifth.at_cap
#print axioms GammaFifth.isolated_value
#print axioms GammaFifth.isolated_fit
#print axioms GammaFifth.rem_max
#print axioms GammaFifth.jump_identity
#print axioms GammaFifth.residual_variance
#print axioms GammaFifth.fourth_derivative
#print axioms GammaFifth.path_equations
#print axioms GammaFifth.path_bounds
#print axioms GammaFifth.fifth_derivative
#print axioms GammaFifth.critical_derivative
#print axioms GammaFifth.critical_bound
#print axioms GammaFifth.endpoint_min
#print axioms GammaFifth.Data.penalty
#print axioms GammaFifth.Data.strict_penalty
#print axioms GammaFifth.gauss_polynomial
#print axioms GammaFifth.triple_moments
#print axioms GammaFifth.no_two_terms
