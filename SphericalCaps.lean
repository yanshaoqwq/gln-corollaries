import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Algebra and inequalities for SphericalCaps.md. The node and area
expansions are inputs here. In particular there is no formalization
of the spherical polynomial space or the limiting strip argument.
-/

noncomputable section
open Finset
namespace SphericalCaps

/-- The log-flux identity (9) with A=n+1, B=n+d-1.
The two nonzero denominators are the node speeds' denominators. -/
theorem flux_factor (A B x y z g h : ℝ)
    (hg : g = A+B*z^2-(A+B)*z*x) (hh : h = A+B*z^2+(A+B)*z*y)
    (gp : 0 < g) (hp : 0 < h) :
    -(B-A+2)*(x/g+y/h) + (2*B*z+(A+B)*y)/h - (2*B*z-(A+B)*x)/g +
      (A+B)*z*((1-x^2)/g^2 - (1-y^2)/h^2) =
    (x+y)*(A^2-B^2*z^2)/(g*h)*(2-(1-z^2)/g-(1-z^2)/h) := by
  field_simp
  rw [hg, hh]
  ring

/-- Secant control at the right root gives the small logarithmic speed. -/
theorem speed {x z g : ℝ} (hzx : z < x) (hx : x < 1)
    (gp : 0 < g) (secant : (1-x^2)/g ≤ (1-x)/(1-z)) :
    (1-z^2)/g < 1 := by
  have a : 0 < 1-z := by linarith
  have b : 0 < 1-x := by linarith
  rw [div_le_div_iff₀ gp a] at secant
  rw [div_lt_iff₀ gp, one_mul]
  apply lt_of_mul_lt_mul_left _ b.le
  have u := mul_pos (mul_pos b a) (sub_pos.mpr hzx)
  nlinarith only [u, secant]

/-- The last factor in (9) is strictly positive. -/
theorem bracket {g h z : ℝ} (small : (1-z^2)/g < 1) (hh : 1 < h) :
    0 < 2-(1-z^2)/g-(1-z^2)/h := by
  have k : (1-z^2)/h < 1 := by
    rw [div_lt_iff₀ (by linarith : 0 < h)]
    nlinarith [sq_nonneg z]
  linarith

/-- Sign change of the logarithmic derivative, with both sides strict. -/
theorem turning {A B x y z g h c : ℝ}
    (ap : 0 < A) (bp : 0 < B) (zp : 0 ≤ z) (xy : 0 < x+y)
    (gp : 0 < g) (hp : 0 < h) (cp : 0 < c) :
    let F := (x+y)*(A^2-B^2*z^2)/(g*h)*c
    (0 < F ↔ z < A/B) ∧ (F < 0 ↔ A/B < z) := by
  let M := (x+y)*(A+B*z)/(g*h)*c
  have mp : 0 < M := by unfold M; positivity
  have fac : (x+y)*(A^2-B^2*z^2)/(g*h)*c = M*(A-z*B) := by
    unfold M
    ring
  dsimp only
  rw [fac, ← mul_zero M, mul_lt_mul_iff_right₀ mp, mul_lt_mul_iff_right₀ mp,
    lt_div_iff₀ bp, div_lt_iff₀ bp]
  constructor <;> constructor <;> intro h' <;> linarith

/-- The varying two-cap mean has a nonsingular moment matrix. -/
theorem mean_det {a b m₀ m₁ m₂ : ℝ} (ab : a < b) (gram : m₁^2 < m₀*m₂) :
    0 < (b*m₀-m₁)*(a*m₁-m₂) * (-1) + (a*m₀-m₁)*(b*m₁-m₂) := by
  convert mul_pos (sub_pos.mpr ab) (sub_pos.mpr gram) using 1
  ring

/-- Stationarity converts a ratio of node speeds into (11). -/
theorem endpoints {wa wb u v X Y : ℝ} (up : 0 < u) (xp : 0 < X)
    (yp : 0 < Y) (area : wa*u = wb*v) (mean : X*u = Y*v) :
    wa/X = wb/Y := by
  rw [div_eq_div_iff xp.ne' yp.ne']
  apply mul_right_cancel₀ up.ne'
  calc
    wa*Y*u = wa*u*Y := by ring
    _ = wb*v*Y := by rw [area]
    _ = wb*(Y*v) := by ring
    _ = wb*X*u := by rw [← mean]; ring

/-- At a double zero, maximize the limiting quadratic to obtain (16). -/
theorem strip {M D h g : ℝ} (mp : 0 < M) (hd : D ≠ 0)
    (test : ∀ z : ℝ, -M*D^2*z^2+D*h*z+g ≤ 0) :
    g ≤ -h^2/(4*M) := by
  have t := test (h/(2*M*D))
  field_simp at t ⊢
  nlinarith

/-- The square at the polar node in local Euclidean coordinates. -/
theorem disk (L Q u v x y g : ℝ) (lp : 0 < L) (hq : Q ≠ 0) :
    -L*Q^2*(x^2+y^2)/2+Q*(u*x+v*y)+g =
    -L*Q^2*((x-u/(L*Q))^2+(y-v/(L*Q))^2)/2 + (g+(u^2+v^2)/(2*L)) := by
  field_simp
  ring

/-- A cap at the pole pays more than the weight in the mean. -/
theorem pole {r x : ℝ} (rp : 0 < r) (hr : r < 1) :
    x ≤ 2/(1-r) * max x 0 := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1-r)]
  have b := mul_le_mul_of_nonneg_right (le_max_left x (0:ℝ)) (sub_nonneg.mpr hr.le)
  nlinarith [mul_nonneg rp.le (le_max_right x (0:ℝ)), le_max_right x (0:ℝ)]

/-- Implicit simple-root displacement including the density derivative.
Use B=S'(e), q=Q(e), u=Q'(e), s=S''(e), v=w'(e)/w(e). -/
theorem boundary (B q u s v h k : ℝ) (hb : B ≠ 0) (hq : q ≠ 0) :
    let f₁ := B*q^2
    let f₂ := s*q^2+4*B*q*u
    let H := q*h
    let H₁ := u*h+q*k;
    -f₁*(H*H₁/f₁^2 - f₂*H^2/(2*f₁^3) + v*H^2/(2*f₁^2)) =
      (-h*k+(u/q+s/(2*B)-v/2)*h^2)/B := by
  dsimp only
  field_simp
  ring

/-- The partial-fraction identity for the two distinguished nodes.
Its constant term multiplies the mean-zero profile. -/
theorem pair (t x y : ℝ) (tx : t ≠ x) (ty : t ≠ y) (xy : x ≠ y) :
    (1-t^2)/((t-x)*(t-y)) = ((1-x^2)/(t-x)-(1-y^2)/(t-y))/(x-y)-1 := by
  have a := sub_ne_zero.mpr tx
  have b := sub_ne_zero.mpr ty
  have c := sub_ne_zero.mpr xy
  field_simp
  ring

/-- Conversion of the polar diagonal using the quadrature ratio (12). -/
theorem polar_diagonal {r L X Y : ℝ} (hL : L = 1+r)
    (weights : 2*X = (1-r)*Y) : X*L = (1-r^2)*Y/2 := by
  rw [hL]
  linear_combination (1+r)/2 * weights

section Energy
variable {ι : Type*}

/-- A single end and its interior nodes. -/
def star (s : Finset ι) (w v : ι → ℝ) (b : ℝ) : ℝ :=
  ∑ i ∈ s, w i * (v i/2-b)^2

/-- The degree-one completion for arbitrary finite sets, given the
end diagonal from (19). Interior diagonals are allocated by end. -/
theorem star_identity (s : Finset ι) (w v : ι → ℝ) (b D c : ℝ)
    (diag : D = (∑ i ∈ s, w i) + c) :
    D*b^2 + (∑ i ∈ s, w i * (v i^2/4-b*v i)) =
    star s w v b + c*b^2 := by
  rw [diag, add_mul, sum_mul]
  unfold star
  rw [add_right_comm, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem star_nonneg (s : Finset ι) (w v : ι → ℝ) (b : ℝ)
    (pos : ∀ i ∈ s, 0 < w i) : 0 ≤ star s w v b :=
  sum_nonneg fun i hi => mul_nonneg (pos i hi).le (sq_nonneg _)

theorem star_zero (s : Finset ι) (w v : ι → ℝ) (b : ℝ)
    (pos : ∀ i ∈ s, 0 < w i) :
    star s w v b = 0 ↔ ∀ i ∈ s, v i = 2*b := by
  unfold star
  rw [sum_eq_zero_iff_of_nonneg (fun i hi => mul_nonneg (pos i hi).le (sq_nonneg _))]
  constructor
  · intro h i hi
    have e := (mul_eq_zero.mp (h i hi)).resolve_left (pos i hi).ne'
    have z := sq_eq_zero_iff.mp e
    linarith
  · intro h i hi
    rw [h i hi]
    ring

/-- The two ends together, including a polar end with zero flux. -/
theorem end_pair (P R L a b : ℝ) :
    (P+R)/(2*L^2)*a^2 - P/L^2*a*b +
    ((P+R)/(2*L^2)*b^2 - R/L^2*b*a) =
    (P+R)/(2*L^2)*(a-b)^2 := by
  by_cases l : L = 0
  · simp [l]
  · field_simp
    ring

/-- Complete kernel for the pair of regular ends. -/
theorem energy_kernel (s : Finset ι) (w t v : ι → ℝ) (a b c : ℝ)
    (wp : ∀ i ∈ s, 0 < w i) (tp : ∀ i ∈ s, 0 < t i) (cp : 0 < c) :
    star s w v a + star s t v b + c*(a-b)^2 ≤ 0 ↔
    a=b ∧ ∀ i ∈ s, v i=2*b := by
  have e := star_nonneg s w v a wp
  have f := star_nonneg s t v b tp
  have g := mul_nonneg cp.le (sq_nonneg (a-b))
  constructor
  · intro h
    have z : c*(a-b)^2 = 0 := by linarith
    have z' := (mul_eq_zero.mp z).resolve_left cp.ne'
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp z'),
      (star_zero s t v b tp).mp (by linarith)⟩
  · rintro ⟨rfl, h⟩
    rw [(star_zero s w v a wp).mpr h, (star_zero s t v a tp).mpr h]
    simp

/-- Domination in a mode of degree at least two, before summation. -/
theorem attenuate {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1) (a b : ℝ) :
    (|a| / 2 - |b|)^2 ≤ a^2/4 - u*a*b + b^2 := by
  have ha : u*a*b ≤ |a| * |b| := by
    calc
      _ = u*(a*b) := by ring
      _ ≤ u*|a*b| := mul_le_mul_of_nonneg_left (le_abs_self _) hu
      _ ≤ 1*|a*b| := mul_le_mul_of_nonneg_right hv (abs_nonneg _)
      _ = _ := by rw [one_mul, abs_mul]
  nlinarith only [ha, sq_abs a, sq_abs b]

/-- A strictly positive end diagonal eliminates the residual kernel. -/
theorem higher_kernel (s : Finset ι) (w v : ι → ℝ) (b D E : ℝ)
    (wp : ∀ i ∈ s, 0 < w i) (dp : 0 < D)
    (bound : star s w (fun i => |v i|) |b| + D*b^2 ≤ E)
    (bad : E ≤ 0) : b = 0 ∧ ∀ i ∈ s, v i = 0 := by
  have a := star_nonneg s w (fun i => |v i|) |b| wp
  have g := mul_nonneg dp.le (sq_nonneg b)
  have z : D*b^2 = 0 := by linarith
  have hb := sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left dp.ne')
  have h := (star_zero s w (fun i => |v i|) |b| wp).mp (by linarith)
  refine ⟨hb, fun i hi => ?_⟩
  simpa [hb] using h i hi

end Energy

/-- Selection in the even case. The ratio starts at one and its
derivative changes sign at c. This gives a unique interior balance
point, with strict decrease and increase of area on the two sides. -/
theorem selection (R F W : ℝ → ℝ) {c : ℝ} (cp : 0 < c) (cl : c < 1)
    (rc : ContinuousOn R (Set.Icc 0 1)) (fc : ContinuousOn F (Set.Icc 0 1))
    (r0 : R 0 = 1) (r1 : R 1 = 0)
    (up : ∀ x ∈ Set.Ioo 0 c, 0 < deriv R x)
    (down : ∀ x ∈ Set.Ioo c 1, deriv R x < 0)
    (wp : ∀ x ∈ Set.Ioo 0 1, 0 < W x)
    (df : ∀ x ∈ Set.Ioo 0 1, deriv F x = W x * (1 - R x)) :
    ∃ z ∈ Set.Ioo c 1, R z = 1 ∧
      (∀ y ∈ Set.Ioo 0 1, R y = 1 → y = z) ∧
      StrictAntiOn F (Set.Icc 0 z) ∧ StrictMonoOn F (Set.Icc z 1) ∧
      ∀ y ∈ Set.Icc 0 1, y ≠ z → F z < F y := by
  have up' : StrictMonoOn R (Set.Icc 0 c) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 c)
      (rc.mono (Set.Icc_subset_Icc le_rfl cl.le))
    rw [interior_Icc]
    exact up
  have rright := rc.mono (Set.Icc_subset_Icc cp.le le_rfl)
  have down' : StrictAntiOn R (Set.Icc c 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc c 1) rright
    rw [interior_Icc]
    exact down
  have rise : ∀ y : ℝ, 0 < y → y ≤ c → 1 < R y := by
    intro y hy yc
    rw [← r0]
    exact up' ⟨le_rfl, cp.le⟩ ⟨hy.le, yc⟩ hy
  have peak := rise c cp le_rfl
  obtain ⟨z, hz, rz⟩ := intermediate_value_Icc' cl.le rright
    (show (1:ℝ) ∈ Set.Icc (R 1) (R c) from ⟨by rw [r1]; norm_num, peak.le⟩)
  have cz : c < z := lt_of_le_of_ne hz.1 (by intro h; rw [h, rz] at peak; exact lt_irrefl _ peak)
  have z1 : z < 1 := lt_of_le_of_ne hz.2 (by intro h; rw [h, r1] at rz; norm_num at rz)
  have zp := cp.trans cz
  have more : ∀ y ∈ Set.Ioo 0 z, 1 < R y := by
    intro y hy
    by_cases yc : y ≤ c
    · exact rise y hy.1 yc
    · rw [← rz]
      exact down' ⟨(not_le.mp yc).le, hy.2.le.trans z1.le⟩ hz hy.2
  have less : ∀ y ∈ Set.Ioo z 1, R y < 1 := by
    intro y hy
    rw [← rz]
    exact down' hz ⟨cz.le.trans hy.1.le, hy.2.le⟩ hy.1
  have fl : StrictAntiOn F (Set.Icc 0 z) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 z)
      (fc.mono (Set.Icc_subset_Icc le_rfl z1.le))
    rw [interior_Icc]
    intro y hy
    have hi : y ∈ Set.Ioo 0 1 := ⟨hy.1, hy.2.trans z1⟩
    rw [df y hi]
    exact mul_neg_of_pos_of_neg (wp y hi) (sub_neg.mpr (more y hy))
  have fr : StrictMonoOn F (Set.Icc z 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc z 1)
      (fc.mono (Set.Icc_subset_Icc zp.le le_rfl))
    rw [interior_Icc]
    intro y hy
    have hi : y ∈ Set.Ioo 0 1 := ⟨zp.trans hy.1, hy.2⟩
    rw [df y hi]
    exact mul_pos (wp y hi) (sub_pos.mpr (less y hy))
  refine ⟨z, ⟨cz, z1⟩, rz, ?_, fl, fr, ?_⟩
  · intro y hy ry
    rcases lt_trichotomy y z with h|h|h
    · exact False.elim ((more y ⟨hy.1, h⟩).ne ry.symm)
    · exact h
    · exact False.elim ((less y ⟨h, hy.2⟩).ne ry)
  · intro y hy hne
    rcases lt_or_gt_of_ne hne with h|h
    · exact fl ⟨hy.1, h.le⟩ ⟨zp.le, le_rfl⟩ h
    · exact fr ⟨le_rfl, z1.le⟩ ⟨h.le, hy.2⟩ h

/-- At the left pole, the Jacobi endpoint derivatives determine T''/T'.
The parameter m stands for the eigenvalue n(n+d-1), with increment 2n+d. -/
theorem left_curvature (d n : ℝ) (hd : 0 < d) (hn : 0 ≤ n) :
    let m := n*(n+d-1)
    let K := 2*n+d
    let J := fun l : ℝ => l*(l-d)/(d*(d+2))
    (J m - J (m+K) + 2*(K/d)*(m/d))/(K/d) =
      4*m/(d*(d+2)) - 2*n/(d+2) := by
  dsimp only
  field_simp
  ring

/-- A finite error bound for the last comparison in (25). Here b is κq,
a is α and err bounds the error in the linear approximation of the derivative. -/
theorem trial_gain (F D : ℝ → ℝ) {u a b err : ℝ} (hu : 1 < u) (ha : 0 < a)
    (hc : ContinuousOn F (Set.Icc 1 u))
    (hf : ∀ x ∈ Set.Ioo 1 u, HasDerivAt F (D x) x)
    (bd : ∀ x ∈ Set.Ioo 1 u, |D x - (b-a*(x-1))| ≤ err) :
    |F u - F 1 - b^2/(2*a) + a/2*(u-1-b/a)^2| ≤ err*(u-1) := by
  let P : ℝ → ℝ := fun x => b*(x-1) - a/2*(x-1)^2
  have hp : ∀ x, HasDerivAt P (b-a*(x-1)) x := by
    intro x
    have h := (hasDerivAt_id' x).sub_const (1 : ℝ)
    convert (h.const_mul b).sub ((h.pow 2).const_mul (a/2)) using 1
    ring
  have cp : ContinuousOn P (Set.Icc 1 u) :=
    (continuous_iff_continuousAt.mpr fun x => (hp x).continuousAt).continuousOn
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope (F-P) (fun x => D x - (b-a*(x-1)))
    hu (hc.sub cp) (fun x h => (hf x h).sub (hp x))
  have h := bd x hx
  rw [he, abs_div, abs_of_pos (sub_pos.mpr hu), div_le_iff₀ (sub_pos.mpr hu)] at h
  convert h using 2
  simp only [Pi.sub_apply, P]
  field_simp
  ring

end SphericalCaps

#print axioms SphericalCaps.flux_factor
#print axioms SphericalCaps.speed
#print axioms SphericalCaps.bracket
#print axioms SphericalCaps.turning
#print axioms SphericalCaps.mean_det
#print axioms SphericalCaps.endpoints
#print axioms SphericalCaps.strip
#print axioms SphericalCaps.disk
#print axioms SphericalCaps.pole
#print axioms SphericalCaps.boundary
#print axioms SphericalCaps.pair
#print axioms SphericalCaps.polar_diagonal
#print axioms SphericalCaps.star_identity
#print axioms SphericalCaps.star_nonneg
#print axioms SphericalCaps.star_zero
#print axioms SphericalCaps.end_pair
#print axioms SphericalCaps.energy_kernel
#print axioms SphericalCaps.attenuate
#print axioms SphericalCaps.higher_kernel
#print axioms SphericalCaps.selection
#print axioms SphericalCaps.left_curvature
#print axioms SphericalCaps.trial_gain
