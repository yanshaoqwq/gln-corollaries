import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
Parts of the proof in WeightedIntervals.md.
The input to the analytic results is a differential system on a real
interval. No theory of Jacobi polynomials is assumed in those results.
The paper supplies that system and the node estimates used in the cover.
-/

noncomputable section
namespace WeightedIntervals
open Set

section Cover

variable {ι : Type*} [Fintype ι]

/-- At a nonexceptional parameter, a positive rule of mean zero
samples a positive value. -/
theorem sample_pos (w f : ι → ℝ) (hw : ∀ i, 0 < w i)
    (mean : ∑ i, w i * f i = 0) (hne : ∃ i, f i ≠ 0) : ∃ i, 0 < f i := by
  by_contra! hn
  have e := (Finset.sum_eq_zero_iff_of_nonpos
    (s := Finset.univ) (f := fun i => w i * f i)
    (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i).le (hn i))).mp mean
  obtain ⟨i, hi⟩ := hne
  exact hi ((mul_eq_zero.mp (e i (Finset.mem_univ i))).resolve_left (hw i).ne')

/-- The covered parameter set is closed, so covering on a dense
subset suffices. The sets E i may already be restricted to the interval. -/
theorem extend_cover (E : ι → Set ℝ) {S D : Set ℝ}
    (closed : ∀ i, IsClosed (E i)) (dense : S ⊆ closure D)
    (sample : ∀ x ∈ D, ∃ i, x ∈ E i) : ∀ x ∈ S, ∃ i, x ∈ E i := by
  have sub : D ⊆ ⋃ i, E i := fun x hx => mem_iUnion.mpr (sample x hx)
  have inc := closure_minimal sub (isClosed_iUnion_of_finite closed)
  exact fun x hx => mem_iUnion.mp (inc (dense hx))

/-- A short interval cannot pass coverage between two moving nodes
on a connected parameter interval. -/
theorem one_branch (E : ι → Set ℝ) {u v : ℝ} (uv : u ≤ v)
    (closed : ∀ i, IsClosed (E i))
    (cover : ∀ s ∈ Icc u v, ∃ i, s ∈ E i)
    (unique : ∀ s ∈ Icc u v, ∀ i j, s ∈ E i → s ∈ E j → i = j) :
    ∃ i, Icc u v ⊆ E i := by
  classical
  have hu : u ∈ Icc u v := ⟨le_rfl, uv⟩
  obtain ⟨i, hi⟩ := cover u hu
  let rest := ⋃ j : {j : ι // j ≠ i}, E j
  have hr : IsClosed rest := isClosed_iUnion_of_finite (fun j => closed j.val)
  have right : ∀ s ∈ Icc u v, s ∉ E i → s ∈ rest := by
    intro s hs hn
    obtain ⟨j, hj⟩ := cover s hs
    have ne : j ≠ i := by rintro rfl; exact hn hj
    exact mem_iUnion.mpr ⟨⟨j, ne⟩, hj⟩
  have either : Icc u v ⊆ E i ∪ rest := by
    intro s hs
    by_cases h : s ∈ E i
    · exact Or.inl h
    · exact Or.inr (right s hs h)
  refine ⟨i, ?_⟩
  intro s hs
  by_contra h
  obtain ⟨z, hz, zi, zr⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc
    (E i) rest (closed i) hr either ⟨u, hu, hi⟩ ⟨s, hs, right s hs h⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp zr
  exact j.property (unique z hz j.val i hj zi)

/-- In mass coordinates, separation of simultaneous nodes provides
the uniqueness hypothesis of the preceding result. -/
theorem interval_cover (x : ι → ℝ → ℝ) {u v a b : ℝ} (uv : u ≤ v)
    (hc : ∀ i, Continuous (x i))
    (gap : ∀ s ∈ Icc u v, ∀ i j, i ≠ j → b-a < |x i s - x j s|)
    (hit : ∀ s ∈ Icc u v, ∃ i, x i s ∈ Icc a b) :
    ∃ i, ∀ s ∈ Icc u v, x i s ∈ Icc a b := by
  let E := fun i => x i ⁻¹' Icc a b
  have closed : ∀ i, IsClosed (E i) := fun i => isClosed_Icc.preimage (hc i)
  have unique : ∀ s ∈ Icc u v, ∀ i j, s ∈ E i → s ∈ E j → i = j := by
    intro s hs i j hi hj
    change x i s ∈ Icc a b at hi
    change x j s ∈ Icc a b at hj
    by_contra ne
    exact (gap s hs i j ne).not_ge (abs_le.mpr
      ⟨by linarith [hi.1, hj.2], by linarith [hi.2, hj.1]⟩)
  obtain ⟨i, sub⟩ := one_branch E uv closed hit unique
  exact ⟨i, fun _ hs => sub hs⟩

end Cover

section Phase

/-- For P' = -a b V and V' = P/W, the phase rate is at most b
if a ≤ b W. Here a = √(λ W₀) and b = √(λ/W₀) in §7. -/
theorem phase_bound {a b W V P : ℝ} (ha : 0 < a) (hw : 0 < W)
    (hv : V ≠ 0) (h : a ≤ b*W) :
    1 / (1 + (-P/(a*V))^2) *
      ((-(-(a*b)*V)*(a*V)-(-P)*(a*(P/W)))/(a*V)^2) ≤ b := by
  have aux : 0 < 1 + (-P/(a*V))^2 := by positivity
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ aux]
  have h₁ : P^2*a ≤ P^2*(b*W) := mul_le_mul_of_nonneg_left h (sq_nonneg P)
  field_simp
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  nlinarith only [h₁]

/-- Integrated estimate used for a terminal gap. -/
theorem phase_distance {a b l r : ℝ} (ha : 0 < a) (lr : l ≤ r)
    (V P W : ℝ → ℝ) (hw : ∀ z ∈ Icc l r, 0 < W z)
    (hv : ∀ z ∈ Icc l r, V z ≠ 0)
    (bound : ∀ z ∈ Icc l r, a ≤ b * W z)
    (dp : ∀ z ∈ Icc l r, HasDerivAt P (-(a*b)*V z) z)
    (dv : ∀ z ∈ Icc l r, HasDerivAt V (P z/W z) z) :
    Real.arctan (-P r/(a*V r)) - Real.arctan (-P l/(a*V l)) ≤ b*(r-l) := by
  let f := fun z => Real.arctan (-P z/(a*V z))
  have df : ∀ z ∈ Icc l r, DifferentiableAt ℝ f z ∧ deriv f z ≤ b := by
    intro z hz
    have dh := ((dp z hz).neg.div ((dv z hz).const_mul a)
      (mul_ne_zero ha.ne' (hv z hz))).arctan
    exact ⟨dh.differentiableAt, dh.deriv.le.trans (phase_bound ha (hw z hz)
      (hv z hz) (bound z hz))⟩
  exact (convex_Icc l r).image_sub_le_mul_sub_of_deriv_le
    (f := f) (fun z hz => (df z hz).1.continuousAt.continuousWithinAt)
    (fun z hz => (df z (interior_subset hz)).1.differentiableWithinAt)
    (fun z hz => (df z (interior_subset hz)).2)
    l ⟨le_rfl, lr⟩ r ⟨lr, le_rfl⟩ lr

end Phase


section Cosine

/-- Comparison via the Wronskian. Take Q to be the comparison cosine
in §6. The derivative data are only needed on the segment. -/
theorem wronskian_comparison (P Q p q a b : ℝ → ℝ)
    {r : ℝ} (hr : 0 ≤ r)
    (init : P 0 = Q 0) (ip : p 0 = 0) (iq : q 0 = 0)
    (hp : ∀ z ∈ Icc 0 r, 0 ≤ P z) (hq : ∀ z ∈ Icc 0 r, 0 < Q z)
    (ab : ∀ z ∈ Icc 0 r, a z ≤ b z)
    (dP : ∀ z ∈ Icc 0 r, HasDerivAt P (p z) z)
    (dQ : ∀ z ∈ Icc 0 r, HasDerivAt Q (q z) z)
    (dp : ∀ z ∈ Icc 0 r, HasDerivAt p (-a z*P z) z)
    (dq : ∀ z ∈ Icc 0 r, HasDerivAt q (-b z*Q z) z) :
    Q r ≤ P r := by
  have hzero : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hr⟩
  have hend : r ∈ Icc 0 r := ⟨hr, le_rfl⟩
  let W := fun z => p z * Q z - P z * q z
  have dW : ∀ z ∈ Icc 0 r,
      HasDerivAt W ((b z - a z) * P z * Q z) z := by
    intro z hz
    convert ((dp z hz).mul (dQ z hz)).sub ((dP z hz).mul (dq z hz)) using 1
    ring
  have inc : MonotoneOn W (Icc 0 r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
      (fun z hz => (dW z hz).continuousAt.continuousWithinAt)
      (fun z hz => (dW z (interior_subset hz)).differentiableAt.differentiableWithinAt)
    intro z hz
    have h := interior_subset hz
    rw [(dW z h).deriv]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (ab z h)) (hp z h)) (hq z h).le
  have w0 : W 0 = 0 := by simp [W, ip, iq]
  have dR : ∀ z ∈ Icc 0 r, HasDerivAt (fun t => P t/Q t) (W z / Q z^2) z :=
    fun z hz => (dP z hz).div (dQ z hz) (hq z hz).ne'
  have ratio : MonotoneOn (fun t => P t/Q t) (Icc 0 r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
      (fun z hz => (dR z hz).continuousAt.continuousWithinAt)
      (fun z hz => (dR z (interior_subset hz)).differentiableAt.differentiableWithinAt)
    intro z hz
    have h := interior_subset hz
    rw [(dR z h).deriv]
    exact div_nonneg (w0.ge.trans (inc hzero h h.1)) (sq_nonneg _)
  have h := ratio hzero hend hr
  dsimp only at h
  rw [init, div_self (hq 0 hzero).ne', le_div_iff₀ (hq r hend), one_mul] at h
  exact h

end Cosine

section Motion

/-- Clearing the denominators of the two node speed difference.
A and B are the constant and linear coefficients of g. -/
theorem log_speed (A B A' B' d x y X Y : ℝ)
    (hx : X = A+B*x) (hy : Y = A+B*y) (px : 0 < X) (py : 0 < Y) :
    (-d*y/Y - (A'+B'*y+B*(1-y^2)/Y)/Y) -
      (-d*x/X - (A'+B'*x+B*(1-x^2)/X)/X) =
    (y-x)/(X*Y) * ((2-d)*A+B*A'-A*B'+(B^2-A^2)*(1/X+1/Y)) := by
  field_simp
  rw [hx, hy]
  ring

/-- The odd rule factor in (19). -/
theorem odd_factor (d q L t : ℝ) :
    let a := 1+q+L*q^2
    let b := 1-(d-1)*q-L*q^2
    (2-d)*a + b*(1+2*L*q) - a*(1-d-2*L*q) + (b^2-a^2)*t =
      (2-(d-2)*q)*(1+2*L*q-(a-b)*t) := by
  dsimp only
  ring

/-- The sum over all logarithmic speeds bounds each distinct pair. -/
theorem two_terms {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (ne : i ≠ j) (v : ι → ℝ) (pos : ∀ k, 0 ≤ v k) :
    v i + v j ≤ ∑ k, v k := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (f := v) (Finset.subset_univ ({i, j} : Finset ι)) (fun k _ _ => pos k)
  simpa [ne] using h

/-- The bracket in (19) stays positive to the right of 1/B. -/
theorem odd_bracket {n B q x y X Y a b : ℝ}
    (hn : 1 ≤ n) (hb : 0 < B) (hq : 0 < q) (big : 1 ≤ B*q)
    (px : 0 < X) (py : 0 < Y)
    (hx : X = a+b*x) (hy : Y = a+b*y)
    (fac : b = (1+n*q)*(1-B*q))
    (pair : (1+x)/X + (1+y)/Y ≤ n/(1+n*q)) :
    0 < 1+2*n*B*q-(a-b)*(1/X+1/Y) := by
  have hn' : 0 < n := by linarith
  have den : 0 < 1+n*q := by positivity
  have hb' : b ≤ 0 := by
    rw [fac]
    exact mul_nonpos_of_nonneg_of_nonpos den.le (sub_nonpos.mpr big)
  have h := mul_le_mul_of_nonneg_left pair (neg_nonneg.mpr hb')
  have eq : -b * (n/(1+n*q)) = n*B*q - n := by
    rw [fac]
    field_simp
    ring
  have eq' : (a-b)*(1/X+1/Y) = 2 + -b*((1+x)/X + (1+y)/Y) := by
    field_simp
    rw [hx, hy]
    ring
  rw [eq] at h
  rw [eq']
  linarith [show 0 < n*B*q by positivity]

/-- With two positive denominators, the unweighted speed difference
has the sign used in the proof of (14). -/
theorem unweighted_difference (x y H s X Y : ℝ)
    (hx : X = H-s*x) (hy : Y = H-s*y) (px : 0 < X) (py : 0 < Y) :
    (1-y^2)/Y - (1-x^2)/X = (y-x)*(s*(1+x*y)-H*(x+y))/(X*Y) := by
  field_simp
  rw [hx, hy]
  ring

/-- The inverse hyperbolic tangent of the first fraction grows faster. -/
theorem angle_slope {k B s X Y : ℝ}
    (kpos : 0 < k) (bk : k < B) (hs : 0 ≤ s) (sk : B*s < k)
    (gx : 1-s^2 < X) (gy : 1-s^2 < Y) :
    1/X+1/Y < (k+B)*(k-B*s^2)/((1-s^2)*(k^2-B^2*s^2)) := by
  have bp := kpos.trans bk
  have sl : s < 1 := by nlinarith
  have p : 0 < 1-s^2 := by nlinarith
  have r : 0 < k^2-B^2*s^2 := by
    have f := mul_pos (sub_pos.mpr sk)
      (show 0 < k+B*s by positivity)
    nlinarith only [f]
  have u : 1/X < 1/(1-s^2) := one_div_lt_one_div_of_lt p gx
  have v : 1/Y < 1/(1-s^2) := one_div_lt_one_div_of_lt p gy
  have main : 1/(1-s^2)+1/(1-s^2) ≤ (k+B)*(k-B*s^2)/((1-s^2)*(k^2-B^2*s^2)) := by
    rw [← add_div, div_le_div_iff₀ p (mul_pos p r)]
    have key := mul_nonneg (mul_nonneg p.le (sub_nonneg.mpr bk.le))
      (show 0 ≤ k+B*s^2 by positivity)
    nlinarith only [key]
  exact (add_lt_add u v).trans_le main

end Motion



section Reductions

/-- In odd degree the two mean derivatives cannot stay parallel
to the fixed area gradient under the factor variations in §3. -/
theorem crossing_rank {a b I J u v : ℝ} (ab : a ≠ b)
    (hI : I ≠ 0) (hJ : J ≠ 0) (uv : u ≠ v) :
    ((1+u*a)*I)*((1+v*b)*J) ≠ ((1+v*a)*I)*((1+u*b)*J) := by
  have h := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ab) (sub_ne_zero.mpr uv))
    (mul_ne_zero hI hJ)
  intro eq
  apply h
  linear_combination eq

/-- The two-root test excludes two bounded positive intervals. -/
theorem no_two_bounded {a b c d : ℝ} (ab : a < b) (cd : c < d)
    (up : 0 ≤ a+c) (down : b+d ≤ 0) : False := by
  linarith

/-- Equal-mass comparison (17) from the reciprocal even rule. -/
theorem transfer {n x y u v : ℝ}
    (pn : 0 < n) (px : 0 ≤ x) (xy : x < y) (uv : v < u) (vy : y < v) :
    n*(v-y)/(1+y) < n*(u-x)/(1+x) := by
  have a : 0 < 1+x := by linarith
  have b : 0 < 1+y := by linarith
  rw [div_lt_div_iff₀ b a]
  have s := mul_lt_mul_of_pos_left (show v-y < u-x by linarith) pn
  exact (mul_lt_mul_of_pos_right s a).trans
    (mul_lt_mul_of_pos_left (by linarith : 1+x < 1+y)
      (mul_pos pn (sub_pos.mpr (xy.trans (vy.trans uv)))))

/-- The tangent exponential estimate and the regular part at the
last zero give (13) after normalizing h by p(R). -/
theorem last_branch {a R t : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ R)
    (ht : 0 ≤ t) :
    (1-(1+R)*t)*(1+(a+1)*R*t)/(1+a*R*t) ≤ 1-t := by
  rw [div_le_iff₀ (by positivity : 0 < 1+a*R*t)]
  have hp : 0 ≤ R*(1+R+a*R)*t^2 := by positivity
  nlinarith only [hp]

/-- The maximum of the left-end quadratic in (22). -/
theorem left_end {R l : ℝ} (hr : 0 ≤ R) (hr' : R < 1) :
    (1-R)*(1-l/(1-R^2))*(1-R+l)/(1-R^2) ≤
      (1-R)*(2+R)^2/(4*(1+R)^2) := by
  have p := sub_pos.mpr hr'
  have pp : 0 < 1-R^2 := by nlinarith
  have e : (1-R)*(2+R)^2/(4*(1+R)^2) -
      (1-R)*(1-l/(1-R^2))*(1-R+l)/(1-R^2) =
      (2*l-R*(1-R))^2/(4*(1-R)*(1+R)^2) := by
    field_simp
    ring
  apply sub_nonneg.mp
  rw [e]
  positivity

/-- A lower bound for the mean-to-edge ratio from the first three
Gaussian degrees and log concavity. -/
theorem gamma_lower {g c : ℝ} (hg : 0 ≤ g)
    (small : c ≤ 1/3) (bound : 1 ≤ g+g^2*c) :
    79/100 < g := by
  by_contra! h
  have e := mul_le_mul_of_nonneg_left small (sq_nonneg g)
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 79/100+g by linarith)]

/-- The bound on the Rayleigh test quotient in (11), n ≥ 3. -/
theorem rayleigh {g beta : ℝ} (gl : 79/100 ≤ g) (gu : g ≤ 1)
    (h : 1 ≤ beta) :
    3*(1-beta*g/2+(beta-1)*g^2/3) ≤ 1815/1000 := by
  have pg : 0 < g := by linarith
  have aux : 0 ≤ (beta-1)*g*(3-2*g) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h) pg.le) (by linarith)
  nlinarith only [gl, aux]

/-- The case n ≥ 3 of the reduction (23), with π > 3.14. -/
theorem spacing_large {n B A : ℝ} (hn : 3 ≤ n) (hb : 0 < B) (ha : A ≤ 1815/1000) :
    (n+1)*B/(n*(B+1))*A < (314/100)^2/4 := by
  have np : 0 < n := by linarith
  have np' : 0 < n+1 := by linarith
  have c : (n+1)*B/(n*(B+1)) ≤ 4/3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg (show 0 ≤ n-3 by linarith) hb.le]
  calc
    _ ≤ (n+1)*B/(n*(B+1))*(1815/1000) :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    _ ≤ 4/3*(1815/1000) := mul_le_mul_of_nonneg_right c (by norm_num)
    _ < _ := by norm_num

/-- If the rightward motion of an interior branch covers a missing
range of the even rule, its cost plus the two caps exceeds the
two-cap profile at the left parameter. All data are mass coordinates. -/
theorem cap_fill {L R₀ R₁ R₂ I₀ I₁ I₂ a b D : ℝ}
    (early : R₁-R₀ ≤ I₁-I₀) (late : R₂-R₁ < I₂-I₁)
    (al : a ≤ I₀) (br : I₂ ≤ b) :
    L+(D-R₀) < L+(D-R₂)+(b-a) := by
  linarith

end Reductions

end WeightedIntervals


#print axioms WeightedIntervals.sample_pos
#print axioms WeightedIntervals.extend_cover
#print axioms WeightedIntervals.one_branch
#print axioms WeightedIntervals.interval_cover
#print axioms WeightedIntervals.phase_bound
#print axioms WeightedIntervals.phase_distance
#print axioms WeightedIntervals.wronskian_comparison
#print axioms WeightedIntervals.log_speed
#print axioms WeightedIntervals.odd_factor
#print axioms WeightedIntervals.two_terms
#print axioms WeightedIntervals.odd_bracket
#print axioms WeightedIntervals.unweighted_difference
#print axioms WeightedIntervals.angle_slope
#print axioms WeightedIntervals.crossing_rank
#print axioms WeightedIntervals.no_two_bounded
#print axioms WeightedIntervals.transfer
#print axioms WeightedIntervals.last_branch
#print axioms WeightedIntervals.left_end
#print axioms WeightedIntervals.gamma_lower
#print axioms WeightedIntervals.rayleigh
#print axioms WeightedIntervals.spacing_large
#print axioms WeightedIntervals.cap_fill
