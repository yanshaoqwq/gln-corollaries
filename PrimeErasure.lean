import Init

/-!
# Finite arguments for critical erasures

All scalar inequalities work in an arbitrary linearly ordered commutative ring.
A row value has two real coordinates. Lists give finite sums, so repeated
sample points and empty pieces require no special conventions. The general
bounds avoid division and extraction of roots.

The row estimate uses units in which the coset line has squared modulus one.
Thus row weights are M times the original weights, and z = D/M, j = J/M.
-/

set_option autoImplicit false

namespace PrimeErasure

open Std Lean.Grind Lean.Grind.OrderedRing

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {ι : Type}

/-- The two inequalities making up an absolute error bound. -/
def Within (x y r : R) : Prop := x - y ≤ r ∧ y - x ≤ r

theorem Within.add {a b c d r s : R} (h : Within a b r) (k : Within c d s) :
    Within (a+c) (b+d) (r+s) := by
  unfold Within at *
  grind only

theorem Within.scale {a b r w : R} (h : Within a b r) (hw : 0 ≤ w) :
    Within (w*a) (w*b) (w*r) := by
  have h₁ := mul_le_mul_of_nonneg_left h.1 hw
  have h₂ := mul_le_mul_of_nonneg_left h.2 hw
  unfold Within
  grind only

omit [LT R] [LawfulOrderLT R] [OrderedRing R] in
theorem Within.weaken {a b r t : R} (h : Within a b r) (hr : r ≤ t) :
    Within a b t := ⟨Std.le_trans h.1 hr, Std.le_trans h.2 hr⟩

theorem boundOfSquare {a r : R} (hr : 0 ≤ r) (h : a^2 ≤ r^2) : a ≤ r := by
  by_cases ha : a ≤ r
  · exact ha
  have h₁ : 0 < a - r := by grind only
  have h₂ : 0 < a + r := by grind only
  have := mul_pos h₁ h₂
  grind only

def total (L : List ι) (f : ι → R) : R :=
  L.foldr (fun i t => f i + t) 0

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_nil (f : ι → R) : total [] f = 0 := rfl

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_cons (i : ι) (L : List ι) (f : ι → R) :
    total (i :: L) f = f i + total L f := rfl

omit [LawfulOrderLT R] in
theorem total_mono (L : List ι) {f g : ι → R} (h : ∀ i, f i ≤ g i) :
    total L f ≤ total L g := by
  induction L with
  | nil => exact Std.le_refl _
  | cons i L ih => exact OrderedAdd.add_le_add (h i) ih

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_congr (L : List ι) {f g : ι → R} (h : ∀ i, f i = g i) :
    total L f = total L g := by rw [funext h]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_zero (L : List ι) : total L (fun _ => (0 : R)) = 0 := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [total_cons, ih]; grind only

omit [LawfulOrderLT R] in
theorem total_nonneg (L : List ι) {f : ι → R} (h : ∀ i, 0 ≤ f i) :
    0 ≤ total L f := by
  rw [← total_zero (R := R) L]
  exact total_mono L h

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_add (L : List ι) (f g : ι → R) :
    total L (fun i => f i + g i) = total L f + total L g := by
  induction L with
  | nil => simp only [total_nil]; grind only
  | cons i L ih => simp only [total_cons, ih]; grind only

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_mul (L : List ι) (r : R) (f : ι → R) :
    total L (fun i => r * f i) = r * total L f := by
  induction L with
  | nil => simp only [total_nil]; grind only
  | cons i L ih => simp only [total_cons, ih]; grind only

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_mul_right (L : List ι) (f : ι → R) (r : R) :
    total L (fun i => f i * r) = total L f * r := by
  induction L with
  | nil => simp only [total_nil]; grind only
  | cons i L ih => simp only [total_cons, ih]; grind only

theorem total_within (L : List ι) {f g r : ι → R} (h : ∀ i, Within (f i) (g i) (r i)) :
    Within (total L f) (total L g) (total L r) := by
  induction L with
  | nil => simp only [total_nil, Within]; grind only
  | cons i L ih => exact (h i).add ih

/-! ## Squared norms in the plane -/

abbrev Plane (R : Type) := R × R

def sq (x : Plane R) : R := x.1^2 + x.2^2

def plus (x y : Plane R) : Plane R := (x.1 + y.1, x.2 + y.2)

def dot (x y : Plane R) : R := x.1 * y.1 + x.2 * y.2

theorem sq_nonnegative (x : Plane R) : 0 ≤ sq x := by
  have h := sq_nonneg (a := x.1)
  have k := sq_nonneg (a := x.2)
  unfold sq
  grind only

theorem dot_square (x y : Plane R) : (dot x y)^2 ≤ sq x * sq y := by
  have := sq_nonneg (a := x.1 * y.2 - x.2 * y.1)
  unfold dot sq
  grind only

/-- Pointwise interference estimate. The orthogonal term has amplitude at most r. -/
theorem row_interference {x y : Plane R} {s r : R}
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hx : sq x = 1-s) (hy : sq y ≤ r^2) :
    Within (sq (plus x y)) 1 (s + 2*r + r^2) := by
  have hn := sq_nonnegative y
  have hxy := dot_square x y
  have hm := mul_le_mul_of_nonneg_right (show sq x ≤ 1 by grind only) hn
  have hd : (dot x y)^2 ≤ r^2 := by grind only
  have hp := boundOfSquare hr hd
  have hq := boundOfSquare (a := -dot x y) hr (by grind only)
  have he : sq (plus x y) = sq x + 2*dot x y + sq y := by
    simp only [sq, plus, dot]
    grind only
  unfold Within
  grind only

theorem small_row {x y : Plane R} {s δ : R}
    (hs : 0 ≤ s) (hsδ : s ≤ δ) (hδ : δ ≤ 1)
    (hx : sq x = 1-s) (hy : sq y ≤ δ*s) :
    Within (sq (plus x y)) 1 (4*δ) := by
  have hd : 0 ≤ δ := by grind only
  have h₁ := mul_le_mul_of_nonneg_left hsδ hd
  have h₂ := mul_le_mul_of_nonneg_left hδ hd
  exact (row_interference hs hd hx (by grind only : sq y ≤ δ^2)).weaken (by grind only)

/-! ## Weighted rows and the two exact partitions -/

def keep (C E : ι → Bool) (i : ι) : Bool := C i && !E i
def extra (C E : ι → Bool) (i : ι) : Bool := !C i && E i
def outside (C E : ι → Bool) (i : ι) : Bool := !C i && !E i

def mass (L : List ι) (w : ι → R) (C : ι → Bool) : R :=
  total L (fun i => if C i then w i else 0)

def energy (L : List ι) (w : ι → R) (C : ι → Bool) (x : ι → Plane R) : R :=
  total L (fun i => if C i then w i * sq (x i) else 0)

def full (L : List ι) (w : ι → R) (y : ι → Plane R) : R :=
  total L (fun i => w i * sq (y i))

def surviving (L : List ι) (w : ι → R) (E : ι → Bool) (x y : ι → Plane R) : R :=
  energy L w (fun i => !E i) (fun i => plus (x i) (y i))

omit [LawfulOrderLT R] in
theorem mass_nonneg (L : List ι) {w : ι → R} (hw : ∀ i, 0 ≤ w i) (C : ι → Bool) :
    0 ≤ mass L w C := by
  apply total_nonneg
  intro i
  cases C i <;> simp [hw, Std.le_refl]

theorem energy_nonneg (L : List ι) {w : ι → R} (hw : ∀ i, 0 ≤ w i)
    (C : ι → Bool) (x : ι → Plane R) : 0 ≤ energy L w C x := by
  apply total_nonneg
  intro i
  have hp := mul_nonneg (hw i) (sq_nonnegative (x i))
  cases C i <;> simp [hp, Std.le_refl]

theorem energy_le (L : List ι) {w : ι → R} (hw : ∀ i, 0 ≤ w i)
    (C : ι → Bool) {y : ι → Plane R} {r : R} (h : ∀ i, C i = true → sq (y i) ≤ r) :
    energy L w C y ≤ mass L w C * r := by
  unfold energy mass
  rw [← total_mul_right]
  apply total_mono
  intro i
  cases hc : C i with
  | false => simp only [Bool.false_eq_true, ite_false]; grind only
  | true => simpa [hc] using mul_le_mul_of_nonneg_left (h i hc) (hw i)

theorem energy_within_mass (L : List ι) {w : ι → R} (hw : ∀ i, 0 ≤ w i)
    (C : ι → Bool) {x : ι → Plane R} {r : R} (h : ∀ i, C i = true → Within (sq (x i)) 1 r) :
    Within (energy L w C x) (mass L w C) (mass L w C * r) := by
  unfold energy mass
  rw [← total_mul_right]
  apply total_within
  intro i
  cases hc : C i with
  | false => simp only [Bool.false_eq_true, ite_false, Within]; grind only
  | true =>
    have hp := (h i hc).scale (hw i)
    simp only [hc, ite_true, Within] at *
    grind only

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem mass_split (L : List ι) (w : ι → R) (C E : ι → Bool) :
    mass L w E + mass L w (keep C E) = mass L w C + mass L w (extra C E) := by
  unfold mass
  rw [← total_add, ← total_add]
  apply total_congr
  intro i
  cases hc : C i <;> cases he : E i <;> simp [keep, extra, hc, he] <;> grind only

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem full_split (L : List ι) (w : ι → R) (C E : ι → Bool) (y : ι → Plane R) :
    full L w y = energy L w (outside C E) y + (energy L w C y + energy L w (extra C E) y) := by
  unfold full energy
  rw [← total_add, ← total_add]
  apply total_congr
  intro i
  cases hc : C i <;> cases he : E i <;> simp [outside, extra, hc, he] <;> grind only

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem surviving_split (L : List ι) (w : ι → R) (C E : ι → Bool) (x y : ι → Plane R)
    (hz : ∀ i, C i = false → x i = (0,0)) :
    surviving L w E x y = energy L w (outside C E) y +
      energy L w (keep C E) (fun i => plus (x i) (y i)) := by
  unfold surviving energy
  rw [← total_add]
  apply total_congr
  intro i
  cases hc : C i with
  | false =>
    have hp : plus (x i) (y i) = y i := by
      rw [hz i hc]
      apply Prod.ext <;> simp only [plus] <;> grind only
    cases he : E i <;> simp [keep, outside, hc, he, hp] <;> grind only
  | true => cases he : E i <;> simp [keep, outside, hc, he] <;> grind only

/-- Combine the outside subtraction and the pointwise bound on the retained part. -/
theorem sum_error (L : List ι) {w : ι → R} (hw : ∀ i, 0 ≤ w i) (C E : ι → Bool)
    (x y : ι → Plane R) {s f g k : R}
    (hz : ∀ i, C i = false → x i = (0,0))
    (hf : Within (full L w y) s f)
    (hg : energy L w C y + energy L w (extra C E) y ≤ g)
    (hk : ∀ i, C i = true → Within (sq (plus (x i) (y i))) 1 k) :
    Within (surviving L w E x y) (s + mass L w (keep C E))
      (f + g + mass L w (keep C E) * k) := by
  have hc := energy_nonneg L hw C y
  have he := energy_nonneg L hw (extra C E) y
  have hpart := full_split L w C E y
  have hoff : Within (energy L w (outside C E) y) s (f+g) := by
    unfold Within at *
    grind only
  rw [surviving_split L w C E x y hz]
  apply hoff.add
  apply energy_within_mass L hw
  intro i hi
  exact hk i (Bool.and_eq_true_iff.mp hi).1

/-- A finite relative bound using only the energy of the orthogonal remainder
on the full list and on the removed union, and a row bound on C. -/
theorem relative_four (L : List ι) {w : ι → R} (hw : ∀ i, 0 ≤ w i) (C E : ι → Bool)
    (x y : ι → Plane R) {s δ : R}
    (hs : 0 ≤ s) (hsδ : s ≤ δ) (hδ : δ ≤ 1)
    (hz : ∀ i, C i = false → x i = (0,0))
    (hx : ∀ i, C i = true → sq (x i) = 1-s)
    (hy : ∀ i, C i = true → sq (y i) ≤ δ*s)
    (hf : Within (full L w y) s (δ*s))
    (hg : energy L w C y + energy L w (extra C E) y ≤ δ*s) :
    Within (surviving L w E x y) (s + mass L w (keep C E))
      (4*δ*(s + mass L w (keep C E))) := by
  have h := sum_error L hw C E x y hz hf hg
    (fun i hi => small_row hs hsδ hδ (hx i hi) (hy i hi))
  have := mul_nonneg (show 0 ≤ δ by grind only) hs
  exact h.weaken (by grind only)

/-! ## Deriving the loss on the union from the budget -/

/-- In units of the coset mass, m is the erased weight, t the surviving
coset weight, c the full coset weight and b the weight erased outside it. -/
theorem budget_bounds {z j s e σ t c m b d : R}
    (hs : 0 ≤ s) (he : 0 ≤ e) (hσ : 0 ≤ σ) (ht : 0 ≤ t) (hb : 0 ≤ b)
    (hj : 1-s ≤ j) (hz : j ≤ z) (hc : Within c 1 e)
    (hm : m+t = c+b) (hbudget : z*m ≤ 1+σ)
    (hd : d = e+σ+(s+t)) (hsmall : 10*d ≤ 1) :
    z ≤ 1+2*d ∧ z-j ≤ 3*d ∧ z*b ≤ d := by
  unfold Within at hc
  have hzn : 0 ≤ z := by grind only
  have hdn : 0 ≤ d := by grind only
  have hpos : 0 < 1-e-t := by grind only
  have h₁ := mul_le_mul_of_nonneg_left (show 1-e-t ≤ m-b by grind only) hzn
  have h₂ := mul_nonneg hzn hb
  have h₃ := mul_le_mul_of_nonneg_right (show 1-s ≤ z by grind only)
    (show 0 ≤ 1-e-t by grind only)
  have h₄ := mul_nonneg hs (show 0 ≤ e+t by grind only)
  have h₅ : z*b ≤ d := by grind only
  have h₆ : z ≤ 1+2*d := by
    by_cases hu : z ≤ 1+2*d
    · exact hu
    have h₇ := mul_pos (show 0 < z-(1+2*d) by grind only) hpos
    have h₈ := mul_nonneg hdn (show 0 ≤ 1-2*(e+t) by grind only)
    grind only
  exact ⟨h₆, by grind only, h₅⟩

theorem coset_row {x y : Plane R} {s z j d : R}
    (hs : 0 ≤ s) (hsd : s ≤ d) (hd : 10*d ≤ 1) (hv : z-j ≤ 3*d)
    (hx : sq x = 1-s) (hy : sq y ≤ (z-j)*s) :
    Within (sq (plus x y)) 1 (6*d) := by
  have hn : 0 ≤ d := by grind only
  have h₁ := mul_le_mul_of_nonneg_right hv hs
  have h₂ := mul_le_mul_of_nonneg_left hsd hn
  have h₃ := mul_nonneg hn hn
  have h₄ := mul_le_mul_of_nonneg_left hd hn
  have h := row_interference (r := 2*d) hs (by grind only) hx
    (show sq y ≤ (2*d)^2 by grind only)
  exact h.weaken (by grind only)

/-- Both parts of the discarded remainder, bounded separately. -/
theorem union_loss (L : List ι) {w : ι → R} (hw : ∀ i, 0 ≤ w i)
    (C E : ι → Bool) (y : ι → Plane R) {s z j d : R}
    (hs : 0 ≤ s) (hd : 0 ≤ d) (hsmall : 10*d ≤ 1)
    (hj : 9 ≤ 10*j) (hz : j ≤ z)
    (hc : mass L w C ≤ 1+d)
    (hv : z-j ≤ 3*d) (hb : z * mass L w (extra C E) ≤ d)
    (hy : ∀ i, C i = true → sq (y i) ≤ (z-j)*s)
    (ha : ∀ i, C i = false → sq (y i) ≤ (z+1-j)*s) :
    energy L w C y + energy L w (extra C E) y ≤ 6*d*s := by
  have hm := mass_nonneg L hw C
  have hn := mass_nonneg L hw (extra C E)
  have hf : energy L w C y ≤ 4*d*s := by
    have h₁ := energy_le L hw C hy
    have h₂ := mul_le_mul_of_nonneg_left hv hm
    have h₃ := mul_le_mul_of_nonneg_right (show 3 * mass L w C ≤ 4 by grind only) hd
    have h₄ := mul_le_mul_of_nonneg_right
      (show mass L w C * (z-j) ≤ 4*d by grind only) hs
    grind only
  have hg : energy L w (extra C E) y ≤ 2*d*s := by
    have h₁ := energy_le L hw (extra C E) (y := y) (r := (z+1-j)*s) (by
      intro i hi
      exact ha i (by simpa using (Bool.and_eq_true_iff.mp hi).1))
    have h₂ := mul_le_mul_of_nonneg_left (show z+1-j ≤ 2*z by grind only) hn
    have h₃ := mul_le_mul_of_nonneg_right
      (show mass L w (extra C E) * (z+1-j) ≤ 2*d by grind only) hs
    grind only
  grind only

/-- The relative estimate (13) on a finite list. The assumptions on y are
pointwise row bounds, with a smaller bound on C from cancellation.
The only frame tests needed here are the full coset line and y itself. -/
theorem relative_seven (L : List ι) {w : ι → R} (hw : ∀ i, 0 ≤ w i)
    (C E : ι → Bool) (x y : ι → Plane R) {s z j e σ : R}
    (hs : 0 ≤ s) (he : 0 ≤ e) (hσ : 0 ≤ σ)
    (hj : 9 ≤ 10*j) (hproj : 1-s ≤ j) (hz : j ≤ z)
    (hzero : ∀ i, C i = false → x i = (0,0))
    (hx : ∀ i, C i = true → sq (x i) = 1-s)
    (hy : ∀ i, C i = true → sq (y i) ≤ (z-j)*s)
    (ha : ∀ i, C i = false → sq (y i) ≤ (z+1-j)*s)
    (hc : Within (mass L w C) 1 e)
    (hf : Within (full L w y) s (e*s))
    (hbudget : z * mass L w E ≤ 1+σ)
    (hsmall : 10*(e+σ+(s + mass L w (keep C E))) ≤ 1) :
    let q := s + mass L w (keep C E)
    Within (surviving L w E x y) q (7*(e+σ+q)*q) := by
  let t := mass L w (keep C E)
  let d := e+σ+(s+t)
  have ht : 0 ≤ t := mass_nonneg L hw _
  have hds : s ≤ d := by unfold d; grind only
  have hde : e ≤ d := by unfold d; grind only
  have hd : 0 ≤ d := by grind only
  have hsplit := mass_split L w C E
  obtain ⟨_, hv, hb⟩ := budget_bounds hs he hσ ht (mass_nonneg L hw (extra C E))
    hproj hz hc hsplit hbudget (show d = e+σ+(s+t) from rfl) hsmall
  have hm : mass L w C ≤ 1+d := by have := hc.1; grind only
  have hg := union_loss L hw C E y hs hd hsmall hj hz hm hv hb hy ha
  have hr := sum_error L hw C E x y hzero hf hg
    (fun i hi => coset_row hs hds hsmall hv (hx i hi) (hy i hi))
  have h₁ := mul_le_mul_of_nonneg_right hde hs
  have h₂ := mul_nonneg hd ht
  change Within _ (s+t) (7*d*(s+t))
  apply hr.weaken
  change e*s + 6*d*s + t*(6*d) ≤ 7*d*(s+t)
  grind only

/-! ## From a masked sample to the fourth moment

Use weights D p and values |A|²/D in this section. The inequality on the
erased rows follows by summing (v-1)² ≥ 0 and includes the empty mask.
-/

def defect (L : List ι) (P : ι → R) : R := total L (fun i => P i * (1-P i))

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem defect_identity (L : List ι) (P : ι → R) :
    total L (fun i => (P i)^2) + defect L P = total L P := by
  unfold defect
  rw [← total_add]
  apply total_congr
  intro i
  grind only

def residual (L : List ι) (w v : ι → R) (E : ι → Bool) : R :=
  total L (fun i => if E i then 0 else w i * v i)

theorem erased_square (L : List ι) {w : ι → R} (hw : ∀ i, 0 ≤ w i)
    (v : ι → R) (E : ι → Bool) :
    2 * total L (fun i => w i * v i) ≤
      mass L w E + total L (fun i => w i * (v i)^2) + 2 * residual L w v E := by
  unfold mass residual
  rw [← total_mul, ← total_mul, ← total_add, ← total_add]
  apply total_mono
  intro i
  cases E i with
  | true =>
    have := mul_nonneg (hw i) (sq_nonneg (a := v i - 1))
    simp only [ite_true]
    grind only
  | false =>
    have := mul_nonneg (hw i) (sq_nonneg (a := v i))
    simp only [Bool.false_eq_true, ite_false]
    grind only

variable {G : Type}

/-- Moment transfer with the counting normalization left undivided. -/
theorem moment_deficit (A : List G) (P : G → R) (hp : 0 ≤ total A P)
    (L : List ι) {w : ι → R} (hw : ∀ i, 0 ≤ w i) (v : ι → R) (E : ι → Bool)
    {e σ : R} (h₂ : Within (total L (fun i => w i * v i)) 1 e)
    (h₄ : Within (total A P * total L (fun i => w i * (v i)^2))
      (total A (fun x => (P x)^2)) (e * total A P))
    (hm : mass L w E ≤ 1+σ) :
    defect A P ≤ (3*e+σ+2*residual L w v E) * total A P := by
  have h := erased_square L hw v E
  have hlow := h₂.2
  have hup := h₄.1
  have hfirst : 1 - 2*e - σ - 2*residual L w v E ≤ total L (fun i => w i * (v i)^2) := by
    grind only
  have hmul := mul_le_mul_of_nonneg_left hfirst hp
  have hdef := defect_identity A P
  grind only

/-! ## Finite group and counting measure -/

/-- Group laws and an enumeration without repetition. -/
structure FiniteGroup (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  assoc (a b c : G) : mul (mul a b) c = mul a (mul b c)
  one_mul (x : G) : mul one x = x
  mul_one (x : G) : mul x one = x
  inv_mul (x : G) : mul (inv x) x = one
  mul_inv (x : G) : mul x (inv x) = one
  elems : List G
  nodup : elems.Nodup
  covers (x : G) : x ∈ elems

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_perm {L L' : List ι} (h : L.Perm L') (f : ι → R) :
    total L f = total L' f := by
  induction h with
  | nil => rfl
  | cons i _ ih => rw [total_cons, total_cons, ih]
  | swap i j L => simp only [total_cons]; grind only
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_map (L : List G) (f : G → ι) (p : ι → R) :
    total L (fun x => p (f x)) = total (L.map f) p := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [List.map_cons, total_cons, total_cons, ih]

theorem map_nodup {L : List G} (hl : L.Nodup) {f : G → G} (hf : Function.Injective f) :
    (L.map f).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a L ih =>
    have h := List.nodup_cons.mp hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hin
    obtain ⟨b, hb, heq⟩ := List.mem_map.mp hin
    exact h.1 (hf heq ▸ hb)

namespace FiniteGroup

variable (F : FiniteGroup G)

theorem undo (h x : G) : F.mul (F.inv h) (F.mul h x) = x := by
  rw [← F.assoc, F.inv_mul, F.one_mul]

theorem redo (h x : G) : F.mul h (F.mul (F.inv h) x) = x := by
  rw [← F.assoc, F.mul_inv, F.one_mul]

theorem translate_perm (h : G) : (F.elems.map (F.mul h)).Perm F.elems := by
  have hinj : Function.Injective (F.mul h) := by
    intro a b heq
    have h₁ := congrArg (F.mul (F.inv h)) heq
    simpa only [F.undo] using h₁
  apply (List.perm_ext_iff_of_nodup (map_nodup F.nodup hinj) F.nodup).mpr
  intro a
  exact ⟨fun _ => F.covers a, fun _ =>
    List.mem_map.mpr ⟨F.mul (F.inv h) a, F.covers _, F.redo h a⟩⟩

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem translate_sum (h : G) (f : G → R) :
    total F.elems (fun x => f (F.mul h x)) = total F.elems f := by
  rw [total_map F.elems (F.mul h) f]
  exact total_perm (F.translate_perm h) f

def conjugate (a x : G) : G := F.mul (F.mul a x) (F.inv a)

theorem conjugate_mul (a x y : G) :
    F.conjugate a (F.mul x y) = F.mul (F.conjugate a x) (F.conjugate a y) := by
  unfold conjugate
  simp only [F.assoc, F.undo]

/-- Exactly the difference set U U⁻¹. -/
def diff (U : G → Prop) (h : G) : Prop := ∃ x, U x ∧ U (F.mul h x)

structure IsNormal (H : G → Prop) : Prop where
  identity : H F.one
  inverse : ∀ h, H h → H (F.inv h)
  product : ∀ h k, H h → H k → H (F.mul h k)
  normal : ∀ a h, H h → H (F.conjugate a h)

theorem diff_normal {U : G → Prop}
    (hclass : ∀ a x, U x → U (F.conjugate a x))
    (hi : F.diff U F.one)
    (hprod : ∀ h k, F.diff U h → F.diff U k → F.diff U (F.mul h k)) :
    F.IsNormal (F.diff U) := by
  refine ⟨hi, ?_, hprod, ?_⟩
  · rintro h ⟨x,hx,hy⟩
    exact ⟨F.mul h x, hy, by rw [F.undo]; exact hx⟩
  · rintro a h ⟨x,hx,hy⟩
    exact ⟨F.conjugate a x, hclass a _ hx, by rw [← F.conjugate_mul]; exact hclass a _ hy⟩

end FiniteGroup

/-! ## High-level set and overlap

For P = |A|²/D the sum of P on all group elements equals |G|/D.
The ratio of defect to this sum is the normalized fourth-moment deficit.
-/

def Near (P : G → R) (x : G) : Prop := 1000 * (1 - P x) < 1

section Counting

variable [DecidableLT R]

def mark (P : G → R) (x : G) : R :=
  if 1000 * (1 - P x) < 1 then 1 else 0

theorem many_near (A : List G) (P : G → R) (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, P x ≤ 1) :
    total A P ≤ total A (mark P) + 1000 * defect A P := by
  unfold defect
  rw [← total_mul, ← total_add]
  apply total_mono
  intro x
  have h := hp x
  have k := hq x
  unfold mark
  split
  · have := mul_nonneg h (show 0 ≤ 1-P x by grind only)
    grind only
  · rename_i hnot
    have := mul_le_mul_of_nonneg_left (show 1 ≤ 1000*(1-P x) by grind only) h
    grind only

theorem mark_pair {P : G → R} {x y : G} (hp : 0 ≤ P y)
    (hbig : Near P x → 20*(1-P y) ≤ 1)
    (hdis : Near P x → ¬ Near P y) :
    19 * (mark P x + mark P y) ≤ 20 * P y := by
  unfold Near at *
  unfold mark
  split <;> split <;> grind only

/-- A translate of the high-level set lying in {P ≥ 19/20} must intersect it.
Invariance of the counting sum is proved from the enumeration and the group laws. -/
theorem near_overlap (F : FiniteGroup G) (P : G → R)
    (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, P x ≤ 1) (hm : 0 < total F.elems P)
    (hu : 1000000 * defect F.elems P ≤ total F.elems P)
    (h : G) (hbig : ∀ x, Near P x → 20*(1-P (F.mul h x)) ≤ 1) :
    F.diff (Near P) h := by
  apply Classical.byContradiction
  intro hno
  have hdis (x : G) (hx : Near P x) (hy : Near P (F.mul h x)) : False :=
    hno ⟨x, hx, hy⟩
  have hpair : 19 * (total F.elems (mark P) + total F.elems (fun x => mark P (F.mul h x))) ≤
      20 * total F.elems (fun x => P (F.mul h x)) := by
    rw [← total_add, ← total_mul, ← total_mul]
    exact total_mono _ fun x => mark_pair (hp _) (hbig x) (hdis x)
  rw [F.translate_sum h (mark P), F.translate_sum h P] at hpair
  have hmany := many_near F.elems P hp hq
  grind only

end Counting

/-! ## Squared distances

One may take V x to be the real and imaginary entries of the orthogonal
projector onto the unit vector at x. The squared distance to the fixed
projector b is then 2(1-P x). Only right translation invariance is used.
-/

def distSq (L : List ι) (a b : ι → R) : R :=
  total L (fun i => (a i - b i)^2)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem distSymm (L : List ι) (a b : ι → R) : distSq L a b = distSq L b a := by
  apply total_congr
  intro i
  grind only

theorem distTriangle (L : List ι) (a b c : ι → R) :
    distSq L a c ≤ 2 * (distSq L a b + distSq L b c) := by
  unfold distSq
  rw [← total_add, ← total_mul]
  apply total_mono
  intro i
  have := sq_nonneg (a := a i - 2*b i + c i)
  grind only

/-- Coordinate data realizing the level function by a squared distance. -/
structure Orbit (F : FiniteGroup G) (P : G → R) (L : List ι) where
  V : G → ι → R
  b : ι → R
  target : ∀ x, distSq L (V x) b = 2*(1-P x)
  right : ∀ x y t, distSq L (V (F.mul x t)) (V (F.mul y t)) = distSq L (V x) (V y)

namespace Orbit

variable {F : FiniteGroup G} {P : G → R} {L : List ι}

theorem step (O : Orbit F P L) {h : G} (hh : F.diff (Near P) h) (y : G) :
    1000*(1-P (F.mul h y)) ≤ 8 + 2000*(1-P y) := by
  obtain ⟨x, hx, hhx⟩ := hh
  have hxy := O.right (F.mul h x) x (F.mul (F.inv x) y)
  rw [F.assoc, F.redo] at hxy
  have h₁ := distTriangle L (O.V (F.mul h x)) O.b (O.V x)
  rw [distSymm L O.b, O.target, O.target] at h₁
  have h₂ := distTriangle L (O.V (F.mul h y)) (O.V y) O.b
  rw [hxy, O.target, O.target] at h₂
  unfold Near at hx hhx
  grind only

theorem two_steps (O : Orbit F P L) {h k : G} (hh : F.diff (Near P) h)
    (hk : F.diff (Near P) k) (y : G) (hy : Near P y) :
    20*(1-P (F.mul (F.mul h k) y)) ≤ 1 := by
  have hk' := O.step hk y
  have hh' := O.step hh (F.mul k y)
  rw [F.assoc]
  unfold Near at hy
  grind only

end Orbit

/-! ## Extraction of the subgroup and central coset -/

def InCoset (F : FiniteGroup G) (H : G → Prop) (g x : G) : Prop :=
  H (F.mul x (F.inv g))

/-- The displayed coset is Hg. The commutator condition expresses centrality
in G/H. The extra character condition of the paper is a later step. -/
structure Extracted (F : FiniteGroup G) (P : G → R) (H : G → Prop) (g : G) : Prop where
  subgroup : F.IsNormal H
  representative : Near P g
  central : ∀ a, H (F.mul (F.conjugate a g) (F.inv g))
  covers : ∀ x, Near P x → InCoset F H g x
  large : ∀ x, InCoset F H g x → 20*(1-P x) ≤ 1

theorem extract_coset (F : FiniteGroup G) (P : G → R) [DecidableLT R]
    {L : List ι} (O : Orbit F P L)
    (hclass : ∀ a x, P (F.conjugate a x) = P x)
    (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, P x ≤ 1) (hm : 0 < total F.elems P)
    (hu : 1000000 * defect F.elems P ≤ total F.elems P) :
    ∃ g, Extracted F P (F.diff (Near P)) g := by
  have classNear (a x : G) (h : Near P x) : Near P (F.conjugate a x) := by
    unfold Near
    rw [hclass]
    exact h
  have hi : F.diff (Near P) F.one := by
    apply near_overlap F P hp hq hm hu
    intro x hx
    rw [F.one_mul]
    unfold Near at hx
    grind only
  have hprod (h k : G) (hh : F.diff (Near P) h) (hk : F.diff (Near P) k) :
      F.diff (Near P) (F.mul h k) :=
    near_overlap F P hp hq hm hu _ (O.two_steps hh hk)
  have hn := F.diff_normal classNear hi hprod
  obtain ⟨g,hg,_⟩ := hi
  have hcov (x : G) (hx : Near P x) : InCoset F (F.diff (Near P)) g x := by
    exact ⟨g, hg, by rw [F.assoc, F.inv_mul, F.mul_one]; exact hx⟩
  refine ⟨g, hn, hg, fun a => hcov _ (classNear a g hg), hcov, ?_⟩
  intro x hx
  have hstep := O.step (h := F.mul x (F.inv g)) hx g
  rw [F.assoc, F.inv_mul, F.mul_one] at hstep
  unfold Near at hg
  grind only

/-- Use any indicator of Hg to measure its size. Taking P = |A|²/D makes
the ratio of the count to the total of P equal to D/M. -/
theorem coset_size (F : FiniteGroup G) {P : G → R} {H : G → Prop} {g : G}
    (h : Extracted F P H g) (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, P x ≤ 1)
    (C : G → Bool) (hC : ∀ x, C x = true ↔ InCoset F H g x) :
    let n := mass F.elems (fun _ => (1:R)) C
    total F.elems P ≤ n + 1000 * defect F.elems P ∧
    19*n ≤ 19 * total F.elems P + 20 * defect F.elems P := by
  have point (x : G) :
      P x ≤ (if C x then 1 else 0) + 1000*(P x*(1-P x)) ∧
      19*(if C x then 1 else 0) ≤ 19*P x + 20*(P x*(1-P x)) := by
    have ha := hp x
    have hb := hq x
    have hn := mul_nonneg ha (show 0 ≤ 1-P x by grind only)
    cases hc : C x with
    | false =>
      have hx : ¬ Near P x := fun hx => Bool.false_ne_true (hc.symm.trans
        ((hC x).mpr (h.covers x hx)))
      unfold Near at hx
      have := mul_le_mul_of_nonneg_left (show 1 ≤ 1000*(1-P x) by grind only) ha
      simp only [Bool.false_eq_true, ite_false]
      grind only
    | true =>
      have hx := h.large x ((hC x).mp hc)
      have := mul_le_mul_of_nonneg_right (show 19 ≤ 20*P x by grind only)
        (show 0 ≤ 1-P x by grind only)
      simp only [ite_true]
      grind only
  dsimp only [mass, defect]
  constructor
  · rw [← total_mul, ← total_add]
    exact total_mono _ fun x => (point x).1
  · rw [← total_mul, ← total_mul, ← total_mul, ← total_add]
    exact total_mono _ fun x => (point x).2

/-- Composition from the finite moment tests all the way to the subgroup.
The parameter r is the actual surviving second moment. -/
theorem extract_from_rows (F : FiniteGroup G) (P : G → R) [DecidableLT R]
    {κ : Type} {coords : List κ} (O : Orbit F P coords)
    (hclass : ∀ a x, P (F.conjugate a x) = P x)
    (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, P x ≤ 1) (hm : 0 < total F.elems P)
    (L : List ι) {w : ι → R} (hw : ∀ i, 0 ≤ w i) (v : ι → R) (E : ι → Bool)
    {e σ : R} (h₂ : Within (total L (fun i => w i * v i)) 1 e)
    (h₄ : Within (total F.elems P * total L (fun i => w i * (v i)^2))
      (total F.elems (fun x => (P x)^2)) (e * total F.elems P))
    (hbudget : mass L w E ≤ 1+σ)
    (hsmall : 1000000 * (3*e+σ+2*residual L w v E) ≤ 1) :
    ∃ g, Extracted F P (F.diff (Near P)) g := by
  have hn : 0 ≤ total F.elems P := by grind only
  have hd := moment_deficit F.elems P hn L hw v E h₂ h₄ hbudget
  have hs := mul_le_mul_of_nonneg_right hsmall hn
  apply extract_coset F P O hclass hp hq hm
  grind only

/-! ## The coefficient space

The scalar product is linear in its first argument. A row is represented
by the conjugates of its trace entries divided by √M. Both real and
imaginary coordinates can be nonzero. No phases need to be chosen.
-/

def times (x y : Plane R) : Plane R :=
  (x.1*y.1 - x.2*y.2, x.1*y.2 + x.2*y.1)

def bar (x : Plane R) : Plane R := (x.1, -x.2)

def minus (x y : Plane R) : Plane R := (x.1-y.1, x.2-y.2)

def inner (K : List ι) (a b : ι → Plane R) : Plane R :=
  (total K (fun i => dot (a i) (b i)),
   total K (fun i => (a i).2 * (b i).1 - (a i).1 * (b i).2))

def norm2 (K : List ι) (a : ι → Plane R) : R := total K (fun i => sq (a i))

def removeLine (a e : ι → Plane R) (c : Plane R) (i : ι) : Plane R :=
  minus (a i) (times c (e i))

def restrictTo (S : ι → Bool) (a : ι → Plane R) (i : ι) : Plane R :=
  if S i then a i else (0,0)

theorem norm_nonneg (K : List ι) (a : ι → Plane R) : 0 ≤ norm2 K a :=
  total_nonneg K (fun i => sq_nonnegative (a i))

theorem sq_zero {x : Plane R} (hx : sq x = 0) : x = (0,0) := by
  unfold sq at hx
  have hn₁ := sq_nonneg (a := x.1)
  have hn₂ := sq_nonneg (a := x.2)
  have a := boundOfSquare (a := x.1) (r := 0) (Std.le_refl _) (by grind only)
  have b := boundOfSquare (a := -x.1) (r := 0) (Std.le_refl _) (by grind only)
  have c := boundOfSquare (a := x.2) (r := 0) (Std.le_refl _) (by grind only)
  have d := boundOfSquare (a := -x.2) (r := 0) (Std.le_refl _) (by grind only)
  apply Prod.ext <;> simp only <;> grind only

section ComplexIdentities

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem sq_times (a b : Plane R) : sq (times a b) = sq a * sq b := by
  simp only [sq, times]
  grind only

theorem inner_cons (i : ι) (K : List ι) (a b : ι → Plane R) :
    inner (i :: K) a b = plus (times (a i) (bar (b i))) (inner K a b) := by
  apply Prod.ext <;> simp only [inner, total_cons, plus, times, bar, dot] <;> grind only

theorem norm_cons (i : ι) (K : List ι) (a : ι → Plane R) :
    norm2 (i :: K) a = sq (a i) + norm2 K a := rfl

theorem inner_symm (K : List ι) (a b : ι → Plane R) :
    inner K b a = bar (inner K a b) := by
  induction K with
  | nil => apply Prod.ext <;> simp only [inner, bar, total_nil] <;> grind only
  | cons i K ih =>
    rw [inner_cons, inner_cons, ih]
    apply Prod.ext <;> simp only [plus, bar, times] <;> grind only

theorem inner_sq_symm (K : List ι) (a b : ι → Plane R) :
    sq (inner K b a) = sq (inner K a b) := by
  rw [inner_symm K a b]
  simp only [sq, bar]
  grind only

theorem inner_self (K : List ι) (a : ι → Plane R) :
    inner K a a = (norm2 K a,0) := by
  induction K with
  | nil => rfl
  | cons i K ih =>
    rw [inner_cons, norm_cons, ih]
    apply Prod.ext <;> simp only [plus, bar, times, sq] <;> grind only

theorem inner_remove (K : List ι) (a e b : ι → Plane R) (c : Plane R) :
    inner K (removeLine a e c) b = minus (inner K a b) (times c (inner K e b)) := by
  induction K with
  | nil => apply Prod.ext <;> simp only [inner, minus, times, total_nil] <;> grind only
  | cons i K ih =>
    rw [inner_cons, inner_cons, inner_cons, ih]
    apply Prod.ext <;> simp only [plus, bar, times, minus, removeLine] <;> grind only

theorem inner_supported (K : List ι) (a e : ι → Plane R) (S : ι → Bool)
    (ha : ∀ i, S i = false → a i = (0,0)) :
    inner K a e = inner K a (restrictTo S e) := by
  induction K with
  | nil => rfl
  | cons i K ih =>
    rw [inner_cons, inner_cons, ih]
    cases hs : S i with
    | true => simp [restrictTo, hs]
    | false =>
      rw [ha i hs]
      apply Prod.ext <;> simp only [times, plus, bar] <;> grind only

/-- Completion of the square over a finite set of complex coordinates. -/
theorem norm_difference (K : List ι) (a b : ι → Plane R) (c d : Plane R) :
    norm2 K (fun i => minus (times c (a i)) (times d (b i))) =
      sq c * norm2 K a + sq d * norm2 K b - 2*dot (times c (inner K a b)) d := by
  induction K with
  | nil =>
    simp only [norm2, inner, total_nil, dot, times]
    grind only
  | cons i K ih =>
    rw [norm_cons, norm_cons, norm_cons, inner_cons, ih]
    simp only [sq, dot, minus, plus, times, bar]
    grind only

theorem norm_projection (K : List ι) (a e : ι → Plane R) (he : norm2 K e = 1) :
    norm2 K (removeLine a e (inner K a e)) = norm2 K a - sq (inner K a e) := by
  have h := norm_difference K a e (1,0) (inner K a e)
  have ha : (fun i => minus (times (1,0) (a i)) (times (inner K a e) (e i))) =
      removeLine a e (inner K a e) := by
    funext i
    apply Prod.ext <;> simp only [removeLine, minus, times] <;> grind only
  rw [ha, he] at h
  simp only [dot, times, sq] at h ⊢
  grind only

theorem orthogonal (K : List ι) (a e : ι → Plane R) (he : norm2 K e = 1) :
    inner K (removeLine a e (inner K a e)) e = (0,0) := by
  rw [inner_remove, inner_self, he]
  apply Prod.ext <;> simp only [minus, times] <;> grind only

theorem eval_split (K : List ι) (a e r : ι → Plane R) (c : Plane R) :
    inner K a r = plus (times c (inner K e r)) (inner K (removeLine a e c) r) := by
  rw [inner_remove]
  apply Prod.ext <;> simp only [plus, minus] <;> grind only

end ComplexIdentities

theorem inner_of_norm_zero (K : List ι) (a b : ι → Plane R) (hb : norm2 K b = 0) :
    inner K a b = (0,0) := by
  induction K with
  | nil => rfl
  | cons i K ih =>
    rw [norm_cons] at hb
    have hm := norm_nonneg K b
    have hn := sq_nonnegative (b i)
    have hzero : sq (b i) = 0 := by grind only
    rw [inner_cons, sq_zero hzero, ih (by grind only)]
    apply Prod.ext <;> simp only [plus, times, bar] <;> grind only

/-- Complex Cauchy–Schwarz by an undivided projection, including a zero vector. -/
theorem cauchy (K : List ι) (a b : ι → Plane R) :
    sq (inner K a b) ≤ norm2 K a * norm2 K b := by
  have hb := norm_nonneg K b
  by_cases hz : norm2 K b = 0
  · rw [inner_of_norm_zero K a b hz, hz]
    simp only [sq]
    grind only
  have hn := norm_nonneg K
    (fun i => minus (times (norm2 K b,0) (a i)) (times (inner K a b) (b i)))
  rw [norm_difference] at hn
  by_cases h : sq (inner K a b) ≤ norm2 K a * norm2 K b
  · exact h
  have hp := mul_pos (show 0 < norm2 K b by grind only)
    (show 0 < sq (inner K a b) - norm2 K a * norm2 K b by grind only)
  simp only [sq, dot, times] at hp hn
  grind only

/-- Remove from the row its projection onto e before using Cauchy–Schwarz. -/
theorem orthogonal_row (K : List ι) (b e r : ι → Plane R)
    (he : norm2 K e = 1) (hb : inner K b e = (0,0)) :
    sq (inner K b r) ≤ (norm2 K r - sq (inner K e r)) * norm2 K b := by
  have h := cauchy K (removeLine r e (inner K r e)) b
  rw [norm_projection K r e he, inner_remove, inner_symm K b e, hb] at h
  have hf : minus (inner K r b) (times (inner K r e) (bar (0,0))) = inner K r b := by
    apply Prod.ext <;> simp only [minus, times, bar] <;> grind only
  rw [hf, inner_sq_symm K b r, inner_sq_symm K e r] at h
  exact h

/-! ## Relative theorem from a full frame on the completed coefficient list -/

variable {κ : Type}

/-- Norm, row-size and full Gram information. The coset identity is the
supported line identity (9) on the samples, with arbitrary row phases. -/
structure CosetFrame (K : List κ) (L : List ι) (w : ι → R) (row : ι → κ → Plane R)
    (C : ι → Bool) (line : κ → Plane R) (z j e : R) : Prop where
  weight : ∀ i, 0 ≤ w i
  unitLine : norm2 K line = 1
  rowSize : ∀ i, norm2 K (row i) ≤ z+1-j
  supported : ∀ i, sq (inner K line (row i)) = if C i then 1 else 0
  gram : ∀ b, Within (full L w (fun i => inner K b (row i))) (norm2 K b) (e * norm2 K b)

def sampleEnergy (K : List κ) (L : List ι) (w : ι → R) (row : ι → κ → Plane R)
    (E : ι → Bool) (a : κ → Plane R) : R :=
  energy L w (fun i => !E i) (fun i => inner K a (row i))

def score (K : List κ) (L : List ι) (w : ι → R) (C E : ι → Bool)
    (line a : κ → Plane R) : R :=
  1 - sq (inner K a line) + mass L w (keep C E)

namespace CosetFrame

variable {K : List κ} {L : List ι} {w : ι → R} {row : ι → κ → Plane R}
  {C : ι → Bool} {line : κ → Plane R} {z j e : R}

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem coset_mass (F : CosetFrame K L w row C line z j e) :
    Within (mass L w C) 1 e := by
  have h := F.gram line
  have htotal : full L w (fun i => inner K line (row i)) = mass L w C := by
    apply total_congr
    intro i
    rw [F.supported i]
    cases C i <;> simp <;> grind only
  rw [htotal, F.unitLine] at h
  unfold Within at *
  grind only

/-- A corollary of the Gram test on arbitrary b and the row data.
No frame tests on erased or surviving subsets are assumed. -/
theorem relative (F : CosetFrame K L w row C line z j e) (S : κ → Bool) (E : ι → Bool)
    (a : κ → Plane R) (ha : norm2 K a = 1) (hS : ∀ i, S i = false → a i = (0,0))
    (hj : norm2 K (restrictTo S line) = j) (hret : 9 ≤ 10*j) (hz : j ≤ z)
    {σ : R} (he : 0 ≤ e) (hσ : 0 ≤ σ) (hbudget : z * mass L w E ≤ 1+σ)
    (hsmall : 10*(e+σ+score K L w C E line a) ≤ 1) :
    let q := score K L w C E line a
    Within (sampleEnergy K L w row E a) q (7*(e+σ+q)*q) := by
  let c := inner K a line
  let b := removeLine a line c
  let s := 1-sq c
  let x (i : ι) := times c (inner K line (row i))
  let y (i : ι) := inner K b (row i)
  have hb : norm2 K b = s := by
    unfold b s c
    rw [norm_projection K a line F.unitLine, ha]
  have hs : 0 ≤ s := hb ▸ norm_nonneg K b
  have hproj : 1-s ≤ j := by
    have h := cauchy K a (restrictTo S line)
    rw [← inner_supported K a line S hS, hj, ha] at h
    unfold s c
    grind only
  have hzero (i : ι) (hi : C i = false) : x i = (0,0) := by
    apply sq_zero
    unfold x
    rw [sq_times, F.supported, hi]
    simp only [Bool.false_eq_true, ite_false]
    grind only
  have hx (i : ι) (hi : C i = true) : sq (x i) = 1-s := by
    unfold x s
    rw [sq_times, F.supported, hi]
    simp only [ite_true]
    grind only
  have hy (i : ι) (hi : C i = true) : sq (y i) ≤ (z-j)*s := by
    have ho : inner K b line = (0,0) := orthogonal K a line F.unitLine
    have h := orthogonal_row K b line (row i) F.unitLine ho
    simp only [hb, F.supported, hi, ite_true] at h
    have hrow := F.rowSize i
    exact Std.le_trans h (mul_le_mul_of_nonneg_right (by grind only) hs)
  have hout (i : ι) (_ : C i = false) : sq (y i) ≤ (z+1-j)*s := by
    have h := cauchy K (row i) b
    rw [inner_sq_symm K b (row i), hb] at h
    exact Std.le_trans h (mul_le_mul_of_nonneg_right (F.rowSize i) hs)
  have hf : Within (full L w y) s (e*s) := by
    have h := F.gram b
    rw [hb] at h
    exact h
  have hA : sampleEnergy K L w row E a = surviving L w E x y := by
    have hfun : (fun i => inner K a (row i)) = (fun i => plus (x i) (y i)) :=
      funext fun i => eval_split K a line (row i) c
    unfold sampleEnergy
    rw [hfun]
    rfl
  rw [hA]
  exact relative_seven L F.weight C E x y hs he hσ hret hproj hz hzero hx hy hout
    F.coset_mass hf hbudget hsmall

end CosetFrame

/-! ## Constructing the squared-distance model from complex unit vectors -/

section Projectors

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem total_append (L M : List ι) (f : ι → R) :
    total (L ++ M) f = total L f + total M f := by
  induction L with
  | nil => simp only [List.nil_append, total_nil]; grind only
  | cons i L ih => rw [List.cons_append, total_cons, total_cons, ih]; grind only

theorem total_flat (L : List ι) (B : ι → List κ) (f : κ → R) :
    total (L.flatMap B) f = total L (fun i => total (B i) f) := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [List.flatMap_cons, total_append, ih, total_cons]

theorem total_swap (L : List ι) (K : List κ) (f : ι → κ → R) :
    total L (fun i => total K (f i)) = total K (fun k => total L (fun i => f i k)) := by
  induction L with
  | nil => simp only [total_nil, total_zero]
  | cons i L ih => simp only [total_cons, ih, total_add]

def realDot (K : List κ) (a b : κ → R) : R := total K (fun i => a i * b i)

theorem realDot_symm (K : List κ) (a b : κ → R) :
    realDot K a b = realDot K b a := by
  apply total_congr
  intro i
  grind only

theorem realDistance (K : List κ) (a b : κ → R) :
    distSq K a b + 2*realDot K a b = realDot K a a + realDot K b b := by
  unfold distSq realDot
  rw [← total_mul, ← total_add, ← total_add]
  apply total_congr
  intro i
  grind only

def projIndices (K : List κ) : List (κ × κ × Bool) :=
  K.flatMap fun i => K.flatMap fun j => [(i,j,false), (i,j,true)]

/-- Real and imaginary coordinates of the matrix a a*. -/
def projector (a : κ → Plane R) (u : κ × κ × Bool) : R :=
  let z := times (a u.1) (bar (a u.2.1))
  if u.2.2 then z.2 else z.1

theorem row_dot (K : List κ) (a b : κ → Plane R) (z : Plane R) :
    total K (fun i => dot (times (a i) (bar (b i))) z) = dot (inner K a b) z := by
  induction K with
  | nil => simp only [total_nil, inner, dot]; grind only
  | cons i K ih => rw [total_cons, inner_cons, ih]; simp only [dot, plus]; grind only

theorem projector_pair (a b : κ → Plane R) (i j : κ) :
    total [(i,j,false), (i,j,true)] (fun u => projector a u * projector b u) =
    dot (times (a j) (bar (b j))) (times (a i) (bar (b i))) := by
  simp [projector, total_cons, total_nil, times, bar, dot]
  grind only

/-- Real Hilbert-Schmidt product of two rank-one operators. -/
theorem projector_dot (K : List κ) (a b : κ → Plane R) :
    realDot (projIndices K) (projector a) (projector b) = sq (inner K a b) := by
  unfold realDot projIndices
  simp only [total_flat, projector_pair, row_dot]
  have h : total K (fun i => dot (inner K a b) (times (a i) (bar (b i)))) =
      total K (fun i => dot (times (a i) (bar (b i))) (inner K a b)) := by
    apply total_congr
    intro i
    unfold dot
    grind only
  rw [h, row_dot]
  unfold dot sq
  grind only

theorem projector_dist (K : List κ) (a b : κ → Plane R) (ha : norm2 K a = 1)
    (hb : norm2 K b = 1) :
    distSq (projIndices K) (projector a) (projector b) = 2*(1-sq (inner K a b)) := by
  have h := realDistance (projIndices K) (projector a) (projector b)
  simp only [projector_dot, inner_self, ha, hb, sq] at h
  unfold sq
  grind only

def orbitOfUnit (F : FiniteGroup G) (K : List κ) (V : G → κ → Plane R)
    (b : κ → Plane R) (hV : ∀ x, norm2 K (V x) = 1) (hb : norm2 K b = 1)
    (hr : ∀ x y g, sq (inner K (V (F.mul x g)) (V (F.mul y g))) =
      sq (inner K (V x) (V y))) :
    Orbit F (fun x => sq (inner K (V x) b)) (projIndices K) where
  V x := projector (V x)
  b := projector b
  target x := projector_dist K _ _ (hV x) hb
  right x y g := by
    rw [projector_dist K _ _ (hV _) (hV _), projector_dist K _ _ (hV _) (hV _), hr]

theorem realDot_total (K : List κ) (A : List ι) (V : ι → κ → R) (b : κ → R) :
    realDot K (fun i => total A (fun x => V x i)) b =
      total A (fun x => realDot K (V x) b) := by
  unfold realDot
  simp only [← total_mul_right]
  exact total_swap K A (fun i x => V x i * b i)

end Projectors

/-- No independence or measure assumptions are needed for a finite list.
This is the squared-norm lower bound for the average projector, multiplied
by the square of the number of points. -/
theorem projector_average (K : List κ) (A : List ι) (V : ι → κ → Plane R)
    (b : κ → Plane R) (hb : norm2 K b = 1) :
    (total A (fun x => sq (inner K (V x) b)))^2 ≤
      total A (fun x => total A (fun y => sq (inner K (V x) (V y)))) := by
  let T := projIndices K
  let W (x : ι) := projector (V x)
  let B := projector b
  let U (i : κ × κ × Bool) := total A (fun x => W x i)
  let d := realDot T U B
  have hbb : realDot T B B = 1 := by
    unfold T B
    rw [projector_dot, inner_self, hb]
    simp only [sq]
    grind only
  have hsum : d = total A (fun x => sq (inner K (V x) b)) := by
    unfold d U
    rw [realDot_total T A W B]
    exact total_congr _ fun x => projector_dot K (V x) b
  have hquad : realDot T U U =
      total A (fun x => total A (fun y => sq (inner K (V x) (V y)))) := by
    rw [show realDot T U U = total A (fun x => realDot T (W x) U) from realDot_total T A W U]
    apply total_congr
    intro x
    rw [realDot_symm T (W x) U, show realDot T U (W x) =
      total A (fun y => realDot T (W y) (W x)) from realDot_total T A W (W x)]
    exact total_congr _ fun y => (realDot_symm T (W y) (W x)).trans
      (projector_dot K (V x) (V y))
  have hsq : 0 ≤ total T (fun i => (U i - d * B i)^2) :=
    total_nonneg _ fun _ => sq_nonneg
  have heq : total T (fun i => (U i - d * B i)^2) + 2*d*realDot T U B =
      realDot T U U + d^2*realDot T B B := by
    unfold realDot
    rw [← total_mul, ← total_mul, ← total_add, ← total_add]
    apply total_congr
    intro i
    grind only
  rw [← hsum, ← hquad]
  rw [hbb] at heq
  change _ + 2*d*d = _ at heq
  grind only

/-! ## Concentration on a single restriction type -/

def countR (R : Type) [CommRing R] (A : List ι) : R := total A (fun _ => 1)

section FiniteCounts

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem total_filter (A : List ι) (C : ι → Bool) (f : ι → R) :
    total (A.filter C) f = total A (fun i => if C i then f i else 0) := by
  induction A with
  | nil => rfl
  | cons i A ih =>
    cases h : C i <;> simp [h, total_cons, ih] <;> grind only

theorem count_mass (A : List ι) (C : ι → Bool) :
    countR R (A.filter C) = mass A (fun _ => (1:R)) C := total_filter A C _

end FiniteCounts

/-- The total loss of P on C is controlled by the deficit on the whole group. -/
theorem coset_defect (F : FiniteGroup G) {P : G → R} {H : G → Prop} {g : G}
    (h : Extracted F P H g) (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, P x ≤ 1)
    (C : G → Bool) (hC : ∀ x, C x = true ↔ InCoset F H g x) :
    let A := F.elems.filter C
    19*countR R A ≤ 19*total A P + 20*defect F.elems P := by
  dsimp only [countR, defect]
  rw [total_filter, total_filter, ← total_mul, ← total_mul, ← total_mul, ← total_add]
  apply total_mono
  intro x
  have hn : 0 ≤ 1-P x := by have := hq x; grind only
  cases hc : C x with
  | false =>
    have := mul_nonneg (hp x) hn
    simp only [Bool.false_eq_true, ite_false]
    grind only
  | true =>
    have hk := h.large x ((hC x).mp hc)
    have := mul_le_mul_of_nonneg_right (show 19 ≤ 20*P x by grind only) hn
    simp only [ite_true]
    grind only

theorem average_lower {n m p u : R} (hm : 0 < m) (hu : 0 ≤ u) (hus : 1000000*u ≤ 1)
    (hn : m ≤ n + 1000*(u*m)) (hp : 19*n ≤ 19*p + 20*(u*m)) :
    0 < n ∧ (1-3*u)*n^2 ≤ p^2 := by
  have hmn := mul_le_mul_of_nonneg_right hus (show 0 ≤ m by grind only)
  have hpos : 0 < n := by grind only
  have hscale := mul_le_mul_of_nonneg_left (show 40*m ≤ 57*n by grind only) hu
  have he := mul_le_mul_of_nonneg_right (show 2*n-2*p ≤ 3*u*n by grind only)
    (show 0 ≤ n by grind only)
  have hs := sq_nonneg (a := n-p)
  exact ⟨hpos, by grind only⟩

theorem total_single_le (L : List ι) {f : ι → R} (hf : ∀ i, 0 ≤ f i)
    {i : ι} (hi : i ∈ L) : f i ≤ total L f := by
  induction L with
  | nil => cases hi
  | cons a L ih =>
    rw [total_cons]
    have ha := hf a
    have hn := total_nonneg L hf
    rcases List.mem_cons.mp hi with h | h
    · rw [h]; grind only
    · have := ih h; grind only

theorem total_two_le (L : List ι) {f : ι → R} (hf : ∀ i, 0 ≤ f i)
    {i j : ι} (hi : i ∈ L) (hj : j ∈ L) (hne : i ≠ j) : f i + f j ≤ total L f := by
  induction L with
  | nil => cases hi
  | cons a L ih =>
    rw [total_cons]
    have ha := hf a
    rcases List.mem_cons.mp hi with h | h
    · subst a
      have := total_single_le L hf ((List.mem_cons.mp hj).resolve_left (Ne.symm hne))
      grind only
    · rcases List.mem_cons.mp hj with k | k
      · subst a
        have := total_single_le L hf h
        grind only
      · have := ih h k
        grind only

theorem total_strict (L : List ι) {f g : ι → R} (hne : L ≠ [])
    (h : ∀ i ∈ L, f i < g i) : total L f < total L g := by
  induction L with
  | nil => exact False.elim (hne rfl)
  | cons i L ih =>
    rw [total_cons, total_cons]
    have hi := h i List.mem_cons_self
    by_cases hl : L = []
    · rw [hl, total_nil, total_nil]; grind only
    · have := ih hl (fun j hj => h j (List.mem_cons_of_mem i hj))
      grind only

/-- The types are those occurring in the restriction, m is multiplicity
divided by D, and d is dimension. Invariance is stated for *every* other
index with the same multiplicity, so it applies to all conjugates. -/
theorem scalar_type (T : List ι) (m d : ι → R)
    (hm : ∀ i, 0 < m i) (hd : ∀ i, d i = 1 ∨ 2 ≤ d i)
    (hn : total T (fun i => m i * d i) = 1)
    {u : R} (hs : 1000000*u ≤ 1)
    (hi : 1-3*u ≤ total T (fun i => (m i)^2)) :
    ∃ i ∈ T, d i = 1 ∧ 1-3*u ≤ m i ∧ ∀ j ∈ T, m j = m i → j = i := by
  have hpos (i : ι) : 0 ≤ m i * d i := by
    have h₁ := hm i
    have h₂ := hd i
    exact mul_nonneg (by grind only) (by grind only)
  have hne : T ≠ [] := by
    intro ht
    rw [ht, total_nil] at hn
    grind only
  have hex : ∃ i ∈ T, (1-3*u)*d i ≤ m i := by
    apply Classical.byContradiction
    intro hno
    have hlt : ∀ i ∈ T, (m i)^2 < (1-3*u)*(m i*d i) := by
      intro i hmem
      have hx : ¬ (1-3*u)*d i ≤ m i := fun h => hno ⟨i,hmem,h⟩
      have := mul_pos (hm i) (show 0 < (1-3*u)*d i - m i by grind only)
      grind only
    have := total_strict T hne hlt
    rw [total_mul, hn] at this
    grind only
  obtain ⟨i, hmem, hbig⟩ := hex
  have hi₁ := total_single_le T hpos hmem
  have hdim : d i = 1 := by
    rcases hd i with h | h
    · exact h
    · have h₁ := mul_le_mul_of_nonneg_left h (show 0 ≤ 1-3*u by grind only)
      have h₂ := mul_le_mul_of_nonneg_left h (show 0 ≤ m i by have := hm i; grind only)
      grind only
  rw [hdim] at hbig
  refine ⟨i,hmem,hdim,by grind only,?_⟩
  intro j hj heq
  apply Classical.byContradiction
  intro hji
  have hpair := total_two_le T hpos hj hmem hji
  have hdj := hd j
  have hge := mul_le_mul_of_nonneg_left (show 1 ≤ d j by grind only)
    (show 0 ≤ m j by have := hm j; grind only)
  rw [hdim] at hpair
  grind only

/-- The numerical part of restriction to the extracted subgroup.
The last hypothesis is the character orthogonality identity on the coset,
with the double sum in counting measure. No lower bound on multiplicities
or on this double sum is an input. -/
theorem restriction_scalar (F : FiniteGroup G) (K : List κ) (V : G → κ → Plane R)
    (b : κ → Plane R) (hb : norm2 K b = 1) (hV : ∀ x, norm2 K (V x) = 1)
    {P : G → R} (hP : ∀ x, P x = sq (inner K (V x) b)) {H : G → Prop} {g : G}
    (h : Extracted F P H g) (C : G → Bool) (hC : ∀ x, C x = true ↔ InCoset F H g x)
    (hmass : 0 < total F.elems P) {u : R} (hu : 0 ≤ u) (hs : 1000000*u ≤ 1)
    (hdef : defect F.elems P = u * total F.elems P)
    (T : List ι) (m d : ι → R) (hm : ∀ i, 0 < m i) (hd : ∀ i, d i = 1 ∨ 2 ≤ d i)
    (hn : total T (fun i => m i * d i) = 1)
    (hortho : let A := F.elems.filter C
              total A (fun x => total A (fun y => sq (inner K (V x) (V y)))) =
                (countR R A)^2 * total T (fun i => (m i)^2)) :
    ∃ i ∈ T, d i = 1 ∧ 1-3*u ≤ m i ∧ ∀ j ∈ T, m j = m i → j = i := by
  let A := F.elems.filter C
  have hp (x : G) : 0 ≤ P x := by rw [hP]; exact sq_nonnegative _
  have hq (x : G) : P x ≤ 1 := by
    have hcs := cauchy K (V x) b
    rw [hV, hb] at hcs
    rw [hP]
    grind only
  have hsize : total F.elems P ≤ countR R A + 1000*(u * total F.elems P) := by
    unfold A
    rw [count_mass, ← hdef]
    exact (coset_size F h hp hq C hC).1
  have hlocal : 19*countR R A ≤ 19*total A P + 20*(u * total F.elems P) := by
    rw [← hdef]
    exact coset_defect F h hp hq C hC
  obtain ⟨hnpos,hlower⟩ := average_lower hmass hu hs hsize hlocal
  have havg := projector_average K A V b hb
  have hid : total A P = total A (fun x => sq (inner K (V x) b)) := total_congr A hP
  have hh : total A (fun x => total A (fun y => sq (inner K (V x) (V y)))) =
      (countR R A)^2 * total T (fun i => (m i)^2) := hortho
  rw [← hid, hh] at havg
  apply scalar_type T m d hm hd hn hs
  by_cases hbig : 1-3*u ≤ total T (fun i => (m i)^2)
  · exact hbig
  have hpos : 0 < 1-3*u-total T (fun i => (m i)^2) := by grind only
  have := mul_pos (mul_pos hnpos hnpos) hpos
  grind only

/-- Specialization to complex unit-vector orbits. Here P and the sample
values are both determined by the given vectors and sample points. -/
theorem unit_orbit_inverse (F : FiniteGroup G) (K : List κ) (V : G → κ → Plane R)
    (b : κ → Plane R) (hb : norm2 K b = 1) (hV : ∀ x, norm2 K (V x) = 1)
    (hr : ∀ x y g, sq (inner K (V (F.mul x g)) (V (F.mul y g))) =
      sq (inner K (V x) (V y))) [DecidableLT R]
    (L : List ι) {w : ι → R} (hw : ∀ i, 0 ≤ w i) (points : ι → G) (E : ι → Bool)
    {e σ : R} (hbudget : mass L w E ≤ 1+σ) :
    let P := fun x => sq (inner K (V x) b)
    let v := fun i => P (points i)
    (∀ a x, P (F.conjugate a x) = P x) → 0 < total F.elems P →
    Within (total L (fun i => w i * v i)) 1 e →
    Within (total F.elems P * total L (fun i => w i * (v i)^2))
      (total F.elems (fun x => (P x)^2)) (e * total F.elems P) →
    1000000 * (3*e+σ+2*residual L w v E) ≤ 1 →
    ∃ g, Extracted F P (F.diff (Near P)) g := by
  intro P v hc hpos h₂ h₄ hsmall
  have hmax (x : G) : P x ≤ 1 := by
    have h := cauchy K (V x) b
    rw [hV, hb] at h
    unfold P
    grind only
  exact extract_from_rows F P (orbitOfUnit F K V b hV hb hr) hc
    (fun _ => sq_nonnegative _) hmax hpos L hw v E h₂ h₄ hbudget hsmall

/-! ## Majority and recovery at the level of characters -/

/-- The character identity in (10), together with detection of membership
in H by the observed character. At a point in H both sums are multiples of
the same phase. Off H the full induced character vanishes. -/
theorem majority_character (M J : R) (V W : Plane R) (inH : Bool)
    (hmajor : M < 2*J) (hM : 0 < M) (hW : sq W ≤ (M-J)^2)
    (hon : inH = true → ∃ a, sq a = 1 ∧ V = times (J,0) a ∧ W = times (M-J,0) a)
    (hoff : inH = false → plus V W = (0,0)) :
    sq V = (2*J-M)*(if inH then M else 0) + sq W ∧
      (inH = true ↔ sq V = J^2) := by
  cases inH with
  | true =>
    obtain ⟨a,ha,hv,hw⟩ := hon rfl
    rw [hv, hw, sq_times, sq_times, ha]
    simp only [ite_true, sq]
    grind only
  | false =>
    have hz := hoff rfl
    have h₁ := congrArg Prod.fst hz
    have h₂ := congrArg Prod.snd hz
    have he : sq V = sq W := by
      simp only [plus] at h₁ h₂
      have hr : V.1 = -W.1 := by grind only
      have hi : V.2 = -W.2 := by grind only
      unfold sq
      rw [hr, hi]
      grind only
    have hp := mul_pos hM (show 0 < 2*J-M by grind only)
    simp only [Bool.false_eq_true, ite_false]
    grind only

/-- Quantitative retention and recovery of the coefficient line from the
coset integral. The variable j is J/D here, and z is D/M. -/
theorem captured_line {u z j s I : R}
    (hu : 0 ≤ u) (hs : 1000000*u ≤ 1)
    (hz : 1-1000*u ≤ z) (hz' : 19*z ≤ 19+20*u)
    (hj : 1-3*u ≤ j) (hj' : j ≤ 1) (hn : 0 ≤ s)
    (hl : 1-1000*u ≤ I) (hr : I ≤ 1-s+(1-j)*z*s) :
    9 ≤ 10*(j*z) ∧ s ≤ 1001*u := by
  have h₁ := mul_le_mul_of_nonneg_right hj (show 0 ≤ z by grind only)
  have h₂ := mul_le_mul_of_nonneg_left hz (show 0 ≤ 1-3*u by grind only)
  have h₃ := mul_nonneg hu hu
  have h₄ := mul_le_mul_of_nonneg_left (show z ≤ 2 by grind only)
    (show 0 ≤ 1-j by grind only)
  have h₅ := mul_le_mul_of_nonneg_right (show 10000*((1-j)*z) ≤ 1 by grind only) hn
  grind only

/-! ## The finite weighted comparison behind completion of conductors

The weights here are squared degrees. In the two cases of the ramification
argument, a column of relative codimensions is either constant, or its
total weighted sum is at least half the full mass.
-/

def observed (w : ι → R) (I : ι → Bool) (i : ι) : R := if I i then w i else 0

def weighted (L : List ι) (w c : ι → R) : R := total L (fun i => w i * c i)

theorem missing_weight (L : List ι) {w c : ι → R} (I : ι → Bool)
    (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, c i ≤ 1) :
    weighted L w c + total L (observed w I) ≤
      weighted L (observed w I) c + total L w := by
  unfold weighted
  rw [← total_add, ← total_add]
  apply total_mono
  intro i
  have h := mul_le_mul_of_nonneg_left (hc i) (hw i)
  cases hi : I i <;> simp [observed, hi] <;> grind only

theorem conductor_term (L : List ι) {w c : ι → R} (I : ι → Bool)
    (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 ≤ c i) (hc' : ∀ i, c i ≤ 1)
    (hcase : (∀ i j, c i = c j) ∨ total L w ≤ 2 * weighted L w c)
    (β : ι) :
    (2*total L (observed w I) - total L w) * c β ≤ 2 * weighted L (observed w I) c := by
  have hm := total_nonneg L hw
  have hpos : 0 ≤ weighted L (observed w I) c := by
    apply total_nonneg
    intro i
    apply mul_nonneg _ (hc i)
    cases h : I i <;> simp [observed, h, hw, Std.le_refl]
  rcases hcase with h | h
  · have he : weighted L (observed w I) c = total L (observed w I) * c β := by
      unfold weighted
      rw [← total_mul_right]
      exact total_congr _ (fun i => by rw [h i β])
    have := mul_nonneg hm (hc β)
    grind only
  · have hmiss := missing_weight L I hw hc'
    have h₁ := mul_le_mul_of_nonneg_right
      (show 2*total L (observed w I) - total L w ≤ 2 * weighted L (observed w I) c
        by grind only) (hc β)
    have h₂ := mul_le_mul_of_nonneg_left (hc' β) hpos
    grind only

/-- Finite addition of the local inequalities in the transposed order.
Constant terms can be included by taking a constant unit column. -/
theorem conductor_completion (L : List ι) (I : ι → Bool) {w : ι → R}
    (hw : ∀ i, 0 ≤ w i) (places : List κ) (r : κ → R) (hr : ∀ v, 0 ≤ r v)
    (c : κ → ι → R) (hc : ∀ v i, 0 ≤ c v i) (hc' : ∀ v i, c v i ≤ 1)
    (hcase : ∀ v, (∀ i j, c v i = c v j) ∨ total L w ≤ 2 * weighted L w (c v))
    (β : ι) :
    let height := fun i => total places (fun v => r v * c v i)
    (2*total L (observed w I) - total L w) * height β ≤
      2 * weighted L (observed w I) height := by
  let a := 2*total L (observed w I) - total L w
  have hstep (v : κ) :
      a * (r v * c v β) ≤ 2 * total L (fun i => observed w I i * (r v * c v i)) := by
    have h := mul_le_mul_of_nonneg_left (conductor_term L I hw (hc v) (hc' v) (hcase v) β)
      (hr v)
    have hmul : total L (fun i => observed w I i * (r v * c v i)) =
        r v * weighted L (observed w I) (c v) := by
      unfold weighted
      rw [← total_mul]
      apply total_congr
      intro i
      grind only
    rw [hmul]
    unfold a
    grind only
  have h := total_mono places hstep
  rw [total_mul, total_mul, total_swap places L
    (fun v i => observed w I i * (r v * c v i))] at h
  simp only [total_mul] at h
  exact h

/-! ## The capped finite score

For each candidate k let s k be its squared residual coefficient norm,
and t k the normalized mass left in the coset. The default score is one.
-/

theorem zero_iff {q t h : R} (hq : 0 ≤ q) (hs : 10*(h+q) ≤ 1)
    (he : Within t q (7*(h+q)*q)) : t = 0 ↔ q = 0 := by
  have := mul_le_mul_of_nonneg_right hs hq
  unfold Within at he
  constructor <;> intro hzero <;> grind only

section Capped

variable [DecidableLE R]

def capped (f : ι → R) : List ι → R
  | [] => 1
  | i :: L => if f i ≤ capped f L then f i else capped f L

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem capped_cases (L : List ι) (f : ι → R) :
    capped f L = 1 ∨ ∃ i ∈ L, capped f L = f i := by
  induction L with
  | nil => exact .inl rfl
  | cons i L ih =>
    rw [capped]
    split
    · exact .inr ⟨i, List.mem_cons_self, rfl⟩
    · rcases ih with h | ⟨j,hj,he⟩
      · exact .inl h
      · exact .inr ⟨j,List.mem_cons_of_mem i hj,he⟩

theorem capped_le (L : List ι) (f : ι → R) :
    capped f L ≤ 1 ∧ ∀ i ∈ L, capped f L ≤ f i := by
  induction L with
  | nil => exact ⟨Std.le_refl _, fun i hi => by cases hi⟩
  | cons i L ih =>
    have ha : capped f (i::L) ≤ capped f L := by
      rw [capped]
      split <;> grind only
    refine ⟨Std.le_trans ha ih.1,?_⟩
    intro j h
    rcases List.mem_cons.mp h with hj | hj
    · subst j
      rw [capped]
      split <;> grind only
    · exact Std.le_trans ha (ih.2 j hj)

/-- The actual constants from the compact extraction suffice to enter the
small-score range. No comparison of U with the minimum is assumed here. -/
theorem cap_entry (L : List ι) (s t : ι → R) {h U u : R}
    (hh : 100000000*h ≤ 1) (hl : 100000000*U ≤ 1)
    (hu : u ≤ 3*(h+U))
    (hex : ∃ i ∈ L, s i ≤ 1001*u ∧ t i ≤ 2*U) :
    1000 * capped (fun i => s i + t i) L ≤ 1 := by
  obtain ⟨i,hi,hs,ht⟩ := hex
  have := (capped_le L (fun i => s i + t i)).2 i hi
  grind only

/-- Cover the small-score range and its complement, including an empty
candidate list. The premises separate the moment estimate, compact
extraction in (11), and the local relative estimate (13). -/
theorem capped_inverse (L : List ι) (s t : ι → R) {h U u : R}
    (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i)
    (hh : 0 ≤ h) (hsmall : 100000000*h ≤ 1)
    (hU : 0 ≤ U) (hfull : U ≤ 1+h) (hdef : u ≤ 3*(h+U))
    (hex : 1000000*u ≤ 1 → ∃ i ∈ L, s i ≤ 1001*u ∧ t i ≤ 2*U)
    (hrel : ∀ i ∈ L, 10*(h+(s i+t i)) ≤ 1 →
      Within U (s i+t i) (7*(h+(s i+t i))*(s i+t i))) :
    let q := capped (fun i => s i+t i) L
    0 ≤ q ∧ U ≤ 100000000*q ∧ q ≤ 100000000*U ∧
      Within U q (100000000*(h+q)*q) ∧ (U = 0 ↔ q = 0) := by
  intro q
  have hcase : q = 1 ∨ ∃ i ∈ L, q = s i+t i := capped_cases L _
  have hq : 0 ≤ q := by
    rcases hcase with h | ⟨i,_,hi⟩
    · grind only
    · have := hs i
      have := ht i
      grind only
  have hq₁ : q ≤ 1 := (capped_le L _).1
  have hprod := mul_nonneg (show 0 ≤ h+q by grind only) hq
  by_cases hlow : 1000*q ≤ 1
  · have hlocal : Within U q (7*(h+q)*q) := by
      rcases hcase with h | ⟨i,hi,he⟩
      · grind only
      · rw [he]
        exact hrel i hi (by grind only)
    have h10 : 10*(h+q) ≤ 1 := by grind only
    have hzero : U = 0 ↔ q = 0 := by
      have := mul_le_mul_of_nonneg_right h10 hq
      unfold Within at hlocal
      constructor <;> intro heq <;> grind only
    have hm := mul_le_mul_of_nonneg_right h10 hq
    have ha := hlocal.1
    have hb := hlocal.2
    exact ⟨hq, by grind only, by grind only, hlocal.weaken (by grind only), hzero⟩
  · have hbig : 1 < 100000000*U := by
      by_cases hl : 100000000*U ≤ 1
      · exact False.elim (hlow (cap_entry L s t hsmall hl hdef (hex (by grind only))))
      · grind only
    have hm := mul_le_mul_of_nonneg_right (show 1 ≤ 1000*(h+q) by grind only) hq
    refine ⟨hq, by grind only, by grind only, ?_, ?_⟩
    · unfold Within
      grind only
    · grind only

end Capped

/-! ## Passing to minima

Only order inequalities are used once two minimizers have been chosen.
In particular, the lower quadratic bound need not be globally monotone.
-/

theorem mul_bounds {a b c d : R} (hab : a ≤ b) (hcd : c ≤ d)
    (ha : 0 ≤ a) (hd : 0 ≤ d) : a*c ≤ b*d :=
  Std.le_trans (mul_le_mul_of_nonneg_left hcd ha) (mul_le_mul_of_nonneg_right hab hd)

theorem relative_minima {X : Type} (U Q : X → R) (x y : X)
    (hU : ∀ a, U x ≤ U a) (hQ : ∀ a, Q y ≤ Q a)
    {h K : R} (hh : 0 ≤ h) (hK : 1 ≤ K) (hq : ∀ a, 0 ≤ Q a)
    (hcompare : ∀ a, U a ≤ K * Q a ∧ Q a ≤ K * U a)
    (hrelative : ∀ a, Within (U a) (Q a) (K*(h+Q a)*Q a)) :
    U x ≤ K*Q y ∧ Q y ≤ K*U x ∧ Within (U x) (Q y) (K^5*(h+Q y)*Q y) := by
  have h₁ := Std.le_trans (hU y) (hcompare y).1
  have h₂ := Std.le_trans (hQ x) (hcompare x).2
  have hk : 0 ≤ K := by grind only
  have h3 := mul_le_mul_of_nonneg_left h₁ hk
  have h4 := (hcompare x).2
  have h5 := hq y
  have h6 := hq x
  have h7 : 1 ≤ K^2 := by
    have := mul_nonneg (show 0 ≤ K-1 by grind only) (show 0 ≤ 1+K by grind only)
    grind only
  have h8 := mul_le_mul_of_nonneg_right h7 hh
  have lift (a : X) (hqa : Q a ≤ K^2*Q y) :
      K*(h+Q a)*Q a ≤ K^5*(h+Q y)*Q y := by
    have h9 := hq a
    have h10 := mul_bounds (show h+Q a ≤ K^2*(h+Q y) by grind only) hqa
      (show 0 ≤ h+Q a by grind only) (show 0 ≤ K^2*Q y by grind only)
    have := mul_le_mul_of_nonneg_left h10 hk
    grind only
  have hu := lift y (by have := mul_le_mul_of_nonneg_right h7 h5; grind only)
  have hl := lift x (by grind only)
  have hr := (hrelative x).2
  have hs := (hrelative y).1
  have hx := hU y
  have hy := hQ x
  exact ⟨h₁, h₂, by unfold Within; grind only⟩

/-! ## Enlarged height matrix

The completion matrix has an identity block and one rank-one block.
The maps extendBy and compress below are P and its transpose. Testing
on nonnegative real vectors suffices for a symmetric nonnegative matrix.
-/

namespace Completion

def both (K : List κ) (L : List ι) : List (κ ⊕ ι) :=
  (K.map Sum.inl) ++ (L.map Sum.inr)

def extendBy (K : List κ) (a : κ → R) (b : ι → R) (x : κ → R) : κ ⊕ ι → R
  | .inl i => x i
  | .inr j => b j * realDot K a x

def compress (L : List ι) (a : κ → R) (b : ι → R) (z : κ ⊕ ι → R) (i : κ) : R :=
  z (.inl i) + a i * realDot L b (fun j => z (.inr j))

def quadratic (K : List κ) (H : κ → κ → R) (x : κ → R) : R :=
  realDot K x (fun j => realDot K x (fun i => H i j))

section Algebra

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem dot_both (K : List κ) (L : List ι) (x y : κ ⊕ ι → R) :
    realDot (both K L) x y =
      realDot K (fun i => x (.inl i)) (fun i => y (.inl i)) +
      realDot L (fun j => x (.inr j)) (fun j => y (.inr j)) := by
  unfold realDot both
  rw [total_append, ← total_map, ← total_map]

theorem dot_scale (K : List κ) (x y : κ → R) (c : R) :
    realDot K x (fun i => y i * c) = realDot K x y * c := by
  unfold realDot
  rw [← total_mul_right]
  apply total_congr
  intro i
  grind only

theorem dot_linear (K : List κ) (x y a : κ → R) (c : R) :
    realDot K (fun i => x i + a i * c) y = realDot K x y + c * realDot K a y := by
  unfold realDot
  rw [← total_mul, ← total_add]
  apply total_congr
  intro i
  grind only

theorem transpose (K : List κ) (L : List ι) (a : κ → R) (b : ι → R)
    (z : κ ⊕ ι → R) (x : κ → R) :
    realDot (both K L) z (extendBy K a b x) = realDot K (compress L a b z) x := by
  rw [dot_both]
  simp only [extendBy, dot_scale]
  rw [realDot_symm L (fun j => z (.inr j)) b]
  exact (dot_linear K (fun i => z (.inl i)) x a (realDot L b (fun j => z (.inr j)))).symm

theorem norm_extend (K : List κ) (L : List ι) (a : κ → R) (b : ι → R) (x : κ → R) :
    realDot (both K L) (extendBy K a b x) (extendBy K a b x) =
      realDot K x x + (realDot K a x)^2 * realDot L b b := by
  rw [dot_both]
  simp only [extendBy]
  apply congrArg (realDot K x x + ·)
  unfold realDot
  rw [← total_mul]
  apply total_congr
  intro i
  grind only

theorem dot_swap (A : List ι) (B : List κ) (x : ι → R) (y : κ → R) (M : ι → κ → R) :
    realDot A x (fun i => realDot B y (M i)) =
      realDot B y (fun j => realDot A x (fun i => M i j)) := by
  unfold realDot
  simp only [← total_mul]
  rw [total_swap A B (fun i j => x i * (y j * M i j))]
  apply total_congr
  intro j
  apply total_congr
  intro i
  grind only

end Algebra

theorem dot_nonneg (K : List κ) (x : κ → R) : 0 ≤ realDot K x x := by
  apply total_nonneg
  intro i
  have := sq_nonneg (a := x i)
  grind only

theorem real_cauchy (K : List κ) (x y : κ → R) :
    (realDot K x y)^2 ≤ realDot K x x * realDot K y y := by
  let r (f : κ → R) (i : κ) : Plane R := (f i, 0)
  have hr (f : κ → R) : norm2 K (r f) = realDot K f f := by
    apply total_congr
    intro i
    simp only [r, sq]
    grind only
  have hi : inner K (r x) (r y) = (realDot K x y,0) := by
    apply Prod.ext
    · simp only [inner, realDot]
      apply total_congr
      intro i
      simp only [dot, r]
      grind only
    · simp only [inner]
      rw [← total_zero (R := R) K]
      apply total_congr
      intro i
      simp only [r]
      grind only
  have h := cauchy K (r x) (r y)
  rw [hi, hr, hr] at h
  simp only [sq] at h
  grind only

theorem compress_norm (K : List κ) (L : List ι) (a : κ → R) (b : ι → R)
    (hsize : 16 * realDot K a a * realDot L b b ≤ 9) (z : κ ⊕ ι → R) :
    let y := compress L a b z
    16 * realDot K y y ≤ 25 * realDot (both K L) z z := by
  intro y
  have ha := dot_nonneg K y
  have hb := dot_nonneg L b
  have hc := dot_nonneg (both K L) z
  have hmul := mul_le_mul_of_nonneg_right (real_cauchy K a y) hb
  have hdim := mul_le_mul_of_nonneg_right hsize ha
  have hP : 16 * realDot (both K L) (extendBy K a b y) (extendBy K a b y) ≤
      25 * realDot K y y := by
    rw [norm_extend]
    grind only
  have hQ := real_cauchy (both K L) z (extendBy K a b y)
  rw [transpose] at hQ
  change (realDot K y y)^2 ≤ _ at hQ
  have hR := mul_le_mul_of_nonneg_left hP hc
  by_cases hu : 16 * realDot K y y ≤ 25 * realDot (both K L) z z
  · exact hu
  have := mul_pos (show 0 < realDot K y y by grind only)
    (show 0 < 16 * realDot K y y - 25 * realDot (both K L) z z by grind only)
  grind only

theorem dot_mono (K : List κ) {x y z : κ → R} (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ i, y i ≤ z i) : realDot K x y ≤ realDot K x z :=
  total_mono _ (fun i => mul_le_mul_of_nonneg_left (hy i) (hx i))

theorem compression_pos (L : List ι) {a : κ → R} {b : ι → R} {z : κ ⊕ ι → R}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (hz : ∀ u, 0 ≤ z u) :
    ∀ i, 0 ≤ compress L a b z i := by
  intro i
  have hn : 0 ≤ realDot L b (fun j => z (.inr j)) :=
    total_nonneg _ fun j => mul_nonneg (hb j) (hz _)
  have := mul_nonneg (ha i) hn
  have := hz (.inl i)
  unfold compress
  grind only

/-- One use of the height comparison for a new first index.
The second index may be new as well. -/
theorem column_bound (K : List κ) (L : List ι) (a : κ → R) (b : ι → R)
    (H : κ ⊕ ι → κ ⊕ ι → R)
    (hnew : ∀ β j, H (.inr β) j ≤ b β * realDot K a (fun i => H (.inl i) j))
    (z : κ ⊕ ι → R) (hz : ∀ i, 0 ≤ z i) (j : κ ⊕ ι) :
    realDot (both K L) z (fun i => H i j) ≤
      realDot K (compress L a b z) (fun i => H (.inl i) j) := by
  rw [← transpose]
  apply dot_mono _ hz
  intro i
  cases i with
  | inl i => exact Std.le_refl _
  | inr β => exact hnew β j

/-- Two applications of the column bound and one transpose give the
comparison of quadratic forms. Only the enlarged matrix is needed. -/
theorem dominate (K : List κ) (L : List ι) (a : κ → R) (b : ι → R)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (H : κ ⊕ ι → κ ⊕ ι → R) (hsym : ∀ i j, H i j = H j i)
    (hnew : ∀ β j, H (.inr β) j ≤ b β * realDot K a (fun i => H (.inl i) j))
    (z : κ ⊕ ι → R) (hz : ∀ i, 0 ≤ z i) :
    quadratic (both K L) H z ≤
      quadratic K (fun i j => H (.inl i) (.inl j)) (compress L a b z) := by
  let y := compress L a b z
  let N := both K L
  have hy : ∀ i, 0 ≤ y i := compression_pos L ha hb hz
  have h₁ : quadratic N H z ≤ realDot N z (fun j => realDot K y (fun i => H (.inl i) j)) :=
    dot_mono _ hz (column_bound K L a b H hnew z hz)
  rw [dot_swap N K z y (fun j i => H (.inl i) j)] at h₁
  apply Std.le_trans h₁
  apply dot_mono K hy
  intro j
  have hfun : (fun i => H (.inl j) i) = (fun i => H i (.inl j)) :=
    funext fun i => hsym _ _
  rw [hfun]
  exact column_bound K L a b H hnew z hz _

/-- The bound 25/16 for every nonnegative test. For the height matrix take
a_i = d_i on I and zero elsewhere, b_β = c d_β / J for new β. -/
theorem matrix_bound (K : List κ) (L : List ι) (a : κ → R) (b : ι → R)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hsize : 16 * realDot K a a * realDot L b b ≤ 9)
    (H : κ ⊕ ι → κ ⊕ ι → R) (hsym : ∀ i j, H i j = H j i)
    (hnew : ∀ β j, H (.inr β) j ≤ b β * realDot K a (fun i => H (.inl i) j))
    {T : R} (ht : 0 ≤ T)
    (hT : ∀ x, (∀ i, 0 ≤ x i) →
      quadratic K (fun i j => H (.inl i) (.inl j)) x ≤ T * realDot K x x)
    (z : κ ⊕ ι → R) (hz : ∀ i, 0 ≤ z i) :
    16 * quadratic (both K L) H z ≤ 25 * T * realDot (both K L) z z := by
  have h := dominate K L a b ha hb H hsym hnew z hz
  have h₁ := hT _ (compression_pos L ha hb hz)
  have h₂ := mul_le_mul_of_nonneg_left (compress_norm K L a b hsize z) ht
  grind only

/-- Numerical verification of the rank-one norm condition from retention.
Here B is the squared norm of the new column b. -/
theorem rank_one_size {M J c B : R} (hpos : 0 < J) (hJ : J ≤ M) (hret : 9*M ≤ 10*J)
    (hc : c*(2*J-M) = 2*J) (hB : B*J^2 = c^2*(M-J)) :
    16*J*B ≤ 9 := by
  have h₁ : 0 ≤ c := by
    by_cases h : 0 ≤ c
    · exact h
    have := mul_pos (show 0 < -c by grind only) (show 0 < 2*J-M by grind only)
    grind only
  have h₂ : 4*c ≤ 9 := by
    by_cases h : 4*c ≤ 9
    · exact h
    have := mul_pos (show 0 < 4*c-9 by grind only) (show 0 < 2*J-M by grind only)
    grind only
  have h₃ := mul_nonneg (show 0 ≤ 9-4*c by grind only) (show 0 ≤ 9+4*c by grind only)
  have h₄ := mul_le_mul_of_nonneg_right (show 16*c^2 ≤ 81 by grind only)
    (show 0 ≤ M-J by grind only)
  by_cases h : 16*J*B ≤ 9
  · exact h
  have := mul_pos (show 0 < 16*J*B-9 by grind only) hpos
  grind only

end Completion

/-! ## Two-row test with non-real coordinates

A rational unitary matrix with rows (24, 7i)/25 and (7i, 24)/25.
With the first row erased, the full line has zero energy. Keeping only
the first column gives loss 49/625 on the same mask.
-/

namespace Test

def indices : List Bool := [false, true]
def C (i : Bool) : Bool := !i
def weight (_ : Bool) : Rat := 1
def row (i j : Bool) : Plane Rat :=
  if i = j then (24/25,0) else (0,7/25)
def line := row false
def first (j : Bool) : Plane Rat := if j then (0,0) else (1,0)

theorem two_gram (b : Bool → Plane Rat) :
    full indices weight (fun i => inner indices b (row i)) = norm2 indices b := by
  simp [indices, full, weight, row, norm2, inner, dot, sq, total_cons, total_nil]
  grind

theorem two_frame (z : Rat) : CosetFrame indices indices weight row C line z z 0 := by
  constructor
  · intro i
    unfold weight
    grind
  · simp [indices, norm2, total_cons, total_nil, sq, line, row]
    grind
  · intro i
    cases i <;> simp [indices, norm2, total_cons, total_nil, sq, row] <;> grind
  · intro i
    cases i <;> simp [indices, C, inner, total_cons, total_nil, sq, dot, line, row] <;> grind
  · intro b
    rw [two_gram]
    unfold Within
    grind

theorem missing_example :
    score indices indices weight C C line first = 49/625 ∧
    sampleEnergy indices indices weight row C first = 49/625 := by
  simp [score, sampleEnergy, indices, first, weight, C, keep, line, row, inner, sq, dot,
    mass, energy, total_cons, total_nil]
  grind

theorem missing_application :
    let q := score indices indices weight C C line first
    Within (sampleEnergy indices indices weight row C first) q (7*(0+0+q)*q) := by
  apply (two_frame (576/625)).relative C C first
    (σ := 0)
  · simp [norm2, indices, first, total_cons, total_nil, sq]
    grind
  · intro i
    cases i <;> simp [C, first]
  · simp [indices, norm2, total_cons, total_nil, sq, restrictTo, line, row, C]
    grind
  · grind
  · grind
  · grind
  · grind
  · simp [mass, weight, indices, C, total_cons, total_nil]
    grind
  · rw [missing_example.1]
    grind

theorem exact_erasure :
    score indices indices weight C C line line = 0 ∧
    sampleEnergy indices indices weight row C line = 0 := by
  simp [score, sampleEnergy, indices, weight, C, keep, line, row, inner, sq, dot,
    mass, energy, total_cons, total_nil]
  grind

/-- A nontrivial proper subgroup and its other coset in the Klein four group. -/
def klein : FiniteGroup (Bool × Bool) where
  one := (false,false)
  mul x y := (x.1 ^^ y.1, x.2 ^^ y.2)
  inv x := x
  assoc _ _ _ := Prod.ext (Bool.xor_assoc _ _ _) (Bool.xor_assoc _ _ _)
  one_mul _ := Prod.ext (Bool.false_xor _) (Bool.false_xor _)
  mul_one _ := Prod.ext (Bool.xor_false _) (Bool.xor_false _)
  inv_mul _ := Prod.ext (Bool.xor_self _) (Bool.xor_self _)
  mul_inv _ := Prod.ext (Bool.xor_self _) (Bool.xor_self _)
  elems := [(false,false),(false,true),(true,false),(true,true)]
  nodup := by simp
  covers := by rintro ⟨a,b⟩; cases a <;> cases b <;> simp

def basis (x : Bool × Bool) (i : Bool) : Plane Rat :=
  if i = x.1 then (1,0) else (0,0)

def level (x : Bool × Bool) : Rat := if x.1 then 1 else 0

theorem basis_inner (x y : Bool × Bool) :
    sq (inner indices (basis x) (basis y)) = if x.1 = y.1 then 1 else 0 := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  cases a <;> cases c <;> simp [basis, indices, sq, dot, inner, total_cons, total_nil] <;> grind

theorem level_near (x : Bool × Bool) : Near level x ↔ x.1 = true := by
  unfold Near level
  cases x.1 <;> simp <;> grind

theorem klein_diff : klein.diff (Near level) = (fun h => h.1 = false) := by
  funext h
  apply propext
  constructor
  · rintro ⟨x,hx,hy⟩
    rw [level_near] at hx hy
    change (h.1 ^^ x.1) = true at hy
    rw [hx] at hy
    simpa using hy
  · intro h₁
    refine ⟨(true,false), (level_near _).mpr rfl, (level_near _).mpr ?_⟩
    change (h.1 ^^ true) = true
    rw [h₁]
    rfl

/-- The two sample points meet the moment tests with zero error.
The erased row is the point over true. The extracted coset is the
nonidentity coset of the subgroup with first coordinate false. -/
theorem klein_inverse :
    ∃ g, g.1 = true ∧ Extracted klein level (fun h => h.1 = false) g := by
  have hu (x : Bool × Bool) : norm2 indices (basis x) = 1 := by
    rcases x with ⟨a,b⟩
    cases a <;> simp [indices, norm2, basis, sq, total_cons, total_nil] <;> grind
  have hr (x y g : Bool × Bool) :
      sq (inner indices (basis (klein.mul x g)) (basis (klein.mul y g))) =
      sq (inner indices (basis x) (basis y)) := by
    rw [basis_inner, basis_inner]
    change (if (x.1 ^^ g.1) = (y.1 ^^ g.1) then (1:Rat) else 0) = _
    cases x.1 <;> cases y.1 <;> cases g.1 <;> rfl
  have hP : (fun x => sq (inner indices (basis x) (basis (true,false)))) = level := by
    funext x
    rw [basis_inner]
    rfl
  have h := unit_orbit_inverse klein indices basis (basis (true,false)) (hu _) hu hr
    indices (w := weight) (by intro i; unfold weight; grind) (fun i => (i,false))
    (fun i => i) (e := 0) (σ := 0) (by
      simp [mass, weight, indices, total_cons, total_nil]
      grind)
  rw [hP] at h
  have he : ∃ g, Extracted klein level (klein.diff (Near level)) g := by
    apply h
    · intro a x
      change (if (a.1 ^^ x.1 ^^ a.1) then (1:Rat) else 0) = if x.1 then 1 else 0
      cases a.1 <;> cases x.1 <;> rfl
    · simp [level, klein, total_cons, total_nil]; grind
    · simp [Within, level, weight, indices, total_cons, total_nil]; grind
    · simp [Within, level, weight, indices, klein, total_cons, total_nil]; grind
    · simp [residual, level, weight, indices, total_cons, total_nil]; grind
  rw [klein_diff] at he
  obtain ⟨g,hg⟩ := he
  exact ⟨g, (level_near g).mp hg.representative, hg⟩

end Test

end PrimeErasure
