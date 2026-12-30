import Init

/-!
# Finite separation of two divisors

Only Lean's implicit Init import is used. Heights are ticks on a grid.
Point identifiers are separate from heights. Aggregate the multiplicities
at each complex point before entering it in the list of points.

The finite weighted sampling theorem is independent of the arithmetic.
The application to component counts uses the same sample for both shifts.
-/

set_option autoImplicit false

namespace ZetaSeparation

section Sums

variable {α β : Type}

def total (xs : List α) (f : α → Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: ys => f x + total ys f

@[simp] theorem total_nil (f : α → Nat) : total [] f = 0 := rfl

@[simp] theorem total_cons (x : α) (xs : List α) (f : α → Nat) :
    total (x :: xs) f = f x + total xs f := rfl

theorem total_mono {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem total_congr {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x = g x) : total xs f = total xs g :=
  Nat.le_antisymm (total_mono fun x hx => Nat.le_of_eq (h x hx))
    (total_mono fun x hx => Nat.le_of_eq (h x hx).symm)

theorem total_add (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total_cons, ih]; omega

theorem total_const (xs : List α) (k : Nat) :
    total xs (fun _ => k) = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem total_mul_left (xs : List α) (k : Nat) (f : α → Nat) :
    total xs (fun x => k * f x) = k * total xs f := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

theorem total_mul_right (xs : List α) (f : α → Nat) (k : Nat) :
    total xs (fun x => f x * k) = total xs f * k := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_mul]

theorem total_swap (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) =
      total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [total_const]
  | cons x xs ih => simp only [total_cons, ih, total_add]

theorem term_le_total {x : α} {xs : List α} (hx : x ∈ xs) (f : α → Nat) :
    f x ≤ total xs f := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rw [total_cons]
    rcases List.mem_cons.mp hx with h | h
    · subst a
      omega
    · have := ih h
      omega

def square (n : Nat) := n * n

theorem le_of_square_le {x y : Nat} (h : square x ≤ square y) : x ≤ y := by
  exact Nat.le_of_not_gt (fun h' => Nat.not_le_of_lt (Nat.mul_self_lt_mul_self h') h)

theorem twice_product (x y : Nat) : 2 * (x * y) ≤ square x + square y := by
  rcases Nat.le_total x y with h | h
  · obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [square, Nat.mul_add, Nat.add_mul, Nat.mul_comm z x]
    omega
  · obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [square, Nat.mul_add, Nat.add_mul, Nat.mul_comm z y]
    omega

/-- Finite Cauchy inequality against the constant vector. -/
theorem square_total_le (xs : List α) (f : α → Nat) :
    square (total xs f) ≤ xs.length * total xs (fun x => square (f x)) := by
  have h :
      total xs (fun x => total xs (fun y => 2 * (f x * f y))) ≤
      total xs (fun x => total xs (fun y => square (f x) + square (f y))) :=
    total_mono fun x _ => total_mono fun y _ => twice_product (f x) (f y)
  simp only [total_mul_left, total_mul_right, total_add, total_const] at h
  unfold square at *
  omega

theorem total_filter_le (xs : List α) (p : α → Bool) (f : α → Nat) :
    total (xs.filter p) f ≤ total xs f := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.filter_cons, total_cons]
    split
    · rw [total_cons]
      omega
    · omega

/-- The cost of discarded samples pays for their weight. -/
theorem discarded_cost (xs : List α) (w err : α → Nat) (cut : Nat) :
    cut * total xs w ≤
    cut * total (xs.filter fun x => decide (err x ≤ cut)) w +
      total xs (fun x => w x * err x) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : err x ≤ cut
    · simp only [List.filter_cons, decide_eq_true h, ite_true, total_cons, Nat.mul_add]
      omega
    · have hx : cut * w x ≤ w x * err x := by
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_left _ (by omega)
      simp only [List.filter_cons, decide_eq_false h, Bool.false_eq_true, ite_false,
        total_cons, Nat.mul_add]
      omega

theorem good_length (xs : List α) (w err : α → Nat) {cut : Nat} (hc : 0 < cut)
    (hm : 2 * total xs (fun x => w x * err x) ≤ cut * total xs w) :
    square (total xs w) ≤
      (4 * total xs (fun x => square (w x))) *
        (xs.filter fun x => decide (err x ≤ cut)).length := by
  let ok := fun x => decide (err x ≤ cut)
  have h := discarded_cost xs w err cut
  have hw : total xs w ≤ 2 * total (xs.filter ok) w := by
    apply Nat.le_of_mul_le_mul_left _ hc
    rw [← Nat.mul_assoc, Nat.mul_comm cut 2, Nat.mul_assoc]
    unfold ok
    omega
  have hcs := square_total_le (xs.filter ok) w
  have he := total_filter_le xs ok (fun x => square (w x))
  calc
    square (total xs w) ≤ square (2 * total (xs.filter ok) w) :=
      Nat.mul_self_le_mul_self hw
    _ = 4 * square (total (xs.filter ok) w) := by
      unfold square
      rw [Nat.mul_mul_mul_comm]
    _ ≤ 4 * ((xs.filter ok).length * total xs (fun x => square (w x))) :=
      Nat.mul_le_mul_left _ (Nat.le_trans hcs (Nat.mul_le_mul_left _ he))
    _ = _ := by rw [Nat.mul_comm (xs.filter ok).length, Nat.mul_assoc]

end Sums

section Packing

def Spaced (span : Nat) (ts : List Nat) : Prop :=
  ts.Pairwise fun t u => t + span ≤ u

/-- No more than one sample per integer tick in a half-open range. -/
theorem grid_bound {ts : List Nat} {a b : Nat} (hab : a ≤ b)
    (hs : ts.Pairwise (· < ·)) (hr : ∀ t ∈ ts, a ≤ t ∧ t < b) :
    a + ts.length ≤ b := by
  induction ts generalizing a with
  | nil => simpa using hab
  | cons t ts ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    obtain ⟨ha, hb⟩ := hr t (by simp)
    have hu : t + 1 + ts.length ≤ b :=
      ih hb htail (fun u hu => ⟨hhead u hu, (hr u (by simp [hu])).2⟩)
    rw [List.length_cons]
    omega

/-- Greedy packing. Select the first start and skip the rest of its span. -/
theorem pack (span : Nat) (hspan : 0 < span) (ts : List Nat)
    (hs : ts.Pairwise (· < ·)) :
    ∃ us : List Nat, (∀ t ∈ us, t ∈ ts) ∧ Spaced span us ∧
      ts.length ≤ span * us.length := by
  cases ts with
  | nil => exact ⟨[], by simp, by simp [Spaced], by simp⟩
  | cons t ts =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    let far := fun u : Nat => decide (t + span ≤ u)
    let near := fun u => !(far u)
    have skip : t + 1 + (ts.filter near).length ≤ t + span := by
      apply grid_bound (by omega) (htail.filter near)
      intro u hu
      obtain ⟨hu, hn⟩ := List.mem_filter.mp hu
      have hlt : ¬t + span ≤ u := by simpa [near, far] using hn
      exact ⟨hhead u hu, by omega⟩
    have count : (ts.filter far).length + (ts.filter near).length = ts.length := by
      simpa only [List.length_append, near] using (List.filter_append_perm far ts).length_eq
    have shorter : (ts.filter far).length < (t :: ts).length := by
      rw [List.length_cons]
      omega
    obtain ⟨us, hsub, hsep, hsize⟩ :=
      pack span hspan (ts.filter far) (htail.filter far)
    refine ⟨t :: us, ?_, List.pairwise_cons.mpr ⟨?_, hsep⟩, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with he | he
      · exact List.mem_cons.mpr (.inl he)
      · exact List.mem_cons.mpr (.inr (List.mem_filter.mp (hsub u he)).1)
    · intro u hu
      exact of_decide_eq_true (List.mem_filter.mp (hsub u hu)).2
    · rw [List.length_cons, List.length_cons, Nat.mul_succ]
      omega
termination_by ts.length

def energy (ts : List Nat) (w : Nat → Nat) : Nat :=
  total ts (fun t => square (w t))

/-- Explicit lower bound with no rounding loss. -/
def Numerous (ts : List Nat) (w : Nat → Nat) (span : Nat) (us : List Nat) : Prop :=
  square (total ts w) ≤ 4 * energy ts w * span * us.length

theorem Numerous.lower {ts us : List Nat} {span : Nat} {w : Nat → Nat}
    (h : Numerous ts w span us) :
    square (total ts w) / (4 * energy ts w * span) ≤ us.length :=
  Nat.div_le_of_le_mul h

theorem Numerous.nonempty {ts us : List Nat} {span : Nat} {w : Nat → Nat}
    (h : Numerous ts w span us) (hw : 0 < total ts w) : 0 < us.length := by
  have hp : 0 < square (total ts w) := Nat.mul_pos hw hw
  unfold Numerous at h
  cases us with
  | nil => simp at h; omega
  | cons t us => simp

/-- From a single global moment estimate to simultaneously good, separated starts. -/
theorem sample_many (ts : List Nat) (w err : Nat → Nat) {cut span : Nat}
    (hs : ts.Pairwise (· < ·)) (hc : 0 < cut) (hlen : 0 < span)
    (hm : 2 * total ts (fun t => w t * err t) ≤ cut * total ts w) :
    ∃ us : List Nat, Spaced span us ∧ Numerous ts w span us ∧
      ∀ t ∈ us, t ∈ ts ∧ err t ≤ cut := by
  let ok := fun t => decide (err t ≤ cut)
  obtain ⟨us, hsub, hsep, hsize⟩ := pack span hlen (ts.filter ok) (hs.filter ok)
  refine ⟨us, hsep, ?_, ?_⟩
  · unfold Numerous energy
    rw [Nat.mul_assoc (4 * _)]
    exact Nat.le_trans (good_length ts w err hc hm) (Nat.mul_le_mul_left _ hsize)
  · intro t ht
    have h := List.mem_filter.mp (hsub t ht)
    exact ⟨h.1, of_decide_eq_true h.2⟩

end Packing

/-- A half-open interval [start, start + width) in integer height coordinates. -/
structure Box where
  start : Nat
  width : Nat

def Box.has (I : Box) (u : Nat) : Prop := I.start ≤ u ∧ u < I.start + I.width

instance (I : Box) (u : Nat) : Decidable (I.has u) := by
  simp only [Box.has]
  infer_instance

def Box.sub (I J : Box) : Prop :=
  J.start ≤ I.start ∧ I.start + I.width ≤ J.start + J.width

def Box.shift (I : Box) (d : Nat) : Box := ⟨I.start + d, I.width⟩

theorem Box.shift_has (I : Box) (d u : Nat) :
    (I.shift d).has (u + d) ↔ I.has u := by
  simp only [Box.shift, Box.has]
  omega

theorem Spaced.disjoint {span : Nat} {ts : List Nat} (hs : Spaced span ts) :
    ts.Pairwise (fun t u => ∀ h, ¬ ((Box.mk t span).has h ∧ (Box.mk u span).has h)) := by
  apply List.Pairwise.imp _ hs
  intro t u htu h
  simp only [Box.has]
  omega

structure Spectrum (α : Type) where
  points : List α
  height : α → Nat

section Divisors

variable {α : Type} (s : Spectrum α)

def mass (a : α → Nat) (I : Box) : Nat :=
  total s.points (fun x => if I.has (s.height x) then a x else 0)

theorem mass_mono {a b : α → Nat} {I J : Box}
    (hab : ∀ x ∈ s.points, a x ≤ b x) (hIJ : I.sub J) :
    mass s a I ≤ mass s b J := by
  apply total_mono
  intro x hx
  have h := hab x hx
  have himp : I.has (s.height x) → J.has (s.height x) := by
    unfold Box.sub at hIJ
    unfold Box.has
    omega
  by_cases hi : I.has (s.height x)
  · simpa only [ite_eq_left hi, ite_eq_left (himp hi)] using h
  · simp [hi]

theorem mass_add (a b : α → Nat) (I : Box) :
    mass s (fun x => a x + b x) I = mass s a I + mass s b I := by
  unfold mass
  rw [← total_add]
  apply total_congr
  intro x _
  split <;> simp

def Allowed (a b q : α → Nat) : Prop :=
  ∀ x ∈ s.points, q x ≤ a x ∧ q x ≤ b x

theorem Allowed.swap {a b q : α → Nat} (h : Allowed s a b q) :
    Allowed s b a q :=
  fun x hx => ⟨(h x hx).2, (h x hx).1⟩

def part (a b q : α → Nat) (x : α) : Nat := (a x - q x) - (b x - q x)

theorem part_exact {a b q : α → Nat} (hq : Allowed s a b q) {x : α}
    (hx : x ∈ s.points) : part a b q x = a x - b x := by
  have := hq x hx
  unfold part
  omega

theorem part_survives (a b q : α → Nat) (I : Box) :
    mass s (part a b q) I ≤ mass s (fun x => a x - q x) I :=
  mass_mono s (fun _ _ => Nat.sub_le _ _) ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem cancel_identity {a b q : α → Nat} (hq : Allowed s a b q) (I : Box) :
    mass s (part a b q) I + mass s b I =
      mass s (part b a q) I + mass s a I := by
  rw [← mass_add, ← mass_add]
  unfold mass
  apply total_congr
  intro x hx
  simp only [part_exact s hq hx, part_exact s (Allowed.swap s hq) hx]
  split <;> omega

theorem cancel_net {a b q : α → Nat} {H : Nat} {I : Box}
    (hq : Allowed s a b q) (h : mass s b I + H ≤ mass s a I) :
    mass s (part b a q) I + H ≤ mass s (part a b q) I := by
  have := cancel_identity s hq I
  omega

/-- Both net inequalities in ordered, separate boxes and both masses in their span. -/
structure Opposite (a b q : α → Nat) (I : Box) (shift H : Nat) : Prop where
  separated : I.start + I.width < (I.shift shift).start
  first : mass s (part b a q) I + H ≤ mass s (part a b q) I
  last : mass s (part a b q) (I.shift shift) + H ≤ mass s (part b a q) (I.shift shift)
  positive : H ≤ mass s (part a b q) ⟨I.start, shift + I.width⟩
  negative : H ≤ mass s (part b a q) ⟨I.start, shift + I.width⟩

theorem ordered_of_net {a b : α → Nat} {I : Box} {shift H : Nat}
    (hshift : I.width < shift)
    (h₁ : mass s b I + H ≤ mass s a I)
    (h₂ : mass s a (I.shift shift) + H ≤ mass s b (I.shift shift)) :
    ∀ q, Allowed s a b q → Opposite s a b q I shift H := by
  intro q hq
  have hp := cancel_net s hq h₁
  have hn := cancel_net s (Allowed.swap s hq) h₂
  refine ⟨by simp [Box.shift, hshift], hp, hn, ?_, ?_⟩
  · exact Nat.le_trans (show H ≤ mass s (part a b q) I by omega)
      (mass_mono s (fun _ _ => Nat.le_refl _) (by simp only [Box.sub]; omega))
  · exact Nat.le_trans (show H ≤ mass s (part b a q) (I.shift shift) by omega)
      (mass_mono s (fun _ _ => Nat.le_refl _) (by simp only [Box.sub, Box.shift]; omega))

end Divisors

/-- An unsigned factor on one side of a quotient. Copies are product powers. -/
structure Factor (α : Type) where
  ord : α → Nat
  degree : Nat
  copies : Nat

section Products

variable {α : Type} (s : Spectrum α)

def orderOf (fs : List (Factor α)) (x : α) : Nat :=
  total fs (fun f => f.copies * f.ord x)

def copiesOf (fs : List (Factor α)) : Nat := total fs Factor.copies

def degreeOf (fs : List (Factor α)) : Nat := total fs (fun f => f.copies * f.degree)

theorem mass_product (fs : List (Factor α)) (I : Box) :
    mass s (orderOf fs) I = total fs (fun f => f.copies * mass s f.ord I) := by
  calc
    mass s (orderOf fs) I =
        total s.points (fun x => total fs
          (fun f => f.copies * (if I.has (s.height x) then f.ord x else 0))) := by
      apply total_congr
      intro x _
      by_cases h : I.has (s.height x)
      · simp [h, orderOf]
      · simp [h, total_const]
    _ = _ := by
      rw [total_swap]
      simp only [total_mul_left, mass]

def distance (x y : Nat) : Nat := x - y + (y - x)

/-- Compare each individual count plus `fall` with degree times `base` plus `rise`.
This definition uses no truncated subtraction in the target count. -/
def rowError (fs : List (Factor α)) (I : Box) (base rise fall : Nat) : Nat :=
  total fs (fun f => square (distance (mass s f.ord I + fall) (f.degree * base + rise)))

theorem row_bounds {fs : List (Factor α)} {I : Box} {base rise fall tol : Nat}
    (he : rowError s fs I base rise fall ≤ square tol) :
    degreeOf fs * base + copiesOf fs * rise ≤
        mass s (orderOf fs) I + copiesOf fs * fall + copiesOf fs * tol ∧
    mass s (orderOf fs) I + copiesOf fs * fall ≤
        degreeOf fs * base + copiesOf fs * rise + copiesOf fs * tol := by
  have h : ∀ f ∈ fs, distance (mass s f.ord I + fall) (f.degree * base + rise) ≤ tol := by
    intro f hf
    apply le_of_square_le
    unfold rowError at he
    exact Nat.le_trans (term_le_total hf (fun g =>
      square (distance (mass s g.ord I + fall) (g.degree * base + rise)))) he
  rw [mass_product]
  unfold copiesOf degreeOf
  simp only [← total_mul_right, ← total_add]
  constructor
  · apply total_mono
    intro f hf
    have hx := h f hf
    unfold distance at hx
    simp only [Nat.mul_assoc, ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  · apply total_mono
    intro f hf
    have hx := h f hf
    unfold distance at hx
    simp only [Nat.mul_assoc, ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)

def gain (A B : List (Factor α)) (amp tol : Nat) : Nat :=
  (copiesOf A + copiesOf B) * (amp - tol)

/-- An arbitrary common divisor may be put back before pointwise cancellation. -/
def withCommon (fs : List (Factor α)) (common : α → Nat) (x : α) : Nat :=
  orderOf fs x + common x

theorem project_net {A B : List (Factor α)} (common : α → Nat)
    {I : Box} {base amp tol : Nat} (ht : tol ≤ amp)
    (hd : degreeOf A = degreeOf B)
    (ha : rowError s A I base amp 0 ≤ square tol)
    (hb : rowError s B I base 0 amp ≤ square tol) :
    mass s (withCommon B common) I + gain A B amp tol ≤
      mass s (withCommon A common) I := by
  have hu := (row_bounds s ha).1
  have hv := (row_bounds s hb).2
  rw [hd] at hu
  simp only [Nat.mul_zero, Nat.add_zero] at hu hv
  have loss := Nat.mul_le_mul_left (copiesOf A + copiesOf B) ht
  rw [Nat.add_mul, Nat.add_mul] at loss
  unfold withCommon gain
  rw [mass_add, mass_add, Nat.mul_sub, Nat.add_mul, Nat.add_mul]
  omega

def patternError (A B : List (Factor α)) (width shift base amp t : Nat) : Nat :=
  let I : Box := ⟨t, width⟩
  rowError s A I base amp 0 + rowError s B I base 0 amp +
    rowError s A (I.shift shift) base 0 amp + rowError s B (I.shift shift) base amp 0

theorem one_pattern {A B : List (Factor α)} {t width shift base amp tol : Nat}
    (hshift : width < shift) (ht : tol ≤ amp) (hd : degreeOf A = degreeOf B)
    (he : patternError s A B width shift base amp t ≤ square tol) :
    ∀ common q, Allowed s (withCommon A common) (withCommon B common) q →
      Opposite s (withCommon A common) (withCommon B common) q
        ⟨t, width⟩ shift (gain A B amp tol) := by
  intro common
  simp only [patternError] at he
  apply ordered_of_net s hshift
  · apply project_net s common (base := base) ht hd <;> omega
  · have hswap : gain A B amp tol = gain B A amp tol := by
      unfold gain
      rw [Nat.add_comm]
    rw [hswap]
    apply project_net s common (base := base) ht hd.symm <;> omega

end Products

section Main

variable {α : Type}

/-- A family in one block. The starts are sorted with disjoint spans.
The last field gives the explicit real-ratio bound after cross multiplication. -/
structure Packed (lo hi span : Nat) (ts : List Nat) (w : Nat → Nat)
    (us : List Nat) : Prop where
  fromSamples : ∀ t ∈ us, t ∈ ts
  inBlock : ∀ t ∈ us, lo ≤ t ∧ t + span ≤ hi
  separated : Spaced span us
  nonempty : 0 < us.length
  numerous : Numerous ts w span us

theorem Packed.at_least {lo hi span : Nat} {ts us : List Nat} {w : Nat → Nat}
    (h : Packed lo hi span ts w us) {k : Nat}
    (hk : 4 * energy ts w * span * k < square (total ts w)) : k + 1 ≤ us.length := by
  have hn := h.numerous
  unfold Numerous at hn
  by_cases hbad : us.length ≤ k
  · have := Nat.mul_le_mul_left (4 * energy ts w * span) hbad
    omega
  · omega

theorem pack_good_samples {ts : List Nat} {w err : Nat → Nat} {lo hi span cut : Nat}
    (hs : ts.Pairwise (· < ·)) (hr : ∀ t ∈ ts, lo ≤ t ∧ t + span ≤ hi)
    (hw : 0 < total ts w) (hlen : 0 < span) (hc : 0 < cut)
    (hm : 2 * total ts (fun t => w t * err t) ≤ cut * total ts w) :
    ∃ us, Packed lo hi span ts w us ∧ ∀ t ∈ us, err t ≤ cut := by
  obtain ⟨us, hsep, hn, hall⟩ := sample_many ts w err hs hc hlen hm
  exact ⟨us, ⟨fun t ht => (hall t ht).1, fun t ht => hr t (hall t ht).1,
    hsep, hn.nonempty hw, hn⟩, fun t ht => (hall t ht).2⟩

/-- Many ordered opposite net excesses from a weighted second moment of
individual component errors, with integer amplitudes, powers and multiplicities.
One list of successful starts serves all common divisors and cancellations. -/
theorem many_opposite (s : Spectrum α) (A B : List (Factor α))
    (ts : List Nat) (w : Nat → Nat) (lo hi width shift base amp tol : Nat)
    (hs : ts.Pairwise (· < ·))
    (hr : ∀ t ∈ ts, lo ≤ t ∧ t + (shift + width) ≤ hi)
    (hw : 0 < total ts w) (hwidth : 0 < width) (hshift : width < shift)
    (hd : degreeOf A = degreeOf B) (hmult : 0 < copiesOf A + copiesOf B)
    (ht : 0 < tol) (hamp : tol < amp)
    (hm : 2 * total ts (fun t => w t * patternError s A B width shift base amp t)
        ≤ square tol * total ts w) :
    0 < gain A B amp tol ∧
    ∃ us, Packed lo hi (shift + width) ts w us ∧
      ∀ t ∈ us, ∀ common q, Allowed s (withCommon A common) (withCommon B common) q →
        Opposite s (withCommon A common) (withCommon B common) q
          ⟨t, width⟩ shift (gain A B amp tol) := by
  have hg : 0 < gain A B amp tol := Nat.mul_pos hmult (by omega)
  obtain ⟨us, hp, he⟩ :=
    pack_good_samples (err := patternError s A B width shift base amp)
      hs hr hw (by omega) (show 0 < square tol from Nat.mul_pos ht ht) hm
  exact ⟨hg, us, hp, fun t h => one_pattern s hshift (Nat.le_of_lt hamp) hd (he t h)⟩

end Main

/-! ## Signed kernel tests

The kernel is the difference of two nonnegative integer functions.
An arbitrary scale can be included in the kernel. Neither test assumes
a bound on the mass of the unwanted sign inside its box.
-/

structure Kernel (α : Type) where
  pos : α → Nat
  neg : α → Nat

section Kernels

variable {α : Type} (s : Spectrum α) (a b : α → Nat)

/-- The signed reading is `reading s a b k` minus `reading s b a k`. -/
def reading (k : Kernel α) : Nat :=
  total s.points (fun x => a x * k.pos x + b x * k.neg x)

/-- Absolute variation times negative kernel everywhere and positive kernel outside. -/
def leakage (I : Box) (k : Kernel α) : Nat :=
  total s.points (fun x => distance (a x) (b x) *
    (k.neg x + if I.has (s.height x) then 0 else k.pos x))

def BoundedOn (I : Box) (k : Kernel α) (cap : Nat) : Prop :=
  ∀ x ∈ s.points, I.has (s.height x) → k.pos x ≤ cap

theorem point_reading (u v p n : Nat) :
    u * p + v * n ≤ v * p + u * n + (u - v) * p + (v - u) * n := by
  have h := Nat.mul_le_mul_right p (show u ≤ v + (u - v) by omega)
  have g := Nat.mul_le_mul_right n (show v ≤ u + (v - u) by omega)
  rw [Nat.add_mul] at h g
  omega

/-- A deterministic localization inequality including arbitrary pointwise removal. -/
theorem localize {I : Box} {k : Kernel α} {cap : Nat} {q : α → Nat}
    (hk : BoundedOn s I k cap) (hq : Allowed s a b q) :
    reading s a b k ≤ reading s b a k + cap * mass s (part a b q) I + leakage s a b I k := by
  unfold reading mass leakage
  rw [← total_mul_left, ← total_add, ← total_add]
  apply total_mono
  intro x hx
  have h := point_reading (a x) (b x) (k.pos x) (k.neg x)
  have hn := Nat.mul_le_mul_right (k.neg x)
    (show b x - a x ≤ distance (a x) (b x) by unfold distance; omega)
  by_cases hi : I.has (s.height x)
  · have hp := Nat.mul_le_mul_left (a x - b x) (hk x hx hi)
    rw [Nat.mul_comm _ cap] at hp
    simp only [ite_eq_left hi, part_exact s hq hx, Nat.add_zero]
    omega
  · have hp := Nat.mul_le_mul_right (k.pos x)
      (show a x - b x ≤ distance (a x) (b x) by unfold distance; omega)
    simp only [ite_eq_right hi, Nat.mul_zero, Nat.add_zero, Nat.mul_add]
    omega

/-- Cost of missing a transform target plus the actual kernel leakage. -/
def testCost (I : Box) (k : Kernel α) (target : Nat) : Nat :=
  distance (reading s a b k) (reading s b a k + target) + leakage s a b I k

theorem mass_of_test {I : Box} {k : Kernel α} {cap H tol : Nat} {q : α → Nat}
    (hc : 0 < cap) (hk : BoundedOn s I k cap) (hq : Allowed s a b q)
    (he : testCost s a b I k (cap * H + tol) ≤ tol) :
    H ≤ mass s (part a b q) I := by
  have := localize s a b hk hq
  apply Nat.le_of_mul_le_mul_left _ hc
  unfold testCost distance at he
  omega

def twoTestError (k : Nat → Kernel α) (width shift target t : Nat) : Nat :=
  let I : Box := ⟨t, width⟩
  square (testCost s a b I (k t) target) +
    square (testCost s b a (I.shift shift) (k (t + shift)) target)

structure BothMasses (q : α → Nat) (I : Box) (shift H : Nat) : Prop where
  separated : I.start + I.width < (I.shift shift).start
  first : H ≤ mass s (part a b q) I
  last : H ≤ mass s (part b a q) (I.shift shift)
  positive : H ≤ mass s (part a b q) ⟨I.start, shift + I.width⟩
  negative : H ≤ mass s (part b a q) ⟨I.start, shift + I.width⟩

theorem both_of_tests {k : Nat → Kernel α} {cap H tol t width shift : Nat}
    (hc : 0 < cap) (hshift : width < shift)
    (h₁ : BoundedOn s ⟨t, width⟩ (k t) cap)
    (h₂ : BoundedOn s ⟨t + shift, width⟩ (k (t + shift)) cap)
    (he : twoTestError s a b k width shift (cap * H + tol) t ≤ square tol) :
    ∀ q, Allowed s a b q → BothMasses s a b q ⟨t, width⟩ shift H := by
  intro q hq
  simp only [twoTestError, Box.shift] at he
  have hp := mass_of_test s a b (H := H) (tol := tol) hc h₁ hq
    (le_of_square_le (by omega))
  have hn := mass_of_test s b a (H := H) (tol := tol) hc h₂ (Allowed.swap s hq)
    (le_of_square_le (by omega))
  refine ⟨by simp [Box.shift, hshift], hp, hn, ?_, ?_⟩
  · exact Nat.le_trans hp (mass_mono s (fun _ _ => Nat.le_refl _)
      (by simp only [Box.sub]; omega))
  · exact Nat.le_trans hn (mass_mono s (fun _ _ => Nat.le_refl _)
      (by simp only [Box.sub]; omega))

/-- Witness points are chosen by their actual orders. Their heights are distinct. -/
def Partners (I : Box) (shift : Nat) : Prop :=
  ∃ x ∈ s.points, ∃ y ∈ s.points, I.has (s.height x) ∧
    (I.shift shift).has (s.height y) ∧ s.height x < s.height y ∧
    b x < a x ∧ a y < b y

theorem mass_witness {u : α → Nat} {I : Box} (hm : 0 < mass s u I) :
    ∃ x ∈ s.points, I.has (s.height x) ∧ 0 < u x := by
  have pick : ∀ xs : List α,
      0 < total xs (fun x => if I.has (s.height x) then u x else 0) →
        ∃ x ∈ xs, I.has (s.height x) ∧ 0 < u x := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro h
      rw [total_cons] at h
      by_cases hh : I.has (s.height x) ∧ 0 < u x
      · exact ⟨x, by simp, hh⟩
      · have hz : (if I.has (s.height x) then u x else 0) = 0 := by
          by_cases hi : I.has (s.height x)
          · rw [ite_eq_left hi]
            have hn : ¬ 0 < u x := fun hu => hh ⟨hi, hu⟩
            omega
          · simp [hi]
        rw [hz, Nat.zero_add] at h
        obtain ⟨y, hy, hv⟩ := ih h
        exact ⟨y, List.mem_cons.mpr (.inr hy), hv⟩
  exact pick s.points hm

theorem BothMasses.partners {q : α → Nat} {I : Box} {shift H : Nat}
    (h : BothMasses s a b q I shift H) (hH : 0 < H) : Partners s a b I shift := by
  obtain ⟨x, hx, hix, hp⟩ := mass_witness s (Nat.lt_of_lt_of_le hH h.first)
  obtain ⟨y, hy, hiy, hn⟩ := mass_witness s (Nat.lt_of_lt_of_le hH h.last)
  have sep := h.separated
  unfold Box.has at hix hiy
  unfold part at hp hn
  exact ⟨x, hx, y, hy, hix, hiy, by omega, by omega, by omega⟩

theorem Opposite.toBothMasses {q : α → Nat} {I : Box} {shift H : Nat}
    (h : Opposite s a b q I shift H) : BothMasses s a b q I shift H :=
  ⟨h.separated, Nat.le_trans (Nat.le_add_left _ _) h.first,
    Nat.le_trans (Nat.le_add_left _ _) h.last, h.positive, h.negative⟩

/-- Many disjoint spans with ordered masses from a pair of signed transform tests.
The second reading uses the translated center and the reversed divisor.
The moment includes the two explicit leakage costs. -/
theorem many_from_tests (k : Nat → Kernel α) (ts : List Nat) (w : Nat → Nat)
    (lo hi width shift cap H tol : Nat)
    (hs : ts.Pairwise (· < ·))
    (hr : ∀ t ∈ ts, lo ≤ t ∧ t + (shift + width) ≤ hi)
    (hw : 0 < total ts w) (hwidth : 0 < width) (hshift : width < shift)
    (hc : 0 < cap) (hH : 0 < H) (ht : 0 < tol)
    (hk : ∀ t ∈ ts, BoundedOn s ⟨t, width⟩ (k t) cap ∧
      BoundedOn s ⟨t + shift, width⟩ (k (t + shift)) cap)
    (hm : 2 * total ts (fun t =>
      w t * twoTestError s a b k width shift (cap * H + tol) t)
        ≤ square tol * total ts w) :
    ∃ us, Packed lo hi (shift + width) ts w us ∧
      ∀ t ∈ us, Partners s a b ⟨t, width⟩ shift ∧
        ∀ q, Allowed s a b q → BothMasses s a b q ⟨t, width⟩ shift H := by
  obtain ⟨us, hp, he⟩ := pack_good_samples
    (err := twoTestError s a b k width shift (cap * H + tol))
    hs hr hw (by omega) (show 0 < square tol from Nat.mul_pos ht ht) hm
  refine ⟨us, hp, ?_⟩
  intro t h
  obtain ⟨h₁, h₂⟩ := hk t (hp.fromSamples t h)
  have hh := both_of_tests s a b hc hshift h₁ h₂ (he t h)
  have hzero : Allowed s a b (fun _ => 0) := fun _ _ => ⟨Nat.zero_le _, Nat.zero_le _⟩
  exact ⟨BothMasses.partners s a b (hh _ hzero) hH, hh⟩

end Kernels

/-! ## Bounded positive smoothing on three consecutive bins -/

section Balance

variable {α : Type} (s : Spectrum α)

/-- Three bins with the middle one starting at t + width. -/
def central (t width : Nat) : Box := ⟨t + width, width⟩

def triple (t width : Nat) : Box := ⟨t, 3 * width⟩

def leftTwo (t width : Nat) : Box := ⟨t, 2 * width⟩

def rightTwo (t width : Nat) : Box := ⟨t + width, 2 * width⟩

theorem triple_cover (a : α → Nat) (t width : Nat) :
    mass s a (triple t width) ≤
      mass s a (leftTwo t width) + mass s a (rightTwo t width) := by
  unfold mass
  rw [← total_add]
  apply total_mono
  intro x _
  by_cases h : (triple t width).has (s.height x)
  · have split : (leftTwo t width).has (s.height x) ∨
        (rightTwo t width).has (s.height x) := by
      simp only [Box.has, triple, leftTwo, rightTwo] at *
      omega
    rw [ite_eq_left h]
    rcases split with h' | h'
    · rw [ite_eq_left h']
      omega
    · rw [ite_eq_left h']
      omega
  · simp [h]

theorem select_neighbor {a b : α → Nat} {t width H : Nat}
    (ha : H ≤ mass s a (central t width))
    (hb : 2 * H ≤ mass s b (triple t width)) :
    ∃ u, (u = t ∨ u = t + width) ∧
      H ≤ mass s a ⟨u, 2 * width⟩ ∧ H ≤ mass s b ⟨u, 2 * width⟩ := by
  have hc := triple_cover s b t width
  by_cases hl : H ≤ mass s b (leftTwo t width)
  · refine ⟨t, .inl rfl, Nat.le_trans ha ?_, hl⟩
    exact mass_mono s (fun _ _ => Nat.le_refl _) (by simp only [central, Box.sub]; omega)
  · have hr : H ≤ mass s b (rightTwo t width) := by omega
    refine ⟨t + width, .inr rfl, Nat.le_trans ha ?_, hr⟩
    exact mass_mono s (fun _ _ => Nat.le_refl _) (by simp only [central, Box.sub]; omega)

def weightMass (a k : α → Nat) (I : Box) : Nat :=
  mass s (fun x => k x * a x) I

theorem cap_bound {a k : α → Nat} {cap : Nat} {I : Box}
    (h : ∀ x ∈ s.points, I.has (s.height x) → k x ≤ cap) :
    weightMass s a k I ≤ cap * mass s a I := by
  unfold weightMass mass
  rw [← total_mul_left]
  apply total_mono
  intro x hx
  by_cases hi : I.has (s.height x)
  · simp only [ite_eq_left hi]
    exact Nat.mul_le_mul_right _ (h x hx hi)
  · simp [hi]

theorem central_weight {a k : α → Nat} {floor : Nat} {t width : Nat}
    (h : ∀ x ∈ s.points, (central t width).has (s.height x) → floor ≤ k x) :
    floor * mass s a (central t width) ≤ weightMass s a k (triple t width) := by
  unfold weightMass mass
  rw [← total_mul_left]
  apply total_mono
  intro x hx
  by_cases hi : (central t width).has (s.height x)
  · have hh : (triple t width).has (s.height x) := by
      simp only [Box.has, central, triple] at hi ⊢
      omega
    simp only [ite_eq_left hi, ite_eq_left hh]
    exact Nat.mul_le_mul_right _ (h x hx hi)
  · simp [hi]

def outside (a k : α → Nat) (I : Box) : Nat :=
  total s.points (fun x => if I.has (s.height x) then 0 else k x * a x)

theorem whole_weight (a k : α → Nat) (I : Box) :
    total s.points (fun x => k x * a x) = weightMass s a k I + outside s a k I := by
  unfold weightMass mass outside
  rw [← total_add]
  apply total_congr
  intro x _
  split <;> simp

def full (a k : α → Nat) : Nat := total s.points (fun x => k x * a x)

/-- Net balance is unchanged if all common multiplicities are removed. -/
theorem full_identity {a b q : α → Nat} (k : α → Nat) (hq : Allowed s a b q) :
    full s (part a b q) k + full s b k = full s (part b a q) k + full s a k := by
  unfold full
  rw [← total_add, ← total_add]
  apply total_congr
  intro x hx
  simp only [← Nat.mul_add, part_exact s hq hx, part_exact s (Allowed.swap s hq) hx]
  exact congrArg (fun n => k x * n) (by omega)

theorem distance_shift {x y u v : Nat} (h : x + v = y + u) :
    distance x y = distance u v := by
  unfold distance
  omega

theorem local_imbalance {a b k : α → Nat} {tail balance : Nat} {I : Box}
    (hg : distance (full s a k) (full s b k) ≤ balance)
    (he : outside s a k I + outside s b k I ≤ tail) :
    distance (weightMass s a k I) (weightMass s b k I) ≤ balance + tail := by
  unfold full distance at *
  rw [whole_weight s a k I, whole_weight s b k I] at hg
  omega

/-- An unsigned central detection and a signed bound suffice.
The margin is expressed without division, including kernel and tail losses. -/
theorem three_bins {a b k : α → Nat} {t width H floor cap tail balance : Nat}
    (hc : 0 < cap)
    (hl : ∀ x ∈ s.points, (central t width).has (s.height x) → floor ≤ k x)
    (hu : ∀ x ∈ s.points, (triple t width).has (s.height x) → k x ≤ cap)
    (hg : distance (full s a k) (full s b k) ≤ balance)
    (he : outside s a k (triple t width) + outside s b k (triple t width) ≤ tail)
    (hm : 2 * H ≤ mass s a (central t width) + mass s b (central t width))
    (hmarg : balance + tail + 2 * (cap * (2 * H)) ≤
      floor * (mass s a (central t width) + mass s b (central t width))) :
    ∃ u, (u = t ∨ u = t + width) ∧
      H ≤ mass s a ⟨u, 2 * width⟩ ∧ H ≤ mass s b ⟨u, 2 * width⟩ := by
  have hp := central_weight s (a := a) hl
  have hn := central_weight s (a := b) hl
  have up := cap_bound s (a := a) hu
  have un := cap_bound s (a := b) hu
  have near := local_imbalance s hg he
  unfold distance at near
  rw [Nat.mul_add] at hmarg
  by_cases h : H ≤ mass s a (central t width)
  · exact select_neighbor s h (Nat.le_of_mul_le_mul_left (by omega) hc)
  · have h' : H ≤ mass s b (central t width) := by omega
    obtain ⟨u, hloc, hb, ha⟩ :=
      select_neighbor s (b := a) h' (Nat.le_of_mul_le_mul_left (by omega) hc)
    exact ⟨u, hloc, ha, hb⟩

end Balance

section Peaks

/-- Denominator for the bin displaced from the detected sample at index c. -/
def penalty (c i : Nat) := 20 + distance c i

theorem penalty_pos (c i : Nat) : 0 < penalty c i := by
  unfold penalty
  omega

theorem penalty_triangle (c i j : Nat) :
    20 * penalty c i ≤ penalty c j * penalty j i := by
  unfold penalty distance
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm _ 20]
  omega

def beats (M : Nat → Nat) (c j i : Nat) : Prop :=
  M i * penalty c j ≤ M j * penalty c i

theorem beats_trans {M : Nat → Nat} {c j i l : Nat}
    (h : beats M c j i) (g : beats M c i l) : beats M c j l := by
  unfold beats at *
  apply Nat.le_of_mul_le_mul_right _ (penalty_pos c i)
  rw [Nat.mul_right_comm, Nat.mul_right_comm (M j)]
  have h₁ := Nat.mul_le_mul_right (penalty c j) g
  have h₂ := Nat.mul_le_mul_right (penalty c l) h
  rw [Nat.mul_right_comm (M i)] at h₁
  exact Nat.le_trans h₁ h₂

theorem peak_exists (M : Nat → Nat) (c : Nat) (bins : List Nat) (hne : bins ≠ []) :
    ∃ j ∈ bins, ∀ i ∈ bins, beats M c j i := by
  induction bins with
  | nil => contradiction
  | cons i bins ih =>
    by_cases h : bins = []
    · subst bins
      exact ⟨i, by simp, by simp [beats]⟩
    obtain ⟨j, hj, hm⟩ := ih h
    by_cases hij : beats M c i j
    · refine ⟨i, by simp, ?_⟩
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact Nat.le_refl _
      · exact beats_trans hij (hm l hl)
    · refine ⟨j, List.mem_cons.mpr (.inr hj), ?_⟩
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · unfold beats at *
        omega
      · exact hm l hl

/-- The input is a single detector lower bound. The output controls the
central mass and every displaced bin relative to that central mass. -/
theorem peak_detection (bins : List Nat) (M coeff : Nat → Nat) (c L : Nat)
    (hp : 0 < total bins (fun i => coeff i * penalty c i))
    (hdet : L * total bins (fun i => coeff i * penalty c i) ≤
      total bins (fun i => coeff i * M i)) :
    ∃ j ∈ bins, L * penalty c j ≤ M j ∧
      ∀ i ∈ bins, 20 * M i ≤ M j * penalty j i := by
  obtain ⟨j, hj, hmax⟩ := peak_exists M c bins (by intro h; subst bins; simp at hp)
  refine ⟨j, hj, ?_, ?_⟩
  · have h : total bins (fun i => coeff i * M i) * penalty c j ≤
        M j * total bins (fun i => coeff i * penalty c i) := by
      rw [← total_mul_right, ← total_mul_left]
      apply total_mono
      intro i hi
      rw [Nat.mul_assoc, Nat.mul_left_comm (M j)]
      exact Nat.mul_le_mul_left _ (hmax i hi)
    have h' := Nat.le_trans (Nat.mul_le_mul_right (penalty c j) hdet) h
    rw [Nat.mul_right_comm L] at h'
    exact Nat.le_of_mul_le_mul_right h' hp
  · intro i hi
    apply Nat.le_of_mul_le_mul_right _ (penalty_pos c j)
    have h := Nat.mul_le_mul_left 20 (hmax i hi)
    rw [← Nat.mul_assoc, Nat.mul_left_comm 20 (M j)] at h
    replace h := Nat.le_trans h (Nat.mul_le_mul_left (M j) (penalty_triangle c i j))
    rw [← Nat.mul_assoc (M j), Nat.mul_right_comm (M j)] at h
    exact h

theorem tail_budget {bins : List Nat} {M coeff : Nat → Nat} {j bound : Nat}
    (hm : ∀ i ∈ bins, 20 * M i ≤ M j * penalty j i)
    (hc : total bins (fun i => coeff i * penalty j i) ≤ 20 * bound) :
    total bins (fun i => coeff i * M i) ≤ bound * M j := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 20 by omega)
  rw [← Nat.mul_assoc 20 bound]
  apply Nat.le_trans _ (Nat.mul_le_mul_right (M j) hc)
  rw [← total_mul_right, ← total_mul_left]
  apply total_mono
  intro i hi
  rw [Nat.mul_left_comm 20, Nat.mul_assoc (coeff i), Nat.mul_comm (penalty j i)]
  exact Nat.mul_le_mul_left _ (hm i hi)

end Peaks

section FixedWidth

variable {α : Type} (s : Spectrum α) (a b : α → Nat)

/-- Width is that of one bin. Index i refers to the middle bin of
the triple starting at off + i * width. -/
def binMass (off width i : Nat) : Nat :=
  let I := central (off + i * width) width
  mass s (part a b (fun _ => 0)) I + mass s (part b a (fun _ => 0)) I

theorem part_mass_eq {q : α → Nat} (hq : Allowed s a b q) (I : Box) :
    mass s (part a b q) I = mass s (part a b (fun _ => 0)) I := by
  unfold mass
  apply total_congr
  intro x hx
  rw [part_exact s hq hx]
  simp only [part, Nat.sub_zero]

/-- One detected sample, arbitrary finite index set, and the constants in
the three-bin argument. Kernel values have been scaled by 120 * scale.
The exterior bound can include the cost of truncating the spectrum. -/
theorem fixed_width (bins : List Nat) (detect : Nat → Nat)
    (kernel : Nat → α → Nat) (tailCoeff : Nat → Nat → Nat)
    (off width c H scale : Nat) (hscale : 0 < scale)
    (hp : 0 < total bins (fun i => detect i * penalty c i))
    (hd : (16 * H) * total bins (fun i => detect i * penalty c i) ≤
      total bins (fun i => detect i * binMass s a b off width i))
    (hl : ∀ j ∈ bins, ∀ x ∈ s.points,
      (central (off + j * width) width).has (s.height x) → 23 * scale ≤ kernel j x)
    (hu : ∀ j ∈ bins, ∀ x ∈ s.points,
      (triple (off + j * width) width).has (s.height x) → kernel j x ≤ 360 * scale)
    (hg : ∀ j ∈ bins, 16 * H * penalty c j ≤ binMass s a b off width j →
      distance (full s a (kernel j)) (full s b (kernel j)) ≤ scale * (320 * H))
    (he : ∀ j ∈ bins,
      outside s (part a b (fun _ => 0)) (kernel j) (triple (off + j * width) width) +
      outside s (part b a (fun _ => 0)) (kernel j) (triple (off + j * width) width) ≤
        total bins (fun i => tailCoeff j i * binMass s a b off width i))
    (hc : ∀ j ∈ bins, total bins (fun i => tailCoeff j i * penalty j i) ≤
      20 * (17 * scale)) :
    ∃ j ∈ bins, ∃ u, (u = off + j * width ∨ u = off + j * width + width) ∧
      ∀ q, Allowed s a b q →
        H ≤ mass s (part a b q) ⟨u, 2 * width⟩ ∧
        H ≤ mass s (part b a q) ⟨u, 2 * width⟩ := by
  let M := binMass s a b off width
  obtain ⟨j, hj, hbig, hrel⟩ := peak_detection bins M detect c (16 * H) hp hd
  have hM : 320 * H ≤ M j := by
    have := Nat.mul_le_mul_left (16 * H) (show 20 ≤ penalty c j by unfold penalty; omega)
    omega
  have hcap : 0 < 360 * scale := Nat.mul_pos (by omega) hscale
  have hz : Allowed s a b (fun _ => 0) := fun _ _ => ⟨Nat.zero_le _, Nat.zero_le _⟩
  have hbal := hg j hj hbig
  rw [← distance_shift (full_identity s (kernel j) hz)] at hbal
  have htail := Nat.le_trans (he j hj) (tail_budget hrel (hc j hj))
  have hm : 2 * H ≤ M j := by omega
  have hmargin : scale * (320 * H) + 17 * scale * M j + 2 * (360 * scale * (2 * H)) ≤
      23 * scale * M j := by
    have hscaled := Nat.mul_le_mul_left scale hM
    rw [Nat.mul_left_comm scale 320 H] at hscaled
    rw [Nat.mul_left_comm scale 320 H, Nat.mul_assoc 17, Nat.mul_assoc 23,
      Nat.mul_assoc 360, Nat.mul_left_comm scale 2]
    omega
  obtain ⟨u, hu', ha, hb⟩ := three_bins s hcap (hl j hj) (hu j hj) hbal htail hm hmargin
  refine ⟨j, hj, u, hu', ?_⟩
  intro q hq
  rw [part_mass_eq s a b hq, part_mass_eq s b a (Allowed.swap s hq)]
  exact ⟨ha, hb⟩

end FixedWidth

namespace Example

/- A two-copy product of degree one against one factor of degree two.
   One low-weight sample is out of alignment. Both sides have positive
   multiplicity at every listed point, even before a common part is added. -/

def samples : List Nat :=
  [0, 1, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36]

def weight (t : Nat) : Nat := if t = 1 then 1 else 1000

def data : Spectrum Nat :=
  ⟨[0, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 17, 18, 20, 21, 23,
    24, 26, 27, 29, 30, 32, 33, 35, 36, 38], id⟩

def numerator : List (Factor Nat) := [⟨fun i => if i % 3 = 0 then 8 else 2, 1, 2⟩]

def denominator : List (Factor Nat) := [⟨fun i => if i % 3 = 0 then 7 else 13, 2, 1⟩]

theorem check_moment :
    total samples (fun t => weight t * patternError data numerator denominator 1 2 5 3 t)
      = 185 := by
  rfl

theorem two_or_more :
    ∃ us, 2 ≤ us.length ∧ Packed 0 39 3 samples weight us ∧
      ∀ t ∈ us, ∀ common q, Allowed data (withCommon numerator common)
          (withCommon denominator common) q →
        Opposite data (withCommon numerator common) (withCommon denominator common)
          q ⟨t, 1⟩ 2 6 := by
  have hs : samples.Pairwise (· < ·) := by simp [samples, List.pairwise_cons]
  have hr : ∀ t ∈ samples, 0 ≤ t ∧ t + (2 + 1) ≤ 39 := by simp [samples]
  have hw : 0 < total samples weight := by change 0 < 13001; omega
  have hc : 0 < copiesOf numerator + copiesOf denominator := by change 0 < 3; omega
  obtain ⟨_, us, hp, he⟩ := many_opposite data numerator denominator samples weight
    0 39 1 2 5 3 1 hs hr hw (by omega) (by omega) rfl hc (by omega) (by omega)
      (by rw [check_moment]; change 2 * 185 ≤ 1 * 13001; omega)
  exact ⟨us, hp.at_least (k := 1) (by change 4 * 13000001 * 3 * 1 < 13001 * 13001; omega),
    hp, he⟩

end Example

end ZetaSeparation

namespace ZetaSeparation.Simultaneous

/-!
A list of factor coordinates and a pair of translated boxes per coordinate.
No multiplicity vector occurs in the second moment hypothesis.
-/

structure Family (α ι : Type) where
  ids : List ι
  ord : ι → α → Nat
  degree : ι → Nat
  offset : ι → Nat

variable {α ι : Type}

theorem max_term (xs : List ι) (g : ι → Nat) (hp : 0 < total xs g) :
    ∃ j ∈ xs, 0 < g j ∧ ∀ i ∈ xs, g i ≤ g j := by
  induction xs with
  | nil => simp at hp
  | cons i xs ih =>
    rw [total_cons] at hp
    by_cases ht : 0 < total xs g
    · obtain ⟨j, hj, hpos, hm⟩ := ih ht
      by_cases hi : g i ≤ g j
      · refine ⟨j, by simp [hj], hpos, ?_⟩
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hl
        · exact hi
        · exact hm l hl
      · refine ⟨i, by simp, by omega, ?_⟩
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hl
        · exact Nat.le_refl _
        · have := hm l hl
          omega
    · refine ⟨i, by simp, by omega, ?_⟩
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact Nat.le_refl _
      · have := term_le_total hl g
        omega

variable (s : Spectrum α) (f : Family α ι)

def product (a : ι → Nat) (x : α) : Nat := total f.ids (fun i => a i * f.ord i x)

def rank (a : ι → Nat) : Nat := total f.ids (fun i => a i * f.degree i)

def side (a : ι → Nat) (common : α → Nat) (x : α) := product f a x + common x

theorem mass_sum (a : ι → Nat) (I : Box) :
    mass s (product f a) I = total f.ids (fun i => a i * mass s (f.ord i) I) := by
  calc
    mass s (product f a) I =
      total s.points (fun x => total f.ids
        (fun i => a i * (if I.has (s.height x) then f.ord i x else 0))) := by
      apply total_congr
      intro x _
      by_cases h : I.has (s.height x)
      · simp [h, product]
      · simp [h, total_const]
    _ = _ := by
      rw [total_swap]
      simp only [total_mul_left, mass]

variable [DecidableEq ι]

def bump (j i : ι) (n : Nat) : Nat := if i = j then n else 0

theorem single (xs : List ι) (a : ι → Nat) (j : ι) (n : Nat)
    (hd : xs.Nodup) (hj : j ∈ xs) :
    total xs (fun i => a i * bump j i n) = a j * n := by
  induction xs with
  | nil => simp at hj
  | cons i xs ih =>
    obtain ⟨hn, hd'⟩ := List.nodup_cons.mp hd
    rw [total_cons]
    rcases List.mem_cons.mp hj with rfl | hj
    · have h : total xs (fun i => a i * bump j i n) = total xs (fun _ => 0) := by
        apply total_congr
        intro l hl
        have hne : l ≠ j := by intro he; subst l; contradiction
        simp [bump, hne]
      rw [h]
      simp [bump, total_const]
    · have hne : i ≠ j := by intro he; subst i; contradiction
      rw [ih hd' hj]
      simp [bump, hne]

def error (j : ι) (I : Box) (base up down : Nat) : Nat :=
  total f.ids fun i =>
    square (distance (mass s (f.ord i) I + bump j i down)
      (f.degree i * base + bump j i up))

def pairError (j : ι) (width shift base amp t : Nat) : Nat :=
  let I : Box := ⟨t + f.offset j, width⟩
  error s f j I base amp 0 + error s f j (I.shift shift) base 0 amp

def allErrors (width shift base amp t : Nat) : Nat :=
  total f.ids (fun j => pairError s f j width shift base amp t)

theorem project (a : ι → Nat) {j : ι} {I : Box} {base up down tol : Nat}
    (hd : f.ids.Nodup) (hj : j ∈ f.ids)
    (he : error s f j I base up down ≤ square tol) :
    rank f a * base + a j * up ≤
        mass s (product f a) I + a j * down + total f.ids a * tol ∧
    mass s (product f a) I + a j * down ≤
        rank f a * base + a j * up + total f.ids a * tol := by
  have h : ∀ i ∈ f.ids, distance (mass s (f.ord i) I + bump j i down)
      (f.degree i * base + bump j i up) ≤ tol := by
    intro i hi
    apply le_of_square_le
    exact Nat.le_trans (term_le_total hi (fun l =>
      square (distance (mass s (f.ord l) I + bump j l down)
        (f.degree l * base + bump j l up)))) he
  rw [mass_sum, ← single f.ids a j up hd hj, ← single f.ids a j down hd hj]
  unfold rank
  simp only [← total_mul_right, ← total_add]
  constructor
  · apply total_mono
    intro i hi
    have hx := h i hi
    unfold distance at hx
    simp only [Nat.mul_assoc, ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  · apply total_mono
    intro i hi
    have hx := h i hi
    unfold distance at hx
    simp only [Nat.mul_assoc, ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)

def loss (a b : ι → Nat) (tol : Nat) := (total f.ids a + total f.ids b) * tol

/-- Apply a selected coordinate when its surviving coefficient is positive. -/
theorem positive_at (a b : ι → Nat) {j : ι} {width shift base amp tol t H : Nat}
    (hd : f.ids.Nodup) (hj : j ∈ f.ids) (hr : rank f a = rank f b) (hb : b j = 0)
    (hshift : width < shift) (hgain : H + loss f a b tol ≤ a j * amp)
    (he : pairError s f j width shift base amp t ≤ square tol) :
    ∀ common q, Allowed s (side f a common) (side f b common) q →
      Opposite s (side f a common) (side f b common) q
        ⟨t + f.offset j, width⟩ shift H := by
  let I : Box := ⟨t + f.offset j, width⟩
  have h₁ : error s f j I base amp 0 ≤ square tol := Nat.le_trans (Nat.le_add_right _ _) he
  have h₂ : error s f j (I.shift shift) base 0 amp ≤ square tol :=
    Nat.le_trans (Nat.le_add_left _ _) he
  have ha₁ := (project s f a hd hj h₁).1
  have hb₁ := (project s f b hd hj h₁).2
  have ha₂ := (project s f a hd hj h₂).2
  have hb₂ := (project s f b hd hj h₂).1
  simp only [hr, hb, Nat.zero_mul, Nat.mul_zero, Nat.add_zero] at ha₁ hb₁ ha₂ hb₂
  unfold loss at hgain
  rw [Nat.add_mul] at hgain
  intro common
  apply ordered_of_net s hshift
  · change mass s (side f b common) I + H ≤ mass s (side f a common) I
    unfold side
    rw [mass_add, mass_add]
    omega
  · change mass s (side f a common) (I.shift shift) + H ≤
        mass s (side f b common) (I.shift shift)
    unfold side
    rw [mass_add, mass_add]
    omega

/-- The two witnesses may occur in either order, inside one common span. -/
def EitherOrder (a b : ι → Nat) (I : Box) (shift H : Nat) : Prop :=
  ∀ common q, Allowed s (side f a common) (side f b common) q →
    Opposite s (side f a common) (side f b common) q I shift H ∨
    Opposite s (side f b common) (side f a common) q I shift H

omit [DecidableEq ι] in
theorem either_mass {a b : ι → Nat} {I J : Box} {shift H : Nat}
    (hsub : (Box.mk I.start (shift + I.width)).sub J)
    (h : EitherOrder s f a b I shift H) (common q : α → Nat)
    (hq : Allowed s (side f a common) (side f b common) q) :
    H ≤ mass s (part (side f a common) (side f b common) q) J ∧
    H ≤ mass s (part (side f b common) (side f a common) q) J := by
  have inc (u : α → Nat) : mass s u ⟨I.start, shift + I.width⟩ ≤ mass s u J :=
    mass_mono s (fun _ _ => Nat.le_refl _) hsub
  rcases h common q hq with h' | h'
  · exact ⟨Nat.le_trans h'.positive (inc _), Nat.le_trans h'.negative (inc _)⟩
  · exact ⟨Nat.le_trans h'.negative (inc _), Nat.le_trans h'.positive (inc _)⟩

theorem one_common_span {width shift span base amp tol t : Nat}
    (hd : f.ids.Nodup) (hshift : width < shift)
    (hspan : ∀ j ∈ f.ids, f.offset j + (shift + width) ≤ span)
    (hamp : 2 * (f.ids.length * tol) ≤ amp)
    (he : allErrors s f width shift base amp t ≤ square tol)
    (a b : ι → Nat)
    (hr : rank f a = rank f b)
    (hdis : ∀ i ∈ f.ids, a i = 0 ∨ b i = 0)
    (hnz : 0 < total f.ids a + total f.ids b) :
    ∃ j ∈ f.ids, ∃ H : Nat, (Box.mk (t + f.offset j) (shift + width)).sub ⟨t, span⟩ ∧
      (∀ i ∈ f.ids, (a i + b i) * amp ≤ 2 * H) ∧
      EitherOrder s f a b ⟨t + f.offset j, width⟩ shift H := by
  rw [← total_add] at hnz
  obtain ⟨j, hj, hpos, hm⟩ := max_term _ _ hnz
  let m := a j + b j
  have ht : total f.ids a + total f.ids b ≤ f.ids.length * m := by
    rw [← total_add, ← total_const]
    exact total_mono hm
  have budget : 2 * loss f a b tol ≤ m * amp := by
    have h := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right tol ht)
    have h' := Nat.mul_le_mul_left m hamp
    rw [Nat.mul_comm f.ids.length m, Nat.mul_assoc m, Nat.mul_left_comm 2 m] at h
    exact Nat.le_trans h h'
  let H := m * amp - loss f a b tol
  have hh : m * amp ≤ 2 * H := by unfold H; omega
  have hg : H + loss f a b tol ≤ m * amp := by unfold H; omega
  have hp : pairError s f j width shift base amp t ≤ square tol :=
    Nat.le_trans (term_le_total hj
      (fun i => pairError s f i width shift base amp t)) he
  refine ⟨j, hj, H, ?_, ?_, ?_⟩
  · have := hspan j hj
    simp only [Box.sub]
    omega
  · intro i hi
    exact Nat.le_trans (Nat.mul_le_mul_right _ (hm i hi)) hh
  · intro common q hq
    rcases hdis j hj with ha | hb
    · right
      apply positive_at s f b a hd hj hr.symm ha hshift _ hp common q (Allowed.swap s hq)
      unfold loss m at hg
      unfold loss
      rw [ha, Nat.zero_add, Nat.add_comm (total f.ids a)] at hg
      exact hg
    · left
      apply positive_at s f a b hd hj hr hb hshift _ hp common q hq
      unfold m at hg
      rw [hb, Nat.add_zero] at hg
      exact hg

/-- The output spans are selected before quantifying over the product powers. -/
theorem many_common_spans (ts : List Nat) (w : Nat → Nat)
    (lo hi span width shift base amp tol : Nat)
    (hs : ts.Pairwise (· < ·)) (hr : ∀ t ∈ ts, lo ≤ t ∧ t + span ≤ hi)
    (hw : 0 < total ts w) (hlen : 0 < span) (hshift : width < shift)
    (hd : f.ids.Nodup) (hspan : ∀ j ∈ f.ids, f.offset j + (shift + width) ≤ span)
    (ht : 0 < tol) (hamp : 2 * (f.ids.length * tol) ≤ amp)
    (hm : 2 * total ts (fun t => w t * allErrors s f width shift base amp t)
      ≤ square tol * total ts w) :
    ∃ us, Packed lo hi span ts w us ∧
      ∀ t ∈ us, ∀ a b : ι → Nat, rank f a = rank f b →
        (∀ i ∈ f.ids, a i = 0 ∨ b i = 0) → 0 < total f.ids a + total f.ids b →
        ∃ j ∈ f.ids, ∃ H : Nat, 0 < H ∧
          (Box.mk (t + f.offset j) (shift + width)).sub ⟨t, span⟩ ∧
          (∀ i ∈ f.ids, (a i + b i) * amp ≤ 2 * H) ∧
          EitherOrder s f a b ⟨t + f.offset j, width⟩ shift H ∧
          ∀ common q, Allowed s (side f a common) (side f b common) q →
            H ≤ mass s (part (side f a common) (side f b common) q) ⟨t, span⟩ ∧
            H ≤ mass s (part (side f b common) (side f a common) q) ⟨t, span⟩ := by
  obtain ⟨us, hp, he⟩ := pack_good_samples (err := allErrors s f width shift base amp)
    hs hr hw hlen (show 0 < square tol from Nat.mul_pos ht ht) hm
  refine ⟨us, hp, ?_⟩
  intro t hut a b hdeg hdis hnz
  obtain ⟨j, hj, H, hsub, hall, horder⟩ :=
    one_common_span s f hd hshift hspan hamp (he t hut) a b hdeg hdis hnz
  refine ⟨j, hj, H, ?_, hsub, hall, horder, ?_⟩
  · have hlen' := List.length_pos_of_mem hj
    have hpos : 0 < amp := Nat.lt_of_lt_of_le
      (Nat.mul_pos (by omega) (Nat.mul_pos hlen' ht)) hamp
    rw [← total_add] at hnz
    obtain ⟨i, hi, hip, _⟩ := max_term _ _ hnz
    have hb := Nat.lt_of_lt_of_le (Nat.mul_pos hip hpos) (hall i hi)
    omega
  · exact either_mass s f hsub horder

end ZetaSeparation.Simultaneous
