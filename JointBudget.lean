import Init

/-!
# Finite conductor and tensor estimates for joint Sato–Tate

The scalar type can be any linearly ordered field. The finite sums may use
the actual logarithms of primes and lengths of upper ramification intervals.
No arithmetic or analytic library is needed.
-/

namespace JointBudget
open Std Lean.Grind
open Semiring CommSemiring OrderedAdd OrderedRing Field.IsOrdered
attribute [local instance] Semiring.natCast

universe u v w
variable {R : Type u} {ι : Type v} {α : Type w}
variable [Field R]

/-- A curve label with the symmetric power exponent, including exponent zero. -/
structure Leg (ι : Type v) where
  curve : ι
  m : Nat

def Leg.k (f : Leg ι) : R := (f.m : R) + 1

def total (xs : List α) (g : α → R) : R :=
  xs.foldr (fun a s => g a + s) 0

def product (xs : List α) (g : α → R) : R :=
  xs.foldr (fun a s => g a * s) 1

@[simp] theorem total_nil (g : α → R) : total [] g = 0 := rfl
@[simp] theorem total_cons (x : α) (xs : List α) (g : α → R) :
    total (x :: xs) g = g x + total xs g := rfl
@[simp] theorem product_nil (g : α → R) : product [] g = 1 := rfl
@[simp] theorem product_cons (x : α) (xs : List α) (g : α → R) :
    product (x :: xs) g = g x * product xs g := rfl

def dim (t : R) (xs : List (Leg ι)) : R := product xs Leg.k * t

@[simp] theorem dim_nil (t : R) : dim t ([] : List (Leg ι)) = t := one_mul _
theorem dim_cons (t : R) (f : Leg ι) (xs : List (Leg ι)) :
    dim t (f :: xs) = f.k * dim t xs := mul_assoc _ _ _

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem div_le_pos {x y z : R} (hz : 0 < z) : x / z ≤ y ↔ x ≤ y * z := by
  rw [← mul_le_mul_iff_of_pos_right hz, Field.div_mul_cancel (by grind : z ≠ 0)]

theorem Leg.pos (f : Leg ι) : 0 < (f.k : R) := by
  unfold k
  have := natCast_nonneg (R := R) (a := f.m)
  grind

theorem dim_pos {t : R} (ht : 0 < t) (xs : List (Leg ι)) : 0 < dim t xs := by
  induction xs with
  | nil => simpa using ht
  | cons f xs ih => rw [dim_cons]; exact mul_pos f.pos ih

omit [LawfulOrderLT R] in
theorem total_mono {xs : List α} {g h : α → R} (b : ∀ x ∈ xs, g x ≤ h x) :
    total xs g ≤ total xs h := by
  induction xs with
  | nil => exact le_refl _
  | cons x xs ih =>
    exact add_le_add (b x List.mem_cons_self) (ih fun y hy => b y (List.mem_cons_of_mem _ hy))

omit [LawfulOrderLT R] in
theorem total_nonneg {xs : List α} {g : α → R} (b : ∀ x ∈ xs, 0 ≤ g x) :
    0 ≤ total xs g := by
  induction xs with
  | nil => exact le_refl _
  | cons x xs ih =>
    have h := add_le_add (b x List.mem_cons_self) (ih fun y hy => b y (List.mem_cons_of_mem _ hy))
    rwa [add_zero] at h

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_add (xs : List α) (g h : α → R) :
    total xs (fun x => g x + h x) = total xs g + total xs h := by
  induction xs with
  | nil => exact (add_zero _).symm
  | cons x xs ih => rw [total_cons, ih, total_cons, total_cons]; grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_scale (xs : List α) (c : R) (g : α → R) :
    total xs (fun x => c * g x) = c * total xs g := by
  induction xs with
  | nil => exact (mul_zero _).symm
  | cons x xs ih => rw [total_cons, ih, total_cons, left_distrib]

theorem total_linear {xs : List α} {g h e w : α → R} {a b : R}
    (hw : ∀ x ∈ xs, 0 ≤ w x) (H : ∀ x ∈ xs, e x ≤ a * g x + b * h x) :
    total xs (fun x => w x * e x) ≤
      a * total xs (fun x => w x * g x) + b * total xs (fun x => w x * h x) := by
  rw [← total_scale, ← total_scale, ← total_add]
  apply total_mono
  intro x hx
  exact le_trans (mul_le_mul_of_nonneg_left (H x hx) (hw x hx)) (le_of_eq (by grind))

/-! ## Iteration and a fixed-space proof of the single step -/

/-- The tensor inequality before normalization. The empty list denotes τ. -/
def Steps (t : R) (C : List (Leg ι) → R) (a : Leg ι → R) : Prop :=
  ∀ f xs, C (f :: xs) ≤ f.k * C xs + dim t xs * a f

/-- Each local cost is divided by its own rank. The degree of τ is also retained. -/
theorem normalized {t : R} {C : List (Leg ι) → R} {a : Leg ι → R}
    (ht : 0 < t) (step : Steps t C a) (xs : List (Leg ι)) :
    C xs / dim t xs ≤ C [] / t + total xs (fun f => a f / f.k) := by
  induction xs with
  | nil => simp only [dim_nil, total_nil, add_zero]; exact le_refl _
  | cons f xs ih =>
    have hp := dim_pos ht xs
    have hk : 0 < (f.k : R) := f.pos
    have eq : (C xs / dim t xs + a f / f.k) * (f.k * dim t xs) =
        f.k * C xs + dim t xs * a f := by
      rw [right_distrib, mul_left_comm, Field.div_mul_cancel (by grind : dim t xs ≠ 0),
        ← mul_assoc (a f / f.k), Field.div_mul_cancel (by grind : (f.k : R) ≠ 0), mul_comm (a f)]
    rw [dim_cons, total_cons]
    refine le_trans (b := C xs / dim t xs + a f / f.k) ?_ ?_
    · apply (div_le_pos (mul_pos hk hp)).mpr
      rw [eq]
      exact step f xs
    · grind

/-- Codimensions of fixed spaces at one ramification level.
At the tame term use the inertia-fixed kernel of monodromy.
The only binary input is inclusion of the tensor of the two fixed spaces. -/
structure Fiber (ι : Type v) (t : R) where
  loss : List (Leg ι) → R
  atom : Leg ι → R
  bounds : ∀ xs, 0 ≤ loss xs ∧ loss xs ≤ dim t xs
  atom_nn : ∀ f, 0 ≤ atom f
  inclusion : ∀ f xs, (f.k - atom f) * (dim t xs - loss xs) ≤
    dim t (f :: xs) - loss (f :: xs)

variable {t : R}

theorem Fiber.steps (z : Fiber ι t) : Steps t z.loss z.atom := by
  intro f xs
  have hin := z.inclusion f xs
  rw [dim_cons] at hin
  have hn := mul_nonneg (z.atom_nn f) (z.bounds xs).1
  grind

theorem Fiber.clear (z : Fiber ι t) (xs : List (Leg ι)) (base : z.loss [] = 0)
    (h : ∀ f ∈ xs, z.atom f = 0) : z.loss xs = 0 := by
  induction xs with
  | nil => exact base
  | cons f xs ih =>
    have s := z.steps f xs
    rw [ih (fun g hg => h g (List.mem_cons_of_mem _ hg)), h f List.mem_cons_self,
      mul_zero, mul_zero, add_zero] at s
    exact le_antisymm s (z.bounds _).1


/-! ## A common finite subdivision of the upper filtration -/

def bit (b : Bool) : R := if b then 1 else 0

theorem bit_nn (b : Bool) : 0 ≤ (bit b : R) := by unfold bit; split <;> grind

/-- One row, either the inertia term or a positive upper group.
The regular representation has fixed proportion 1 / |J|. -/
structure Row (ι : Type v) (t : R) extends Fiber ι t where
  order : Nat
  positive : 0 < order
  proportion : R
  orbits : (order : R) * proportion = 1
  unramified : order = 1 → loss [] = 0

def Row.reg (z : Row ι t) : R := 1 - z.proportion
def Row.ram (z : Row ι t) : Bool := decide (1 < z.order)

theorem Row.cover (z : Row ι t) : (bit z.ram : R) ≤ 2 * z.reg := by
  have ho := z.orbits
  have hp := z.positive
  unfold reg ram bit
  by_cases h : 1 < z.order
  · have hn : (2 : R) ≤ (z.order : R) := by
      have h2 := natCast_le_natCast_of_le (R := R) 2 z.order h
      grind
    have hq : 0 ≤ z.proportion := by
      apply (mul_le_mul_iff_of_pos_left (pos_natCast_of_pos (R := R) _ hp)).mp
      rw [mul_zero, ho]
      exact zero_le_one
    have := mul_le_mul_of_nonneg_right hn hq
    simp only [decide_eq_true h, ite_true]
    grind
  · rw [show z.order = 1 by omega, natCast_one, one_mul] at ho
    rw [ho]
    simp only [decide_eq_false h, Bool.false_eq_true, ite_false]
    grind

theorem Row.reg_nn (z : Row ι t) : 0 ≤ z.reg := by
  have := le_trans (bit_nn _) z.cover
  grind

/-- The active elliptic flag can pay for every factor in this row at once. -/
theorem Row.bound (z : Row ι t) (ht : 0 < t) (xs : List (Leg ι)) (flag : Bool)
    (quiet : flag = false → ∀ f ∈ xs, z.atom f = 0) :
    z.loss xs ≤ dim t xs * (bit flag + 2 * z.reg) := by
  have hp := le_of_lt (dim_pos ht xs)
  have hcov := z.cover
  have hnn := z.reg_nn
  by_cases hf : flag = true
  · apply le_trans (z.bounds _).2
    exact le_trans (le_of_eq (mul_one _).symm)
      (mul_le_mul_of_nonneg_left (by rw [hf]; unfold bit; grind) hp)
  · have hf' : flag = false := by cases flag <;> simp_all
    rw [hf', show (bit false : R) = 0 from rfl, add_comm (0 : R), add_zero]
    by_cases hk : 1 < z.order
    · apply le_trans (z.bounds _).2
      exact le_trans (le_of_eq (mul_one _).symm)
        (mul_le_mul_of_nonneg_left (by simpa [ram, hk, bit] using hcov) hp)
    · have hp' := z.positive
      rw [z.toFiber.clear xs (z.unramified (by omega)) (quiet hf')]
      exact mul_nonneg hp (le_trans (bit_nn _) hcov)

/-- Index j stands for the j-th positive upper interval, starting at zero. -/
structure Band (ι : Type v) (t : R) where
  j : Nat
  width : R
  nonneg : 0 ≤ width
  row : Row ι t

/-- Rank-two data are drop = the first term of the conductor and
stop = the number of initial bands of nontrivial elliptic action.
On a nontrivial wild band the rank-two codimension is two. -/
structure Place (ι : Type v) (t : R) where
  inertia : Row ι t
  bands : List (Band ι t)
  drop : ι → Nat
  stop : ι → Nat
  full : ∀ i, 0 < stop i → drop i = 2
  tame_clear : ∀ f, f.m = 0 ∨ drop f.curve = 0 → inertia.atom f = 0
  wild_clear : ∀ b ∈ bands, ∀ f, f.m = 0 ∨ stop f.curve ≤ b.j → b.row.atom f = 0

namespace Place
variable (P : Place ι t)

def integrate (g : Row ι t → R) : R :=
  g P.inertia + total P.bands (fun b => b.width * g b.row)
def exponent (xs : List (Leg ι)) : R := P.integrate (fun z => z.loss xs)
def single (f : Leg ι) : R := P.integrate (fun z => z.atom f)
def disc : R := P.integrate Row.reg
def span (n : Nat) : R :=
  total P.bands (fun b => b.width * bit (decide (b.j < n)))
def elliptic (i : ι) : R := (P.drop i : R) + 2 * P.span (P.stop i)

def bad (xs : List (Leg ι)) : Bool := xs.any (fun f => decide (0 < P.drop f.curve))
def active (xs : List (Leg ι)) : Bool :=
  xs.any (fun f => decide (0 < f.m ∧ 0 < P.drop f.curve))
def excluded (xs : List (Leg ι)) : Bool := P.bad xs || P.inertia.ram

def last : List (Leg ι) → Nat
  | [] => 0
  | f :: xs => max (if f.m = 0 then 0 else P.stop f.curve) (last xs)

theorem steps : Steps t P.exponent P.single := by
  intro f xs
  have hw := total_linear (xs := P.bands) (w := Band.width)
    (g := fun b => b.row.loss xs) (h := fun b => b.row.atom f)
    (e := fun b => b.row.loss (f :: xs)) (a := f.k) (b := dim t xs)
    (fun b _ => b.nonneg) (fun b _ => b.row.toFiber.steps f xs)
  have hi := P.inertia.toFiber.steps f xs
  unfold exponent single integrate
  exact le_trans (add_le_add hi hw) (le_of_eq (by grind))

theorem disc_nn : 0 ≤ P.disc := by
  have h := total_nonneg (xs := P.bands) (g := fun b => b.width * b.row.reg)
    (fun b _ => mul_nonneg b.nonneg b.row.reg_nn)
  unfold disc integrate
  have := P.inertia.reg_nn
  grind

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem span_zero : P.span 0 = 0 := by
  unfold span
  induction P.bands with
  | nil => rfl
  | cons b bs ih => rw [total_cons, ih]; simp [bit, mul_zero, add_zero]

theorem span_nn (n : Nat) : 0 ≤ P.span n :=
  total_nonneg (fun b _ => mul_nonneg b.nonneg (bit_nn _))

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem stop_le {xs : List (Leg ι)} {f : Leg ι} (hf : f ∈ xs) (hm : f.m ≠ 0) :
    P.stop f.curve ≤ P.last xs := by
  induction xs with
  | nil => simp at hf
  | cons g xs ih =>
    rw [last]
    rcases List.mem_cons.mp hf with rfl | h
    · rw [ite_eq_right hm]
      omega
    · have := ih h
      omega

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- No disjointness assumption. A nonempty union ends at one active factor. -/
theorem attained (xs : List (Leg ι)) (h : 0 < P.last xs) :
    ∃ f ∈ xs, 0 < f.m ∧ P.stop f.curve = P.last xs := by
  induction xs with
  | nil => simp [last] at h
  | cons f xs ih =>
    rw [last] at h ⊢
    by_cases hi : (if f.m = 0 then 0 else P.stop f.curve) ≤ P.last xs
    · rw [Nat.max_eq_right hi] at h ⊢
      obtain ⟨g, hg, hm, hs⟩ := ih h
      exact ⟨g, List.mem_cons_of_mem _ hg, hm, hs⟩
    · have hm : f.m ≠ 0 := by intro he; simp [he] at hi
      rw [ite_eq_right hm] at hi ⊢
      exact ⟨f, List.mem_cons_self, by omega, by omega⟩

theorem active_le (xs : List (Leg ι)) : (bit (P.active xs) : R) ≤ bit (P.bad xs) := by
  have h : P.active xs = true → P.bad xs = true := by
    simp only [active, bad, List.any_eq_true, decide_eq_true_eq]
    rintro ⟨f, hf, _, hd⟩
    exact ⟨f, hf, hd⟩
  unfold bit
  split <;> split <;> grind


theorem excluded_le (xs : List (Leg ι)) :
    (bit (P.excluded xs) : R) ≤ bit (P.bad xs) + 2 * P.disc := by
  have he : (bit (P.excluded xs) : R) ≤ bit (P.bad xs) + bit P.inertia.ram := by
    unfold excluded
    cases P.bad xs <;> cases P.inertia.ram <;> simp [bit] <;> grind
  have hw := total_nonneg (xs := P.bands) (g := fun b => b.width * b.row.reg)
    (fun b _ => mul_nonneg b.nonneg b.row.reg_nn)
  have hi := P.inertia.cover
  unfold disc integrate
  grind

theorem local_bound (ht : 0 < t) (xs : List (Leg ι)) :
    P.exponent xs ≤ dim t xs * (bit (P.active xs) + P.span (P.last xs) + 2 * P.disc) := by
  have hi : P.inertia.loss xs ≤ dim t xs * (bit (P.active xs) + 2 * P.inertia.reg) := by
    apply Row.bound _ ht
    intro ha f hf
    apply P.tame_clear
    by_cases hm : f.m = 0
    · exact .inl hm
    right
    by_cases hd : P.drop f.curve = 0
    · exact hd
    have h : P.active xs = true :=
      List.any_eq_true.mpr ⟨f, hf, decide_eq_true (by omega)⟩
    simp [ha] at h
  have hw : total P.bands (fun b => b.width * b.row.loss xs) ≤
      dim t xs * P.span (P.last xs) +
      (2 * dim t xs) * total P.bands (fun b => b.width * b.row.reg) := by
    apply total_linear (fun b _ => b.nonneg)
    intro b hb
    have h := b.row.bound ht xs (decide (b.j < P.last xs)) (by
      intro ho f hf
      apply P.wild_clear b hb
      by_cases hm : f.m = 0
      · exact .inl hm
      have := P.stop_le hf hm
      simp only [decide_eq_false_iff_not] at ho
      right
      omega)
    exact le_trans h (le_of_eq (by grind))
  unfold exponent disc integrate
  exact le_trans (add_le_add hi hw) (le_of_eq (by grind))

/-- The classical upper bounds on the rank-two conductor exponent. -/
def cap (p : Nat) : R := if p = 2 then 8 else if p = 3 then 5 else 2

def extra (p : Nat) : R :=
  3 * bit (decide (p = 2)) + (3 / 2 : R) * bit (decide (p = 3))

theorem half_eq : (3 / 2 : R) * 2 = 3 := Field.div_mul_cancel (by grind)

theorem cap_eq (p : Nat) : (cap p : R) = 2 + 2 * extra p := by
  have h := half_eq (R := R)
  unfold cap extra bit
  by_cases h2 : p = 2
  · subst p; simp; grind
  by_cases h3 : p = 3
  · subst p; simp; grind
  simp [h2, h3]
  grind

theorem extra_nn (p : Nat) : 0 ≤ (extra p : R) := by
  have := cap_eq (R := R) p
  unfold cap at this
  split at this <;> try split at this
  all_goals grind

theorem span_bound (xs : List (Leg ι)) {p : Nat}
    (hp : ∀ f ∈ xs, P.elliptic f.curve ≤ cap p) :
    P.span (P.last xs) ≤ (bit (P.active xs) : R) * extra p := by
  by_cases hz : P.last xs = 0
  · rw [hz, span_zero]
    exact mul_nonneg (bit_nn _) (extra_nn _)
  obtain ⟨f, hf, hm, he⟩ := P.attained xs (by omega)
  have hd := P.full f.curve (by omega)
  have ha : P.active xs = true :=
    List.any_eq_true.mpr ⟨f, hf, decide_eq_true ⟨hm, by omega⟩⟩
  have h := hp f hf
  rw [elliptic, he, hd, cap_eq] at h
  rw [ha, show (bit true : R) = 1 from rfl, one_mul]
  grind

theorem prime_bound (ht : 0 < t) (xs : List (Leg ι)) {p : Nat}
    (hp : ∀ f ∈ xs, P.elliptic f.curve ≤ cap p) :
    P.exponent xs ≤ dim t xs *
      (bit (P.active xs) + 2 * P.disc + bit (P.active xs) * extra p) := by
  apply le_trans (P.local_bound ht xs)
  apply mul_le_mul_of_nonneg_left _ (le_of_lt (dim_pos ht _))
  have := P.span_bound xs hp
  grind

end Place


/-! ## Simultaneous prime sums -/

/-- Use a list containing all relevant primes exactly once and w p = log p.
Values at nonprimes may be set to zero. -/
structure Ledger (ι : Type v) (t : R) where
  ps : List Nat
  distinct : ps.Nodup
  w : Nat → R
  weight_nn : ∀ p, 0 ≤ w p
  place : Nat → Place ι t

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_at (xs : List Nat) (nd : xs.Nodup) (q : Nat) (g : Nat → R) :
    total xs (fun p => g p * bit (decide (p = q))) = if q ∈ xs then g q else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp nd
    rw [total_cons, ih ht]
    by_cases h : x = q
    · subst x; simp [bit, hn, mul_one, add_zero]
    · have h' := Ne.symm h
      simp [bit, h, h', mul_zero, add_comm (0 : R), add_zero]

namespace Ledger
variable (A : Ledger ι t)

def weighted (g : Nat → R) : R := total A.ps (fun p => A.w p * g p)
def logC (xs : List (Leg ι)) : R := A.weighted (fun p => (A.place p).exponent xs)
def logSingle (f : Leg ι) : R := A.weighted (fun p => (A.place p).single f)
def logRoot : R := A.weighted (fun p => (A.place p).disc)
def logN (xs : List (Leg ι)) : R := A.weighted (fun p => bit ((A.place p).bad xs))
def logPlus (xs : List (Leg ι)) : R := A.weighted (fun p => bit ((A.place p).active xs))
def atPlus (xs : List (Leg ι)) (q : Nat) : R :=
  if q ∈ A.ps then A.w q * bit ((A.place q).active xs) else 0
def correction (xs : List (Leg ι)) : R := 3 * A.atPlus xs 2 + 3 / 2 * A.atPlus xs 3
def caps (xs : List (Leg ι)) : Prop :=
  ∀ p ∈ A.ps, ∀ f ∈ xs, (A.place p).elliptic f.curve ≤ Place.cap p

theorem weighted_mono {g h : Nat → R} (b : ∀ p ∈ A.ps, g p ≤ h p) :
    A.weighted g ≤ A.weighted h :=
  total_mono (fun p hp => mul_le_mul_of_nonneg_left (b p hp) (A.weight_nn p))

theorem weighted_nn {g : Nat → R} (b : ∀ p ∈ A.ps, 0 ≤ g p) :
    0 ≤ A.weighted g :=
  total_nonneg (fun p hp => mul_nonneg (A.weight_nn p) (b p hp))

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem weighted_add (g h : Nat → R) :
    A.weighted (fun p => g p + h p) = A.weighted g + A.weighted h := by
  unfold weighted
  simp only [left_distrib, total_add]

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem weighted_scale (c : R) (g : Nat → R) :
    A.weighted (fun p => c * g p) = c * A.weighted g := by
  unfold weighted
  simp only [mul_left_comm (A.w _) c, total_scale]

theorem steps : Steps t A.logC A.logSingle := by
  intro f xs
  exact total_linear (w := A.w) (g := fun p => (A.place p).exponent xs)
    (h := fun p => (A.place p).single f) (e := fun p => (A.place p).exponent (f :: xs))
    (fun p _ => A.weight_nn p) (fun p _ => (A.place p).steps f xs)

/-- The cofactor-weighted sum for the actual conductor functional. -/
theorem normalized_sum (ht : 0 < t) (xs : List (Leg ι)) :
    A.logC xs / dim t xs ≤ A.logC [] / t + total xs (fun f => A.logSingle f / f.k) :=
  normalized ht A.steps xs

theorem plus_nn (xs : List (Leg ι)) : 0 ≤ A.logPlus xs :=
  A.weighted_nn (fun _ _ => bit_nn _)

theorem root_nn : 0 ≤ A.logRoot := A.weighted_nn (fun p _ => (A.place p).disc_nn)

theorem plus_le (xs : List (Leg ι)) : A.logPlus xs ≤ A.logN xs :=
  A.weighted_mono (fun p _ => (A.place p).active_le xs)

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem exception_sum (xs : List (Leg ι)) :
    A.weighted (fun p => bit ((A.place p).active xs) * Place.extra p) = A.correction xs := by
  unfold weighted Place.extra correction atPlus
  rw [← total_at A.ps A.distinct 2 (fun p => A.w p * bit ((A.place p).active xs)),
      ← total_at A.ps A.distinct 3 (fun p => A.w p * bit ((A.place p).active xs)),
      ← total_scale, ← total_scale, ← total_add]
  apply congrArg (total A.ps)
  funext p
  grind

/-- The first, active-prime version of (7). -/
theorem conductor (ht : 0 < t) (xs : List (Leg ι)) (hc : A.caps xs) :
    A.logC xs / dim t xs ≤ A.logPlus xs + 2 * A.logRoot + A.correction xs := by
  apply (div_le_pos (dim_pos ht xs)).mpr
  rw [mul_comm]
  unfold logC logPlus logRoot
  rw [← exception_sum, ← weighted_scale, ← weighted_add, ← weighted_add, ← weighted_scale]
  exact A.weighted_mono (fun p hp => (A.place p).prime_bound ht xs (hc p hp))

theorem atPlus_le (xs : List (Leg ι)) (p : Nat) : A.atPlus xs p ≤ A.w p := by
  have h := A.weight_nn p
  unfold atPlus bit
  split <;> try split
  all_goals grind

theorem correction_le (xs : List (Leg ι)) (h₂ : A.w 2 ≤ 1) (h₃ : A.w 3 ≤ 2) :
    A.correction xs ≤ 6 := by
  have a := le_trans (A.atPlus_le xs 2) h₂
  have b := le_trans (A.atPlus_le xs 3) h₃
  have h := Place.half_eq (R := R)
  have h' := mul_le_mul_of_nonneg_left b (show (0 : R) ≤ 3 / 2 by grind)
  unfold correction
  grind


/-! ## First powers on the support of a test -/

/-- Prime selection is independent of the symmetric power exponents. -/
def selected (xs : List (Leg ι)) (support : Nat → Bool) (p : Nat) : R :=
  bit ((A.place p).excluded xs && support p)

def badWeight (xs : List (Leg ι)) (support : Nat → Bool) : R :=
  A.weighted (A.selected xs support)

theorem badWeight_nn (xs : List (Leg ι)) (support : Nat → Bool) :
    0 ≤ A.badWeight xs support := A.weighted_nn (fun _ _ => bit_nn _)

theorem bad_primes (xs : List (Leg ι)) (support : Nat → Bool) :
    A.badWeight xs support ≤ A.logN xs + 2 * A.logRoot := by
  unfold badWeight logN logRoot
  rw [← weighted_scale, ← weighted_add]
  apply A.weighted_mono
  intro p _
  apply le_trans _ ((A.place p).excluded_le xs)
  unfold selected
  cases support p <;> simp [bit] <;> split <;> grind

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem inactive (xs : List (Leg ι)) (hm : ∀ f ∈ xs, f.m = 0) :
    A.logPlus xs = 0 ∧ A.correction xs = 0 := by
  have ha (p : Nat) : (A.place p).active xs = false := by
    cases h : (A.place p).active xs with
    | false => rfl
    | true =>
      obtain ⟨f, hf, he⟩ := List.any_eq_true.mp h
      have hf' : 0 < f.m ∧ 0 < (A.place p).drop f.curve := of_decide_eq_true he
      have := hm f hf
      omega
  constructor
  · unfold logPlus weighted
    induction A.ps with
    | nil => rfl
    | cons p ps ih => rw [total_cons, ih]; simp [ha, bit, mul_zero, add_zero]
  · simp [correction, atPlus, ha, bit, mul_zero, add_zero]

omit [LawfulOrderLT R] in
/-- A list of absolute values of local roots. The hypotheses also allow
the empty inverse factor. -/
theorem root_mass (bs : List R) {D : R} (hn : (bs.length : R) ≤ D)
    (hb : ∀ b ∈ bs, b ≤ 1) : total bs id ≤ D := by
  apply le_trans _ hn
  clear hn
  induction bs with
  | nil => rw [total_nil, List.length_nil, natCast_zero]; exact le_refl _
  | cons b bs ih =>
    rw [total_cons, List.length_cons, natCast_succ, add_comm (bs.length : R)]
    exact add_le_add (hb b List.mem_cons_self) (ih fun y hy => hb y (List.mem_cons_of_mem _ hy))

def deleted (xs : List (Leg ι)) (support : Nat → Bool)
    (W : Nat → R) (roots : Nat → List R) : R :=
  A.weighted (fun p => (W p * total (roots p) id) * A.selected xs support p)

/-- Deletion after taking absolute values. No bound at an admissible
prime or off the support is used. -/
theorem first_powers (xs : List (Leg ι)) (support : Nat → Bool)
    (W : Nat → R) (roots : Nat → List R) {c : R} (ht : 0 < t)
    (data : ∀ p ∈ A.ps, (A.place p).excluded xs = true → support p = true →
      0 ≤ W p ∧ W p ≤ c ∧ ((roots p).length : R) ≤ dim t xs ∧ ∀ b ∈ roots p, b ≤ 1) :
    A.deleted xs support W roots ≤ (c * dim t xs) * A.badWeight xs support := by
  unfold deleted badWeight
  rw [← weighted_scale]
  apply A.weighted_mono
  intro p hp
  unfold selected
  cases h : ((A.place p).excluded xs && support p) with
  | false => simp [bit, mul_zero]
  | true =>
    obtain ⟨he, hs⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hw, hw', hn, hb⟩ := data p hp he hs
    rw [show (bit true : R) = 1 from rfl, mul_one, mul_one]
    exact le_trans (mul_le_mul_of_nonneg_left (root_mass _ hn hb) hw)
      (mul_le_mul_of_nonneg_right hw' (le_of_lt (dim_pos ht _)))

end Ledger


/-! ## The logarithms and constants in (6a) and (6) -/

/-- Only positive arguments are used. -/
structure Log (R : Type u) [Field R] [LE R] [LT R] where
  val : R → R
  mono : ∀ {x y}, 0 < x → x ≤ y → val x ≤ val y
  mul : ∀ {x y}, 0 < x → 0 < y → val (x * y) = val x + val y
  two : val 2 ≤ 1

namespace Log
variable (L : Log R)

theorem one : L.val 1 = 0 := by
  have h := L.mul (x := 1) (y := 1) (by grind) (by grind)
  rw [mul_one] at h
  grind

theorem nn {x : R} (h : 1 ≤ x) : 0 ≤ L.val x := by
  have h' := L.mono (by grind) h
  rwa [L.one] at h'

theorem dyadic (n : Nat) : L.val (2 ^ n) ≤ (n : R) := by
  induction n with
  | zero => rw [pow_zero, L.one, natCast_zero]; exact le_refl _
  | succ n ih =>
    have h : 0 < (2 : R)^n := by
      clear ih
      induction n with
      | zero => rw [pow_zero]; grind
      | succ n ih => rw [pow_succ]; exact mul_pos ih (by grind)
    rw [pow_succ, L.mul h (by grind), natCast_succ]
    exact add_le_add ih L.two

theorem height {m y : R} (hm : 0 ≤ m) (hy : 1 ≤ y) :
    L.val (3 + m + y) ≤ 1 + L.val (2 + m) + L.val y := by
  have hh : 3 + m + y ≤ 2 * (2 + m) * y := by
    have := mul_le_mul_of_nonneg_left hy hm
    grind
  have hx := L.mono (by grind) hh
  rw [L.mul (by grind) (by grind), L.mul (by grind) (by grind)] at hx
  have := L.two
  grind
end Log

def degreeSum (xs : List (Leg ι)) : R := total xs (fun f => (f.m : R))
theorem degreeSum_nn (xs : List (Leg ι)) : 0 ≤ (degreeSum xs : R) :=
  total_nonneg (fun _ _ => natCast_nonneg)

def budget (L : Log R) (N r y : R) (xs : List (Leg ι)) : R :=
  1 + N + 2 * r + L.val (2 + degreeSum xs) + L.val y

theorem budget_ge (L : Log R) (N r : R) {y : R} (hy : 1 ≤ y)
    (xs : List (Leg ι)) : 1 + N + 2 * r ≤ budget L N r y xs := by
  have hm := degreeSum_nn (R := R) xs
  have := L.nn (show 1 ≤ 2 + degreeSum xs (R := R) by grind)
  have := L.nn hy
  unfold budget
  grind

def K6 (c : R) : R := 2^38 * (1 + c)^2

namespace Ledger
variable (A : Ledger ι t)

/-- Raw height in the contour estimate, y = 1/h. -/
def star (L : Log R) (xs : List (Leg ι)) (y : R) : R :=
  A.logC xs + dim t xs * L.val (3 + degreeSum xs + y)

theorem star_bound (L : Log R) (xs : List (Leg ι)) (ht : 0 < t) (hc : A.caps xs)
    (h₂ : A.w 2 ≤ 1) (h₃ : A.w 3 ≤ 2) {y : R} (hy : 1 ≤ y) :
    A.star L xs y ≤ 7 * dim t xs * budget L (A.logPlus xs) A.logRoot y xs := by
  have hd := dim_pos ht xs
  have hC := (div_le_pos hd).mp (A.conductor ht xs hc)
  have hh := L.height (degreeSum_nn xs) hy
  have hN := A.plus_nn xs
  have hr := A.root_nn
  have hb := budget_ge L (A.logPlus xs) A.logRoot hy xs
  have hx := A.correction_le xs h₂ h₃
  have he : A.logPlus xs + 2 * A.logRoot + A.correction xs + L.val (3 + degreeSum xs + y) ≤
      7 * budget L (A.logPlus xs) A.logRoot y xs := by
    unfold budget at *
    grind
  have := mul_le_mul_of_nonneg_right he (le_of_lt hd)
  unfold star
  grind

end Ledger


/-- Bookkeeping after the two analytic estimates. S denotes √X.
The constant for deletion is kept separate until the last inequality. -/
theorem combine {c S D B B' W E P Q e : R}
    (hc : 0 ≤ c) (hS : 1 ≤ S) (hD : 0 < D)
    (hB : 1 ≤ B) (hb : B ≤ B') (hw : W ≤ B')
    (hE : E ≤ 2^32 * (1+c)^2 * S * (7 * D * B))
    (hP : P ≤ 40 * c * D * S) (hQ : Q ≤ c * D * W)
    (he : e ≤ E + P + Q) :
    e ≤ D * (2^36 * (1+c)^2 * S * B + c * W) ∧
    e ≤ K6 c * D * S * B' := by
  have hd := le_of_lt hD
  have hs : 0 ≤ S := by grind
  have hbb : 0 ≤ B := by grind
  have hf : c ≤ (1+c)^2 := by have := sq_nonneg (a := c); grind
  have hds := mul_nonneg hd hs
  have hsq := sq_nonneg (a := 1+c)
  have hn := mul_nonneg hsq hds
  have ha := mul_le_mul_of_nonneg_right hf hds
  have hl := mul_le_mul_of_nonneg_left hB hn
  have hu := mul_le_mul_of_nonneg_left hb hn
  have hw' := mul_le_mul_of_nonneg_left hw (mul_nonneg hc hd)
  have hcS := mul_le_mul_of_nonneg_left hS hc
  have hB' : 0 ≤ B' := le_trans hbb hb
  have hs' := mul_le_mul_of_nonneg_right hf hs
  have hq' := mul_le_mul_of_nonneg_right (le_trans (by simpa only [mul_one] using hcS) hs')
    (mul_nonneg hd hB')
  unfold K6
  constructor <;> grind


/-- The paper inputs for one moment, before the conductor or deletion
bounds. E and P bound the contour error and higher powers respectively. -/
structure Ledger.Input (A : Ledger ι t) (L : Log R) (xs : List (Leg ι)) (y c S e : R) where
  support : Nat → Bool
  W : Nat → R
  roots : Nat → List R
  E : R
  P : R
  caps : A.caps xs
  data : ∀ p ∈ A.ps, (A.place p).excluded xs = true → support p = true →
    0 ≤ W p ∧ W p ≤ c ∧ ((roots p).length : R) ≤ dim t xs ∧ ∀ b ∈ roots p, b ≤ 1
  contour : E ≤ 2^32 * (1+c)^2 * S * A.star L xs y
  higher : P ≤ 40 * c * dim t xs * S
  triangle : e ≤ E + P + A.deleted xs support W roots

/-- Finite part of Proposition 3. The contour and higher-power inputs
are unnormalized, with the actual conductor still in the contour term. -/
theorem Ledger.moment (A : Ledger ι t) (L : Log R) (xs : List (Leg ι))
    (ht : 0 < t) (h₂ : A.w 2 ≤ 1) (h₃ : A.w 3 ≤ 2)
    {y c S e : R} (hy : 1 ≤ y) (hc : 0 ≤ c) (hS : 1 ≤ S)
    (I : A.Input L xs y c S e) :
    e ≤ dim t xs * (2^36 * (1+c)^2 * S * budget L (A.logPlus xs) A.logRoot y xs +
          c * A.badWeight xs I.support) ∧
    e ≤ K6 c * dim t xs * S * budget L (A.logN xs) A.logRoot y xs := by
  have hB := budget_ge L (A.logPlus xs) A.logRoot hy xs
  have hw := le_trans (A.bad_primes xs I.support)
    (le_trans (show A.logN xs + 2 * A.logRoot ≤ 1 + A.logN xs + 2 * A.logRoot by grind)
      (budget_ge L (A.logN xs) A.logRoot hy xs))
  have ha := A.plus_nn xs
  have hr := A.root_nn
  have hm := A.plus_le xs
  have hn : 0 ≤ 2^32 * (1+c)^2 * S :=
    mul_nonneg (mul_nonneg (by grind) sq_nonneg) (by grind)
  exact combine hc hS (dim_pos ht xs) (by grind) (by unfold budget; grind) hw
    (le_trans I.contour (mul_le_mul_of_nonneg_left
      (A.star_bound L xs ht I.caps h₂ h₃ hy) hn)) I.higher
    (A.first_powers xs I.support I.W I.roots ht I.data) I.triangle


/-! ## Angular rank sums in §4 -/

theorem dyadic_ge (n : Nat) : (1 : R) ≤ 2 ^ n := by
  induction n with
  | zero => rw [pow_zero]; exact le_refl _
  | succ n ih => rw [pow_succ]; grind

theorem dyadic_mono {i n : Nat} (h : i ≤ n) : (2 : R)^i ≤ 2^n := by
  induction h with
  | refl => exact le_refl _
  | @step j _ ih => rw [pow_succ]; have := dyadic_ge (R := R) j; grind

/-- Finite rank truncation for one coordinate. The entries of terms are
exponents m, and coeff m is the absolute coefficient at k = m + 1. -/
structure Block (ι : Type v) (R : Type u) where
  curve : ι
  terms : List Nat
  coeff : Nat → R
  rho : R
  level : Nat
  ratio : R

namespace Block
variable (b : Block ι R)

def leg (m : Nat) : Leg ι := ⟨b.curve, m⟩
def mass (m : Nat) : R := b.coeff m * (b.leg m).k
def fee (L : Log R) (m : Nat) : R := L.val (1 + (b.leg m).k * b.rho)
def plain : R := total b.terms b.mass
def logged (L : Log R) : R := total b.terms (fun m => b.mass m * b.fee L m)
def allowance (U : R) : R := U * b.ratio * 2^b.level

/-- The two one-variable sums may have different constants.
V is the ratio of the allowed logarithmic cost to the plain allowance. -/
structure Good (L : Log R) (U V : R) : Prop where
  positive : ∀ m ∈ b.terms, 0 ≤ b.coeff m
  rho_nn : 0 ≤ b.rho
  unweighted : b.plain ≤ b.allowance U
  weighted : b.logged L ≤ b.allowance U * V

theorem Good.allow_nn {b : Block ι R} {L : Log R} {U V : R} (h : b.Good L U V) :
    0 ≤ b.allowance U :=
  le_trans (total_nonneg (fun m hm => mul_nonneg (h.positive m hm)
    (le_of_lt (b.leg m).pos))) h.unweighted

theorem fee_nn (L : Log R) (m : Nat) (hr : 0 ≤ b.rho) : 0 ≤ b.fee L m := by
  apply L.nn
  have := mul_nonneg (le_of_lt (show 0 < ((b.leg m).k : R) from Leg.pos _)) hr
  grind

/-- Logarithmic increment for adjoining a rank, with one common T.
This avoids even the d in the paper's bound for the initial height. -/
theorem increment (L : Log R) (m : Nat) (xs : List (Leg ι)) {T : R}
    (hT : 1 ≤ T) (hr : 0 ≤ b.rho) (hs : 1 ≤ T * b.rho) :
    L.val (T + degreeSum (b.leg m :: xs)) ≤
      L.val (T + degreeSum xs) + b.fee L m := by
  have hn := degreeSum_nn (R := R) xs
  have hk := (b.leg m).pos (R := R)
  have hm : (m : R) ≤ (b.leg m).k := by unfold Leg.k leg; simp; grind
  have h0 := mul_nonneg (le_of_lt hk) hr
  have ht : 1 ≤ (T + degreeSum xs) * b.rho := by
    have := mul_nonneg hn hr
    grind
  have hd : degreeSum (b.leg m :: xs) = (m : R) + degreeSum xs := rfl
  rw [hd, fee, ← L.mul (by grind) (by grind)]
  apply L.mono (by have := natCast_nonneg (a := m) (R := R); grind)
  have := mul_le_mul_of_nonneg_left ht (le_of_lt hk)
  grind

end Block

/-- Nested sums over arbitrary separate truncations of the rank series. -/
def grid : List (Block ι R) → (List (Leg ι) → R) → R
  | [], F => F []
  | b :: bs, F => total b.terms (fun m =>
      b.coeff m * grid bs (fun xs => F (b.leg m :: xs)))

def fits : List (Block ι R) → List (Leg ι) → Prop
  | [], xs => xs = []
  | b :: bs, xs => ∃ m ∈ b.terms, ∃ ys, fits bs ys ∧ xs = b.leg m :: ys

theorem product_nonneg {xs : List α} {g : α → R} (hn : ∀ i ∈ xs, 0 ≤ g i) :
    0 ≤ product xs g := by
  induction xs with
  | nil => exact zero_le_one
  | cons a xs ih =>
    exact mul_nonneg (hn a List.mem_cons_self) (ih fun i hi => hn i (List.mem_cons_of_mem _ hi))

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- A sum with one varying logarithmic cost, before using (12). -/
theorem Block.split (b : Block ι R) (L : Log R) (H q : R) :
    total b.terms (fun m => q * (b.mass m * (H + b.fee L m))) =
      q * (H * b.plain + b.logged L) := by
  rw [total_scale]
  unfold Block.plain Block.logged
  apply congrArg (q * ·)
  rw [← total_scale, ← total_add]
  apply congrArg (total b.terms)
  funext m
  grind


/-- Pointwise moment estimates imply a product bound. The proof
uses the logarithmic estimate in exactly one slot at a time. -/
theorem grid_budget (L : Log R) (bs : List (Block ι R)) {U V T a q : R}
    (hV : 0 ≤ V) (hT : 1 ≤ T) (ha : 0 ≤ a) (hq : 0 ≤ q) (ht : 0 < t)
    (good : ∀ b ∈ bs, b.Good L U V)
    (scale : ∀ b ∈ bs, 1 ≤ T * b.rho)
    (F : List (Leg ι) → R)
    (point : ∀ xs, fits bs xs → F xs ≤ q * dim t xs * (a + L.val (T + degreeSum xs))) :
    grid bs F ≤ q * t * product bs (fun b => b.allowance U) *
      (a + L.val T + (bs.length : R) * V) := by
  induction bs generalizing a q F with
  | nil =>
    have h := point [] rfl
    simpa only [grid, dim_nil, degreeSum, total_nil, add_zero, product_nil,
      mul_one, List.length_nil, natCast_zero, zero_mul] using h
  | cons b bs ih =>
    have hb := good b List.mem_cons_self
    have gt : ∀ c ∈ bs, c.Good L U V := fun c hc => good c (List.mem_cons_of_mem _ hc)
    have st : ∀ c ∈ bs, 1 ≤ T * c.rho := fun c hc => scale c (List.mem_cons_of_mem _ hc)
    let H := a + L.val T + (bs.length : R) * V
    let z := q * t * product bs (fun c => c.allowance U)
    have hz : 0 ≤ z := mul_nonneg (mul_nonneg hq (le_of_lt ht))
      (product_nonneg fun c hc => (gt c hc).allow_nn)
    have hH : 0 ≤ H := by
      have := L.nn hT
      have := mul_nonneg (natCast_nonneg (R := R) (a := bs.length)) hV
      unfold H
      grind
    rw [grid]
    refine le_trans (b := total b.terms (fun m => z * (b.mass m * (H + b.fee L m)))) ?_ ?_
    · apply total_mono
      intro m hm
      have hk := le_of_lt ((b.leg m).pos (R := R))
      have hfee := b.fee_nn L m hb.rho_nn
      have ihr := ih (a := a + b.fee L m) (q := q * (b.leg m).k)
        (by grind) (mul_nonneg hq hk) gt st (fun xs => F (b.leg m :: xs)) (by
          intro xs hx
          apply le_trans (point _ ⟨m, hm, xs, hx, rfl⟩)
          rw [dim_cons, ← mul_assoc q]
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg hq hk) (le_of_lt (dim_pos ht _)))
          have := b.increment L m xs hT hb.rho_nn (scale b List.mem_cons_self)
          grind)
      apply le_trans (mul_le_mul_of_nonneg_left ihr (hb.positive m hm))
      apply le_of_eq
      unfold Block.mass z H
      grind
    · rw [Block.split]
      have h₀ := add_le_add (mul_le_mul_of_nonneg_left hb.unweighted hH) hb.weighted
      apply le_trans (mul_le_mul_of_nonneg_left h₀ hz)
      apply le_of_eq
      rw [product_cons, List.length_cons, natCast_succ]
      unfold H z
      grind


def levels (bs : List (Block ι R)) : Nat := bs.foldr (fun b n => b.level + n) 0

omit [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem level_le {bs : List (Block ι R)} {b : Block ι R} (hb : b ∈ bs) :
    b.level ≤ levels bs := by
  induction bs with
  | nil => simp at hb
  | cons a bs ih =>
    change b.level ≤ a.level + levels bs
    rcases List.mem_cons.mp hb with rfl | h
    · omega
    · have := ih h
      omega

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem product_allowance (U : R) (bs : List (Block ι R)) :
    product bs (fun b => b.allowance U) = U ^ bs.length * product bs Block.ratio * 2^levels bs := by
  induction bs with
  | nil => simp [levels, pow_zero, mul_one]
  | cons b bs ih =>
    rw [product_cons, ih, List.length_cons, pow_succ, product_cons,
      show levels (b :: bs) = b.level + levels bs from rfl, pow_add]
    unfold Block.allowance
    grind

/-- Use r = 1/w_* and x = X/H. This base logarithm has no d in it. -/
def baseLog (L : Log R) (N rK x r : R) : R :=
  1 + N + 2 * rK + L.val x + L.val (2+r)

def initial (r : R) (n : Nat) : R := 2^3 * (2+r) * 2^n

theorem initial_ge {r : R} (hr : 0 ≤ r) (n : Nat) : 2 ≤ initial r n := by
  have h := mul_le_mul_of_nonneg_left (dyadic_ge (R := R) n) (show 0 ≤ 2+r by grind)
  unfold initial
  grind

theorem initial_log (L : Log R) {r : R} (hr : 0 ≤ r) (n : Nat) :
    L.val (initial r n) ≤ 3 + L.val (2+r) + (n : R) := by
  have hn := dyadic_ge (R := R) n
  have h3 := L.dyadic 3
  have h := L.dyadic n
  unfold initial
  rw [L.mul (by grind) (by grind), L.mul (by grind) (by grind)]
  grind

theorem common_height {b : Block ι R} {bs : List (Block ι R)} {r : R}
    (hr : 0 ≤ r) (hb : b ∈ bs) (hn : 0 ≤ b.rho)
    (h : 1 ≤ 8 * r * 2^b.level * b.rho) : 1 ≤ initial r (levels bs) * b.rho := by
  apply le_trans h
  apply mul_le_mul_of_nonneg_right _ hn
  have h₁ := mul_le_mul_of_nonneg_left (dyadic_mono (level_le hb)) hr
  have h₂ := dyadic_ge (R := R) (levels bs)
  unfold initial
  grind

/-- The finite error estimate of (13) before absorbing constants.
The pointwise inequality is the form obtained from Ledger.moment,
with q = K6 c times √X. No growth 2^j is incurred. -/
theorem fourier_budget (L : Log R) (bs : List (Block ι R)) (j : Nat) {N rK x r U V q : R}
    (hN : 0 ≤ N) (hrK : 0 ≤ rK) (hx : 1 ≤ x) (hr : 0 ≤ r)
    (hV : 0 ≤ V) (hq : 0 ≤ q) (ht : 0 < t)
    (good : ∀ b ∈ bs, b.Good L U V)
    (width : ∀ b ∈ bs, 1 ≤ 8 * r * 2 ^ b.level * b.rho)
    (F : List (Leg ι) → R)
    (point : ∀ xs, fits bs xs → F xs ≤ q * dim t xs * budget L N rK (x * 2^j) xs) :
    grid bs F ≤ q * t * (U^bs.length * product bs Block.ratio * 2^levels bs) *
      (baseLog L N rK x r + 3 + (levels bs : R) + (j : R) + (bs.length : R) * V) := by
  let T := initial r (levels bs)
  let a := 1 + N + 2 * rK + L.val (x * 2^j)
  have hT : 2 ≤ T := initial_ge hr _
  have hj := dyadic_ge (R := R) j
  have hxp : 0 < x := by grind
  have hlog : L.val (x * 2^j) = L.val x + L.val (2^j) := L.mul hxp (by grind)
  have ha : 0 ≤ a := by
    have := L.nn hx
    have := L.nn hj
    unfold a
    grind
  have he : ∀ xs, fits bs xs → F xs ≤ q * dim t xs * (a + L.val (T + degreeSum xs)) := by
    intro xs hs
    apply le_trans (point xs hs)
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hq (le_of_lt (dim_pos ht _)))
    have hm := degreeSum_nn (R := R) xs
    have hl := L.mono (show 0 < 2 + degreeSum xs (R := R) by grind)
      (show 2 + degreeSum xs ≤ T + degreeSum xs by grind)
    unfold budget a
    grind
  apply le_trans (grid_budget L bs hV (show 1 ≤ T by grind) ha hq ht good
    (fun b hb => common_height hr hb (good b hb).rho_nn (width b hb)) F he)
  rw [← product_allowance]
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (mul_nonneg hq (le_of_lt ht)) (product_nonneg fun b hb => (good b hb).allow_nn))
  have hi : L.val T ≤ 3 + L.val (2+r) + (levels bs : R) := initial_log L hr _
  have hj' := L.dyadic j
  unfold a baseLog
  grind


/-! ## From raw moments to the finite product with characters -/

/-- The tuple with the same curves and every exponent zero. -/
def reference (bs : List (Block ι R)) : List (Leg ι) := bs.map (fun b => b.leg 0)

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem Place.same_bad (P : Place ι t) {bs : List (Block ι R)} {xs : List (Leg ι)}
    (h : fits bs xs) : P.bad xs = P.bad (reference bs) := by
  induction bs generalizing xs with
  | nil => rw [show xs = [] from h]; rfl
  | cons b bs ih =>
    obtain ⟨m, _, ys, hy, rfl⟩ := h
    change (decide (0 < P.drop b.curve) || P.bad ys) =
      (decide (0 < P.drop b.curve) || P.bad (reference bs))
    rw [ih hy]

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem Ledger.same_N (A : Ledger ι t) {bs : List (Block ι R)} {xs : List (Leg ι)}
    (h : fits bs xs) : A.logN xs = A.logN (reference bs) := by
  unfold logN
  apply congrArg A.weighted
  funext p
  rw [(A.place p).same_bad h]

theorem reciprocal_ge {x : R} (hx : 1 ≤ x) (j : Nat) : 1 ≤ x * 2^j := by
  have := mul_le_mul_of_nonneg_left (dyadic_ge (R := R) j) (show 0 ≤ x by grind)
  grind

/-- All finite rank boxes and any finite character expansion. The only
arithmetic error inputs are those *before* (6a). No normalized conductor,
deletion estimate, mixed-moment bound or product estimate is a hypothesis. -/
theorem mixed_product (L : Log R) (bs : List (Block ι R)) (j : Nat)
    {N rK x r U V c S : R} (hN : 0 ≤ N) (hrK : 0 ≤ rK)
    (hx : 1 ≤ x) (hr : 0 ≤ r) (hV : 0 ≤ V) (hc : 0 ≤ c) (hS : 1 ≤ S)
    (good : ∀ b ∈ bs, b.Good L U V)
    (width : ∀ b ∈ bs, 1 ≤ 8 * r * 2 ^ b.level * b.rho)
    (us : List α) (rank weight : α → R)
    (A : (u : α) → Ledger ι (rank u))
    (characters : ∀ u ∈ us, 0 < rank u ∧ 0 ≤ weight u ∧
      (A u).logN (reference bs) = N ∧ (A u).logRoot = rK ∧
      (A u).w 2 ≤ 1 ∧ (A u).w 3 ≤ 2)
    (F : α → List (Leg ι) → R)
    (input : ∀ u ∈ us, ∀ xs, fits bs xs → (A u).Input L xs (x * 2^j) c S (F u xs)) :
    total us (fun u => weight u * grid bs (F u)) ≤
      K6 c * S * total us (fun u => weight u * rank u) *
      (U^bs.length * product bs Block.ratio * 2^levels bs) *
      (baseLog L N rK x r + 3 + (levels bs : R) + (j : R) + (bs.length : R) * V) := by
  let B := U^bs.length * product bs Block.ratio * 2^levels bs
  let H := baseLog L N rK x r + 3 + (levels bs : R) + (j : R) + (bs.length : R) * V
  let q := K6 c * S
  have hq : 0 ≤ q := mul_nonneg (mul_nonneg (by grind) sq_nonneg) (by grind)
  refine le_trans (b := total us (fun u => (q * B * H) * (weight u * rank u))) ?_ ?_
  · apply total_mono
    intro u hu
    obtain ⟨ht, hw, hn, hd, h₂, h₃⟩ := characters u hu
    have point : ∀ xs, fits bs xs →
        F u xs ≤ q * dim (rank u) xs * budget L N rK (x * 2^j) xs := by
      intro xs hs
      have he := ((A u).moment L xs ht h₂ h₃ (reciprocal_ge hx j) hc hS (input u hu xs hs)).2
      rw [(A u).same_N hs, hn, hd] at he
      exact le_trans he (le_of_eq (by unfold q; grind))
    have hg := fourier_budget L bs j hN hrK hx hr hV hq ht good width (F u) point
    apply le_trans (mul_le_mul_of_nonneg_left hg hw)
    apply le_of_eq
    unfold B H
    grind
  · rw [total_scale]
    apply le_of_eq
    unfold q B H
    grind

/-- (12a) costs U on plain slots. If (12) costs K, the multiplier
in mixed_product can be taken to be exactly K/U. -/
theorem Block.of_bounds (b : Block ι R) (L : Log R) {U K : R} (hU : 0 < U)
    (hn : ∀ m ∈ b.terms, 0 ≤ b.coeff m) (hr : 0 ≤ b.rho)
    (h₀ : b.plain ≤ b.allowance U) (h₁ : b.logged L ≤ b.allowance K) :
    b.Good L U (K/U) := by
  refine ⟨hn, hr, h₀, le_trans h₁ (le_of_eq ?_)⟩
  have he : K / U * U = K := Field.div_mul_cancel (by grind)
  unfold allowance
  grind

/-- Scalar absorption for the fine version of (13), with U = 2^12.
Z groups K6, the character mass, the scale product, 2^n and √X.
The expensive constant K occurs only once. -/
theorem fine_constant {Z K H e : R} (d : Nat) (hz : 0 ≤ Z) (hk : 1 ≤ K) (hh : 1 ≤ H)
    (he : e ≤ Z * ((2:R)^12)^d * (H + 3 + (d : R) * (K / 2^12))) :
    e ≤ ((d : R) + 4) * K * Z * 2^(12*d) * H := by
  have hp : ((2:R)^12)^d = 2^(12*d) := by
    clear he
    induction d with
    | zero => rw [pow_zero, Nat.mul_zero, pow_zero]
    | succ d ih => rw [pow_succ, ih, Nat.mul_succ, pow_add]
  rw [hp] at he
  have hK : K / 2^12 ≤ K := by
    apply (div_le_pos (by grind : (0:R) < 2^12)).mpr
    grind
  have hKH := mul_le_mul_of_nonneg_left hh (show 0 ≤ K by grind)
  have hHK := mul_le_mul_of_nonneg_right hk (show 0 ≤ H by grind)
  have hstep : H + 3 + (d : R) * (K / 2^12) ≤ ((d : R) + 4) * K * H := by
    have := mul_le_mul_of_nonneg_left (le_trans hK
      (show K ≤ K * H by grind)) (natCast_nonneg (a := d))
    grind
  have hpow : (0 : R) ≤ 2^(12*d) := le_trans zero_le_one (dyadic_ge _)
  exact le_trans he (le_trans (mul_le_mul_of_nonneg_left hstep (mul_nonneg hz hpow))
    (le_of_eq (by grind)))

/-- A dyadic logarithmic range for the *individual* product error in (13).
For signs use Q = (4/π)^d, S = √X and L = floor(log₂ X).
The remaining constants, character cost and logarithm are grouped in Z. -/
theorem sign_product_range (d n L : Nat) (hd : 40*d ≤ L) (hn : 16*n ≤ L)
    {S Z Q e : R} (hs : 0 < S) (hx : 2^L ≤ S*S) (hz : 0 ≤ Z) (hq : Q ≤ 2^d)
    (he : e*S ≤ Z * (((d : R) + 4) * 2^(12*d) * Q * 2^n)) :
    e * 2^(7*L/80) ≤ 4 * Z := by
  have growth (i : Nat) : (i : R) + 4 ≤ 4 * 2^i := by
    induction i with
    | zero => rw [natCast_zero, pow_zero]; grind
    | succ i ih =>
      have := dyadic_ge (R := R) i
      rw [natCast_succ, pow_succ]
      grind
  have nn (i : Nat) : (0:R) ≤ 2^i := le_trans zero_le_one (dyadic_ge i)
  let a := 7*L/80
  let k := 14*d + n + a
  have hk : k + k ≤ L := by unfold k a; omega
  have hscale : (2:R)^k ≤ S := by
    have hsq := le_trans (dyadic_mono hk) hx
    rw [pow_add] at hsq
    have hp : 0 < (2:R)^k + S := by have := nn k; grind
    apply (mul_le_mul_iff_of_pos_right hp).mp
    grind
  have hcost : ((d : R) + 4) * 2^(12*d) * Q * 2^n * 2^a ≤ 4*S := by
    have hpos : (0:R) ≤ (d : R) + 4 := by have := natCast_nonneg (a := d) (R := R); grind
    have h₁ := mul_le_mul_of_nonneg_left hq (mul_nonneg hpos (nn (12*d)))
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (growth d) (nn (12*d))) (nn d)
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_trans h₁ h₂) (nn n)) (nn a))
    rw [show k = d + 12*d + d + n + a by unfold k; omega,
      pow_add, pow_add, pow_add, pow_add] at hscale
    grind
  apply (mul_le_mul_iff_of_pos_right hs).mp
  have h₁ := mul_le_mul_of_nonneg_right he (nn a)
  have h₂ := mul_le_mul_of_nonneg_left hcost hz
  change e * 2^a * S ≤ 4 * Z * S
  grind

end JointBudget
