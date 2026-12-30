import Init

/-!
# Exchanges and the uniform squeeze in §§7–8 of TwistExtremes

This file is independent of the finite Walsh calculations.
-/

set_option autoImplicit false

namespace TwistMeasures

open Std Lean.Grind Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast Ring.intCast

variable {F X G J I : Type} [Field F] [LE F] [LT F]
  [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

/-! ## Sums, intervals and finite index sets -/

def sum (xs : List I) (f : I → F) : F := xs.foldr (fun i a => f i + a) 0

omit [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
@[simp] theorem sum_nil (f : I → F) : sum [] f = 0 := rfl
omit [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
@[simp] theorem sum_cons (i : I) (xs : List I) (f : I → F) :
    sum (i :: xs) f = f i + sum xs f := rfl

omit [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem sum_eq (xs : List I) {f g : I → F} (h : ∀ i ∈ xs, f i = g i) :
    sum xs f = sum xs g := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [sum_cons, sum_cons, h i (by simp), ih (fun j hj => h j (by simp [hj]))]

theorem sum_le (xs : List I) {f g : I → F} (h : ∀ i ∈ xs, f i ≤ g i) :
    sum xs f ≤ sum xs g := by
  induction xs with
  | nil => exact le_refl _
  | cons i xs ih =>
    have := h i (by simp)
    have := ih (fun j hj => h j (by simp [hj]))
    rw [sum_cons, sum_cons]
    grind only

@[simp] theorem sum_zero (xs : List I) : sum xs (fun _ => (0 : F)) = 0 := by
  induction xs <;> simp only [sum_nil, sum_cons] <;> grind only

theorem sum_add (xs : List I) (f g : I → F) :
    sum xs (fun i => f i + g i) = sum xs f + sum xs g := by
  induction xs <;> simp only [sum_nil, sum_cons] <;> grind only

theorem sum_sub (xs : List I) (f g : I → F) :
    sum xs (fun i => f i - g i) = sum xs f - sum xs g := by
  induction xs <;> simp only [sum_nil, sum_cons] <;> grind only

theorem sum_mul (xs : List I) (f : I → F) (r : F) :
    sum xs (fun i => f i * r) = sum xs f * r := by
  induction xs <;> simp only [sum_nil, sum_cons] <;> grind only

theorem mul_sum (xs : List I) (r : F) (f : I → F) :
    sum xs (fun i => r * f i) = r * sum xs f := by
  induction xs <;> simp only [sum_nil, sum_cons] <;> grind only

theorem sum_const (xs : List I) (r : F) :
    sum xs (fun _ => r) = (xs.length : F) * r := by
  induction xs <;> simp only [sum_nil, sum_cons, List.length_nil, List.length_cons,
    Semiring.natCast_zero, Semiring.natCast_succ] <;> grind only

theorem sum_swap (xs : List I) (ys : List J) (f : I → J → F) :
    sum xs (fun i => sum ys (f i)) = sum ys (fun j => sum xs (fun i => f i j)) := by
  induction xs with
  | nil => simp
  | cons i xs ih => simp only [sum_cons, ih, sum_add]

structure EnumSet (I : Type) where
  items : List I
  unique : items.Nodup
  mem : ∀ i, i ∈ items
  first : I

def atom [DecidableEq G] (a g : G) : F := if a = g then 1 else 0

theorem atom_nonneg [DecidableEq G] (a g : G) : (0 : F) ≤ atom a g := by
  unfold atom
  split <;> grind only

theorem sum_atom_mul [DecidableEq G] (s : EnumSet G) (a : G) (f : G → F) :
    sum s.items (fun g => atom a g * f g) = f a := by
  suffices ∀ xs : List G, xs.Nodup → a ∈ xs →
      sum xs (fun g => atom a g * f g) = f a from this _ s.unique (s.mem a)
  intro xs
  induction xs with
  | nil => simp
  | cons g xs ih =>
    intro hn ha
    obtain ⟨hn, hu⟩ := List.nodup_cons.mp hn
    rw [sum_cons]
    by_cases he : a = g
    · subst g
      have hz : sum xs (fun g => atom a g * f g) = 0 := by
        rw [← sum_zero (F := F) xs]
        apply sum_eq
        intro i hi
        have h : a ≠ i := fun h => hn (h.symm ▸ hi)
        simp only [atom, ite_eq_right h]
        grind only
      rw [hz]
      simp only [atom]
      grind only
    · rw [ih hu ((List.mem_cons.mp ha).resolve_left he)]
      simp only [atom, ite_eq_right he]
      grind only

theorem sum_atom [DecidableEq G] (s : EnumSet G) (a : G) :
    sum s.items (atom a : G → F) = 1 := by
  have h := sum_atom_mul s a (fun _ => (1 : F))
  rw [sum_mul] at h
  grind only

theorem pigeon (s : EnumSet G) (f : G → F) (r : F)
    (h : (s.items.length : F) * r ≤ sum s.items f) : ∃ g, r ≤ f g := by
  apply Classical.byContradiction
  intro hno
  have hn : ∀ i, f i < r :=
    fun i => LinearOrder.lt_of_not_le (fun hi => hno ⟨i, hi⟩)
  have strict : ∀ xs : List G, xs ≠ [] → sum xs f < sum xs (fun _ => r) := by
    intro xs ne
    cases xs with
    | nil => contradiction
    | cons i xs =>
      have hi := hn i
      have ht := sum_le xs (f := f) (g := fun _ => r)
        (fun j _ => Preorder.le_of_lt (hn j))
      rw [sum_cons, sum_cons]
      grind only
  have ne : s.items ≠ [] := by
    have := s.mem s.first
    intro he
    rw [he] at this
    simp at this
  have := strict _ ne
  rw [sum_const] at this
  grind only

/-- Symmetric error interval with its radius kept explicit. -/
def Near (x y d : F) : Prop := y - d ≤ x ∧ x ≤ y + d

theorem Near.add {x y d a b e : F} (h : Near x y d) (k : Near a b e) :
    Near (x+a) (y+b) (d+e) := by unfold Near at *; grind only

theorem Near.scale {x y d r : F} (h : Near x y d) (hr : 0 ≤ r) :
    Near (r*x) (r*y) (r*d) := by
  have := mul_le_mul_of_nonneg_left h.1 hr
  have := mul_le_mul_of_nonneg_left h.2 hr
  unfold Near
  grind only

theorem Near.widen {x y d e : F} (h : Near x y d) (he : d ≤ e) : Near x y e := by
  unfold Near at *
  grind only

theorem Near.sum {xs : List I} {f g e : I → F}
    (h : ∀ i ∈ xs, Near (f i) (g i) (e i)) :
    Near (sum xs f) (sum xs g) (sum xs e) := by
  induction xs with
  | nil => simp only [sum_nil, Near]; grind only
  | cons i xs ih =>
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

/-! ## Positive linear integrals on a specified algebra of tests

An unrestricted domain of tests would not model Borel integration. Use an
algebra such as the bounded measurable functions. All equality and order
requirements on integrals refer only to admissible functions.
-/

structure Tests (F X : Type) [Field F] where
  ok : (X → F) → Prop
  const : ∀ c, ok (fun _ => c)
  add : ∀ {f g}, ok f → ok g → ok (fun x => f x + g x)
  sub : ∀ {f g}, ok f → ok g → ok (fun x => f x - g x)
  mul : ∀ {f g}, ok f → ok g → ok (fun x => f x * g x)

variable {S : Tests F X}

structure Integral (S : Tests F X) where
  val : (X → F) → F
  add : ∀ {f g}, S.ok f → S.ok g →
    val (fun x => f x + g x) = val f + val g
  scale : ∀ c {f}, S.ok f → val (fun x => c * f x) = c * val f

def Positive (m : Integral S) : Prop := ∀ {f}, S.ok f → (∀ x, 0 ≤ f x) → 0 ≤ m.val f

omit [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem Integral.sub (m : Integral S) {f g} (hf : S.ok f) (hg : S.ok g) :
    m.val (fun x => f x - g x) = m.val f - m.val g := by
  have he : (fun x => f x - g x) = (fun x => f x + (-1)*g x) := by
    funext x; grind only
  rw [he, m.add hf (S.mul (S.const _) hg), m.scale _ hg]
  grind only

theorem Positive.mono {m : Integral S} (hp : Positive m) {f g} (hf : S.ok f) (hg : S.ok g)
    (hle : ∀ x, f x ≤ g x) : m.val f ≤ m.val g := by
  have h := hp (S.sub hg hf) (fun x => by have := hle x; grind only)
  rw [m.sub hg hf] at h
  grind only

omit [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem Integral.const (m : Integral S) (c : F) :
    m.val (fun _ => c) = c * m.val (fun _ => 1) := by
  have h := m.scale c (S.const 1)
  rw [show (fun _ : X => c * 1) = (fun _ => c) by funext; grind only] at h
  exact h

def Integral.weight (m : Integral S) {w : X → F} (hw : S.ok w) : Integral S where
  val f := m.val (fun x => w x * f x)
  add := by
    intro f g hf hg
    rw [← m.add (S.mul hw hf) (S.mul hw hg)]
    congr 1
    funext x; grind only
  scale := by
    intro c f hf
    rw [← m.scale c (S.mul hw hf)]
    congr 1
    funext x; grind only

theorem Positive.weight {m : Integral S} (hp : Positive m) {w} (hw : S.ok w)
    (hn : ∀ x, 0 ≤ w x) : Positive (m.weight hw) :=
  fun hf h => hp (S.mul hw hf) (fun x => mul_nonneg (hn x) (h x))

def Integral.plus (m n : Integral S) : Integral S where
  val f := m.val f + n.val f
  add := by
    intro f g hf hg
    rw [m.add hf hg, n.add hf hg]
    grind only
  scale := by
    intro c f hf
    rw [m.scale c hf, n.scale c hf]
    grind only

omit [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem Tests.sum_ok (s : Tests F X) (xs : List I) {f : I → X → F}
    (h : ∀ i, s.ok (f i)) : s.ok (fun x => sum xs (fun i => f i x)) := by
  induction xs with
  | nil => exact s.const 0
  | cons i xs ih => exact s.add (h i) ih

omit [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem Integral.sum_val (m : Integral S) (xs : List I) {f : I → X → F}
    (h : ∀ i, S.ok (f i)) :
    m.val (fun x => sum xs (fun i => f i x)) = sum xs (fun i => m.val (f i)) := by
  induction xs with
  | nil => rw [sum_nil, show (fun x => sum ([] : List I) (fun i => f i x)) =
        (fun _ => 0) from rfl, m.const]; grind only
  | cons i xs ih =>
    simp only [sum_cons]
    rw [m.add (h i) (S.sum_ok xs h), ih]

/-- Concrete atomic specialization, including rational weights and repeated sites. -/
def allTests (F X : Type) [Field F] : Tests F X where
  ok _ := True
  const _ := trivial
  add := by intros; trivial
  sub := by intros; trivial
  mul := by intros; trivial

def atomic (xs : List X) (w : X → F) : Integral (allTests F X) where
  val f := sum xs (fun x => w x * f x)
  add := by
    intro f g _ _
    rw [← sum_add]
    apply sum_eq
    intros; grind only
  scale := by
    intro c f _
    rw [← mul_sum]
    apply sum_eq
    intros; grind only

theorem atomic_positive (xs : List X) {w : X → F} (h : ∀ x ∈ xs, 0 ≤ w x) :
    Positive (atomic xs w) := by
  intro f _ hf
  change 0 ≤ sum xs _
  rw [← sum_zero (F := F) xs]
  exact sum_le xs (fun x hx => mul_nonneg (h x hx) (hf x))

/-! ## Extracting an exact submeasure from a current label -/

structure Box (S : Tests F X) where
  hit : X → F
  good : S.ok hit
  binary : ∀ x, hit x = 0 ∨ hit x = 1

/-- Equality of the entire marginal, not just its mass or first moments. -/
structure Flow (s : EnumSet G) (μ : Integral S) (τ : F) (ν : G → Integral S) : Prop where
  pos : ∀ g, Positive (ν g)
  total : ∀ {f}, S.ok f → sum s.items (fun g => (ν g).val f) = τ * μ.val f

structure Slice (m : Integral S) (b : Box S) (q : F) (ζ : Integral S) : Prop where
  pos : Positive ζ
  dominated : ∀ {f}, S.ok f → (∀ x, 0 ≤ f x) → ζ.val f ≤ m.val f
  mass : ζ.val (fun _ => 1) = q
  localOrder : ∀ {f g}, S.ok f → S.ok g →
    (∀ x, b.hit x = 1 → f x ≤ g x) → ζ.val f ≤ ζ.val g

theorem extract {m : Integral S} (hm : Positive m) (b : Box S) {q : F}
    (hq : 0 < q) (henough : q ≤ m.val b.hit) : ∃ ζ, Slice m b q ζ := by
  let r := q / m.val b.hit
  have hp := Preorder.lt_of_lt_of_le hq henough
  have he : r * m.val b.hit = q := Field.div_mul_cancel (Preorder.ne_of_gt hp)
  have hr : 0 ≤ r := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hp).mp
    rw [he]
    grind only
  have hu : r ≤ 1 := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hp).mp
    rw [he]
    grind only
  have hw := S.mul (S.const r) b.good
  have hw' (x : X) : 0 ≤ r * b.hit x ∧ r * b.hit x ≤ 1 := by
    rcases b.binary x with hx | hx <;> rw [hx] <;> grind only
  refine ⟨m.weight hw, hm.weight hw (fun x => (hw' x).1), ?_, ?_, ?_⟩
  · intro f hf hn
    apply hm.mono (S.mul hw hf) hf
    intro x
    have := mul_le_mul_of_nonneg_right (hw' x).2 (hn x)
    grind only
  · change m.val (fun x => r * b.hit x * 1) = q
    rw [show (fun x => r * b.hit x * 1) = (fun x => r * b.hit x) by funext; grind only,
        m.scale r b.good, he]
  · intro f g hf hg h
    apply hm.mono (S.mul hw hf) (S.mul hw hg)
    intro x
    rcases b.binary x with hx | hx
    · rw [hx]; grind only
    · exact mul_le_mul_of_nonneg_left (h x hx) (hw' x).1

variable {s : EnumSet G} {μ : Integral S} {τ : F} {ν : G → Integral S}

def Capacity (s : EnumSet G) (μ : Integral S) (τ : F) (b : Box S) (q : F) : Prop :=
  (s.items.length : F) * q ≤ τ * μ.val b.hit

omit [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem Flow.mass (h : Flow s μ τ ν) (unit : μ.val (fun _ => 1) = 1) :
    sum s.items (fun g => (ν g).val (fun _ => 1)) = τ := by
  rw [h.total (S.const 1), unit]
  grind only

theorem Flow.select (h : Flow s μ τ ν) {b : Box S} {q : F} (hq : 0 < q)
    (cap : Capacity s μ τ b q) : ∃ a ζ, Slice (ν a) b q ζ := by
  unfold Capacity at cap
  rw [← h.total b.good] at cap
  obtain ⟨a, ha⟩ := pigeon s (fun g => (ν g).val b.hit) q cap
  exact ⟨a, extract (h.pos a) b hq ha⟩

/-- The cutoff inequalities imply capacity even at equality. -/
theorem capacity_of_cutoff {b : Box S} {H V c C q : F} (hq : 0 < q)
    (hc : 0 ≤ c) (hh : 0 ≤ H) (hv : 0 ≤ V) (ht : H ≤ 2*τ)
    (hC : 2 ≤ c*C) (cut : C*(s.items.length : F) ≤ V*H)
    (lower : c*V*q ≤ μ.val b.hit) : Capacity s μ τ b q := by
  have h1 := mul_le_mul_of_nonneg_right hC (natCast_nonneg (R := F) (a := s.items.length))
  have h2 := mul_le_mul_of_nonneg_left cut hc
  have h3 := mul_le_mul_of_nonneg_left ht (mul_nonneg hc hv)
  have h4 : (s.items.length : F) ≤ τ * (c*V) := by grind only
  have h5 := mul_le_mul_of_nonneg_right h4 (Preorder.le_of_lt hq)
  have h6 := mul_le_mul_of_nonneg_left lower (show 0 ≤ τ by grind only)
  unfold Capacity
  grind only

/-- A lot is one early prime, with q = 1/p, paid vector a, fractional
distribution θ, model value base, tail bound t and local oscillation w. -/
structure Lot (S : Tests F X) (G J : Type) where
  q : F
  box : Box S
  θ : G → F
  a : J → F
  base : J → F
  t : F
  w : F

def Lot.cost (p : Lot S G J) : F := p.t + p.q * p.w

variable {A : J → X → F} {p : Lot S G J}

structure Ready (s : EnumSet G) (μ : Integral S) (τ : F) (A : J → X → F)
    (p : Lot S G J) : Prop where
  positive : 0 < p.q
  capacity : Capacity s μ τ p.box p.q
  prob : ∀ g, 0 ≤ p.θ g
  norm : sum s.items p.θ = 1
  tail : ∀ j, Near (p.a j) (p.q * p.base j) p.t
  osc : ∀ j x, p.box.hit x = 1 → Near (A j x) (p.base j) p.w

theorem Slice.error {a : G} {ζ : Integral S} (sl : Slice (ν a) p.box p.q ζ)
    (hp : Ready s μ τ A p) (ha : ∀ j, S.ok (A j)) (j : J) :
    Near (p.a j - ζ.val (A j)) 0 p.cost := by
  have hlo := sl.localOrder (S.const (p.base j - p.w)) (ha j) (fun x hx => (hp.osc j x hx).1)
  have hhi := sl.localOrder (ha j) (S.const (p.base j + p.w)) (fun x hx => (hp.osc j x hx).2)
  rw [ζ.const, sl.mass] at hlo hhi
  have ht := hp.tail j
  unfold Near at *
  unfold Lot.cost
  grind only

variable [DecidableEq G]

def move (p : Lot S G J) (ν : G → Integral S) (a : G) (ζ : Integral S)
    (g : G) : Integral S where
  val f := (ν g).val f + (p.θ g - atom a g) * ζ.val f
  add := by
    intro f h hf hh
    rw [(ν g).add hf hh, ζ.add hf hh]
    grind only
  scale := by
    intro c f hf
    rw [(ν g).scale c hf, ζ.scale c hf]
    grind only

theorem Flow.move (flow : Flow s μ τ ν) (hp : Ready s μ τ A p)
    {a : G} {ζ : Integral S} (sl : Slice (ν a) p.box p.q ζ) :
    Flow s μ τ (TwistMeasures.move p ν a ζ) := by
  constructor
  · intro g f hf hn
    change 0 ≤ (ν g).val f + (p.θ g - atom a g) * ζ.val f
    have h1 := flow.pos g hf hn
    have h2 := mul_nonneg (hp.prob g) (sl.pos hf hn)
    by_cases he : a = g
    · subst g
      have h3 := sl.dominated hf hn
      simp only [atom]
      grind only
    · simp only [atom, ite_eq_right he]
      grind only
  · intro f hf
    change sum s.items (fun g => (ν g).val f + (p.θ g - atom a g) * ζ.val f) = _
    rw [sum_add, sum_mul, sum_sub, hp.norm, sum_atom, flow.total hf]
    grind only

/-! ## Propagation through a list, including every intermediate state -/

/-- The residual is controlled in the sum over labels of the coordinate
suprema. Its column sums vanish exactly. -/
structure Budget (s : EnumSet G) (D : G → J → F) (e : G → F) (B : F) : Prop where
  zeroSum : ∀ j, sum s.items (fun g => D g j) = 0
  bound : ∀ g j, Near (D g j) 0 (e g)
  nonneg : ∀ g, 0 ≤ e g
  total : sum s.items e = B

variable {D : G → J → F} {e : G → F} {B : F}

theorem one_budget (ha : ∀ j, S.ok (A j)) (hp : Ready s μ τ A p)
    {a : G} {ζ : Integral S} (sl : Slice (ν a) p.box p.q ζ) (j₀ : J) :
    Budget s (fun g j => (atom a g - p.θ g) * (p.a j - ζ.val (A j)))
      (fun g => (atom a g + p.θ g) * p.cost) (2*p.cost) := by
  have hc : 0 ≤ p.cost := by
    have h := sl.error hp ha j₀
    unfold Near at h
    grind only
  constructor
  · intro j
    rw [sum_mul, sum_sub, sum_atom, hp.norm]
    grind only
  · intro g j
    have h := sl.error hp ha j
    have h1 := h.scale (atom_nonneg a g)
    have h2 := h.scale (hp.prob g)
    unfold Near at *
    grind only
  · intro g
    have := atom_nonneg (F := F) a g
    have := hp.prob g
    exact mul_nonneg (by grind only) hc
  · rw [sum_mul, sum_add, sum_atom, hp.norm]
    grind only

omit [DecidableEq G] in
theorem Budget.add {D' : G → J → F} {e' : G → F} {B' : F}
    (x : Budget s D e B) (y : Budget s D' e' B') :
    Budget s (fun g j => D g j + D' g j) (fun g => e g + e' g) (B+B') := by
  constructor
  · intro j
    rw [sum_add, x.zeroSum j, y.zeroSum j]
    grind only
  · intro g j
    have h := (x.bound g j).add (y.bound g j)
    rw [show (0 : F) + 0 = 0 by grind only] at h
    exact h
  · intro g
    have := x.nonneg g
    have := y.nonneg g
    grind only
  · rw [sum_add, x.total, y.total]

def mixed (ps : List (Lot S G J)) (g : G) (j : J) : F :=
  sum ps (fun p => p.θ g * p.a j)

def paid : List (Lot S G J) → List G → G → J → F
  | p :: ps, a :: as, g, j => atom a g * p.a j + paid ps as g j
  | _, _, _, _ => 0

def gap (A : J → X → F) (ν : G → Integral S) (ps : List (Lot S G J))
    (as : List G) (ρ : G → Integral S) (g : G) (j : J) : F :=
  paid ps as g j + (ρ g).val (A j) - mixed ps g j - (ν g).val (A j)

def cost (ps : List (Lot S G J)) : F := 2 * sum ps Lot.cost

/-- The trace stores exactly one label for each lot. Every witness for a
step must be a slice of the current measure. -/
inductive Run (s : EnumSet G) (μ : Integral S) (τ : F) (A : J → X → F) :
    (G → Integral S) → List (Lot S G J) → List G → (G → Integral S) → Prop
  | nil (ν : G → Integral S) : Run s μ τ A ν [] [] ν
  | step {ν : G → Integral S} {ps : List (Lot S G J)} {as : List G} {ρ : G → Integral S}
      {p : Lot S G J} {a : G} {ζ : Integral S}
      (ready : Ready s μ τ A p) (sl : Slice (ν a) p.box p.q ζ)
      (more : Run s μ τ A (move p ν a ζ) ps as ρ) :
      Run s μ τ A ν (p :: ps) (a :: as) ρ

variable {ps : List (Lot S G J)} {as : List G} {ρ : G → Integral S}

theorem run_exists (flow : Flow s μ τ ν)
    (ready : ∀ p ∈ ps, Ready s μ τ A p) : ∃ as ρ, Run s μ τ A ν ps as ρ := by
  induction ps generalizing ν with
  | nil => exact ⟨[], ν, .nil ν⟩
  | cons p ps ih =>
    have hp := ready p (by simp)
    obtain ⟨a, ζ, sl⟩ := flow.select hp.positive hp.capacity
    obtain ⟨as, ρ, h⟩ := ih (flow.move hp sl) (fun i hi => ready i (by simp [hi]))
    exact ⟨a :: as, ρ, .step hp sl h⟩

theorem Run.control (run : Run s μ τ A ν ps as ρ) (flow : Flow s μ τ ν)
    (ha : ∀ j, S.ok (A j)) (j₀ : J) :
    as.length = ps.length ∧ Flow s μ τ ρ ∧
      ∃ e, Budget s (gap A ν ps as ρ) e (cost ps) := by
  induction run with
  | nil ν =>
    refine ⟨rfl, flow, fun _ => 0, ?_⟩
    have eq : gap A ν [] [] ν = (fun _ _ => 0) := by
      funext g j
      simp only [gap, mixed, paid, sum_nil]
      grind only
    rw [eq]
    constructor
    · intro j; rw [sum_zero]
    · intro g j; unfold Near; grind only
    · intro g; exact le_refl _
    · rw [sum_zero, cost, sum_nil]; grind only
  | @step ν ps as ρ p a ζ hp sl _ ih =>
    obtain ⟨len, endFlow, e, h⟩ := ih (flow.move hp sl)
    have localB := one_budget ha hp sl j₀
    have comb := localB.add h
    have recGap : gap A ν (p :: ps) (a :: as) ρ = fun g j =>
        (atom a g - p.θ g) * (p.a j - ζ.val (A j)) + gap A (move p ν a ζ) ps as ρ g j := by
      funext g j
      simp only [gap, paid, mixed, sum_cons, move]
      grind only
    have recCost : cost (p :: ps) = 2 * p.cost + cost ps := by
      simp only [cost, sum_cons]
      grind only
    refine ⟨by simp [len], endFlow, (fun g => (atom a g + p.θ g) * p.cost + e g), ?_⟩
    rw [recGap, recCost]
    exact comb

omit [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem Run.split {left right : List (Lot S G J)}
    (run : Run s μ τ A ν (left ++ right) as ρ) :
    ∃ bs cs σ, as = bs ++ cs ∧ Run s μ τ A ν left bs σ ∧ Run s μ τ A σ right cs ρ := by
  induction left generalizing ν as with
  | nil => exact ⟨[], as, ν, rfl, .nil ν, run⟩
  | cons p left ih =>
    cases run with
    | @step _ _ _ _ _ a _ hp sl rest =>
      obtain ⟨bs, cs, σ, eq, front, back⟩ := ih rest
      exact ⟨a :: bs, cs, σ, by simp [eq], .step hp sl front, back⟩

theorem Run.prefix_control {left right : List (Lot S G J)}
    (run : Run s μ τ A ν (left ++ right) as ρ) (flow : Flow s μ τ ν)
    (ha : ∀ j, S.ok (A j)) (j₀ : J) :
    ∃ bs cs σ e, as = bs ++ cs ∧ bs.length = left.length ∧ Flow s μ τ σ ∧
      Budget s (gap A ν left bs σ) e (cost left) ∧ Run s μ τ A σ right cs ρ := by
  obtain ⟨bs, cs, σ, eq, front, back⟩ := run.split
  obtain ⟨len, inv, e, bound⟩ := front.control flow ha j₀
  exact ⟨bs, cs, σ, e, eq, len, inv, bound, back⟩

/-! ## Uniform support bound -/

/-- A signed multiplier bounded in magnitude by m. -/
theorem Near.product {x y m d : F} (hx : Near x 0 d) (hy : Near y 0 m) :
    Near (x*y) 0 (d*m) := by
  have hd : 0 ≤ d := by unfold Near at hx; grind only
  have h1 := mul_le_mul_of_nonneg_left hy.1 hd
  have h2 := mul_le_mul_of_nonneg_left hy.2 hd
  rcases le_total (a := (0 : F)) (b := y) with pos | neg
  · have := mul_le_mul_of_nonneg_right hx.1 pos
    have := mul_le_mul_of_nonneg_right hx.2 pos
    unfold Near
    grind only
  · have := mul_le_mul_of_nonpos_right hx.1 neg
    have := mul_le_mul_of_nonpos_right hx.2 neg
    unfold Near
    grind only

def pairing (s : EnumSet G) (js : List J) (W : G → J → F) (o : G) (D : G → J → F) : F :=
  sum js (fun j => sum s.items (fun g => D g j * (W g j - W o j)))

omit [DecidableEq G] in
theorem Budget.pair (h : Budget s D e B) (js : List J) (W M : G → J → F) (o : G)
    (R : F) (hw : ∀ g j, Near (W g j) 0 (M g j))
    (hr : ∀ g, sum js (M g) ≤ R) :
    Near (pairing s js W o D) 0 (B*R) := by
  have cancel (j : J) :
      sum s.items (fun g => D g j * (W g j - W o j)) =
      sum s.items (fun g => D g j * W g j) := by
    calc
      _ = sum s.items (fun g => D g j * W g j - D g j * W o j) := by
        apply sum_eq; intros; grind only
      _ = _ := by rw [sum_sub, sum_mul, h.zeroSum]; grind only
  unfold pairing
  rw [sum_eq js (fun j _ => cancel j), sum_swap js s.items (fun j g => D g j * W g j)]
  have one (g : G) : Near (sum js (fun j => D g j * W g j)) 0 (e g * R) := by
    have h1 := Near.sum (xs := js) (f := fun j => D g j * W g j) (g := fun _ => 0)
      (e := fun j => e g * M g j) (fun j _ => (h.bound g j).product (hw g j))
    rw [sum_zero, mul_sum] at h1
    exact h1.widen (mul_le_mul_of_nonneg_left (hr g) (h.nonneg g))
  have h2 := Near.sum (xs := s.items) (f := fun g => sum js (fun j => D g j * W g j))
    (g := fun _ => 0) (e := fun g => e g * R) (fun g _ => one g)
  rw [sum_zero, sum_mul, h.total] at h2
  exact h2

/-! ## Exact correction by a nonnegative density

The correction uses only first and second moments and a pointwise bound,
so no separation or duality principle is required in this step.
-/

variable [DecidableEq J]

structure Frame (μ : Integral S) (js : EnumSet J) (A : J → X → F) (M : F) : Prop where
  pos : Positive μ
  mass : μ.val (fun _ => 1) = 1
  good : ∀ j, S.ok (A j)
  mean : ∀ j, μ.val (A j) = 0
  gram : ∀ i j, μ.val (fun x => A i x * A j x) = atom j i
  bounded : ∀ i x, Near (A i x) 0 M

variable {js : EnumSet J} {M κ : F}

def price (js : EnumSet J) (M : F) : F := (js.items.length : F) * M

def wave (js : EnumSet J) (A : J → X → F) (v : J → F) (x : X) : F :=
  sum js.items (fun i => v i * A i x)

omit [DecidableEq G] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem Frame.wave_ok (h : Frame μ js A M) (v : J → F) : S.ok (wave js A v) :=
  S.sum_ok js.items (f := fun i x => v i * A i x) (fun i => S.mul (S.const _) (h.good i))

omit [DecidableEq G] in
theorem Frame.wave_bound (h : Frame μ js A M) {v : J → F} {r : F}
    (hv : ∀ i, Near (v i) 0 r) (x : X) : wave js A v x ≤ price js M * r := by
  have hb : sum js.items (fun i => v i * A i x) ≤ sum js.items (fun _ => r*M) := by
    apply sum_le
    intro i _
    have hi := ((hv i).product (h.bounded i x)).2
    grind only
  rw [sum_const] at hb
  unfold wave price
  grind only

omit [DecidableEq G] in
theorem Frame.wave_moment (h : Frame μ js A M) (v : J → F) (j : J) :
    μ.val (fun x => wave js A v x * A j x) = v j := by
  have eq : (fun x => wave js A v x * A j x) =
      (fun x => sum js.items (fun i => v i * (A i x * A j x))) := by
    funext x
    unfold wave
    rw [← sum_mul]
    apply sum_eq
    intros; grind only
  rw [eq, μ.sum_val js.items (f := fun i x => v i * (A i x * A j x))
    (fun i => S.mul (S.const _) (S.mul (h.good i) (h.good j)))]
  rw [← sum_atom_mul js j v]
  apply sum_eq
  intro i _
  rw [μ.scale _ (S.mul (h.good i) (h.good j)), h.gram]
  grind only

def level (s : EnumSet G) (js : EnumSet J) (M κ B : F) (e : G → F) (g : G) : F :=
  price js M * e g + atom s.first g * (κ - price js M * B)

def density (s : EnumSet G) (js : EnumSet J) (A : J → X → F)
    (M κ B : F) (D : G → J → F) (e : G → F) (g : G) (x : X) : F :=
  level s js M κ B e g - wave js A (D g) x

omit [DecidableEq J] in
theorem Budget.density_sum (h : Budget s D e B) (js : EnumSet J) (A : J → X → F)
    (M κ : F) (x : X) : sum s.items (fun g => density s js A M κ B D e g x) = κ := by
  have hw : sum s.items (fun g => wave js A (D g) x) = 0 := by
    unfold wave
    rw [sum_swap s.items js.items (fun g i => D g i * A i x), ← sum_zero (F := F) js.items]
    apply sum_eq
    intro i _
    rw [sum_mul, h.zeroSum]
    grind only
  unfold density
  rw [sum_sub, hw]
  unfold level
  rw [sum_add, mul_sum, sum_mul, sum_atom, h.total]
  grind only

theorem correction (frame : Frame μ js A M) (h : Budget s D e B)
    (reserve : price js M * B ≤ κ) :
    ∃ ξ, Flow s μ κ ξ ∧ ∀ g j, (ξ g).val (A j) = -D g j := by
  let l := level s js M κ B e
  let d := density s js A M κ B D e
  have good (g : G) : S.ok (d g) := S.sub (S.const (l g)) (frame.wave_ok (D g))
  have nonneg (g : G) (x : X) : 0 ≤ d g x := by
    have h1 := frame.wave_bound (h.bound g) x
    have h2 := mul_nonneg (atom_nonneg (F := F) s.first g)
      (show 0 ≤ κ - price js M * B by grind only)
    unfold d density level
    grind only
  refine ⟨fun g => μ.weight (good g), ⟨fun g => Positive.weight frame.pos (good g) (nonneg g), ?_⟩, ?_⟩
  · intro f hf
    change sum s.items (fun g => μ.val (fun x => d g x * f x)) = _
    rw [← μ.sum_val s.items (f := fun g x => d g x * f x) (fun g => S.mul (good g) hf),
      ← μ.scale κ hf]
    congr 1
    funext x
    rw [sum_mul, h.density_sum js A M κ x]
  · intro g j
    change μ.val (fun x => (l g - wave js A (D g) x) * A j x) = _
    have eq : (fun x => (l g - wave js A (D g) x) * A j x) =
        (fun x => l g * A j x - wave js A (D g) x * A j x) := by
      funext x; grind only
    rw [eq, μ.sub (S.mul (S.const _) (frame.good j))
        (S.mul (frame.wave_ok (D g)) (frame.good j)), μ.scale _ (frame.good j),
        frame.mean, frame.wave_moment]
    grind only

omit [DecidableEq G] [DecidableEq J] in
theorem Flow.plus (h : Flow s μ τ ν) (k : Flow s μ κ ρ) :
    Flow s μ (τ+κ) (fun g => (ν g).plus (ρ g)) := by
  constructor
  · intro g f hf hn
    have := h.pos g hf hn
    have := k.pos g hf hn
    change 0 ≤ (ν g).val f + (ρ g).val f
    grind only
  · intro f hf
    change sum s.items (fun g => (ν g).val f + (ρ g).val f) = _
    rw [sum_add, h.total hf, k.total hf]
    grind only

omit [DecidableEq G] [DecidableEq J] in
theorem Flow.normalize (h : Flow s μ τ ν) (ht : 0 < τ) :
    ∃ η, Flow s μ 1 η ∧ ∀ g f, S.ok f → τ * (η g).val f = (ν g).val f := by
  let r := 1 / τ
  have eq : r * τ = 1 := Field.div_mul_cancel (Preorder.ne_of_gt ht)
  have hr : 0 ≤ r := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right ht).mp
    rw [eq]
    grind only
  refine ⟨fun g => (ν g).weight (S.const r), ⟨?_, ?_⟩, ?_⟩
  · exact fun g => Positive.weight (h.pos g) (S.const r) (fun _ => hr)
  · intro f hf
    change sum s.items (fun g => (ν g).val (fun x => r * f x)) = _
    rw [h.total (S.mul (S.const r) hf), μ.scale _ hf]
    calc
      _ = (r * τ) * μ.val f := by grind only
      _ = _ := by rw [eq]
  · intro g f hf
    change τ * (ν g).val (fun x => r * f x) = _
    rw [(ν g).scale _ hf]
    calc
      _ = (r * τ) * (ν g).val f := by grind only
      _ = _ := by rw [eq]; grind only

/-- A certificate keeps the original run, the reserve and the normalized
remainder. The displayed identity is before multiplication by characters. -/
structure Exchange (s : EnumSet G) (μ : Integral S) (τ κ : F) (A : J → X → F)
    (ν : G → Integral S) (ps : List (Lot S G J)) (as : List G)
    (ρ ξ η : G → Integral S) : Prop where
  run : Run s μ τ A ν ps as ρ
  length : as.length = ps.length
  kept : Flow s μ τ ρ
  extra : Flow s μ κ ξ
  full : Flow s μ (τ+κ) (fun g => (ρ g).plus (ξ g))
  unit : Flow s μ 1 η
  restore : ∀ g f, S.ok f → (τ+κ) * (η g).val f = (ρ g).val f + (ξ g).val f
  exactMoment : ∀ g j, paid ps as g j + (τ+κ) * (η g).val (A j) =
    mixed ps g j + (ν g).val (A j)

omit [DecidableEq J] in
theorem Exchange.project {ξ η : G → Integral S} (h : Exchange s μ τ κ A ν ps as ρ ξ η)
    (χ : I → G → F) (i : I) (j : J) :
    sum s.items (fun g => paid ps as g j * (χ i g - 1)) +
      (τ+κ) * sum s.items (fun g => (η g).val (A j) * (χ i g - 1)) =
    sum s.items (fun g => mixed ps g j * (χ i g - 1)) +
      sum s.items (fun g => (ν g).val (A j) * (χ i g - 1)) := by
  rw [← mul_sum, ← sum_add, ← sum_add]
  apply sum_eq
  intro g _
  have he := congrArg (fun z => z * (χ i g - 1)) (h.exactMoment g j)
  grind only

theorem exchange (frame : Frame μ js A M) (flow : Flow s μ τ ν)
    (ready : ∀ p ∈ ps, Ready s μ τ A p)
    (reserve : price js M * cost ps ≤ κ) (hw : 0 < τ+κ) :
    ∃ as ρ ξ η, Exchange s μ τ κ A ν ps as ρ ξ η := by
  obtain ⟨as, ρ, run⟩ := run_exists flow ready
  obtain ⟨len, kept, e, h⟩ := run.control flow frame.good js.first
  obtain ⟨ξ, extra, cancel⟩ := correction frame h reserve
  have full := kept.plus extra
  obtain ⟨η, unit, restore⟩ := full.normalize hw
  refine ⟨as, ρ, ξ, η, run, len, kept, extra, full, unit, restore, ?_⟩
  intro g j
  rw [restore g _ (frame.good j)]
  change paid ps as g j + ((ρ g).val (A j) + (ξ g).val (A j)) = _
  rw [cancel]
  unfold gap
  grind only

/-! ## A uniform dyadic estimate with no dependence on rank or list length -/

section Shells
omit [DecidableEq J] [DecidableEq G]

theorem sum_append (xs ys : List I) (f : I → F) :
    sum (xs ++ ys) f = sum xs f + sum ys f := by
  induction xs <;> simp only [List.nil_append, List.cons_append, sum_cons, sum_nil] <;> grind only

/-- At lower endpoint u take L = log V. The counting bound is weakened
to use L throughout. The envelope d may cover both the tail divided by q
and the local oscillation. -/
structure Block (L C d : F) (ps : List (Lot S G J)) : Prop where
  data : ∃ u : F, 0 < u ∧ (ps.length : F)*L ≤ C*u ∧
    ∀ p ∈ ps, p.q*u ≤ 1 ∧ p.cost ≤ p.q*d

theorem Block.estimate {L C d : F} (hb : Block L C d ps) (hl : 0 < L) (hd : 0 ≤ d) :
    sum ps Lot.cost * L ≤ C*d := by
  obtain ⟨u, hu, count, h⟩ := hb.data
  have q : sum ps (fun p => p.q*u) ≤ sum ps (fun _ => (1 : F)) :=
    sum_le ps (fun p hp => (h p hp).1)
  rw [sum_mul, sum_const] at q
  have h1 := mul_le_mul_of_nonneg_right q (Preorder.le_of_lt hl)
  have h2 : sum ps Lot.q * L ≤ C := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hu).mp
    grind only
  have h3 : sum ps Lot.cost ≤ sum ps (fun p => p.q*d) := sum_le ps (fun p hp => (h p hp).2)
  rw [sum_mul] at h3
  have h4 := mul_le_mul_of_nonneg_right h3 (Preorder.le_of_lt hl)
  have h5 := mul_le_mul_of_nonneg_right h2 hd
  grind only

/-- Consecutive blocks are allowed to be empty. -/
inductive Shells (L C r : F) : F → List (Lot S G J) → Prop
  | nil (d : F) : Shells L C r d []
  | cons {d : F} {xs ys : List (Lot S G J)} (head : Block L C d xs)
      (tail : Shells L C r (d*r) ys) : Shells L C r d (xs ++ ys)

variable {L C r d K : F}

theorem Shells.estimate (hs : Shells L C r d ps) (hl : 0 < L) (hc : 0 ≤ C)
    (hr : 0 ≤ r) (hr1 : r < 1) (hd : 0 ≤ d) :
    sum ps Lot.cost * L * (1-r) ≤ C*d := by
  induction hs with
  | nil d =>
    rw [sum_nil]
    have := mul_nonneg hc hd
    grind only
  | @cons d xs ys head _ ih =>
    have ht := ih (mul_nonneg hd hr)
    have hh := mul_le_mul_of_nonneg_right (head.estimate hl hd)
      (show 0 ≤ 1-r by grind only)
    rw [sum_append]
    grind only

theorem Shells.reserve (hs : Shells L C r d ps) (hl : 0 < L) (hc : 0 ≤ C)
    (hr : 0 ≤ r) (hr1 : r < 1) (hd : 0 ≤ d) (hm : 0 ≤ price js M)
    (hk : 2 * price js M * C * d ≤ K * (1-r)) (fund : K ≤ κ*L) :
    price js M * cost ps ≤ κ := by
  have h := mul_le_mul_of_nonneg_left (hs.estimate hl hc hr hr1 hd) hm
  have hr' : 0 < 1-r := by grind only
  have h1 := mul_le_mul_of_nonneg_right fund (Preorder.le_of_lt hr')
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hl).mp
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hr').mp
  unfold cost
  grind only

end Shells

end TwistMeasures

/-! ## Relaxed sums and actual choices -/
namespace TwistMeasures

open Std Lean.Grind Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast Ring.intCast

variable {F X G J I : Type} [Field F] [LE F] [LT F]
  [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

/-! ## From support comparison to the two rounds of §5 -/

abbrev Matrix (F J I : Type) := J → I → F

def Cube (r : F) (t : Matrix F J I) : Prop := ∀ j i, Near (t j i) 0 r

def Interpolates (Q : Matrix F J I → Prop) (η r : F) : Prop :=
  ∀ t, Cube r t → ∃ z, Q z ∧ ∀ j i, Near (z j i) (t j i) η

/-- Data of a single instance. Early identifies the prescribed list, allowing
the fractional probabilities to vary. Late is unscaled. First and Last
are sets of scaled sums of actual choices in the two rounding blocks. -/
structure Stage (F X G J I : Type) [Field F] where
  tests : Tests F X
  labels : EnumSet G
  coords : EnumSet J
  μ : Integral tests
  A : J → X → F
  χ : I → G → F
  M : F
  τ : F
  κ : F
  scale : F
  shift : Matrix F J I
  Early : List (Lot tests G J) → Prop
  Late : Matrix F J I → Prop
  First : Matrix F J I → Prop
  Last : Matrix F J I → Prop

namespace Stage
variable (d : Stage F X G J I)

def proj (z : G → J → F) (j : J) (i : I) : F :=
  sum d.labels.items (fun g => z g j * (d.χ i g - 1))

def body (ν : G → Integral d.tests) : Matrix F J I := d.proj (fun g j => (ν g).val (d.A j))

/-- The early relaxation constrains only the individual probabilities. -/
def Fractional (ps : List (Lot d.tests G J)) : Prop :=
  d.Early ps ∧ ∀ p ∈ ps, (∀ g, 0 ≤ p.θ g) ∧ sum d.labels.items p.θ = 1

def combine (ps : List (Lot d.tests G J)) (ν : G → Integral d.tests) (j : J) (i : I) : F :=
  d.scale * (d.shift j i + d.proj (mixed ps) j i + d.body ν j i)

/-- The translated and scaled relaxed sum in (32). -/
def Source (t : Matrix F J I) : Prop :=
  ∃ ps ν, d.Fractional ps ∧ Flow d.labels d.μ d.τ ν ∧ t = d.combine ps ν

/-- Scalar multiple of a flow. -/
def dilate (τ : F) (ν : G → Integral d.tests) (g : G) : Integral d.tests :=
  (ν g).weight (d.tests.const τ)

theorem dilate_flow {ν : G → Integral d.tests} (h : Flow d.labels d.μ 1 ν)
    (ht : 0 ≤ d.τ) : Flow d.labels d.μ d.τ (d.dilate d.τ ν) := by
  constructor
  · intro g
    exact Positive.weight (h.pos g) (d.tests.const _) (fun _ => ht)
  · intro f hf
    change sum d.labels.items (fun g => (ν g).val (fun x => d.τ * f x)) = _
    rw [h.total (d.tests.mul (d.tests.const _) hf), d.μ.scale _ hf]
    grind only

theorem dilate_body {ν : G → Integral d.tests} (ha : ∀ j, d.tests.ok (d.A j))
    (t : F) (j : J) (i : I) :
    d.body (d.dilate t ν) j i = t * d.body ν j i := by
  unfold body proj
  rw [← mul_sum]
  apply sum_eq
  intro g _
  change (ν g).val (fun x => t * d.A j x) * _ = _
  rw [(ν g).scale _ (ha j)]
  grind only

/-- Support data. Hiding the directions behind L allows restriction to
unit dual norm. The early coefficient u may have either sign. -/
structure Support (L : Type) (c Δ u : F) where
  eval : L → Matrix F J I → F
  norm : L → F
  main : L → F
  early : L → F
  trans : L → F
  cube : ∀ l r t, Cube r t → eval l t ≤ r * norm l
  cubeBound : ∀ l, c * norm l ≤ d.scale * main l
  R : L → F
  rangeBound : ∀ l, c * R l ≤ 2 * main l
  translation : ∀ l, -(Δ * R l) ≤ 2 * trans l
  prime : ∀ l, u * main l ≤ early l
  scalePos : 0 ≤ d.scale
  cPos : 0 < c
  deltaPos : 0 ≤ Δ
  tauPos : 0 ≤ d.τ
  good : ∀ j, d.tests.ok (d.A j)
  shiftEval : ∀ l, eval l d.shift = trans l
  linear : ∀ l (v w z : Matrix F J I) (a b : F),
    eval l (fun j i => a * (v j i + w j i + b * z j i)) =
      a * (eval l v + eval l w + b * eval l z)
  earlyWitness : ∀ l, ∃ ps, d.Fractional ps ∧ early l ≤ eval l (d.proj (mixed ps))
  bodyWitness : ∀ l, ∃ ν, Flow d.labels d.μ 1 ν ∧ main l ≤ eval l (d.body ν)
  separate : ∀ t, ¬d.Source t → ∃ l, ∀ v, d.Source v → eval l v < eval l t

variable {d} {L : Type} {c Δ u : F}

theorem Support.reach (h : d.Support L c Δ u) (l : L) :
    ∃ v, d.Source v ∧ d.scale * (h.trans l + h.early l + d.τ * h.main l) ≤ h.eval l v := by
  obtain ⟨ps, early, he⟩ := h.earlyWitness l
  obtain ⟨ν, unit, hb⟩ := h.bodyWitness l
  refine ⟨_, ⟨ps, d.dilate d.τ ν, early, d.dilate_flow unit h.tauPos, rfl⟩, ?_⟩
  have heq : d.combine ps (d.dilate d.τ ν) = fun j i =>
      d.scale * (d.shift j i + d.proj (mixed ps) j i + d.τ * d.body ν j i) := by
    funext j i
    unfold combine
    rw [d.dilate_body h.good]
  rw [heq, h.linear, h.shiftEval]
  apply mul_le_mul_of_nonneg_left _ h.scalePos
  have := mul_le_mul_of_nonneg_left hb h.tauPos
  grind only

/-- Charge translation in support units before using the cube bound.
A direct estimate in scaled cube units could grow with the rank. -/
theorem Support.cover (h : d.Support L c Δ u) (positive : 0 ≤ c*(u+d.τ)-Δ)
    (t : Matrix F J I) (ht : Cube (c*(u+d.τ)-Δ) t) : d.Source t := by
  apply Classical.byContradiction
  intro out
  obtain ⟨l, sep⟩ := h.separate t out
  obtain ⟨v, inside, reach⟩ := h.reach l
  have trans : -(Δ * h.main l) ≤ c * h.trans l := by
    have := mul_le_mul_of_nonneg_left (h.rangeBound l) h.deltaPos
    have := mul_le_mul_of_nonneg_left (h.translation l) (Preorder.le_of_lt h.cPos)
    grind only
  have h1 := mul_le_mul_of_nonneg_left (h.cube l _ t ht) (Preorder.le_of_lt h.cPos)
  have h2 := mul_le_mul_of_nonneg_left (h.cubeBound l) positive
  have h3 := mul_le_mul_of_nonneg_left trans h.scalePos
  have h4 := mul_le_mul_of_nonneg_left (h.prime l)
    (mul_nonneg (Preorder.le_of_lt h.cPos) h.scalePos)
  have h5 := mul_lt_mul_of_pos_left (Preorder.lt_of_le_of_lt reach (sep v inside)) h.cPos
  grind only

variable [DecidableEq G] [DecidableEq J]

/-- The only late-body inclusion used here is for a normalized flow. -/
structure Supply (d : Stage F X G J I) : Prop where
  frame : Frame d.μ d.coords d.A d.M
  positive : 0 < d.τ + d.κ
  feasible : ∀ ps, d.Early ps → ∀ p ∈ ps, 0 < p.q ∧
    Capacity d.labels d.μ d.τ p.box p.q ∧
    (∀ j, Near (p.a j) (p.q * p.base j) p.t) ∧
    (∀ j x, p.box.hit x = 1 → Near (d.A j x) (p.base j) p.w)
  funds : ∀ ps, d.Early ps → price d.coords d.M * cost ps ≤ d.κ
  includeBody : ∀ ν, Flow d.labels d.μ 1 ν →
    d.Late (fun j i => (d.τ + d.κ) * d.body ν j i)

theorem Supply.install (h : d.Supply) {t : Matrix F J I} (src : d.Source t) :
    ∃ ps as b, d.Early ps ∧ as.length = ps.length ∧ d.Late b ∧
      ∀ j i, t j i = d.scale * (d.shift j i + d.proj (paid ps as) j i + b j i) := by
  obtain ⟨ps, ν, ⟨early, prob⟩, flow, eq⟩ := src
  have ready : ∀ p ∈ ps, Ready d.labels d.μ d.τ d.A p := by
    intro p hp
    obtain ⟨hq, cap, tail, osc⟩ := h.feasible ps early p hp
    exact ⟨hq, cap, (prob p hp).1, (prob p hp).2, tail, osc⟩
  obtain ⟨as, ρ, ξ, η, ex⟩ := exchange h.frame flow ready (h.funds ps early) h.positive
  refine ⟨ps, as, _, early, ex.length, h.includeBody η ex.unit, ?_⟩
  intro j i
  have e : d.proj (paid ps as) j i + (d.τ + d.κ) * d.body η j i =
      d.proj (mixed ps) j i + d.body ν j i := ex.project d.χ i j
  rw [eq]
  unfold combine
  apply congrArg (fun z => d.scale * z)
  grind only

/-- A first rounding bound, a second block covering the correction cube,
and realization of actual choices. The witness here is a single array. -/
structure Rounds (d : Stage F X G J I) (Q : Matrix F J I → Prop)
    (b e δ : F) : Prop where
  first : ∀ v, d.Late v →
    ∃ a, d.First a ∧ ∀ j i, Near (a j i) (d.scale * v j i) b
  last : ∀ t, Cube b t → ∃ w, d.Last w ∧ ∀ j i, Near (w j i) (t j i) e
  realize : ∀ ps as a w, d.Early ps → List.length as = ps.length → d.First a → d.Last w →
    ∃ z, Q z ∧ ∀ j i,
      Near (z j i) (d.scale * (d.shift j i + d.proj (paid ps as) j i) + a j i + w j i) δ

variable {Q : Matrix F J I → Prop} {b e δ η : F}

theorem Rounds.finish (h : d.Rounds Q b e δ) (supply : d.Supply)
    (t : Matrix F J I) (src : d.Source t) :
    ∃ z, Q z ∧ ∀ j i, Near (z j i) (t j i) (e+δ) := by
  obtain ⟨ps, as, v, early, len, late, eq⟩ := supply.install src
  obtain ⟨a, first, err⟩ := h.first v late
  let rem := fun j i => d.scale * v j i - a j i
  have hrem : Cube b rem := by
    intro j i
    have := err j i
    unfold Near at *
    unfold rem
    grind only
  obtain ⟨w, last, hw⟩ := h.last rem hrem
  obtain ⟨z, hz, close⟩ := h.realize ps as a w early len first last
  refine ⟨z, hz, ?_⟩
  intro j i
  have h1 := hw j i
  have h2 := close j i
  rw [eq]
  unfold rem at h1
  unfold Near at *
  grind only

theorem interpolate (hs : d.Support L c Δ u) (positive : 0 ≤ c*(u+d.τ)-Δ)
    (supply : d.Supply) (rounds : d.Rounds Q b e δ) (tol : e+δ ≤ η) :
    Interpolates Q η (c*(u+d.τ)-Δ) := by
  intro t ht
  obtain ⟨z, hz, h⟩ := rounds.finish supply t (hs.cover positive t ht)
  exact ⟨z, hz, fun j i => (h j i).widen tol⟩

end Stage

/-! ## Vertices and least upper bounds -/

def Signs (σ : Matrix F J I) : Prop := ∀ j i, σ j i = 1 ∨ σ j i = -1

def Guarantees (Q : Matrix F J I → Prop) (t : F) : Prop :=
  ∀ σ, Signs σ → ∃ z, Q z ∧ ∀ j i, t ≤ σ j i * z j i

/-- A single demand, fixed before considering any attainable array. -/
def Obstructs (Q : Matrix F J I → Prop) (u : F) : Prop :=
  ∃ σ, Signs σ ∧ ∀ z, Q z → ∃ j i, σ j i * z j i ≤ u

def Supremum (good : F → Prop) (x : F) : Prop :=
  (∀ t, good t → t ≤ x) ∧ (∀ b, (∀ t, good t → t ≤ b) → x ≤ b)

structure Values (Q : Matrix F J I → Prop) (η P R : F) : Prop where
  margin : Supremum (Guarantees Q) P
  radius : Supremum (fun r => r = 0 ∨ (0 ≤ r ∧ Interpolates Q η r)) R

variable {Q : Matrix F J I → Prop} {η P R r t u : F}

theorem Interpolates.vertices (h : Interpolates Q η r) (hr : 0 ≤ r) :
    Guarantees Q (r-η) := by
  intro σ hs
  have cube : Cube r (fun j i => σ j i * r) := by
    intro j i
    change Near (σ j i * r) 0 r
    unfold Near
    rcases hs j i with he | he <;> rw [he] <;> grind only
  obtain ⟨z, hz, err⟩ := h _ cube
  refine ⟨z, hz, ?_⟩
  intro j i
  have h1 := err j i
  change Near (z j i) (σ j i * r) η at h1
  unfold Near at h1
  rcases hs j i with he | he <;> rw [he] at h1 ⊢ <;> grind only

omit [LT F] [LawfulOrderLT F] [OrderedRing F] in
theorem Obstructs.bound (h : Obstructs Q u) (k : Guarantees Q t) : t ≤ u := by
  obtain ⟨σ, hs, bad⟩ := h
  obtain ⟨z, hz, ok⟩ := k σ hs
  obtain ⟨j, i, hi⟩ := bad z hz
  exact le_trans (ok j i) hi

theorem Values.lower (v : Values Q η P R) (h : Interpolates Q η r) (hr : 0 ≤ r) :
    r-η ≤ P ∧ r ≤ R :=
  ⟨v.margin.1 _ (h.vertices hr), v.radius.1 r (.inr ⟨hr, h⟩)⟩

theorem Values.upper (v : Values Q η P R) (h : Obstructs Q u) (hu : 0 ≤ u+η) :
    P ≤ u ∧ R ≤ u+η := by
  refine ⟨v.margin.2 _ (fun _ ht => h.bound ht), v.radius.2 _ ?_⟩
  intro r hr
  rcases hr with he | ⟨hr, interp⟩
  · rw [he]; exact hu
  · have := h.bound (interp.vertices hr)
    grind only

/-- A trial may have different index types, test algebra and sets of
attainable arrays at each term of a sequence. -/
structure Trial (F : Type) [Field F] [LE F] where
  X : Type
  G : Type
  J : Type
  I : Type
  L : Type
  decG : DecidableEq G
  decJ : DecidableEq J
  stage : Stage F X G J I
  Q : Matrix F J I → Prop
  rank : Nat
  H : F
  J₀ : F
  η : F
  P : F
  R : F
  values : Values Q η P R

/-- The support, funding and rounding inputs, without any assumption
of a margin bound or of success at any target. -/
def Construct (w : Trial F) (c loss : F) : Prop :=
  letI := w.decG
  letI := w.decJ
  ∃ Δ u b e δ, Nonempty (w.stage.Support w.L c Δ u) ∧
    w.stage.Supply ∧ w.stage.Rounds w.Q b e δ ∧
    e+δ ≤ w.η ∧ c*w.J₀ - loss ≤ c*(u+w.stage.τ) - Δ

variable {w : Trial F} {c loss : F}

theorem Construct.lower (h : Construct w c loss) (pos : 0 ≤ c*w.J₀ - loss) :
    c*w.J₀ - loss - w.η ≤ w.P ∧ c*w.J₀ - loss ≤ w.R := by
  letI := w.decG
  letI := w.decJ
  obtain ⟨Δ, u, b, e, δ, ⟨hs⟩, supply, rounds, tol, coeff⟩ := h
  have ok := Stage.interpolate hs (le_trans pos coeff) supply rounds tol
  obtain ⟨hp, hi⟩ := w.values.lower ok (le_trans pos coeff)
  grind only

/-- The additive comparison of §7.3, with the tolerance kept separate. -/
theorem additive (h : Construct w c loss) (pos : 0 ≤ c*w.J₀-loss)
    (test : Obstructs w.Q (c*w.J₀+u)) (hu : 0 ≤ c*w.J₀+u+w.η) :
    (c*w.J₀-loss-w.η ≤ w.P ∧ w.P ≤ c*w.J₀+u) ∧
    (c*w.J₀-loss ≤ w.R ∧ w.R ≤ c*w.J₀+u+w.η) := by
  obtain ⟨lp, li⟩ := h.lower pos
  obtain ⟨up, ui⟩ := w.values.upper test hu
  exact ⟨⟨lp, up⟩, ⟨li, ui⟩⟩

/-- In §7.3 the signed test is valid for every array in Q. Deletion
can depend on the array. Its loss times the main term must be bounded. -/
def SignedTest (Q : Matrix F J I → Prop) (T K : F) : Prop :=
  ∃ σ, Signs σ ∧ ∀ z, Q z → ∃ j i m b, 0 ≤ b ∧ b+b ≤ 1 ∧ 1-b ≤ m ∧
    b*T ≤ K ∧ (σ j i * z j i) * m ≤ T+K

theorem SignedTest.obstruction {T K : F} (test : SignedTest Q T K)
    (ht : 0 ≤ T) (hk : 0 ≤ K) : Obstructs Q (T+4*K) := by
  obtain ⟨σ, signs, test⟩ := test
  refine ⟨σ, signs, ?_⟩
  intro z hz
  obtain ⟨j, i, m, b, _, half, lower, lossBound, h⟩ := test z hz
  refine ⟨j, i, ?_⟩
  have hm : 0 < m := by grind only
  have h1 := mul_le_mul_of_nonneg_left lower (show 0 ≤ T+4*K by grind only)
  have h2 := mul_le_mul_of_nonneg_right half hk
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hm).mp
  grind only

theorem additive_even {K : F} (h : Construct w c loss) (pos : 0 ≤ c*w.J₀-loss)
    (test : SignedTest w.Q (c*w.J₀) K) (ht : 0 ≤ c*w.J₀) (hk : 0 ≤ K) (he : 0 ≤ w.η) :
    (c*w.J₀-loss-w.η ≤ w.P ∧ w.P ≤ c*w.J₀+4*K) ∧
    (c*w.J₀-loss ≤ w.R ∧ w.R ≤ c*w.J₀+4*K+w.η) :=
  additive h pos (test.obstruction ht hk) (by grind only)

/-! ## Varying rank and the qualitative odd spectral input -/

def Eventually (p : Nat → Prop) : Prop := ∃ n₀, ∀ n, n₀ ≤ n → p n
def Diverges (x : Nat → F) : Prop := ∀ a, Eventually (fun n => a < x n)
def Tends (x : Nat → F) (a : F) : Prop :=
  ∀ ε : F, 0 < ε → Eventually (fun n => a-ε < x n ∧ x n < a+ε)

theorem Eventually.both {p q : Nat → Prop} (hp : Eventually p) (hq : Eventually q) :
    Eventually (fun n => p n ∧ q n) := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  exact ⟨a+b, fun n h => ⟨ha n (by omega), hb n (by omega)⟩⟩

theorem Eventually.weaken {p q : Nat → Prop} (hp : Eventually p) (h : ∀ n, p n → q n) :
    Eventually q := by
  obtain ⟨a, ha⟩ := hp
  exact ⟨a, fun n hn => h n (ha n hn)⟩

theorem Diverges.large {x : Nat → F} (hx : Diverges x) {d : F} (hd : 0 < d) (b : F) :
    Eventually (fun n => b < d * x n) := by
  apply (hx (b/d)).weaken
  intro n hn
  have h := mul_lt_mul_of_pos_right hn hd
  rw [Field.div_mul_cancel (Preorder.ne_of_gt hd)] at h
  grind only

def Arch (F : Type) [Field F] [LT F] : Prop :=
  ∀ b d : F, 0 < d → ∃ n : Nat, b < (n : F) * d

theorem half_pos {x : F} (hx : 0 < x) : 0 < x/2 ∧ x/2 + x/2 = x := by
  have hp : (0 : F) < 2 := by grind only
  have h := Field.div_mul_cancel (x := x) (Preorder.ne_of_gt hp)
  grind only

/-- A finite height argument. No limit of the spectral constants and
no modulus of convergence is an input. -/
theorem approach_top (arch : Arch F) (f : Nat → F) (b : F) (ub : ∀ n, f n ≤ b)
    {d : F} (hd : 0 < d) : ∃ m, ∀ j, f j ≤ f m + d := by
  apply Classical.byContradiction
  intro no
  have improve (i : Nat) : ∃ j, f i + d < f j := by
    apply Classical.byContradiction
    intro fail
    exact no ⟨i, fun j => LinearOrder.le_of_not_lt (fun hj => fail ⟨j, hj⟩)⟩
  have climb (n : Nat) : ∃ i, f 0 + (n : F) * d ≤ f i := by
    induction n with
    | zero =>
      refine ⟨0, ?_⟩
      rw [Semiring.natCast_zero]
      grind only
    | succ n ih =>
      obtain ⟨i, hi⟩ := ih
      obtain ⟨j, hj⟩ := improve i
      refine ⟨j, ?_⟩
      rw [Semiring.natCast_succ]
      grind only
  obtain ⟨n, hn⟩ := arch (b-f 0) d hd
  obtain ⟨i, hi⟩ := climb n
  have := ub i
  grind only

/-- β i denotes the normalized full spectral mass in rank 2*i+1.
For large odd r the short rank is 2*((r-3)/6)+1. -/
structure Spectrum (β : Nat → F) : Prop where
  mono : ∀ i j, i ≤ j → β i ≤ β j
  bound : ∀ i, β i ≤ 1

def drift (β : Nat → F) (r : Nat) : F := β (r/2) - β ((r-3)/6)

variable {β : Nat → F} {C : F}

theorem Spectrum.small (h : Spectrum β) (arch : Arch F) (hc : 0 ≤ C)
    {d : F} (hd : 0 < d) :
    ∃ R : Nat, ∀ r : Nat, R ≤ r → C * drift β r ≤ d := by
  have ub (i : Nat) : C * β i ≤ C := by
    have := mul_le_mul_of_nonneg_left (h.bound i) hc
    grind only
  obtain ⟨m, hm⟩ := approach_top arch (fun i => C*β i) C ub hd
  refine ⟨6*m+3, ?_⟩
  intro r hr
  have h1 := hm (r/2)
  have h2 := mul_le_mul_of_nonneg_left (h.mono m ((r-3)/6) (by omega)) hc
  unfold drift
  grind only

omit [LT F] [LawfulOrderLT F] [OrderedRing F] in
theorem Obstructs.weaken {a b : F} (h : Obstructs Q a) (hle : a ≤ b) : Obstructs Q b := by
  obtain ⟨σ, signs, bad⟩ := h
  refine ⟨σ, signs, ?_⟩
  intro z hz
  obtain ⟨j, i, hi⟩ := bad z hz
  exact ⟨j, i, le_trans hi hle⟩

/-- The nonspectral coefficient a may absorb O(1/(r√N)) in (5)
or O(N^(-1/6)) in (30). The same C works throughout the large ranks. -/
def LongTest (w : Trial F) (β : Nat → F) (c C : F) : Prop :=
  ∃ a : F, 0 ≤ a ∧ (w.rank : F) * a ≤ C ∧
    ((w.rank % 2 = 0 ∧ Obstructs w.Q (c*w.H + C + a*w.H)) ∨
     (w.rank % 2 = 1 ∧ Obstructs w.Q (c*w.H + C + (a + C*drift β w.rank)*w.H)))

structure UpperInputs (seq : Nat → Trial F) (β : Nat → F) (c C : F) : Prop where
  fixed : ∀ R : Nat, ∃ K : F, 0 ≤ K ∧ Eventually (fun n =>
    (seq n).rank < R → Obstructs (seq n).Q (c*(seq n).H+K))
  growing : ∃ R : Nat, Eventually (fun n =>
    R ≤ (seq n).rank → LongTest (seq n) β c C)

variable {seq : Nat → Trial F}

theorem UpperInputs.uniform (tests : UpperInputs seq β c C) (arch : Arch F)
    (spec : Spectrum β) (hc : 0 ≤ C) (high : Diverges (fun n => (seq n).H))
    {ε : F} (he : 0 < ε) :
    ∃ K, 0 ≤ K ∧ Eventually (fun n =>
      Obstructs (seq n).Q (c*(seq n).H + K + ε*(seq n).H)) := by
  obtain ⟨hd, split⟩ := half_pos he
  obtain ⟨m, hm⟩ := spec.small arch hc hd
  obtain ⟨k, hk⟩ := arch C _ hd
  obtain ⟨b, hb⟩ := tests.growing
  obtain ⟨B, hB, bounded⟩ := tests.fixed (b+k+m)
  refine ⟨B+C, by grind only, ?_⟩
  apply ((bounded.both hb).both (high 0)).weaken
  intro n h
  obtain ⟨⟨short, long⟩, hn⟩ := h
  by_cases hr : (seq n).rank < b+k+m
  · apply (short hr).weaken
    have := mul_pos he hn
    grind only
  · obtain ⟨a, ha, hcost, test⟩ := long (by omega)
    have h1 := natCast_le_natCast_of_le (R := F) k (seq n).rank (by omega)
    have h2 := mul_le_mul_of_nonneg_right h1 ha
    have hk0 : (0 : F) < (k : F) := by
      rcases (mul_pos_iff.mp (Preorder.lt_of_le_of_lt hc hk)) with p | p
      · exact p.1
      · grind only
    have h3 : a ≤ ε/2 := (Field.IsOrdered.mul_le_mul_iff_of_pos_left hk0).mp (by grind only)
    rcases test with ⟨_, even⟩ | ⟨_, odd⟩
    · apply even.weaken
      have := mul_le_mul_of_nonneg_right (show a ≤ ε by grind only) (Preorder.le_of_lt hn)
      grind only
    · apply odd.weaken
      have driftBound := hm (seq n).rank (by omega)
      have := mul_le_mul_of_nonneg_right (show a + C*drift β (seq n).rank ≤ ε by grind only)
        (Preorder.le_of_lt hn)
      grind only

/-! ## Actual relative limits in §8.1 -/

theorem arch_rat : Arch Rat := by
  intro b d hd
  let z := (b/d).floor + 1
  have h : b/d < (z : Rat) := Rat.lt_floor_add_one _
  have hi : z ≤ (z.toNat : Int) := by omega
  have h' : (z : Rat) ≤ (z.toNat : Rat) := Rat.intCast_le_intCast.mpr hi
  have h'' := mul_lt_mul_of_pos_right (Preorder.lt_of_lt_of_le h h') hd
  rw [Field.div_mul_cancel (Preorder.ne_of_gt hd)] at h''
  exact ⟨z.toNat, h''⟩

/-- Uniform coefficient and tolerance estimates for the lower construction. -/
def LowerInputs (seq : Nat → Trial F) (c C : F) : Prop :=
  Eventually (fun n => Construct (seq n) c C ∧ c*(seq n).H ≤ c*(seq n).J₀ + C ∧
    0 ≤ (seq n).η ∧ (seq n).η ≤ C)

theorem ratio_window {x y b ε : F} (hy : 0 < y) (eq : b+b = ε*y)
    (lo : y-(b+b) < x) (hi : x < y+(b+b)) : 1-ε < x/y ∧ x/y < 1+ε := by
  have mul : x/y * y = x := Field.div_mul_cancel (Preorder.ne_of_gt hy)
  constructor
  · apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right hy).mp
    rw [mul]
    grind only
  · apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right hy).mp
    rw [mul]
    grind only

theorem trial_window {d K ε : F} (low : Construct w c C) (j0 : c*w.H ≤ c*w.J₀+C)
    (eta : 0 ≤ w.η) (small : w.η ≤ C)
    (test : Obstructs w.Q (c*w.H+K+d*w.H)) (hc : 0 ≤ C) (hk : 0 ≤ K)
    (pos : 2*C < c*w.H) (big : 3*C+K < d*w.H) (split : d+d = ε*c) :
    (1-ε < w.P/(c*w.H) ∧ w.P/(c*w.H) < 1+ε) ∧
    (1-ε < w.R/(c*w.H) ∧ w.R/(c*w.H) < 1+ε) := by
  obtain ⟨lp, li⟩ := low.lower (by grind only)
  obtain ⟨up, ui⟩ := w.values.upper test (by grind only)
  have hy : 0 < c*w.H := by grind only
  have eq : d*w.H + d*w.H = ε*(c*w.H) := by
    have := congrArg (fun t => t*w.H) split
    grind only
  exact ⟨ratio_window hy eq (by grind only) (by grind only),
         ratio_window hy eq (by grind only) (by grind only)⟩

/-- Both limits hold on the original sequence. No convergence or parity
assumption on its ranks is needed. -/
theorem relative_law (arch : Arch F) (hc : 0 < c) (hC : 0 ≤ C)
    (high : Diverges (fun n => (seq n).H)) (low : LowerInputs seq c C)
    (tests : UpperInputs seq β c C) (spec : Spectrum β) :
    Tends (fun n => (seq n).P / (c * (seq n).H)) 1 ∧
    Tends (fun n => (seq n).R / (c * (seq n).H)) 1 := by
  have both (ε : F) (he : 0 < ε) : Eventually (fun n =>
      (1-ε < (seq n).P / (c * (seq n).H) ∧ (seq n).P / (c * (seq n).H) < 1+ε) ∧
      (1-ε < (seq n).R / (c * (seq n).H) ∧ (seq n).R / (c * (seq n).H) < 1+ε)) := by
    obtain ⟨hd, eq⟩ := half_pos (mul_pos he hc)
    obtain ⟨K, hk, up⟩ := tests.uniform arch spec hC high hd
    have large := (high.large hc (2*C)).both (high.large hd (3*C+K))
    apply ((Eventually.both low up).both large).weaken
    intro n h
    obtain ⟨⟨⟨built, hj, eta, small⟩, test⟩, pos, big⟩ := h
    exact trial_window built hj eta small test hC hk pos big eq
  exact ⟨fun ε he => (both ε he).weaken (fun _ h => h.1),
         fun ε he => (both ε he).weaken (fun _ h => h.2)⟩

/-! ## The separate two-sided test of §7.4 -/

/-- Divide only after bounding the effect of mass loss on the main term.
Here b is a fractional loss and L is the logarithm of the cutoff. -/
theorem mass_division {a m b T E L H K d : F} (ha : 0 ≤ a)
    (test : a*m ≤ T+E) (lower : 1-b ≤ m) (half : b+b ≤ 1)
    (hb : 0 ≤ b) (hl : 0 < L) (hk : 0 ≤ K) (lossBound : b*H*L ≤ K)
    (scale : T ≤ K*H) (hd : 0 < d) (big : K*K < d*L) (small : E < d) :
    a ≤ T + (d+d) + (d+d) := by
  have h1 := mul_le_mul_of_nonneg_left scale hb
  have h2 := mul_le_mul_of_nonneg_right h1 (Preorder.le_of_lt hl)
  have h3 := mul_le_mul_of_nonneg_left lossBound hk
  have h4 : b*T < d := (Field.IsOrdered.mul_lt_mul_iff_of_pos_right hl).mp (by grind only)
  have h5 := mul_le_mul_of_nonneg_left lower ha
  have h6 := mul_le_mul_of_nonneg_right half (Preorder.le_of_lt hd)
  have h7 : 0 < 1-b := by grind only
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right h7).mp
  grind only

/-- The normalized mass m and loss b can depend on the tuple, while
the demand is fixed. No sign condition on the deleted coefficients occurs. -/
def TwoSided (w : Trial F) (T E L K : F) : Prop :=
  ∃ σ, Signs σ ∧ T ≤ K*w.H ∧
    ∀ a : F, 0 ≤ a → ∀ z, w.Q z → (∀ j i, Near (z j i) (σ j i * a) w.η) →
      ∃ m b, 0 ≤ b ∧ b+b ≤ 1 ∧ 1-b ≤ m ∧ b*w.H*L ≤ K ∧ a*m ≤ T+E

theorem TwoSided.upper {T E L K d : F} (h : TwoSided w T E L K) (ht : 0 ≤ T)
    (hl : 0 < L) (hk : 0 ≤ K) (hd : 0 < d) (big : K*K < d*L) (small : E < d) :
    w.R ≤ T + (d+d) + (d+d) := by
  obtain ⟨σ, hs, scale, test⟩ := h
  apply w.values.radius.2
  intro a ha
  rcases ha with he | ⟨hn, interp⟩
  · rw [he]; grind only
  have cube : Cube a (fun j i => σ j i * a) := by
    intro j i
    change Near (σ j i * a) 0 a
    unfold Near
    rcases hs j i with he | he <;> rw [he] <;> grind only
  obtain ⟨z, hz, err⟩ := interp _ cube
  obtain ⟨m, b, hb, half, lower, lossBound, tested⟩ := test a hn z hz err
  exact mass_division hn tested lower half hb hl hk lossBound scale hd big small

/-- In either parity, an inverse-logarithmic coefficient loss gives
the actual one-sided additive bound for every positive tolerance ε. -/
theorem sharp_lower {L : Nat → F} (high : Diverges (fun n => c*(seq n).J₀))
    (cut : Diverges L) (K : F)
    (build : Eventually (fun n => ∃ loss, Construct (seq n) c loss ∧ loss * L n ≤ K)) :
    ∀ ε : F, 0 < ε → Eventually (fun n => c*(seq n).J₀ - ε < (seq n).R) := by
  intro ε he
  apply ((build.both (high ε)).both ((cut 0).both (cut.large he K))).weaken
  intro n h
  obtain ⟨⟨⟨loss, built, inv⟩, hj⟩, hl, big⟩ := h
  have small := (Field.IsOrdered.mul_lt_mul_iff_of_pos_right hl).mp
    (Preorder.lt_of_le_of_lt inv big)
  have li := (built.lower (by grind only)).2
  grind only

/-- Take shift = c log 2 in the even-rank application. The conclusion
allows a nonzero gap above the center. -/
theorem sharp_upper {L E : Nat → F} {K shift : F} (hk : 0 ≤ K)
    (cut : Diverges L) (rem : Tends E 0)
    (tests : Eventually (fun n => 0 ≤ c*(seq n).J₀+shift ∧
      TwoSided (seq n) (c*(seq n).J₀+shift) (E n) (L n) K)) :
    ∀ ε : F, 0 < ε → Eventually (fun n => (seq n).R < c*(seq n).J₀+shift+ε) := by
  intro ε he
  obtain ⟨h1, eq1⟩ := half_pos he
  obtain ⟨h2, eq2⟩ := half_pos h1
  obtain ⟨hd, eq3⟩ := half_pos h2
  apply ((tests.both (rem _ hd)).both ((cut 0).both (cut.large hd (K*K)))).weaken
  intro n h
  obtain ⟨⟨⟨ht, test⟩, _, small⟩, hl, big⟩ := h
  have hu := test.upper ht hl hk hd big (by grind only)
  grind only

end TwistMeasures

namespace TwistMeasures

open Std Lean.Grind Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast Ring.intCast

variable {F X G J I : Type} [Field F] [LE F] [LT F]
  [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
  {S : Tests F X} {s : EnumSet G} {μ : Integral S} {τ : F} {ν : G → Integral S}

/-! ## Fiberwise support in (31) -/

/-- A pointwise majorant bounds every positive splitting of the same
marginal, even when its components need not be given by densities. -/
theorem Flow.envelope (h : Flow s μ τ ν) {f : G → X → F} {b : X → F}
    (hf : ∀ g, S.ok (f g)) (hb : S.ok b) (upper : ∀ g x, f g x ≤ b x) :
    sum s.items (fun g => (ν g).val (f g)) ≤ τ * μ.val b := by
  rw [← h.total hb]
  exact sum_le _ (fun g _ => Positive.mono (h.pos g) (hf g) hb (upper g))

variable [DecidableEq G]

/-- Given measurable tie breaking, construct a maximizing splitting. -/
theorem selector (hp : Positive μ) (s : EnumSet G) {f : G → X → F} {b : X → F}
    (hf : ∀ g, S.ok (f g)) (pick : X → G)
    (cells : ∀ g, S.ok (fun x => atom (pick x) g)) (hit : ∀ x, f (pick x) x = b x) :
    ∃ ν, Flow s μ 1 ν ∧ sum s.items (fun g => (ν g).val (f g)) = μ.val b := by
  let ν := fun g => μ.weight (cells g)
  refine ⟨ν, ⟨fun g => Positive.weight hp (cells g) (fun x => atom_nonneg (pick x) g), ?_⟩, ?_⟩
  · intro u hu
    change sum s.items (fun g => μ.val (fun x => atom (pick x) g * u x)) = _
    rw [← μ.sum_val s.items (f := fun g x => atom (pick x) g * u x)
      (fun g => S.mul (cells g) hu), ← μ.scale 1 hu]
    congr 1
    funext x
    rw [sum_mul, sum_atom]
  · change sum s.items (fun g => μ.val (fun x => atom (pick x) g * f g x)) = _
    rw [← μ.sum_val s.items (f := fun g x => atom (pick x) g * f g x)
      (fun g => S.mul (cells g) (hf g))]
    congr 1
    funext x
    rw [sum_atom_mul s (pick x) (fun g => f g x), hit]

/-- A scalar support computation at a fixed direction. The evaluation
identity amounts to linearity of the finite pairing. -/
structure Fiber (d : Stage F X G J I) (eval : Matrix F J I → F) where
  reward : G → X → F
  top : X → F
  good : ∀ g, d.tests.ok (reward g)
  topGood : d.tests.ok top
  pair : ∀ ν, Flow d.labels d.μ 1 ν →
    eval (d.body ν) = sum d.labels.items (fun g => (ν g).val (reward g))
  upper : ∀ g x, reward g x ≤ top x

variable {d : Stage F X G J I} {eval : Matrix F J I → F}

theorem Fiber.attain (f : Fiber d eval) (hp : Positive d.μ) (pick : X → G)
    (cells : ∀ g, d.tests.ok (fun x => atom (pick x) g))
    (hit : ∀ x, f.reward (pick x) x = f.top x) :
    ∃ ν, Flow d.labels d.μ 1 ν ∧ d.μ.val f.top ≤ eval (d.body ν) := by
  obtain ⟨ν, flow, eq⟩ := selector hp d.labels f.good pick cells hit
  refine ⟨ν, flow, ?_⟩
  rw [f.pair ν flow, eq]
  exact le_refl _

omit [DecidableEq G] in
theorem Fiber.bound (f : Fiber d eval) {ν : G → Integral d.tests}
    (flow : Flow d.labels d.μ 1 ν) : eval (d.body ν) ≤ d.μ.val f.top := by
  rw [f.pair ν flow]
  have := flow.envelope f.good f.topGood f.upper
  grind only

omit [DecidableEq G] in
theorem late_inclusion {L : Type} (dir : L → Matrix F J I → F)
    (fiber : ∀ l, Fiber d (dir l))
    (hom : ∀ l v, dir l (fun j i => (d.τ+d.κ) * v j i) = (d.τ+d.κ) * dir l v)
    (sep : ∀ t, ¬d.Late t → ∃ l, ∀ v, d.Late v → dir l v < dir l t)
    (support : ∀ l, ∃ v, d.Late v ∧ (d.τ+d.κ) * d.μ.val (fiber l).top ≤ dir l v)
    (pos : 0 < d.τ+d.κ) (ν : G → Integral d.tests) (flow : Flow d.labels d.μ 1 ν) :
    d.Late (fun j i => (d.τ+d.κ) * d.body ν j i) := by
  apply Classical.byContradiction
  intro out
  obtain ⟨l, bad⟩ := sep _ out
  obtain ⟨v, hv, sv⟩ := support l
  have lt := bad v hv
  rw [hom] at lt
  have := mul_le_mul_of_nonneg_left ((fiber l).bound flow) (Preorder.le_of_lt pos)
  grind only

/-! ## Uniform inputs for the funding and cutoff parts of a stage -/

variable [DecidableEq J]

/-- One set of constants covers all fractional representations of the
early list. The small-box estimate and pointwise bounds are analytic inputs. -/
structure Pricing (d : Stage F X G J I) (H V b C L A r D K : F) : Prop where
  hpos : 0 ≤ H
  vpos : 0 ≤ V
  bpos : 0 ≤ b
  tau : H ≤ 2*d.τ
  enough : 2 ≤ b*C
  cutoff : C*(d.labels.items.length : F) ≤ V*H
  lpos : 0 < L
  apos : 0 ≤ A
  rate : 0 ≤ r ∧ r < 1
  dpos : 0 ≤ D
  bound : 0 ≤ d.M
  constant : 2 * price d.coords d.M * A * D ≤ K * (1-r)
  reserve : K ≤ d.κ*L
  blocks : ∀ ps, d.Early ps → Shells L A r D ps
  localData : ∀ ps, d.Early ps → ∀ p ∈ ps, 0 < p.q ∧
    b*V*p.q ≤ d.μ.val p.box.hit ∧
    (∀ j, Near (p.a j) (p.q * p.base j) p.t) ∧
    (∀ j x, p.box.hit x = 1 → Near (d.A j x) (p.base j) p.w)

variable {H V b C L A r D K : F}

omit [DecidableEq G] in
theorem Pricing.supply (data : Pricing d H V b C L A r D K)
    (frame : Frame d.μ d.coords d.A d.M) (pos : 0 < d.τ+d.κ)
    (late : ∀ ν, Flow d.labels d.μ 1 ν →
      d.Late (fun j i => (d.τ+d.κ) * d.body ν j i)) : d.Supply := by
  refine ⟨frame, pos, ?_, ?_, late⟩
  · intro ps early p hp
    obtain ⟨hq, lower, tail, osc⟩ := data.localData ps early p hp
    exact ⟨hq, capacity_of_cutoff hq data.bpos data.hpos data.vpos data.tau data.enough
      data.cutoff lower, tail, osc⟩
  · intro ps early
    exact (data.blocks ps early).reserve data.lpos data.apos data.rate.1 data.rate.2 data.dpos
      (mul_nonneg natCast_nonneg data.bound) data.constant data.reserve

end TwistMeasures

namespace TwistMeasures

open Std Lean.Grind Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast Ring.intCast

variable {F X G J I : Type} [Field F] [LE F] [LT F]
  [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
  {S : Tests F X} {ps : List (Lot S G J)} {as : List G}

/-- A sufficient per-prime envelope in a dyadic block. With q=1/p
the two terms divided by q cost at most C*q^2 and w. -/
theorem cost_envelope (p : Lot S G J) {d C : F} (pos : 0 < p.q)
    (tail : p.t ≤ C*p.q*p.q*p.q) (env : C*p.q*p.q+p.w ≤ d) :
    p.cost ≤ p.q*d := by
  have := mul_le_mul_of_nonneg_left env (Preorder.le_of_lt pos)
  unfold Lot.cost
  grind only

/-- The unscaled early term really is a list of individual choices. -/
def choices (χ : I → G → F) (i : I) (j : J) :
    List (Lot S G J) → List G → F
  | p :: xs, a :: ys => p.a j * (χ i a - 1) + choices χ i j xs ys
  | _, _ => 0

variable [DecidableEq G]

theorem paid_eq_choices (s : EnumSet G) (χ : I → G → F) (i : I) (j : J)
    (len : as.length = ps.length) :
    sum s.items (fun g => paid ps as g j * (χ i g - 1)) = choices χ i j ps as := by
  induction ps generalizing as with
  | nil =>
    cases as with
    | nil =>
      change sum s.items (fun g => (0 : F) * (χ i g - 1)) = 0
      exact (sum_eq s.items (g := fun _ => 0) (fun _ _ => by grind only)).trans (sum_zero _)
    | cons => simp at len
  | cons p xs ih =>
    cases as with
    | nil => simp at len
    | cons a ys =>
      have ht : ys.length = xs.length := by simpa using len
      rw [choices, ← ih ht]
      conv => rhs; lhs; rw [← sum_atom_mul s a (fun g => p.a j * (χ i g - 1))]
      rw [← sum_add]
      apply sum_eq
      intros
      rw [paid]
      grind only

omit [DecidableEq G] in
/-- Split the coefficient bookkeeping into endpoint, early, late,
reserve and translation losses. None is multiplied by the rank. -/
theorem coefficient {J₀ c u τ κ a b h e f Δ : F} (hc : 0 ≤ c)
    (endpoints : J₀ ≤ a+b+h) (early : a-e ≤ u) (late : b-f ≤ τ+κ) :
    c*J₀ - (c*(h+e+f+κ)+Δ) ≤ c*(u+τ)-Δ := by
  have := mul_le_mul_of_nonneg_left (show J₀-(h+e+f+κ) ≤ u+τ by grind only) hc
  grind only

end TwistMeasures

/-! ## Rational example with repeated use of a saturated box -/

namespace TwistMeasures
namespace Example
open Std Lean.Grind Lean.Grind.OrderedRing

def two : EnumSet Bool := ⟨[false,true], by decide, by intro g; cases g <;> simp, false⟩
def one : EnumSet Unit := ⟨[()], by decide, by intro j; cases j; simp, ()⟩

def S : Tests Rat Bool := allTests Rat Bool
def μ : Integral S := atomic [false,true] (fun _ => 1/2)
def A (_ : Unit) (x : Bool) : Rat := if x then 1 else -1
def Q : Box S where
  hit x := if x then 1 else 0
  good := trivial
  binary x := by cases x <;> simp

def initial (_ : Bool) : Integral S := atomic [false,true] (fun _ => 1/4)

theorem initial_flow : Flow two μ 1 initial := by
  constructor
  · intro g
    exact atomic_positive _ (w := fun _ => (1/4 : Rat)) (by intros; decide +kernel)
  · intro f _
    simp only [two, initial, μ, atomic, sum_cons, sum_nil]
    grind only

theorem frame : Frame μ one A 1 := by
  constructor
  · exact atomic_positive _ (w := fun _ => (1/2 : Rat)) (by intros; decide +kernel)
  · change (1/2 : Rat)*1 + ((1/2)*1 + 0) = 1
    decide +kernel
  · intro j; trivial
  · intro j
    change (1/2 : Rat)*(-1) + ((1/2)*1 + 0) = 0
    decide +kernel
  · intro i j
    cases i; cases j
    change (1/2 : Rat)*((-1)*(-1)) + ((1/2)*(1*1) + 0) = 1
    decide +kernel
  · intro j x
    cases x <;> simp only [A, Near] <;> decide +kernel

def p : Lot S Bool Unit where
  q := 1/4
  box := Q
  θ _ := 1/2
  a _ := 5/16
  base _ := 1
  t := 1/16
  w := 0

theorem ready : Ready two μ 1 A p := by
  constructor
  · change (0 : Rat) < 1/4; decide +kernel
  · change ((2 : Nat) : Rat)*(1/4) ≤ 1*((1/2)*0 + ((1/2)*1 + 0))
    decide +kernel
  · intro g; change (0 : Rat) ≤ 1/2; decide +kernel
  · change (1/2 : Rat) + (1/2 + 0) = 1; decide +kernel
  · intro j
    change Near (5/16 : Rat) (1/4*1) (1/16)
    unfold Near
    decide +kernel
  · intro j x hx
    cases x with
    | false => exact False.elim ((by decide +kernel : (0 : Rat) ≠ 1) hx)
    | true =>
      change Near (1 : Rat) 1 0
      unfold Near
      decide +kernel

/-- The second selection cannot reuse the first label. -/
theorem change_label {a b : Bool} {ζ ξ : Integral S}
    (z : Slice (initial a) Q p.q ζ) (x : Slice (move p initial a ζ b) Q p.q ξ) :
    a ≠ b := by
  intro eq
  subst b
  have hitPos (i : Bool) : (0 : Rat) ≤ Q.hit i := by cases i <;> decide +kernel
  have hζ : ζ.val Q.hit = p.q := by
    rw [← z.mass]
    exact le_antisymm (z.localOrder Q.good (S.const 1) (fun _ h => by rw [h]; exact le_refl _))
      (z.localOrder (S.const 1) Q.good (fun _ h => by rw [h]; exact le_refl _))
  have hξ := x.localOrder (S.const 1) Q.good (fun _ h => by rw [h]; exact le_refl _)
  rw [x.mass] at hξ
  have le := le_trans hξ (x.dominated Q.good hitPos)
  change p.q ≤ (initial a).val Q.hit + (p.θ a - atom a a) * ζ.val Q.hit at le
  have eqAtom : (atom a a : Rat) = 1 := by simp [atom]
  rw [hζ, eqAtom] at le
  change (1/4 : Rat) ≤ (1/4*0+(1/4*1+0)) + (1/2-1)*(1/4) at le
  exact (by decide +kernel : ¬ (1/4 : Rat) ≤ (1/4*0+(1/4*1+0)) + (1/2-1)*(1/4)) le

theorem overlap (n : Nat) :
    ∃ as ρ ξ η, Exchange two μ 1 (cost (List.replicate n p)) A initial
      (List.replicate n p) as ρ ξ η := by
  apply exchange frame initial_flow
  · intro lot member
    rw [(List.mem_replicate.mp member).2]
    exact ready
  · have h : price one (1 : Rat) = 1 := by decide +kernel
    rw [h]
    grind only
  · have hn : 0 ≤ sum (List.replicate n p) Lot.cost := by
      rw [← sum_zero (F := Rat) (List.replicate n p)]
      apply sum_le
      intro lot member
      rw [(List.mem_replicate.mp member).2]
      change (0 : Rat) ≤ 1/16 + 1/4*0
      decide +kernel
    unfold cost
    grind only

end Example
end TwistMeasures
