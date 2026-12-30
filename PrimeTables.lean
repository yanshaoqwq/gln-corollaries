import Init

/-!
# Prime tables

Finite identities for §§2–5 of PrimeTables.md. All sums use explicit
lists or iterated sums over Fin p. The integer model multiplies each
elementary test by Q = q^f and omits 1/2 in each parity projection.

* §2. `identity5` evaluates the local products. `lower_from_local`
  proves (1) from record, centralizer, dimension and divisibility data.
* §3. `triple_eq`, `identity6`, `formula7` and `identity8` cover the
  three tests, the strict sign calculation and the six-sum kernel.
* §4. `product_split` contracts a chain of arbitrary length.
  `live_iff`, `drop_unique`, `drop_data` and `drop_count` describe the
  paths. `identity11` and `identity11_marked` evaluate the odd terms.
* §5. `constrained_table` proves a positive integral progression for
  the explicit coordinate sum. `diagonal_table` counts solutions on
  supplied summands satisfying `Action`. `order_estimate` is a power
  bound with the stated dimensions.

The file does not construct the group or prove its structure theory.
-/

namespace PrimeTables

/-! ## Finite sums -/

variable {p : Nat}

def total {α : Type} (xs : List α) (g : α → Int) : Int := (xs.map g).sum

def sigma (g : Fin p → Int) : Int := total (List.finRange p) g

section
variable {α : Type}

theorem total_congr (xs : List α) {g h : α → Int} (e : ∀ x, g x = h x) :
    total xs g = total xs h := by rw [funext e]

theorem total_add (xs : List α) (g h : α → Int) :
    total xs (fun x => g x + h x) = total xs g + total xs h := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

theorem total_mul (xs : List α) (k : Int) (g : α → Int) :
    total xs (fun x => k * g x) = k * total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    rw [ih, Int.mul_add]

theorem total_const (xs : List α) (k : Int) :
    total xs (fun _ => k) = (xs.length : Int) * k := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons, List.length_cons] at *
    rw [ih]
    grind

theorem total_perm {xs ys : List α} (e : xs.Perm ys) (g : α → Int) :
    total xs g = total ys g := by
  induction e with
  | nil => rfl
  | cons _ _ ih => simp only [total, List.map_cons, List.sum_cons] at *; rw [ih]
  | swap => simp only [total, List.map_cons, List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

theorem total_point [DecidableEq α] (xs : List α) (nd : xs.Nodup) (a : α) (k : Int) :
    total xs (fun x => if x = a then k else 0) = if a ∈ xs then k else 0 := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [List.nodup_cons] at nd
    specialize ih nd.2
    simp only [total, List.map_cons, List.sum_cons, List.mem_cons] at *
    grind

theorem nodup_map {β : Type} {xs : List α} (nd : xs.Nodup) {f : α → β}
    (inj : ∀ a b, f a = f b → a = b) : (xs.map f).Nodup :=
  List.pairwise_map.mpr (nd.imp fun h e => h (inj _ _ e))

end

theorem sum_congr {g h : Fin p → Int} (e : ∀ x, g x = h x) : sigma g = sigma h :=
  total_congr _ e

theorem sum_add (g h : Fin p → Int) :
    sigma (fun x => g x + h x) = sigma g + sigma h := total_add _ _ _

theorem sum_mul (k : Int) (g : Fin p → Int) :
    sigma (fun x => k * g x) = k * sigma g := total_mul _ _ _

@[simp] theorem sum_const (k : Int) :
    sigma (fun _ : Fin p => k) = (p : Int) * k := by
  simp only [sigma, total_const, List.length_finRange]

@[simp] theorem sum_point (a : Fin p) (k : Int) :
    sigma (fun x => if x = a then k else 0) = k := by
  rw [sigma, total_point _ (List.nodup_finRange p), ite_eq_left (List.mem_finRange a)]

theorem sum_single (a : Fin p) (g : Fin p → Int) (h : ∀ x, x ≠ a → g x = 0) :
    sigma g = g a := by
  refine Eq.trans (b := sigma fun x => if x = a then g a else 0) ?_ (sum_point _ _)
  apply sum_congr
  intro x
  split
  · subst x; rfl
  · exact h x ‹_›

theorem sum_pair {a b : Fin p} (d : a ≠ b) (g : Fin p → Int)
    (h : ∀ x, x ≠ a → x ≠ b → g x = 0) : sigma g = g a + g b := by
  rw [← sum_point a (g a), ← sum_point b (g b), ← sum_add]
  apply sum_congr
  intro x
  grind

variable [NeZero p]

@[simp] theorem opposite (x : Fin p) : - -x = x := by grind
@[simp] theorem neg_origin : -(0 : Fin p) = 0 := by grind
@[simp] theorem diff_zero (x y : Fin p) : x - y = 0 ↔ x = y := by grind
@[simp] theorem neg_is_zero (x : Fin p) : -x = 0 ↔ x = 0 := by grind

theorem two_signs (hp : p % 2 = 1) {a : Fin p} (ha : a ≠ 0) : a ≠ -a := by
  intro h
  have hn : a.val ≠ 0 := fun hv => ha (Fin.ext hv)
  have ht := congrArg Fin.val h
  rw [Fin.neg_def] at ht
  simp only [Nat.mod_eq_of_lt (show p - a.val < p by omega)] at ht
  omega

theorem sum_negate (g : Fin p → Int) : sigma (fun x => g (-x)) = sigma g := by
  have nd := List.nodup_finRange p
  have perm : ((List.finRange p).map fun x => -x).Perm (List.finRange p) := by
    apply (List.perm_ext_iff_of_nodup (nodup_map nd (by intros; grind)) nd).mpr
    intro a
    exact ⟨fun _ => List.mem_finRange a,
      fun _ => List.mem_map.mpr ⟨-a, List.mem_finRange _, opposite a⟩⟩
  simpa only [total, List.map_map, Function.comp_def, sigma] using total_perm perm g

/-! ## The record bound of §2

The inputs here model (4), (5), the fixed p-part of the centralizer
order and the available dimension. No group-theoretic premise is inferred
from the records. Zero denotes failure, positive digits the recorded dᵢ.
-/

def Fits : List Nat → List Nat → Prop
  | [], [] => True
  | m :: ms, d :: ds => d ≤ m ∧ Fits ms ds
  | _, _ => False

def records : List Nat → List (List Nat)
  | [] => [[]]
  | m :: ms => (List.range (m+1)).flatMap fun d => (records ms).map (d :: ·)

def capacity : List Nat → Nat
  | [] => 1
  | m :: ms => (m+1) * capacity ms

theorem records_spec (ms ds : List Nat) : ds ∈ records ms ↔ Fits ms ds := by
  induction ms generalizing ds with
  | nil => cases ds <;> simp [records, Fits]
  | cons m ms ih =>
    cases ds with
    | nil => simp [records, Fits]
    | cons d ds =>
      simp only [records, List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq,
        Fits, ih]
      grind

theorem records_length (ms : List Nat) : (records ms).length = capacity ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [records, capacity, ← ih]
    conv => rhs; rw [← List.length_range (n := m+1)]
    generalize List.range (m+1) = xs
    induction xs with
    | nil => simp
    | cons x xs ihx =>
      rw [List.flatMap_cons, List.length_append, List.length_map, ihx,
        List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem one_digit_bound (m : Nat) : m+1 ≤ 2^m := by
  induction m with
  | zero => decide
  | succ m ih => rw [Nat.pow_succ]; omega

theorem capacity_bound (ms : List Nat) : capacity ms ≤ 2^ms.sum := by
  induction ms with
  | nil => exact Nat.le_refl _
  | cons m ms ih =>
    rw [capacity, List.sum_cons, Nat.pow_add]
    exact Nat.mul_le_mul (one_digit_bound m) ih

-- A row specifies those indices with a outside Hᵢ.
def survives : List Nat → List Bool → Bool
  | d :: ds, b :: bs => (!(b && (d == 0))) && survives ds bs
  | _, _ => true

def degree : List Nat → List Bool → Nat
  | d :: ds, b :: bs => (if b then d else 0) + degree ds bs
  | _, _ => 0

-- Repeated activity rows are allowed, with one row for each element of A.
def surviving (A : List (List Bool)) (ds : List Nat) : List (List Bool) :=
  A.filter (survives ds)

def quotientCount (q f : Nat) (A : List (List Bool)) (ds : List Nat) : Nat :=
  ((surviving A ds).map fun row => q ^ (f * degree ds row)).sum

theorem record_packing {N q f C : Nat} (ms : List Nat) (A : List (List Bool))
    (recOf : Fin N → List Nat) (kernel count : Fin N → Nat)
    (ok : ∀ i, Fits ms (recOf i))
    (hc : 0 < C)
    (constant : ∀ i, kernel i * (surviving A (recOf i)).length = C)
    (formula : ∀ i, count i = kernel i * quotientCount q f A (recOf i))
    (distinct : ∀ i j, count i = count j → i = j) :
    N ≤ capacity ms := by
  have inj (i j : Fin N) (e : recOf i = recOf j) : i = j := by
    have hi := constant i
    rw [e] at hi
    have hn : 0 < (surviving A (recOf j)).length := by
      apply Nat.pos_of_ne_zero
      intro h0
      rw [h0, Nat.mul_zero] at hi
      omega
    have eq := Nat.eq_of_mul_eq_mul_right hn (hi.trans (constant j).symm)
    apply distinct
    rw [formula i, formula j, eq, e]
  have nd := nodup_map (List.nodup_finRange N) inj
  have sub : (List.finRange N).map recOf ⊆ records ms := by
    intro ds hd
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hd
    exact (records_spec _ _).mpr (ok i)
  simpa only [List.length_map, List.length_finRange, records_length] using
    nd.length_le_of_subset sub

def bits (N : Nat) : Nat := if N ≤ 1 then 0 else (N-1).log2 + 1

theorem bits_iff (N r : Nat) : bits N ≤ r ↔ N ≤ 2^r := by
  unfold bits
  split
  · have h : 0 < 2^r := Nat.pow_pos (by decide)
    omega
  · have h := Nat.log2_lt (k := r) (show N-1 ≠ 0 by omega)
    omega

theorem fits_bits (N : Nat) : N ≤ 2^bits N := (bits_iff _ _).mp (Nat.le_refl _)

theorem lower_bound {N p q f C dim order : Nat} (ms : List Nat) (A : List (List Bool))
    (recOf : Fin N → List Nat) (kernel count : Fin N → Nat)
    (ok : ∀ i, Fits ms (recOf i))
    (hc : 0 < C)
    (constant : ∀ i, kernel i * (surviving A (recOf i)).length = C)
    (formula : ∀ i, count i = kernel i * quotientCount q f A (recOf i))
    (distinct : ∀ i j, count i = count j → i = j)
    (hq : 0 < q) (hdim : f * ms.sum ≤ dim)
    (horder : 0 < order) (divides : p * q^dim ∣ order) :
    p * q ^ (f * bits N) ≤ order := by
  have hn := record_packing ms A recOf kernel count ok hc constant formula distinct
  have hb := (bits_iff N ms.sum).mpr (Nat.le_trans hn (capacity_bound ms))
  have he := Nat.le_trans (Nat.mul_le_mul_left f hb) hdim
  exact Nat.le_trans (Nat.mul_le_mul_left p (Nat.pow_le_pow_right hq he))
    (Nat.le_of_dvd horder divides)

-- A component contributes one choice if inactive, zero on an active
-- failure, and q^(f*d) otherwise. This gives the sum over S in (5).
def localChoices (q f : Nat) : List Nat → List Bool → Nat
  | d :: ds, active :: bs =>
    (if active then (if d = 0 then 0 else q^(f*d)) else 1) * localChoices q f ds bs
  | _, _ => 1

theorem choices_eq (q f : Nat) (ds : List Nat) (bs : List Bool) :
    localChoices q f ds bs =
      if survives ds bs then q^(f * degree ds bs) else 0 := by
  induction ds generalizing bs with
  | nil => simp [localChoices, survives, degree]
  | cons d ds ih =>
    cases bs with
    | nil => simp [localChoices, survives, degree]
    | cons b bs =>
      cases b <;> by_cases h : d = 0 <;>
        simp [localChoices, survives, degree, ih, h, Nat.mul_add, Nat.pow_add] <;>
        split <;> simp

theorem identity5 (q f : Nat) (ds : List Nat) (A : List (List Bool)) :
    (A.map (localChoices q f ds)).sum = quotientCount q f A ds := by
  induction A with
  | nil => rfl
  | cons row A ih =>
    unfold quotientCount surviving at *
    cases e : survives ds row <;> simp [choices_eq, e, ih]

/-! ## Additional details of the record enumeration and arithmetic inputs -/

theorem extend_nodup {α : Type} {xs : List (List α)} (hx : xs.Nodup)
    {digits : List α} (hd : digits.Nodup) :
    (digits.flatMap fun d => xs.map (d :: ·)).Nodup := by
  induction digits with
  | nil => simp
  | cons d ds ih =>
    rw [List.nodup_cons] at hd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨nodup_map hx (by intros; grind), ih hd.2, ?_⟩
    intro a ha b hb e
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,hj,he⟩ := List.mem_flatMap.mp hb
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp he
    exact hd.1 ((List.cons.inj e).1.symm ▸ hj)

theorem records_nodup (ms : List Nat) : (records ms).Nodup := by
  induction ms with
  | nil => simp [records]
  | cons m ms ih => exact extend_nodup ih List.nodup_range

theorem surviving_zero (ds : List Nat) (n : Nat) :
    survives ds (List.replicate n false) = true := by
  induction ds generalizing n with
  | nil => rfl
  | cons d ds ih =>
    cases n with
    | zero => rfl
    | succ n => simp [List.replicate_succ, survives, ih]

theorem record_dimension {ms ds : List Nat} (ok : Fits ms ds) : ds.length = ms.length := by
  induction ms generalizing ds with
  | nil =>
    cases ds with
    | nil => rfl
    | cons => contradiction
  | cons m ms ih =>
    cases ds with
    | nil => contradiction
    | cons d ds => exact congrArg Nat.succ (ih ok.2)

-- Version starting with the product of local solution counts instead
-- of (5), and with separate divisibilities p | order and q^dim | order.
theorem lower_from_local {N p q f C dim order : Nat} (ms : List Nat) (A : List (List Bool))
    (recOf : Fin N → List Nat) (kernel count : Fin N → Nat) (hN : 2 ≤ N)
    (ok : ∀ i, Fits ms (recOf i)) (hk : ∀ i, 0 < kernel i)
    (zeroRow : List.replicate ms.length false ∈ A)
    (constant : ∀ i, kernel i * (surviving A (recOf i)).length = C)
    (formula : ∀ i, count i = kernel i * (A.map (localChoices q f (recOf i))).sum)
    (distinct : ∀ i j, count i = count j → i = j)
    (hq : 0 < q) (cop : Nat.Coprime p q) (hdim : f * ms.sum ≤ dim)
    (horder : 0 < order) (hp : p ∣ order) (hw : q^dim ∣ order) :
    p * q ^ (f * bits N) ≤ order := by
  let i : Fin N := ⟨0, by omega⟩
  have hc : 0 < C := by
    rw [← constant i]
    have hz : List.replicate ms.length false ∈ surviving A (recOf i) :=
      List.mem_filter.mpr ⟨zeroRow, surviving_zero _ _⟩
    exact Nat.mul_pos (hk i) (List.length_pos_of_mem hz)
  apply lower_bound ms A recOf kernel count ok hc constant _ distinct hq hdim horder
    ((cop.pow_right dim).mul_dvd_of_dvd_of_dvd hp hw)
  intro j
  rw [formula j, identity5]

/-! ## The three scalar tests and their signs (6) -/

structure Weights where
  b : Int
  c : Int
  d : Int

def table (p : Nat) (Q : Int) : Weights :=
  let z := 1 - Q
  let b := (p : Int) * Q^3 + 3*z*Q^2
  ⟨b, b + z^2*Q, b + 3*z^2*Q + z^3⟩

def test (Q : Int) (x : Fin p) : Int := if x = 0 then 1 else Q

def W (t : Weights) (u v : Fin p) : Int :=
  if u = 0 then (if v = 0 then t.d else t.c) else
  if v = 0 ∨ u = v then t.c else t.b

def triple (Q : Int) (u v : Fin p) : Int :=
  sigma fun w => test Q w * test Q (w - u) * test Q (w - v)

-- Attribute the three pair corrections and the triple correction to their
-- common points. This formula also covers coincident and zero arguments.
theorem triple_eq (Q : Int) (u v : Fin p) : triple Q u v = W (table p Q) u v := by
  let z := 1 - Q
  let A := z*Q^2 + (if u = 0 then z^2*Q else 0) + (if v = 0 then z^2*Q else 0) +
    (if u = 0 ∧ v = 0 then z^3 else 0)
  let B := z*Q^2 + (if u = v then z^2*Q else 0)
  have point (w : Fin p) :
      test Q w * test Q (w - u) * test Q (w - v) =
      Q^3 + (if w = 0 then A else 0) + (if w = u then B else 0) +
        (if w = v then z*Q^2 else 0) := by
    simp only [test, diff_zero, A, B, z]
    grind
  unfold triple
  rw [sum_congr point, sum_add, sum_add, sum_add, sum_const, sum_point, sum_point, sum_point]
  simp only [W, table, A, B, z]
  grind

def Positive (t : Weights) : Prop := 0 < t.b ∧ 0 < t.c ∧ 0 < t.d

omit [NeZero p] in
theorem table_positive (hp : 3 ≤ p) {Q : Int} (hq : 1 < Q) :
    Positive (table p Q) := by
  have h : 0 < Q := by omega
  have hb : 0 < (table p Q).b := by
    have e : (table p Q).b = ((p : Int)-3)*Q^3 + 3*Q^2 := by simp only [table]; grind
    rw [e]
    have := Int.mul_nonneg (show 0 ≤ (p : Int)-3 by omega) (Int.le_of_lt (Int.pow_pos (m := 3) h))
    have := Int.pow_pos (m := 2) h
    omega
  refine ⟨hb, ?_, ?_⟩
  · have := Int.mul_pos (Int.pow_pos (m := 2) (show 0 < Q-1 by omega)) h
    have e : (table p Q).c = (table p Q).b + (Q-1)^2*Q := by simp only [table]; grind
    rw [e]; omega
  · have e : (table p Q).d = ((p : Int)-1)*Q^3 + 1 := by simp only [table]; grind
    rw [e]
    have := Int.mul_pos (show 0 < (p : Int)-1 by omega) (Int.pow_pos (m := 3) h)
    omega

theorem identity6 (p : Nat) (Q : Int) :
    let t := table p Q
    let z := 1 - Q
    t.d*t.b^2 - t.c^3 = t.b^2*z^3 - 3*t.b*z^4*Q^2 - z^6*Q^3 := by
  suffices ∀ b z : Int, (b+3*z^2*Q+z^3)*b^2 - (b+z^2*Q)^3 =
      b^2*z^3 - 3*b*z^4*Q^2 - z^6*Q^3 from this _ _
  intros
  grind

omit [NeZero p] in
theorem sign6 (hp : 3 ≤ p) {Q : Int} (hq : 1 < Q) :
    let t := table p Q
    t.d*t.b^2 < t.c^3 := by
  let t := table p Q
  let z := Q-1
  have hb : 0 < t.b := (table_positive hp hq).1
  have hz : 0 < z := by unfold z; omega
  have h : 0 < Q := by omega
  have e : t.d*t.b^2 - t.c^3 =
      -(t.b^2*z^3) - 3*t.b*z^4*Q^2 - z^6*Q^3 := by
    rw [identity6]
    change t.b^2*(1-Q)^3 - 3*t.b*(1-Q)^4*Q^2 - (1-Q)^6*Q^3 = _
    generalize t.b = b
    unfold z
    grind
  have h₁ := Int.mul_pos (Int.pow_pos (m := 2) hb) (Int.pow_pos (m := 3) hz)
  have h₂ := Int.mul_pos (Int.mul_pos (Int.mul_pos (show (0:Int) < 3 by decide) hb)
    (Int.pow_pos (m := 4) hz)) (Int.pow_pos (m := 2) h)
  have h₃ := Int.mul_pos (Int.pow_pos (m := 6) hz) (Int.pow_pos (m := 3) h)
  change t.d*t.b^2 < t.c^3
  omega

def delta (t : Weights) : Int := (t.d*t.b^2)^2 - t.c^6

omit [NeZero p] in
theorem delta_negative (hp : 3 ≤ p) {Q : Int} (hq : 1 < Q) :
    delta (table p Q) < 0 := by
  obtain ⟨hb,hc,hd⟩ := table_positive hp hq
  have h := sign6 hp hq
  have h₁ := Int.mul_lt_mul_of_pos_left h (Int.mul_pos hd (Int.pow_pos (m := 2) hb))
  have h₂ := Int.mul_lt_mul_of_pos_right h (Int.pow_pos (m := 3) hc)
  unfold delta
  grind

/-! ## Six independent sums (7) and the odd part (8) -/

abbrev Link (p : Nat) := Fin p → Fin p → Int

def even (l : Link p) : Link p := fun a y => l a y + l a (-y)
def odd (l : Link p) : Link p := fun a y => l a y - l a (-y)
def Sym (l : Link p) : Prop := ∀ a y, l (-a) (-y) = l a y

def row (t : Weights) (x a y : Fin p) : Int :=
  W t x (y-a) * W t a (-y) * W t (x+a) (-y)

-- Negate both arguments of the first and third W in the s = -1 row.
def K (t : Weights) (x : Fin p) : Link p := fun a y =>
  row t x a y * row t (-x) a y

variable {t : Weights}

theorem W_neg (t : Weights) (u v : Fin p) : W t (-u) (-v) = W t u v := by
  unfold W
  grind

theorem formula7 (t : Weights) (x a y : Fin p) :
    K t x a y =
      (W t x (-(a-y)) * W t a (-y) * W t (x+a) (-y)) *
      (W t x (a-y) * W t a (-y) * W t (x-a) y) := by
  unfold K row
  rw [show -(a-y) = y-a by grind, show y-a = -(a-y) by grind,
    W_neg t x (a-y), show -x+a = -(x-a) by grind, W_neg]

theorem row_sym (t : Weights) (x a y : Fin p) : row t (-x) (-a) (-y) = row t x a y := by
  unfold row
  rw [show -y - -a = -(y-a) by grind, show -x + -a = -(x+a) by grind,
    W_neg, W_neg, W_neg]

theorem K_sym (t : Weights) (x : Fin p) : Sym (K t x) := by
  intro a y
  have e := row_sym t (-x) a y
  rw [opposite] at e
  unfold K
  rw [e, row_sym, Int.mul_comm]

theorem K_neg (t : Weights) (x : Fin p) : K t (-x) = K t x := by
  funext a y
  unfold K
  rw [opposite, Int.mul_comm]

theorem W_pos (ht : Positive t) (u v : Fin p) : 0 < W t u v := by
  unfold W
  obtain ⟨_,_,_⟩ := ht
  split <;> split <;> assumption

theorem K_pos (ht : Positive t) (x a y : Fin p) : 0 < K t x a y := by
  have h (z : Fin p) : 0 < row t z a y :=
    Int.mul_pos (Int.mul_pos (W_pos ht _ _) (W_pos ht _ _)) (W_pos ht _ _)
  exact Int.mul_pos (h _) (h _)

-- For x nonzero none of the three tests can be a triple collision
-- when the endpoints are nonzero. Pair collisions may occur together.
theorem row_flip {x a y : Fin p} (hx : x ≠ 0) (ha : a ≠ 0) (hy : y ≠ 0) :
    row t x a y = row t x a (-y) := by
  unfold row W
  grind

theorem K_flip {x : Fin p} (hx : x ≠ 0) (a y : Fin p) : K t x a y = K t x a (-y) := by
  by_cases ha : a = 0
  · subst a
    simpa only [neg_origin] using (K_sym t x 0 y).symm
  by_cases hy : y = 0
  · simp [hy]
  unfold K
  rw [row_flip hx ha hy, row_flip (show -x ≠ 0 by simp [hx]) ha hy]

theorem K_at_zero (hp : p % 2 = 1) {a y : Fin p} (ha : a ≠ 0) (hy : y ≠ 0) :
    K t 0 a y = if a = y then (t.d*t.b^2)^2 else
      if a = -y then t.c^6 else (t.c*t.b^2)^2 := by
  have := two_signs hp ha
  simp only [K, neg_origin, row, W, Fin.zero_add, diff_zero]
  grind

def orientation (a y : Fin p) : Int :=
  (if a = y then 1 else 0) - (if a = -y then 1 else 0)

theorem identity8 (hp : p % 2 = 1) (t : Weights) (x a y : Fin p) :
    odd (K t x) a y = if x = 0 then delta t * orientation a y else 0 := by
  by_cases hx : x = 0
  · subst x
    by_cases ha : a = 0
    · subst a
      have e := K_sym t 0 0 y
      rw [neg_origin] at e
      simp only [odd, orientation, e]
      grind
    by_cases hy : y = 0
    · simp [hy, odd, orientation]
    have hy' : -y ≠ 0 := by simp [hy]
    have := two_signs hp hy
    rw [odd, K_at_zero hp ha hy, K_at_zero hp ha hy', opposite]
    unfold orientation delta
    grind
  · simp only [odd, ite_eq_right hx, Int.sub_eq_zero]
    exact K_flip hx _ _

/-! The uniform value J. A collision at 2a = -a survives exactly at
p = 3 for the moduli used below. We spell out the modulus condition
so that the code does not need a library of prime field theory. -/

structure Modulus (p : Nat) : Prop where
  size : 3 ≤ p
  odd : p % 2 = 1
  three : p = 3 ∨ p % 3 ≠ 0

theorem triple_collision (hp : Modulus p) {a : Fin p} (ha : a ≠ 0) :
    a + a = -a ↔ p = 3 := by
  have hn : a.val ≠ 0 := fun hv => ha (Fin.ext hv)
  have e : (-a).val = p - a.val := Nat.mod_eq_of_lt (by omega)
  have h₃ := hp.three
  rw [Fin.ext_iff, Fin.val_add, e]
  by_cases h : a.val + a.val < p
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : p ≤ a.val + a.val), Nat.mod_eq_of_lt (by omega)]
    omega

def J (t : Weights) (p : Nat) : Int :=
  (t.c * t.b * (if p = 3 then t.c else t.b)) * (t.c * t.b * t.c)

theorem J_pos (ht : Positive t) (p : Nat) : 0 < J t p := by
  have h := Int.mul_pos ht.2.1 ht.1
  exact Int.mul_pos (Int.mul_pos h (by split; exact ht.2.1; exact ht.1)) (Int.mul_pos h ht.2.1)

theorem K_diagonal (hp : Modulus p) {a : Fin p} (ha : a ≠ 0) :
    K t a a a = J t p := by
  have := triple_collision hp ha
  have := two_signs hp.odd ha
  unfold K row W J
  grind

theorem K_unit (hp : Modulus p) : K t (1 : Fin p) 1 1 = J t p := by
  apply K_diagonal hp
  have := hp.size
  intro h
  have he := congrArg Fin.val h
  change 1 % p = 0 at he
  rw [Nat.mod_eq_of_lt (show 1 < p by omega)] at he
  omega

/-! ## Parity under contraction at an independent internal vertex -/

def conv (l g : Link p) : Link p := fun a y => sigma fun x => l a x * g x y

def walk (l : Link p) : List (Link p) → Link p
  | [] => l
  | j :: ls => conv l (walk j ls)

def SymList (ls : List (Link p)) : Prop := ∀ l ∈ ls, Sym l

theorem left_flip {l : Link p} (hl : Sym l) (x y : Fin p) : l (-x) y = l x (-y) := by
  simpa only [opposite] using hl x (-y)

theorem mixed_cancel (f g : Fin p → Int) (e : ∀ x, f (-x) = f x)
    (o : ∀ x, g (-x) = -g x) : sigma (fun x => f x * g x) = 0 := by
  have eq := sum_negate (fun x => f x * g x)
  have h (x : Fin p) : f (-x) * g (-x) = (-1) * (f x * g x) := by
    rw [e, o]
    grind
  rw [sum_congr h, sum_mul] at eq
  omega

theorem even_odd_cancel (l : Link p) {g : Link p} (hg : Sym g) (a y : Fin p) :
    conv (even l) (odd g) a y = 0 := by
  apply mixed_cancel (even l a) (fun x => odd g x y)
  · intro x
    simp only [even, opposite, Int.add_comm]
  · intro x
    simp only [odd, hg x y, left_flip hg x y]
    omega

theorem odd_even_cancel (l : Link p) {g : Link p} (hg : Sym g) (a y : Fin p) :
    conv (odd l) (even g) a y = 0 := by
  unfold conv
  simp only [Int.mul_comm (odd l a _)]
  apply mixed_cancel (fun x => even g x y) (odd l a)
  · intro x
    simp only [even, hg x y, left_flip hg x y, Int.add_comm]
  · intro x
    simp only [odd, opposite]
    omega

theorem conv_sym {l g : Link p} (hl : Sym l) (hg : Sym g) : Sym (conv l g) := by
  intro a y
  unfold conv
  rw [← sum_negate (fun x => l (-a) x * g x (-y))]
  apply sum_congr
  intro x
  rw [hl, hg]

theorem walk_sym {l : Link p} {ls : List (Link p)} (hl : Sym l)
    (hs : SymList ls) : Sym (walk l ls) := by
  induction ls generalizing l with
  | nil => exact hl
  | cons j ls ih =>
    exact conv_sym hl (ih (hs j (by simp)) fun k hk => hs k (by simp [hk]))

theorem conv_even (l : Link p) {g : Link p} (hg : Sym g) (a y : Fin p) :
    conv (even l) (even g) a y = 2 * even (conv l g) a y := by
  have zero := odd_even_cancel l hg a y
  rw [← Int.add_zero (conv _ _ _ _), ← zero]
  simp only [even, odd, conv, ← sum_add, ← sum_mul]
  apply sum_congr
  intro x
  grind

omit [NeZero p] in
theorem sum_sub (g h : Fin p → Int) :
    sigma (fun x => g x - h x) = sigma g - sigma h := by
  have e (x : Fin p) : g x - h x = g x + (-1) * h x := by grind
  rw [sum_congr e, sum_add, sum_mul]
  omega

theorem conv_odd (l : Link p) {g : Link p} (hg : Sym g) (a y : Fin p) :
    conv (odd l) (odd g) a y = 2 * odd (conv l g) a y := by
  have zero := even_odd_cancel l hg a y
  rw [← Int.add_zero (conv _ _ _ _), ← zero]
  simp only [even, odd, conv, ← sum_sub, ← sum_add, ← sum_mul]
  apply sum_congr
  intro x
  grind

-- Each contraction supplies one factor 2 to the selected projection.
theorem walk_project (P : Link p → Link p)
    (step : ∀ l g, Sym g → ∀ a y, conv (P l) (P g) a y = 2 * P (conv l g) a y)
    (l : Link p) {ls : List (Link p)} (hs : SymList ls) (a y : Fin p) :
    walk (P l) (ls.map P) a y = 2^ls.length * P (walk l ls) a y := by
  induction ls generalizing a l with
  | nil => simp [walk]
  | cons j ls ih =>
    have ht : SymList ls := fun k hk => hs k (by simp [hk])
    have hg := walk_sym (hs j (by simp)) ht
    simp only [walk, List.map_cons, List.length_cons, Int.pow_succ]
    calc
      _ = 2^ls.length * conv (P l) (P (walk j ls)) a y := by
        unfold conv
        rw [← sum_mul]
        apply sum_congr
        intro x
        rw [ih j ht x]
        grind
      _ = _ := by rw [step l _ hg, Int.mul_assoc]

theorem product_split (l : Link p) {ls : List (Link p)} (hs : SymList ls) (a y : Fin p) :
    (2:Int)^(ls.length+1) * walk l ls a y =
      walk (even l) (ls.map even) a y + walk (odd l) (ls.map odd) a y := by
  rw [walk_project even (fun i _ h => conv_even i h) l hs,
      walk_project odd (fun i _ h => conv_odd i h) l hs, Int.pow_succ]
  unfold even odd
  grind

/-! ## Reduction of the all-odd product to diagonal entries -/

def Regular (l : Link p) : Prop :=
  Sym l ∧ ∀ a y, y ≠ a → y ≠ -a → l a y = l a (-y)

def RegularList (ls : List (Link p)) : Prop := ∀ l ∈ ls, Regular l

omit [NeZero p] in
theorem RegularList.symm {ls : List (Link p)} (hs : RegularList ls) : SymList ls :=
  fun l hl => (hs l hl).1

theorem K_regular (hp : p % 2 = 1) (t : Weights) (x : Fin p) : Regular (K t x) := by
  refine ⟨K_sym t x, ?_⟩
  intro a y h₁ h₂
  have e := identity8 hp t x a y
  unfold odd orientation at e
  grind

theorem walk_odd_neg {l : Link p} (hl : Sym l) (ls : List (Link p)) (a y : Fin p) :
    walk (odd l) ls (-a) y = -walk (odd l) ls a y := by
  have e (x : Fin p) : odd l (-a) x = -odd l a x := by
    simp only [odd, hl a x, left_flip hl a x]
    omega
  cases ls with
  | nil => exact e y
  | cons j ls =>
    simp only [walk, conv]
    rw [← Int.neg_one_mul (sigma _), ← sum_mul]
    apply sum_congr
    intro x
    rw [e]
    grind

theorem walk_odd_zero {l : Link p} (hl : Sym l) (ls : List (Link p)) (y : Fin p) :
    walk (odd l) ls 0 y = 0 := by
  have h := walk_odd_neg hl ls 0 y
  rw [neg_origin] at h
  omega

def diag (a : Fin p) : List (Link p) → Int
  | [] => 1
  | l :: ls => odd l a a * diag a ls

omit [NeZero p] in
theorem diag_append (a : Fin p) (ls js : List (Link p)) :
    diag a (ls ++ js) = diag a ls * diag a js := by
  induction ls with
  | nil => simp [diag]
  | cons l ls ih => simp only [List.cons_append, diag, ih, Int.mul_assoc]

theorem odd_product (hp : p % 2 = 1) {a : Fin p} (ha : a ≠ 0)
    {l : Link p} {ls : List (Link p)} (hl : Regular l) (hs : RegularList ls) :
    walk (odd l) (ls.map odd) a a = 2^ls.length * odd l a a * diag a ls := by
  induction ls generalizing l with
  | nil => simp [walk, diag]
  | cons j ls ih =>
    have hj := hs j (by simp)
    have ht : RegularList ls := fun k hk => hs k (by simp [hk])
    simp only [List.map_cons, walk, conv, List.length_cons, diag, Int.pow_succ]
    rw [sum_pair (two_signs hp ha)]
    · rw [walk_odd_neg hj.1, ih hj ht]
      simp only [odd, opposite]
      grind
    · intro x h₁ h₂
      rw [odd, hl.2 a x h₁ h₂, Int.sub_self, Int.zero_mul]

/-! ## The links of §4, with (9) imposed by a choice of the free coordinate -/

def memberLink (t : Weights) (L x : Fin p) : Link p :=
  fun a y => K t x a y * K t (x-L) a y

def digit (t : Weights) (L u v : Fin p) : Link p :=
  fun a y => K t (u+v) a y * K t (u+(v+v)-L) a (-y) * K t (u+u+v-L) a y

def digitAt (t : Weights) (L x : Fin p) (b : Bool) : Link p :=
  if b then digit t L 0 x else digit t L x 0

def allowed (L x : Fin p) : Prop := x = 0 ∨ x = L

instance (L x : Fin p) : Decidable (allowed L x) := by
  unfold allowed
  infer_instance

def bitSign (b : Bool) : Int := if b then 1 else -1

def signAt (b : Bool) (x : Fin p) : Int := if x = 0 then 1 else bitSign b

theorem member_regular (hp : p % 2 = 1) (t : Weights) (L x : Fin p) :
    Regular (memberLink t L x) := by
  constructor
  · intro a y
    simp only [memberLink, K_sym t x a y, K_sym t (x-L) a y]
  · intro a y h₁ h₂
    unfold memberLink
    rw [(K_regular hp t x).2 a y h₁ h₂, (K_regular hp t (x-L)).2 a y h₁ h₂]

theorem digit_regular (hp : p % 2 = 1) (t : Weights) (L u v : Fin p) :
    Regular (digit t L u v) := by
  constructor
  · intro a y
    unfold digit
    rw [K_sym t _ a y, K_sym t _ a (-y), K_sym t _ a y]
  · intro a y h₁ h₂
    have e (x : Fin p) := (K_regular hp t x).2 a y h₁ h₂
    simp only [digit, opposite, e]

theorem digitAt_regular (hp : p % 2 = 1) (t : Weights) (L x : Fin p) (b : Bool) :
    Regular (digitAt t L x b) := by
  unfold digitAt
  split <;> apply digit_regular hp

-- This equality also holds for L = 0 and for x outside {0,L}.
theorem digit_exchange (t : Weights) (L x : Fin p) :
    even (digit t L 0 x) = even (digit t L x 0) := by
  by_cases hx : x = 0
  · rw [hx]
  funext a y
  simp only [even, digit, opposite, Fin.zero_add, Fin.add_zero, K_flip hx a y]
  grind

theorem digit_even (t : Weights) (L x : Fin p) (b c : Bool) :
    even (digitAt t L x b) = even (digitAt t L x c) := by
  cases b <;> cases c <;>
    simp only [digitAt, Bool.false_eq_true, ite_false, ite_true, digit_exchange]

theorem equation_odd (hp : Modulus p) {L : Fin p} (hL : L ≠ 0) (x : Fin p) :
    odd (K t x) L L = if x = 0 then delta t else 0 := by
  simp [identity8 hp.odd, orientation, two_signs hp.odd hL]

theorem K_scaled (hp : Modulus p) {L : Fin p} (hL : L ≠ 0) :
    K t L L (-L) = J t p := by
  rw [← K_flip hL, K_diagonal hp hL]

theorem member_odd (hp : Modulus p) {L : Fin p} (hL : L ≠ 0) (x : Fin p) :
    odd (memberLink t L x) L L = if allowed L x then delta t * J t p else 0 := by
  have e := equation_odd (t := t) hp hL 0
  simp only [odd, ite_true] at e
  unfold odd memberLink allowed
  by_cases hx : x = 0
  · subst x
    rw [show 0 - L = -L by grind, K_neg, K_diagonal hp hL, K_scaled hp hL]
    grind
  by_cases he : x = L
  · subst x
    rw [Fin.sub_self, K_diagonal hp hL, K_scaled hp hL]
    grind
  rw [K_flip hx L L, K_flip (show x - L ≠ 0 by simp [he]) L L]
  grind

theorem digit_odd (hp : Modulus p) {L x : Fin p} (hL : L ≠ 0) (hx : allowed L x)
    (b : Bool) : odd (digitAt t L x b) L L = delta t * J t p ^ 2 * signAt b x := by
  have e := equation_odd (t := t) hp hL 0
  simp only [odd, ite_true] at e
  have ed : L + L - L = L := by grind
  have en : 0 - L = -L := by grind
  rcases hx with hx | hx <;> subst x <;> cases b <;>
    simp only [odd, digitAt, digit, Bool.false_eq_true, ite_false, ite_true, opposite,
      Fin.zero_add, Fin.add_zero, en, ed, Fin.sub_self, K_neg, K_diagonal hp hL,
      K_scaled hp hL, signAt, ite_eq_right hL, bitSign] <;> grind

/-! ## One block and the padded tail of a chain -/

structure Step (p : Nat) where
  next : Fin p
  free : Fin p
  w : Fin p

def valid (L h : Fin p) (s : Step p) : Prop :=
  s.free = h - s.next ∧ allowed L s.free ∧ allowed L h ∧ allowed L (h - s.next) ∧
    allowed L s.w ∧ allowed L (s.next - s.w)

instance (L h : Fin p) (s : Step p) : Decidable (valid L h s) := by
  unfold valid
  infer_instance

def block (t : Weights) (L h : Fin p) (s : Step p) (b : Bool) : List (Link p) :=
  [K t (s.free - h + s.next), memberLink t L s.free, digitAt t L s.free b,
   memberLink t L h, memberLink t L (h - s.next), memberLink t L s.w,
   memberLink t L (s.next - s.w)]

theorem block_regular (hp : Modulus p) (t : Weights) (L h : Fin p) (s : Step p) (b : Bool) :
    RegularList (block t L h s b) := by
  intro l hl
  simp only [block, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with e|e|e|e|e|e|e <;> rw [e]
  · exact K_regular hp.odd _ _
  · exact member_regular hp.odd _ _ _
  · exact digitAt_regular hp.odd _ _ _ _
  all_goals exact member_regular hp.odd _ _ _

theorem block_even (t : Weights) (L h : Fin p) (s : Step p) (b c : Bool) :
    (block t L h s b).map even = (block t L h s c).map even := by
  simp only [block, List.map_cons, digit_even t L s.free b c]

theorem block_diag (hp : Modulus p) {L : Fin p} (hL : L ≠ 0) (h : Fin p)
    (s : Step p) (b : Bool) :
    diag L (block t L h s b) =
      if valid L h s then delta t ^ 7 * J t p ^ 7 * signAt b s.free else 0 := by
  have e : s.free - h + s.next = 0 ↔ s.free = h - s.next := by grind
  simp only [block, diag, equation_odd hp hL, member_odd hp hL, e, valid]
  by_cases hf : allowed L s.free
  · rw [digit_odd hp hL hf]
    grind
  · simp [hf]

def T (r : Nat) := 7*r + 2 + r%2
def U (r : Nat) := 14*r + 2 + r%2

theorem T_even (r : Nat) : T r = 2 * (T r / 2) := by unfold T; omega
theorem T_pos (r : Nat) : 0 < T r := by unfold T; omega

def finish (t : Weights) (h : Fin p) (r : Nat) : List (Link p) :=
  if r % 2 = 0 then [K t h] else [K t h, K t 0]

def links (t : Weights) (L : Fin p) (r : Nat) : Fin p → Nat → List (Step p) → List (Link p)
  | h, _, [] => finish t h r
  | h, m, s :: xs =>
    block t L h s (m%2 == 1) ++ links t L r s.next (m/2) xs

-- Use a separate name for the first equation h₀ = L.
def firstLink (t : Weights) (L h : Fin p) := K t (h-L)

theorem links_length (t : Weights) (L h : Fin p) (r m : Nat) (xs : List (Step p)) :
    (links t L r h m xs).length = 7*xs.length + 1 + r%2 := by
  induction xs generalizing h m with
  | nil =>
    simp only [links, finish, List.length_nil]
    split <;> simp only [List.length_cons, List.length_nil] <;> omega
  | cons s xs ih =>
    rw [links, List.length_append, ih, List.length_cons]
    have e (b : Bool) : (block t L h s b).length = 7 := rfl
    rw [e]
    omega

theorem links_regular (hp : Modulus p) (t : Weights) (L h : Fin p) (r m : Nat)
    (xs : List (Step p)) : RegularList (links t L r h m xs) := by
  induction xs generalizing h m with
  | nil =>
    intro l hl
    simp only [links, finish] at hl
    split at hl
    · simp only [List.mem_singleton] at hl
      rw [hl]; exact K_regular hp.odd _ _
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with e|e <;> rw [e] <;> exact K_regular hp.odd _ _
  | cons s xs ih =>
    intro l hl
    rw [links, List.mem_append] at hl
    exact hl.elim (block_regular hp _ _ _ _ _ l) (ih _ _ l)

theorem links_even (t : Weights) (L h : Fin p) (r m n : Nat) (xs : List (Step p)) :
    (links t L r h m xs).map even = (links t L r h n xs).map even := by
  induction xs generalizing h m n with
  | nil => rfl
  | cons s xs ih =>
    rw [links, links, List.map_append, List.map_append,
      block_even _ _ _ _ _ (n%2 == 1), ih _ (m/2) (n/2)]

def pathSign (L : Fin p) : Fin p → Nat → List (Step p) → Int
  | h, _, [] => if h = 0 then 1 else 0
  | h, m, s :: xs => if valid L h s then
      signAt (m%2 == 1) s.free * pathSign L s.next (m/2) xs else 0

theorem links_diag (hp : Modulus p) {L : Fin p} (hL : L ≠ 0) (h : Fin p)
    (r m : Nat) (xs : List (Step p)) :
    diag L (links t L r h m xs) =
      delta t ^ (7*xs.length + 1 + r%2) * J t p ^ (7*xs.length) * pathSign L h m xs := by
  induction xs generalizing h m with
  | nil =>
    simp only [links, finish, pathSign, List.length_nil, Nat.mul_zero, Int.pow_zero]
    split
    · rename_i he
      simp only [diag, equation_odd hp hL, he]
      grind
    · rename_i hn
      have he : r % 2 = 1 := by omega
      simp only [diag, equation_odd hp hL, he]
      grind
  | cons s xs ih =>
    rw [links, diag_append, block_diag hp hL, ih, pathSign, List.length_cons]
    rw [show 7*(xs.length + 1)+1+r%2 = (7*xs.length+1+r%2)+7 by omega,
        show 7*(xs.length + 1) = 7*xs.length+7 by omega, Int.pow_add _ _ 7, Int.pow_add _ _ 7]
    split <;> grind

/-! ## The scalar paths. Sum over all three free coordinates at each step. -/

def stepSum (g : Step p → Int) : Int :=
  sigma fun n => sigma fun x => sigma fun w => g ⟨n,x,w⟩

def paths : Nat → (List (Step p) → Int) → Int
  | 0, f => f []
  | r+1, f => stepSum fun s => paths r fun xs => f (s :: xs)

omit [NeZero p] in
theorem step_congr {g k : Step p → Int} (e : ∀ s, g s = k s) :
    stepSum g = stepSum k := by rw [funext e]

omit [NeZero p] in
theorem step_mul (c : Int) (g : Step p → Int) :
    stepSum (fun s => c * g s) = c * stepSum g := by
  simp only [stepSum, sum_mul]

omit [NeZero p] in
theorem step_add (g k : Step p → Int) :
    stepSum (fun s => g s + k s) = stepSum g + stepSum k := by
  simp only [stepSum, sum_add]

omit [NeZero p] in
theorem paths_congr (r : Nat) {g k : List (Step p) → Int}
    (e : ∀ xs, xs.length = r → g xs = k xs) : paths r g = paths r k := by
  induction r generalizing g k with
  | zero => exact e [] rfl
  | succ r ih =>
    rw [paths, paths]
    apply step_congr
    intro s
    apply ih
    intro xs he
    exact e (s::xs) (by simp [he])

omit [NeZero p] in
theorem paths_mul (r : Nat) (c : Int) (g : List (Step p) → Int) :
    paths r (fun xs => c * g xs) = c * paths r g := by
  induction r generalizing g with
  | zero => rfl
  | succ r ih => simp only [paths, ih, step_mul]

omit [NeZero p] in
theorem paths_add (r : Nat) (g k : List (Step p) → Int) :
    paths r (fun xs => g xs + k xs) = paths r g + paths r k := by
  induction r generalizing g k with
  | zero => rfl
  | succ r ih => simp only [paths, ih, step_add]

omit [NeZero p] in
@[simp] theorem paths_zero (r : Nat) :
    paths r (fun _ : List (Step p) => 0) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [paths, ih, stepSum]

def mark (Q : Int) (x : Fin p) : Int := if x = 0 then 1 else Q

def marked (Q : Int) : List (Step p) → Int
  | [] => 1
  | s :: xs => mark Q s.free * marked Q xs

def transfer (Q : Int) (L h : Fin p) (b : Bool) (g : Fin p → Int) (s : Step p) : Int :=
  if valid L h s then mark Q s.free * signAt b s.free * g s.next else 0

def Supported (L : Fin p) (g : Fin p → Int) : Prop :=
  ∀ h, h ≠ 0 → h ≠ L → g h = 0

-- w may equal L only on a step whose next state is L. The odd
-- modulus condition rules out a rise from 0 to L.
theorem valid_dead (hp : Modulus p) {L : Fin p} (hL : L ≠ 0)
    (s : Step p) (hn : allowed L s.next) :
    valid L 0 s ↔ s.next = 0 ∧ s.free = 0 ∧ s.w = 0 := by
  have := two_signs hp.odd hL
  unfold valid allowed
  unfold allowed at hn
  grind

theorem valid_drop (hp : Modulus p) {L : Fin p} (hL : L ≠ 0) (x w : Fin p) :
    valid L L ⟨0,x,w⟩ ↔ x = L ∧ w = 0 := by
  have := two_signs hp.odd hL
  simp only [valid, allowed]
  grind

theorem valid_stay (L x w : Fin p) :
    valid L L ⟨L,x,w⟩ ↔ x = 0 ∧ (w = 0 ∨ w = L) := by
  simp only [valid, allowed]
  grind

theorem transfer_dead (hp : Modulus p) {L : Fin p} (hL : L ≠ 0) (Q : Int)
    (b : Bool) {g : Fin p → Int} (hg : Supported L g) :
    stepSum (transfer Q L 0 b g) = g 0 := by
  have e (n x w : Fin p) : transfer Q L 0 b g ⟨n,x,w⟩ =
      if w = 0 then (if x = 0 then (if n = 0 then g 0 else 0) else 0) else 0 := by
    by_cases hn : allowed L n
    · simp only [transfer, valid_dead hp hL ⟨n,x,w⟩ hn, mark, signAt]
      grind
    · unfold allowed at hn
      have := hg n (by grind) (by grind)
      simp only [transfer]
      grind
  simp only [stepSum, e, sum_point]

theorem transfer_live (hp : Modulus p) {L : Fin p} (hL : L ≠ 0) (Q : Int)
    (b : Bool) {g : Fin p → Int} (hg : Supported L g) :
    stepSum (transfer Q L L b g) = Q * bitSign b * g 0 + 2 * g L := by
  unfold stepSum
  rw [sum_pair (Ne.symm hL)]
  · have d (x w : Fin p) : transfer Q L L b g ⟨0,x,w⟩ =
        if w = 0 then (if x = L then Q * bitSign b * g 0 else 0) else 0 := by
      simp only [transfer, valid_drop hp hL, mark, signAt]
      grind
    have s (x w : Fin p) : transfer Q L L b g ⟨L,x,w⟩ =
        (if w = 0 then (if x = 0 then g L else 0) else 0) +
        (if w = L then (if x = 0 then g L else 0) else 0) := by
      simp only [transfer, valid_stay, mark, signAt]
      grind
    simp only [d, s, sum_add, sum_point]
    omega
  · intro n hn hn'
    simp [transfer, hg n hn hn']

def weighted (Q : Int) (L h : Fin p) (r m : Nat) : Int :=
  paths r fun xs => marked Q xs * pathSign L h m xs

theorem path_supported (L : Fin p) (m : Nat) (xs : List (Step p)) :
    Supported L (fun h => pathSign L h m xs) := by
  intro h h₀ hL
  cases xs with
  | nil => simp [pathSign, h₀]
  | cons s xs =>
    have hn : ¬valid L h s := fun e => e.2.2.1.elim h₀ hL
    simp [pathSign, hn]

theorem weighted_supported (Q : Int) (L : Fin p) (r m : Nat) :
    Supported L (fun h => weighted Q L h r m) := by
  intro h h₀ hL
  simp [weighted, path_supported L m _ h h₀ hL]

theorem weighted_step (Q : Int) (L h : Fin p) (r m : Nat) :
    weighted Q L h (r+1) m =
      stepSum (transfer Q L h (m%2 == 1) (fun n => weighted Q L n r (m/2))) := by
  rw [weighted, paths]
  apply step_congr
  intro s
  by_cases hv : valid L h s
  · simp only [marked, pathSign, transfer, ite_eq_left hv, weighted]
    rw [← paths_mul]
    apply paths_congr
    intros
    grind
  · simp [marked, pathSign, transfer, hv]

theorem weighted_dead (hp : Modulus p) {L : Fin p} (hL : L ≠ 0)
    (Q : Int) (r m : Nat) : weighted Q L 0 r m = 1 := by
  induction r generalizing m with
  | zero => simp [weighted, paths, marked, pathSign]
  | succ r ih =>
    rw [weighted_step, transfer_dead hp hL _ _ (weighted_supported Q L r (m/2))]
    exact ih _

def balance (r m : Nat) : Int := 2 * (m : Int) - (2^r - 1)

theorem balance_step (r m : Nat) :
    balance (r+1) m = bitSign (m%2 == 1) + 2 * balance r (m/2) := by
  simp only [balance, bitSign, beq_iff_eq, Int.pow_succ]
  split <;> omega

-- This is a sum over the original unrestricted coordinate lists,
-- including the weight of every marked summand.
theorem signed_paths (hp : Modulus p) {L : Fin p} (hL : L ≠ 0)
    (Q : Int) (r m : Nat) (hm : m < 2^r) :
    weighted Q L L r m = Q * balance r m := by
  induction r generalizing m with
  | zero =>
    have : m = 0 := by omega
    simp [weighted, paths, marked, pathSign, hL, balance, this]
  | succ r ih =>
    rw [Nat.pow_succ] at hm
    rw [weighted_step, transfer_live hp hL _ _ (weighted_supported Q L r (m/2)),
      weighted_dead hp hL, ih (m/2) (by omega), balance_step]
    grind

/-! ### A separate count at a specified drop position -/

def feasible (L : Fin p) : Fin p → List (Step p) → Prop
  | h, [] => h = 0
  | h, s :: xs => valid L h s ∧ feasible L s.next xs

def still : List (Step p) → Bool
  | [] => true
  | s :: xs => decide (s.next = 0 ∧ s.free = 0 ∧ s.w = 0) && still xs

def dropAt (L : Fin p) : Nat → List (Step p) → Bool
  | _, [] => false
  | 0, s :: xs => decide (s.next = 0 ∧ s.free = L ∧ s.w = 0) && still xs
  | j+1, s :: xs =>
    decide (s.next = L ∧ s.free = 0 ∧ allowed L s.w) && dropAt L j xs

theorem feasible_start {L h : Fin p} {xs : List (Step p)} (e : feasible L h xs) :
    allowed L h := by
  cases xs with
  | nil => exact Or.inl e
  | cons s xs => exact e.1.2.2.1

theorem dead_iff (hp : Modulus p) {L : Fin p} (hL : L ≠ 0) (xs : List (Step p)) :
    feasible L 0 xs ↔ still xs = true := by
  induction xs with
  | nil => simp [feasible, still]
  | cons s xs ih =>
    simp only [feasible, still, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hv, ht⟩
      have e := (valid_dead hp hL s (feasible_start ht)).mp hv
      rw [e.1] at ht
      exact ⟨e, ih.mp ht⟩
    · rintro ⟨he, ht⟩
      refine ⟨(valid_dead hp hL s (.inl he.1)).mpr he, ?_⟩
      rw [he.1]
      exact ih.mpr ht

theorem live_iff (hp : Modulus p) {L : Fin p} (hL : L ≠ 0) (xs : List (Step p)) :
    feasible L L xs ↔ ∃ j, dropAt L j xs = true := by
  induction xs with
  | nil => simp [feasible, hL, dropAt]
  | cons s xs ih =>
    obtain ⟨n,x,w⟩ := s
    rw [feasible]
    constructor
    · rintro ⟨hv,ht⟩
      rcases (show allowed L n from feasible_start ht) with hn|hn <;> subst n
      · rw [valid_drop hp hL] at hv
        exact ⟨0, by simp [dropAt, hv.1, hv.2, (dead_iff hp hL xs).mp ht]⟩
      · rw [valid_stay] at hv
        obtain ⟨j,hj⟩ := ih.mp ht
        exact ⟨j+1, by simp [dropAt, hv.1, show allowed L w from hv.2, hj]⟩
    · rintro ⟨j,hj⟩
      cases j with
      | zero =>
        simp only [dropAt, Bool.and_eq_true, decide_eq_true_eq] at hj
        rw [hj.1.1, valid_drop hp hL, dead_iff hp hL]
        exact ⟨hj.1.2, hj.2⟩
      | succ j =>
        simp only [dropAt, Bool.and_eq_true, decide_eq_true_eq] at hj
        rw [hj.1.1, valid_stay]
        exact ⟨hj.1.2, ih.mpr ⟨j,hj.2⟩⟩

theorem drop_unique {L : Fin p} (hL : L ≠ 0) {xs : List (Step p)} {i j : Nat}
    (a : dropAt L i xs = true) (b : dropAt L j xs = true) : i = j := by
  induction xs generalizing i j with
  | nil => simp [dropAt] at a
  | cons s xs ih =>
    cases i <;> cases j <;> simp only [dropAt, Bool.and_eq_true, decide_eq_true_eq] at a b
    · rfl
    · exact (hL (b.1.1.symm.trans a.1.1)).elim
    · exact (hL (a.1.1.symm.trans b.1.1)).elim
    · exact congrArg Nat.succ (ih a.2 b.2)

def marks : List (Step p) → Nat
  | [] => 0
  | s :: xs => (if s.free = 0 then 0 else 1) + marks xs

theorem still_data {L : Fin p} (hp : Modulus p) (hL : L ≠ 0)
    {xs : List (Step p)} (hs : still xs = true) (m : Nat) :
    marks xs = 0 ∧ pathSign L 0 m xs = 1 := by
  induction xs generalizing m with
  | nil => simp [marks, pathSign]
  | cons s xs ih =>
    have hv := ((dead_iff hp hL _).mpr hs).1
    simp only [still, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨hm,he⟩ := ih hs.2 (m/2)
    simp [marks, pathSign, hv, hs.1.1, hs.1.2.1, hm, he, signAt]

theorem drop_data {L : Fin p} (hp : Modulus p) (hL : L ≠ 0)
    {xs : List (Step p)} {j : Nat} (hj : dropAt L j xs = true) (m : Nat) :
    j < xs.length ∧ marks xs = 1 ∧ pathSign L L m xs = bitSign (m / 2^j % 2 == 1) := by
  induction xs generalizing j m with
  | nil => simp [dropAt] at hj
  | cons s xs ih =>
    have hv := ((live_iff hp hL _).mpr ⟨j,hj⟩).1
    cases j with
    | zero =>
      simp only [dropAt, Bool.and_eq_true, decide_eq_true_eq] at hj
      obtain ⟨hm,he⟩ := still_data hp hL hj.2 (m/2)
      simp [marks, pathSign, hv, hj.1.1, hj.1.2.1, hm, he, signAt, hL]
    | succ j =>
      simp only [dropAt, Bool.and_eq_true, decide_eq_true_eq] at hj
      obtain ⟨hl,hm,he⟩ := ih hj.2 (m/2)
      simp [marks, pathSign, hv, hj.1.1, hj.1.2.1, hm, he, signAt, hl,
        Nat.div_div_eq_div_mul, Nat.pow_succ']

theorem marked_power (Q : Int) (xs : List (Step p)) : marked Q xs = Q ^ marks xs := by
  induction xs with
  | nil => simp [marked, marks]
  | cons s xs ih =>
    rw [marks, marked, Int.pow_add, ih]
    simp only [mark]
    split <;> grind

omit [NeZero p] in
theorem step_point (n x w : Fin p) (v : Int) :
    stepSum (fun s => if s.w = w then
      (if s.free = x then (if s.next = n then v else 0) else 0) else 0) = v := by
  unfold stepSum
  refine Eq.trans ?_ (sum_point n v)
  apply sum_congr
  intro a
  refine Eq.trans ?_ (sum_point x _)
  apply sum_congr
  intro b
  exact sum_point w (if b = x then (if a = n then v else 0) else 0)

theorem still_count (r : Nat) :
    paths r (fun xs : List (Step p) => if still xs then 1 else 0) = 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [paths]
    have e (s : Step p) :
        paths r (fun xs => if still (s :: xs) then 1 else 0) =
        if s.w = 0 then (if s.free = 0 then (if s.next = 0 then 1 else 0) else 0) else 0 := by
      by_cases h : s.next = 0 ∧ s.free = 0 ∧ s.w = 0
      · simp [still, h.1, h.2.1, h.2.2, ih]
      · simp only [still, Bool.and_eq_true, decide_eq_true_eq, h, false_and, ite_false, paths_zero]
        grind
    rw [step_congr e]
    exact step_point 0 0 0 1

theorem drop_count {L : Fin p} (hL : L ≠ 0) (r j : Nat) (hj : j < r) :
    paths r (fun xs => if dropAt L j xs then 1 else 0) = 2^j := by
  induction r generalizing j with
  | zero => omega
  | succ r ih =>
    rw [paths]
    cases j with
    | zero =>
      have e (s : Step p) :
          paths r (fun xs => if dropAt L 0 (s :: xs) then 1 else 0) =
          if s.w = 0 then (if s.free = L then (if s.next = 0 then 1 else 0) else 0) else 0 := by
        by_cases h : s.next = 0 ∧ s.free = L ∧ s.w = 0
        · simp [dropAt, h.1, h.2.1, h.2.2, still_count]
        · simp only [dropAt, Bool.and_eq_true, decide_eq_true_eq, h, false_and, ite_false, paths_zero]
          grind
      rw [step_congr e]
      rw [Int.pow_zero]
      exact step_point 0 L 0 1
    | succ j =>
      specialize ih j (by omega)
      have e (s : Step p) :
          paths r (fun xs => if dropAt L (j+1) (s :: xs) then 1 else 0) =
          let c := if s.free = 0 then (if s.next = L then (2:Int)^j else 0) else 0
          (if s.w = 0 then c else 0) + (if s.w = L then c else 0) := by
        by_cases h : s.next = L ∧ s.free = 0 ∧ allowed L s.w
        · simp only [dropAt, Bool.and_eq_true, decide_eq_true_eq, h, true_and, ih]
          unfold allowed at h
          grind
        · simp only [dropAt, Bool.and_eq_true, decide_eq_true_eq, h, false_and, ite_false, paths_zero]
          unfold allowed at h
          grind
      rw [step_congr e]
      rw [step_add, step_point L 0 0, step_point L 0 L, Int.pow_succ]
      omega

/-! ## The full sums in §4. The projection factors 1/2 are still omitted. -/

def volume (p r : Nat) (g : Fin p → Fin p → List (Step p) → Int) : Int :=
  sigma fun L => sigma fun h => paths r (g L h)

theorem volume_congr (p r : Nat) {g k : Fin p → Fin p → List (Step p) → Int}
    (e : ∀ L h xs, xs.length = r → g L h xs = k L h xs) : volume p r g = volume p r k := by
  apply sum_congr
  intro L
  apply sum_congr
  intro h
  exact paths_congr r (e L h)

theorem volume_add (p r : Nat) (g k : Fin p → Fin p → List (Step p) → Int) :
    volume p r (fun L h xs => g L h xs + k L h xs) = volume p r g + volume p r k := by
  simp only [volume, paths_add, sum_add]

theorem volume_mul (p r : Nat) (c : Int) (g : Fin p → Fin p → List (Step p) → Int) :
    volume p r (fun L h xs => c * g L h xs) = c * volume p r g := by
  simp only [volume, paths_mul, sum_mul]

theorem sum_nonzero (g : Fin p → Int) (g₀ : g 0 = 0) (k : Int)
    (e : ∀ L, L ≠ 0 → g L = k) : sigma g = ((p : Int) - 1) * k := by
  have pt (L : Fin p) : g L = k - (if L = 0 then k else 0) := by
    by_cases h : L = 0
    · simp [h, g₀]
    · simp [h, e L h]
  rw [sum_congr pt, sum_sub, sum_const, sum_point]
  grind

def term (P : Link p → Link p) (t : Weights) (r m : Nat)
    (L h : Fin p) (xs : List (Step p)) : Int :=
  walk (P (firstLink t L h)) ((links t L r h m xs).map P) L L

def score (p : Nat) [NeZero p] (t : Weights) (Q : Int) (r m : Nat) : Int :=
  volume p r fun L h xs => marked Q xs * term id t r m L h xs

def evenSum (p : Nat) [NeZero p] (t : Weights) (Q : Int) (r m : Nat) : Int :=
  volume p r fun L h xs => marked Q xs * term even t r m L h xs

def oddSum (p : Nat) [NeZero p] (t : Weights) (Q : Int) (r m : Nat) : Int :=
  volume p r fun L h xs => marked Q xs * term odd t r m L h xs

theorem even_independent (t : Weights) (Q : Int) (r m n : Nat) :
    evenSum p t Q r m = evenSum p t Q r n := by
  apply volume_congr
  intro L h xs _
  unfold term
  rw [links_even t L h r m n]

theorem score_split (hp : Modulus p) (t : Weights) (Q : Int) (r m : Nat) :
    2^T r * score p t Q r m = evenSum p t Q r m + oddSum p t Q r m := by
  unfold score evenSum oddSum
  rw [← volume_mul, ← volume_add]
  apply volume_congr
  intro L h xs hx
  have e := product_split (firstLink t L h) (links_regular hp t L h r m xs).symm L L
  have el : (links t L r h m xs).length + 1 = T r := by
    rw [links_length, hx, T]; omega
  rw [el] at e
  simp only [term, List.map_id, id_eq]
  rw [Int.mul_left_comm, e, Int.mul_add]

def factor (t : Weights) (p r : Nat) : Int :=
  2^(T r - 1) * delta t ^ T r * J t p ^ (7*r)

theorem odd_term (hp : Modulus p) (t : Weights) (r m : Nat) {L : Fin p} (hL : L ≠ 0)
    (h : Fin p) (xs : List (Step p)) (hx : xs.length = r) :
    term odd t r m L h xs =
      if h = L then factor t p r * pathSign L h m xs else 0 := by
  have len : 7*r+1+r%2 = T r - 1 := by unfold T; omega
  have e : T r = (7*r+1+r%2) + 1 := by unfold T; omega
  unfold term firstLink
  rw [odd_product hp.odd hL (K_regular hp.odd t _) (links_regular hp _ _ _ _ _ _),
      links_length, equation_odd hp hL, links_diag hp hL, hx]
  unfold factor
  simp only [diff_zero]
  rw [← len, show delta t ^ T r = delta t ^ (7*r+1+r%2) * delta t by rw [e, Int.pow_succ]]
  split <;> grind

theorem odd_at_origin (t : Weights) (r m : Nat) (h : Fin p) (xs : List (Step p)) :
    term odd t r m 0 h xs = 0 :=
  walk_odd_zero (K_sym t _) _ _

theorem odd_inner (hp : Modulus p) (t : Weights) (Q : Int) (r m : Nat)
    (hm : m < 2^r) {L : Fin p} (hL : L ≠ 0) :
    (sigma fun h => paths r fun xs => marked Q xs * term odd t r m L h xs) =
      factor t p r * (Q * balance r m) := by
  rw [sum_single L]
  · rw [← signed_paths hp hL Q r m hm, weighted, ← paths_mul]
    apply paths_congr
    intro xs hx
    rw [odd_term hp t r m hL L xs hx, ite_eq_left rfl, Int.mul_left_comm]
  · intro h hn
    refine Eq.trans ?_ (paths_zero (p := p) r)
    apply paths_congr
    intro xs hx
    rw [odd_term hp t r m hL h xs hx, ite_eq_right hn, Int.mul_zero]

theorem identity11_marked (hp : Modulus p) (t : Weights) (Q : Int) (r m : Nat)
    (hm : m < 2^r) :
    oddSum p t Q r m = ((p : Int)-1) * factor t p r * Q * balance r m := by
  unfold oddSum volume
  rw [sum_nonzero _ _ _ (fun _ h => odd_inner hp t Q r m hm h)]
  · grind
  · simp [odd_at_origin]

theorem identity11 (hp : Modulus p) (t : Weights) (r m : Nat) (hm : m < 2^r) :
    oddSum p t 1 r m =
      ((p : Int)-1) * 2^(T r-1) * delta t ^ T r * J t p ^ (7*r) *
        (2 * (m : Int) - (2^r - 1)) := by
  rw [identity11_marked hp t 1 r m hm]
  unfold factor balance
  grind

/-! ## The affine slope of the integer-weight model -/

def slope (p : Nat) (t : Weights) (Q : Int) (r : Nat) : Int :=
  ((p : Int)-1) * delta t ^ T r * J t p ^ (7*r) * Q

omit [NeZero p] in
theorem slope_pos (hp : Modulus p) {Q : Int} (hq : 1 < Q) (r : Nat) :
    0 < slope p (table p Q) Q r := by
  have h := delta_negative hp.size hq
  have d : 0 < delta (table p Q) ^ T r := by
    rw [T_even, Int.pow_mul]
    apply Int.pow_pos
    have e := Int.mul_pos (Int.neg_pos_of_neg h) (Int.neg_pos_of_neg h)
    grind
  have a := hp.size
  exact Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) d)
    (Int.pow_pos (J_pos (table_positive hp.size hq) p))) (by omega)

theorem progression (hp : Modulus p) (t : Weights) (Q : Int) (r m : Nat) (hm : m < 2^r) :
    score p t Q r m = score p t Q r 0 + slope p t Q r * m := by
  have h2 : (0:Int) < 2 ^ T r := Int.pow_pos (by decide)
  apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt h2)
  rw [Int.mul_add, score_split hp, score_split hp, even_independent t Q r m 0,
      identity11_marked hp t Q r m hm, identity11_marked hp t Q r 0 (Nat.pow_pos (by decide))]
  have e : (2:Int) ^ T r = 2^(T r-1) * 2 := by
    rw [← Int.pow_succ, show (T r - 1).succ = T r by have := T_pos r; omega]
  rw [e]
  unfold balance factor slope
  grind

theorem sum_pos (g : Fin p → Int) (hg : ∀ x, 0 < g x) : 0 < sigma g := by
  have aux (xs : List (Fin p)) : (xs.length : Int) ≤ total xs g := by
    induction xs with
    | nil => simp [total]
    | cons x xs ih =>
      simp only [total, List.length_cons, List.map_cons, List.sum_cons] at *
      specialize hg x
      omega
  have h := aux (List.finRange p)
  rw [List.length_finRange] at h
  have : p ≠ 0 := NeZero.ne p
  unfold sigma
  omega

def PosLink (l : Link p) : Prop := ∀ a y, 0 < l a y

theorem walk_pos {l : Link p} {ls : List (Link p)} (hl : PosLink l)
    (hs : ∀ j ∈ ls, PosLink j) : PosLink (walk l ls) := by
  induction ls generalizing l with
  | nil => exact hl
  | cons j ls ih =>
    intro a y
    have ht := ih (hs j (by simp)) (fun k hk => hs k (by simp [hk]))
    exact sum_pos _ (fun x => Int.mul_pos (hl a x) (ht x y))

theorem block_pos (ht : Positive t) (L h : Fin p) (s : Step p) (b : Bool) :
    ∀ l ∈ block t L h s b, PosLink l := by
  have hm (x : Fin p) : PosLink (memberLink t L x) :=
    fun a y => Int.mul_pos (K_pos ht _ a y) (K_pos ht _ a y)
  have hd (u v : Fin p) : PosLink (digit t L u v) :=
    fun a y => Int.mul_pos (Int.mul_pos (K_pos ht _ a y) (K_pos ht _ a (-y))) (K_pos ht _ a y)
  intro l hl
  simp only [block, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with e|e|e|e|e|e|e <;> rw [e]
  · exact K_pos ht _
  · exact hm _
  · unfold digitAt
    split <;> exact hd _ _
  all_goals exact hm _

theorem links_pos (ht : Positive t) (L h : Fin p) (r m : Nat) (xs : List (Step p)) :
    ∀ l ∈ links t L r h m xs, PosLink l := by
  induction xs generalizing h m with
  | nil =>
    intro l hl
    simp only [links, finish] at hl
    split at hl
    · simp only [List.mem_singleton] at hl
      rw [hl]; exact K_pos ht _
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with e|e <;> rw [e] <;> exact K_pos ht _
  | cons s xs ih =>
    intro l hl
    rw [links, List.mem_append] at hl
    exact hl.elim (block_pos ht _ _ _ _ l) (ih _ _ l)

theorem paths_pos (r : Nat) (g : List (Step p) → Int) (hg : ∀ xs, 0 < g xs) :
    0 < paths r g := by
  induction r generalizing g with
  | zero => exact hg []
  | succ r ih =>
    rw [paths, stepSum]
    exact sum_pos _ fun _ => sum_pos _ fun _ => sum_pos _ fun _ => ih _ fun _ => hg _

theorem score_pos (ht : Positive t) {Q : Int} (hq : 0 < Q) (r m : Nat) :
    0 < score p t Q r m := by
  unfold score volume
  apply sum_pos
  intro L
  apply sum_pos
  intro h
  apply paths_pos
  intro xs
  simp only [marked_power]
  apply Int.mul_pos (Int.pow_pos hq)
  simp only [term, List.map_id, id_eq]
  exact walk_pos (K_pos ht _) (links_pos ht L h r m xs) L L

/-! ## Sign conventions and normalization checks -/

theorem parity_laws {l : Link p} (hl : Sym l) (a y : Fin p) :
    even l a (-y) = even l a y ∧ even l (-a) y = even l a y ∧
    odd l a (-y) = -odd l a y ∧ odd l (-a) y = -odd l a y := by
  simp only [even, odd, opposite, hl a y, left_flip hl a y]
  omega

-- The diagonal computation determines every entry of the odd projection.
theorem odd_orientation (hp : Modulus p) {l : Link p} (hl : Regular l) (a y : Fin p) :
    odd l a y = odd l a a * orientation a y := by
  by_cases h : a = 0
  · subst a
    have he := (parity_laws hl.1 0 y).2.2.2
    rw [neg_origin] at he
    have eo : odd l 0 0 = 0 := by simp [odd]
    rw [eo, Int.zero_mul]
    omega
  have hd := two_signs hp.odd h
  by_cases h₁ : y = a
  · subst y
    simp [orientation, hd]
  by_cases h₂ : y = -a
  · subst y
    rw [(parity_laws hl.1 a a).2.2.1]
    simp [orientation, hd]
  rw [odd, hl.2 a y h₁ h₂, Int.sub_self]
  have h₃ : a ≠ -y := by grind
  simp [orientation, Ne.symm h₁, h₃]

def signed (b : Bool) (L : Fin p) : Fin p := if b then L else -L

theorem signed_odd {l : Link p} (hl : Sym l) (L : Fin p) (b c : Bool) :
    odd l (signed b L) (signed c L) = bitSign b * bitSign c * odd l L L := by
  have e := (parity_laws hl L L).2.2
  have e' := (parity_laws hl L (-L)).2.2
  cases b <;> cases c <;> simp only [signed, bitSign, Bool.false_eq_true, ite_true, ite_false] <;>
    grind

theorem J_uniform (hp : Modulus p) {L : Fin p} (hL : L ≠ 0) (b c d : Bool) :
    K t (signed d L) (signed b L) (signed c L) = J t p := by
  have hx : K t (signed d L) = K t L := by
    unfold signed
    split
    · rfl
    · exact K_neg _ _
  rw [hx]
  cases b <;> cases c <;>
    simp only [signed, Bool.false_eq_true, ite_true, ite_false, K_sym t L L L,
      left_flip (K_sym t L) L L, K_diagonal hp hL, K_scaled hp hL]

theorem signed_block (hp : Modulus p) {L : Fin p} (hL : L ≠ 0) (b c bit : Bool)
    {x : Fin p} (hx : allowed L x) :
    let a := signed b L
    let y := signed c L
    let e := bitSign b * bitSign c
    odd (K t 0) a y = e * delta t ∧
    odd (memberLink t L x) a y = e * (delta t * J t p) ∧
    odd (digitAt t L x bit) a y = e * (delta t * J t p ^ 2 * signAt bit x) := by
  dsimp only
  rw [signed_odd (K_sym t 0), signed_odd (member_regular hp.odd t L x).1,
    signed_odd (digitAt_regular hp.odd t L x bit).1, equation_odd hp hL,
    member_odd hp hL, digit_odd hp hL hx, ite_eq_left rfl, ite_eq_left hx]
  exact ⟨rfl,rfl,rfl⟩

-- Exchange of the digit coordinates preserves any external weight
-- invariant under each exchange. In the free parameterization the
-- same arbitrary weight on L,h,xs can be used for both integers.
theorem weighted_even (t : Weights) (r m n : Nat)
    (w : Fin p → Fin p → List (Step p) → Int) :
    volume p r (fun L h xs => w L h xs * term even t r m L h xs) =
      volume p r (fun L h xs => w L h xs * term even t r n L h xs) := by
  apply volume_congr
  intro L h xs _
  unfold term
  rw [links_even t L h r m n]

-- A common multiplier R on each of b,c,d contributes R^6 to each K.
def scale (R : Int) (t : Weights) : Weights := ⟨R*t.b,R*t.c,R*t.d⟩

theorem scale_W (R : Int) (t : Weights) (u v : Fin p) :
    W (scale R t) u v = R * W t u v := by
  unfold W
  split <;> split <;> rfl

theorem scale_K (R : Int) (t : Weights) (x a y : Fin p) :
    K (scale R t) x a y = R^6 * K t x a y := by
  simp only [K, row, scale_W]
  grind

theorem scale_delta (R : Int) (t : Weights) :
    delta (scale R t) = R^6 * delta t := by
  simp only [delta, scale]
  grind

theorem scale_J (p : Nat) (R : Int) (t : Weights) :
    J (scale R t) p = R^6 * J t p := by
  simp only [J, scale]
  split <;> grind

theorem scale_slope (p r : Nat) (Q : Int) (t : Weights) :
    slope p (scale (Q^3) t) Q r = Q^(18*U r + 1) * slope p t 1 r := by
  have pow (x y : Int) (n : Nat) : (x*y)^n = x^n * y^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Int.pow_succ, ih, Int.pow_succ, Int.pow_succ]
      grind
  have e : 18 * U r = 3*6*T r + 3*6*(7*r) := by unfold T U; omega
  unfold slope
  rw [scale_delta, scale_J, pow _ (delta t), pow _ (J t p),
    ← Int.pow_mul (a := Q) (n := 3) (m := 6), ← Int.pow_mul (a := Q) (n := 3*6) (m := T r),
    ← Int.pow_mul (a := Q) (n := 3*6) (m := 7*r), Int.pow_succ Q (18*U r), e,
    Int.pow_add Q (3*6*T r) (3*6*(7*r))]
  clear pow e
  grind

/-! ## Reading the private coordinates literally

A pair (u,v) calls for one new coordinate w and the tests w,w-u,w-v.
The innermost sum uses a single power of q, with exponent f times the
number of nonzero tests including the marks. It does not call W or K.
-/

abbrev TestPair (p : Nat) := Fin p × Fin p

def nz (x : Fin p) : Nat := if x = 0 then 0 else 1

def privateSum (q : Int) (f : Nat) : List (TestPair p) → Nat → Int
  | [], n => q^(f*n)
  | (u,v) :: ps, n => sigma fun w =>
    privateSum q f ps (n + (nz w + nz (w-u) + nz (w-v)))

def evalPairs (t : Weights) : List (TestPair p) → Int
  | [] => 1
  | (u,v) :: ps => W t u v * evalPairs t ps

theorem eval_append (t : Weights) (xs ys : List (TestPair p)) :
    evalPairs t (xs ++ ys) = evalPairs t xs * evalPairs t ys := by
  induction xs with
  | nil => simp [evalPairs]
  | cons x xs ih =>
    obtain ⟨u,v⟩ := x
    rw [List.cons_append, evalPairs, evalPairs, ih, Int.mul_assoc]

theorem nz_weight (Q : Int) (x : Fin p) : Q ^ nz x = test Q x := by
  unfold nz test
  split <;> grind

theorem private_eval (q : Int) (f : Nat) (ps : List (TestPair p)) (n : Nat) :
    privateSum q f ps n = (q^f)^n * evalPairs (table p (q^f)) ps := by
  induction ps generalizing n with
  | nil => simp only [privateSum, evalPairs, Int.mul_one, Int.pow_mul]
  | cons uv ps ih =>
    obtain ⟨u,v⟩ := uv
    rw [privateSum, evalPairs, ← triple_eq, triple]
    rw [Int.mul_comm (sigma _), ← Int.mul_assoc, ← sum_mul]
    apply sum_congr
    intro w
    rw [ih, Int.pow_add, Int.pow_add, Int.pow_add, nz_weight, nz_weight, nz_weight]
    grind

inductive Instruction (p : Nat) where
  | eqn (x : Fin p)
  | member (L x : Fin p)
  | readBit (L u v : Fin p)

open Instruction

def six (x a y : Fin p) : List (TestPair p) :=
  [(x,-(a-y)), (a,-y), (x+a,-y), (x,a-y), (a,-y), (x-a,y)]

def emit : Instruction p → Fin p → Fin p → List (TestPair p)
  | eqn x, a, y => six x a y
  | member L x, a, y => six x a y ++ six (x-L) a y
  | readBit L u v, a, y =>
    six (u+v) a y ++ six (u+(v+v)-L) a (-y) ++ six (u+u+v-L) a y

def interpret (t : Weights) : Instruction p → Link p
  | eqn x => K t x
  | member L x => memberLink t L x
  | readBit L u v => digit t L u v

theorem eval_six (t : Weights) (x a y : Fin p) :
    evalPairs t (six x a y) = K t x a y := by
  rw [formula7]
  simp only [six, evalPairs, Int.mul_one, Int.mul_assoc]

theorem eval_emit (t : Weights) (i : Instruction p) (a y : Fin p) :
    evalPairs t (emit i a y) = interpret t i a y := by
  cases i <;> simp only [emit, eval_append, eval_six, interpret, memberLink, digit]

-- First sum over the intermediate endpoints. Keep the entire list of
-- private tests until the endpoints have all been fixed.
def expanded (q : Int) (f : Nat) (i : Instruction p) :
    List (Instruction p) → Fin p → Fin p → List (TestPair p) → Nat → Int
  | [], a, y, ps, n => privateSum q f (ps ++ emit i a y) n
  | j :: js, a, y, ps, n =>
    sigma fun x => expanded q f j js x y (ps ++ emit i a x) n

theorem expanded_eval (q : Int) (f : Nat) (i : Instruction p)
    (js : List (Instruction p)) (a y : Fin p) (ps : List (TestPair p)) (n : Nat) :
    let t := table p (q^f)
    expanded q f i js a y ps n =
      (q^f)^n * evalPairs t ps * walk (interpret t i) (js.map (interpret t)) a y := by
  dsimp only
  induction js generalizing i a ps with
  | nil =>
    rw [expanded, private_eval, eval_append, eval_emit, List.map_nil, walk, Int.mul_assoc]
  | cons j js ih =>
    rw [expanded, List.map_cons, walk, conv, ← sum_mul]
    apply sum_congr
    intro x
    rw [ih, eval_append, eval_emit]
    simp only [Int.mul_assoc]

def codeBlock (L h : Fin p) (s : Step p) (b : Bool) : List (Instruction p) :=
  [eqn (s.free - h + s.next), member L s.free,
   if b then readBit L 0 s.free else readBit L s.free 0,
   member L h, member L (h-s.next), member L s.w, member L (s.next-s.w)]

def program (L : Fin p) (r : Nat) : Fin p → Nat → List (Step p) → List (Instruction p)
  | h, _, [] => if r%2 = 0 then [eqn h] else [eqn h, eqn 0]
  | h, m, s :: xs =>
    codeBlock L h s (m%2 == 1) ++ program L r s.next (m/2) xs

theorem codeBlock_eval (t : Weights) (L h : Fin p) (s : Step p) (b : Bool) :
    (codeBlock L h s b).map (interpret t) = block t L h s b := by
  cases b <;> simp only [codeBlock, List.map_cons, List.map_nil, interpret, block, digitAt,
    Bool.false_eq_true, ite_false, ite_true]

theorem program_eval (t : Weights) (L h : Fin p) (r m : Nat) (xs : List (Step p)) :
    (program L r h m xs).map (interpret t) = links t L r h m xs := by
  induction xs generalizing h m with
  | nil =>
    rw [program, links, finish]
    split <;> rfl
  | cons s xs ih =>
    rw [program, List.map_append, codeBlock_eval, ih, links]

def coordinateSum (p : Nat) [NeZero p] (q : Int) (f r m : Nat) : Int :=
  volume p r fun L h xs =>
    expanded q f (eqn (h-L)) (program L r h m xs) L L [] (marks xs)

theorem coordinate_eval (q : Int) (f r m : Nat) :
    coordinateSum p q f r m = score p (table p (q^f)) (q^f) r m := by
  apply volume_congr
  intro L h xs _
  simp only [expanded_eval, program_eval, interpret, evalPairs, Int.mul_one, term, firstLink,
    List.map_id, id_eq, marked_power]

/-! ## Specialization to the parameters of the manuscript -/

-- Explicit odd-prime hypotheses suffice for all three Modulus fields.
omit [NeZero p] in
theorem modulus_of_prime (hp : 2 < p) (prime : ∀ d : Nat, d ∣ p → d = 1 ∨ d = p) :
    Modulus p := by
  refine ⟨hp, ?_, ?_⟩
  · by_cases h : p%2 = 0
    · have := prime 2 (Nat.dvd_of_mod_eq_zero h)
      omega
    · omega
  · by_cases h : p%3 = 0
    · have := prime 3 (Nat.dvd_of_mod_eq_zero h)
      omega
    · exact Or.inr h

theorem pow_gt_one {q : Nat} (hq : 1 < q) {f : Nat} (hf : 0 < f) :
    (1:Int) < (q : Int)^f := by
  rw [← Int.natCast_pow]
  have h := Nat.pow_le_pow_right (show 0 < q by omega) hf
  rw [Nat.pow_one] at h
  omega

-- An integral progression for the full coordinate sum, with a formula
-- for the positive common difference, for every m in the given range.
theorem finite_table {q f : Nat} (hp : 2 < p) (prime : ∀ d : Nat, d ∣ p → d = 1 ∨ d = p)
    (hq : 1 < q) (hf : 0 < f) (N : Nat) :
    ∃ B C : Nat, 0 < B ∧ 0 < C ∧
      (C : Int) = slope p (table p ((q:Int)^f)) ((q:Int)^f) (bits N) ∧
      ∀ m : Nat, m < N → coordinateSum p q f (bits N) m = (B : Int) + C * (m : Int) := by
  have hmod := modulus_of_prime hp prime
  let Q := (q:Int)^f
  let t := table p Q
  let B := score p t Q (bits N) 0
  let C := slope p t Q (bits N)
  have hQ : 1 < Q := pow_gt_one hq hf
  have hB : 0 < B := score_pos (table_positive hp hQ) (by omega) _ _
  have hC : 0 < C := slope_pos hmod hQ _
  have eB : (B.toNat : Int) = B := by omega
  have eC : (C.toNat : Int) = C := by omega
  refine ⟨B.toNat,C.toNat,by omega,by omega,eC,?_⟩
  intro m hm
  rw [eB, eC, coordinate_eval]
  exact progression hmod t Q _ _ (Nat.lt_of_lt_of_le hm (fits_bits N))

def copies : Instruction p → Nat
  | eqn _ => 1
  | member _ _ => 2
  | readBit _ _ _ => 3

omit [NeZero p] in
theorem emit_size (i : Instruction p) (a y : Fin p) : (emit i a y).length = 6 * copies i := by
  cases i <;> rfl

theorem codeBlock_copies (L h : Fin p) (s : Step p) (b : Bool) :
    ((codeBlock L h s b).map copies).sum = 14 := by
  cases b <;> rfl

theorem program_copies (L h : Fin p) (r m : Nat) (xs : List (Step p)) :
    ((program L r h m xs).map copies).sum = 14 * xs.length + 1 + r%2 := by
  induction xs generalizing h m with
  | nil =>
    rw [program]
    split <;> simp only [List.map_cons, List.map_nil, copies, List.sum_cons,
      List.sum_nil, List.length_nil] <;> omega
  | cons s xs ih =>
    rw [program, List.map_append, List.sum_append, codeBlock_copies, ih, List.length_cons]
    omega

theorem program_counts (L h : Fin p) (r m : Nat) (xs : List (Step p)) (hx : xs.length = r) :
    let js := eqn (h-L) :: program L r h m xs
    js.length = T r ∧ (js.map copies).sum = U r := by
  have e := links_length (table p 1) L h r m xs
  rw [← program_eval, List.length_map, hx] at e
  dsimp only
  rw [List.length_cons, List.map_cons, List.sum_cons, program_copies, hx, copies]
  unfold T U
  omega

def dimA (r : Nat) : Nat := 4*r + 1 + T r + 6*U r
def dimV (f r : Nat) : Nat := f*(18*U r + 2*r) + 1

theorem dimension_budget {r f : Nat} (hr : 0 < r) (hf : 0 < f) :
    f * dimA r + dimV f r ≤ f * (426 * r) := by
  have h : dimA r + (18*U r + 2*r) + 1 ≤ 426 * r := by
    unfold dimA T U
    omega
  have e := Nat.mul_le_mul_left f h
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at e
  unfold dimV
  omega

-- A power inequality in place of logarithms, conditional on the
-- dimension formulas and p ≤ q^f from the construction.
theorem order_estimate {p q f N : Nat} (hN : 2 ≤ N) (hf : 0 < f) (hq : 0 < q)
    (hp : p ≤ q^f) :
    p ^ dimA (bits N) * q ^ dimV f (bits N) ≤ q ^ (f * (426 * bits N)) := by
  have hr : 0 < bits N := by unfold bits; split <;> omega
  have h := Nat.mul_le_mul_right (q ^ dimV f (bits N)) (Nat.pow_le_pow_left hp (dimA (bits N)))
  rw [← Nat.pow_mul, ← Nat.pow_add] at h
  exact Nat.le_trans h (Nat.pow_le_pow_right hq (dimension_budget hr hf))

/-! ## The same family before choosing the free coordinates

In this version the unconstrained test data do not mention m. Only the
predicate `restricted` uses the digits of m. Summing against the predicate
is equivalent to the parameterization used for the proof above.
-/

structure FullStep (p : Nat) where
  next : Fin p
  u : Fin p
  v : Fin p
  w : Fin p

def allSteps : Nat → (List (FullStep p) → Int) → Int
  | 0, g => g []
  | r+1, g => sigma fun n => sigma fun u => sigma fun v => sigma fun w =>
    allSteps r fun xs => g (⟨n,u,v,w⟩ :: xs)

def restricted : Nat → List (FullStep p) → Bool
  | _, [] => true
  | m, s :: xs =>
    (if m%2 == 1 then decide (s.u = 0) else decide (s.v = 0)) && restricted (m/2) xs

def insertZero (b : Bool) (s : Step p) : FullStep p :=
  if b then ⟨s.next,0,s.free,s.w⟩ else ⟨s.next,s.free,0,s.w⟩

def fill : Nat → List (Step p) → List (FullStep p)
  | _, [] => []
  | m, s :: xs => insertZero (m%2 == 1) s :: fill (m/2) xs

omit [NeZero p] in
@[simp] theorem allSteps_zero (r : Nat) :
    allSteps r (fun _ : List (FullStep p) => 0) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [allSteps, ih]

theorem restriction_sum (r m : Nat) (g : List (FullStep p) → Int) :
    allSteps r (fun xs => if restricted m xs then g xs else 0) =
      paths r (fun xs => g (fill m xs)) := by
  induction r generalizing m g with
  | zero => rfl
  | succ r ih =>
    rw [allSteps, paths, stepSum]
    apply sum_congr
    intro n
    by_cases hb : m%2 == 1
    · rw [sum_single 0]
      · apply sum_congr
        intro v
        apply sum_congr
        intro w
        simp only [restricted, hb, ite_true, decide_true, Bool.true_and, fill, insertZero]
        exact ih (m/2) (fun xs => g (⟨n,0,v,w⟩ :: xs))
      · intro u hu
        simp [restricted, hb, hu]
    · apply sum_congr
      intro u
      rw [sum_single 0]
      · apply sum_congr
        intro w
        simp only [restricted, ite_eq_right hb, decide_true, Bool.true_and, fill, insertZero]
        exact ih (m/2) (fun xs => g (⟨n,u,0,w⟩ :: xs))
      · intro v hv
        simp [restricted, hb, hv]

def fullMarks : List (FullStep p) → Nat
  | [] => 0
  | s :: xs => (nz s.u + nz s.v) + fullMarks xs

def fullProgram (L : Fin p) (r : Nat) : Fin p → List (FullStep p) → List (Instruction p)
  | h, [] => if r%2 = 0 then [eqn h] else [eqn h, eqn 0]
  | h, s :: xs =>
    [eqn (s.u+s.v-h+s.next), member L (s.u+s.v), readBit L s.u s.v,
     member L h, member L (h-s.next), member L s.w, member L (s.next-s.w)] ++
      fullProgram L r s.next xs

theorem fill_marks (m : Nat) (xs : List (Step p)) : fullMarks (fill m xs) = marks xs := by
  induction xs generalizing m with
  | nil => rfl
  | cons s xs ih =>
    rw [fill, fullMarks, marks, ih]
    unfold insertZero
    split <;> simp [nz]

theorem fill_program (L h : Fin p) (r m : Nat) (xs : List (Step p)) :
    fullProgram L r h (fill m xs) = program L r h m xs := by
  induction xs generalizing h m with
  | nil => rfl
  | cons s xs ih =>
    rw [fill, fullProgram, program, ih]
    unfold insertZero codeBlock
    split <;> simp only [Fin.zero_add, Fin.add_zero]

def testWeight (q : Int) (f r : Nat) (L h : Fin p) (xs : List (FullStep p)) : Int :=
  expanded q f (eqn (h-L)) (fullProgram L r h xs) L L [] (fullMarks xs)

def constrainedSum (p : Nat) [NeZero p] (q : Int) (f r m : Nat) : Int :=
  sigma fun L : Fin p => sigma fun h => allSteps r fun xs =>
    if restricted m xs then testWeight q f r L h xs else 0

theorem eliminate_constraint (q : Int) (f r m : Nat) :
    constrainedSum p q f r m = coordinateSum p q f r m := by
  unfold constrainedSum coordinateSum volume
  apply sum_congr
  intro L
  apply sum_congr
  intro h
  rw [restriction_sum r m (testWeight q f r L h)]
  simp only [testWeight, fill_program, fill_marks]

omit [NeZero p] in
theorem unrestricted_size (r : Nat) :
    allSteps r (fun _ : List (FullStep p) => 1) = (p : Int) ^ (4*r) := by
  induction r with
  | zero => simp [allSteps]
  | succ r ih =>
    simp only [allSteps, ih, sum_const]
    rw [show 4*(r+1) = 4*r+4 by omega, Int.pow_add]
    grind

omit [NeZero p] in
theorem free_size (r : Nat) :
    paths r (fun _ : List (Step p) => 1) = (p : Int) ^ (3*r) := by
  induction r with
  | zero => simp [paths]
  | succ r ih =>
    simp only [paths, stepSum, ih, sum_const]
    rw [show 3*(r+1) = 3*r+3 by omega, Int.pow_add]
    grind

theorem restriction_index (r m : Nat) :
    allSteps r (fun _ : List (FullStep p) => 1) =
      (p : Int)^r * allSteps r (fun xs : List (FullStep p) => if restricted m xs then 1 else 0) := by
  rw [unrestricted_size, restriction_sum r m (fun _ => 1), free_size, ← Int.pow_add]
  rw [show r+3*r = 4*r by omega]

-- The positions of the required zeros distinguish the elements.
def mask : Nat → Nat → List Bool
  | 0, _ => []
  | r+1, m => (m%2 == 1) :: mask r (m/2)

theorem mask_injective {r m n : Nat} (hm : m < 2^r) (hn : n < 2^r)
    (e : mask r m = mask r n) : m = n := by
  induction r generalizing m n with
  | zero => omega
  | succ r ih =>
    rw [Nat.pow_succ] at hm hn
    rw [mask, mask, List.cons.injEq] at e
    have h := ih (m := m/2) (n := n/2) (by omega) (by omega) e.2
    have hb : (m%2 = 1) ↔ n%2 = 1 := by
      rw [← beq_iff_eq, ← beq_iff_eq (a := n%2), e.1]
    omega

theorem constrained_table {q f : Nat} (hp : 2 < p) (prime : ∀ d : Nat, d ∣ p → d = 1 ∨ d = p)
    (hq : 1 < q) (hf : 0 < f) (N : Nat) :
    ∃ B C : Nat, 0 < B ∧ 0 < C ∧
      (C : Int) = slope p (table p ((q:Int)^f)) ((q:Int)^f) (bits N) ∧
      ∀ m : Nat, m < N → constrainedSum p q f (bits N) m = (B : Int) + C * (m : Int) := by
  obtain ⟨B,C,hB,hC,he,hm⟩ := finite_table hp prime hq hf N
  refine ⟨B,C,hB,hC,he,?_⟩
  intro m h
  rw [eliminate_constraint, hm m h]

/-! ## Arbitrary symmetric weights before restriction -/

def swapStep (s : FullStep p) : FullStep p := ⟨s.next,s.v,s.u,s.w⟩

def SwapInvariant (w : List (FullStep p) → Int) : Prop :=
  ∀ left s right, w (left ++ s :: right) = w (left ++ swapStep s :: right)

omit [NeZero p] in
theorem swap_tail {w : List (FullStep p) → Int} (hw : SwapInvariant w) (s : FullStep p) :
    SwapInvariant (fun xs => w (s :: xs)) :=
  fun left a right => hw (s :: left) a right

theorem swap_fill {w : List (FullStep p) → Int} (hw : SwapInvariant w)
    (m n : Nat) (xs : List (Step p)) : w (fill m xs) = w (fill n xs) := by
  induction xs generalizing w m n with
  | nil => rfl
  | cons s xs ih =>
    rw [fill, fill]
    refine Eq.trans (ih (swap_tail hw _) (m/2) (n/2)) ?_
    have e (b c : Bool) (tail : List (FullStep p)) :
        w (insertZero b s :: tail) = w (insertZero c s :: tail) := by
      cases b <;> cases c
      · rfl
      · exact hw [] (insertZero false s) tail
      · exact hw [] (insertZero true s) tail
      · rfl
    exact e _ _ _

def fullEven (t : Weights) (r : Nat) (L h : Fin p) (xs : List (FullStep p)) : Int :=
  walk (even (firstLink t L h)) (((fullProgram L r h xs).map (interpret t)).map even) L L

theorem symmetric_even_sum (t : Weights) (r m n : Nat) (L h : Fin p)
    {w : List (FullStep p) → Int} (hw : SwapInvariant w) :
    (allSteps r fun xs => if restricted m xs then w xs * fullEven t r L h xs else 0) =
    (allSteps r fun xs => if restricted n xs then w xs * fullEven t r L h xs else 0) := by
  let g := fun xs => w xs * fullEven t r L h xs
  rw [restriction_sum r m g, restriction_sum r n g]
  apply paths_congr
  intro xs _
  dsimp only [g, fullEven]
  rw [swap_fill hw m n, fill_program, fill_program, program_eval, program_eval,
    links_even t L h r m n]

theorem mark_symmetric (Q : Int) :
    SwapInvariant (fun xs : List (FullStep p) => Q ^ fullMarks xs) := by
  intro left s right
  have e : fullMarks (left ++ s :: right) = fullMarks (left ++ swapStep s :: right) := by
    induction left with
    | nil => simp only [List.nil_append, fullMarks, swapStep]; omega
    | cons a left ih => simp only [List.cons_append, fullMarks, ih]
  exact congrArg (fun n : Nat => Q ^ n) e

/-! ## The translation fibers in (12) for a supplied action

Each test gives one copy of V. We assume the size, additive laws, period,
fixed-point property and unique solvability of scalar multiplication by
k on V. The following calculation does not construct a finite field.
-/

section Fibers
variable {V : Type} [Zero V] [Add V] {k q f : Nat}

def iterateOp (a : V → V) : Nat → V → V
  | 0, x => x
  | n+1, x => a (iterateOp a n x)

def normSum (a : V → V) : Nat → V → V
  | 0, _ => 0
  | n+1, x => normSum a n x + iterateOp a n x

structure Action (V : Type) [Zero V] [Add V] (p k q f : Nat) [NeZero p] where
  values : List V
  complete : ∀ x, x ∈ values
  nodup : values.Nodup
  size : values.length = q^f
  zero_add : ∀ x : V, 0+x = x
  add_zero : ∀ x : V, x+0 = x
  assoc : ∀ x y z : V, x+(y+z) = (x+y)+z
  comm : ∀ x y : V, x+y = y+x
  cancel : ∀ x y z : V, x+z = y+z → x = y
  scalar : ∀ y : V, ∃ z : V, ∀ x : V, normSum id k x = y ↔ x = z
  act : Fin p → V → V
  identity : act 0 = id
  map_zero : ∀ a, act a 0 = 0
  map_add : ∀ a x y, act a (x+y) = act a x + act a y
  period : ∀ a x, iterateOp (act a) p x = x
  no_fixed : ∀ a, a ≠ 0 → ∀ x, act a x = x → x = 0

omit [Zero V] [Add V] in
theorem iterate_add (A : V → V) (n m : Nat) (x : V) :
    iterateOp A (n+m) x = iterateOp A m (iterateOp A n x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.add_succ, iterateOp, iterateOp, ih]

variable (R : Action V p k q f)

theorem period_multiple (hk : p ∣ k) (a : Fin p) (x : V) :
    iterateOp (R.act a) k x = x := by
  obtain ⟨m,hm⟩ := hk
  suffices ∀ j, iterateOp (R.act a) (p*j) x = x from
    (congrArg (fun n => iterateOp (R.act a) n x) hm).trans (this m)
  intro j
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.mul_succ, iterate_add, R.period, ih]

theorem telescope (a : Fin p) (n : Nat) (x : V) :
    x + R.act a (normSum (R.act a) n x) =
      normSum (R.act a) n x + iterateOp (R.act a) n x := by
  induction n with
  | zero => rw [normSum, iterateOp, R.map_zero, R.zero_add, R.add_zero]
  | succ n ih =>
    rw [normSum, iterateOp, R.map_add, R.assoc, ih]

theorem norm_vanish (hk : p ∣ k) {a : Fin p} (ha : a ≠ 0) (x : V) :
    normSum (R.act a) k x = 0 := by
  have e := telescope R a k x
  rw [period_multiple R hk, R.comm x] at e
  exact R.no_fixed a ha _ (R.cancel _ _ _ e)

variable [DecidableEq V]

def solutionList (a : Fin p) (y : V) : List V :=
  R.values.filter fun x => decide (normSum (R.act a) k x = y)

omit [Zero V] [Add V] in
theorem unique_length (xs : List V) (hn : xs.Nodup) (z : V) (hz : z ∈ xs) :
    (xs.filter fun x => decide (x = z)).length = 1 := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.nodup_cons] at hn
    rw [List.mem_cons] at hz
    by_cases h : x = z
    · subst x
      have e : (xs.filter fun x => decide (x = z)) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro a ha
        obtain ⟨hm,he⟩ := List.mem_filter.mp ha
        exact hn.1 ((of_decide_eq_true he) ▸ hm)
      simp [e]
    · have he := ih hn.2 (hz.resolve_left (Ne.symm h))
      simp [h, he]

theorem solution_count (hk : p ∣ k) (a : Fin p) (y : V) :
    (solutionList R a y).length =
      if a = 0 then 1 else if y = 0 then q^f else 0 := by
  by_cases ha : a = 0
  · subst a
    obtain ⟨z,hz⟩ := R.scalar y
    simp only [solutionList, R.identity, hz, ite_true]
    exact unique_length R.values R.nodup z (R.complete z)
  · by_cases hy : y = 0
    · simp [solutionList, norm_vanish R hk ha, ha, hy]
      rw [List.filter_eq_self.mpr (by intros; rfl), R.size]
    · have h : (0:V) ≠ y := Ne.symm hy
      simp [solutionList, norm_vanish R hk ha, ha, hy, h]

-- All translation solutions for the independent summands.
def vectors : List (Fin p × V) → List (List V)
  | [] => [[]]
  | (a,y) :: rows =>
    (solutionList R a y).flatMap fun x => (vectors rows).map (x :: ·)

def fixes : List (Fin p × V) → Bool
  | [] => true
  | (a,y) :: rows => decide (a = 0 ∨ y = 0) && fixes rows

def moved : List (Fin p × V) → Nat
  | [] => 0
  | (a,_) :: rows => nz a + moved rows

theorem vector_count (hk : p ∣ k) (rows : List (Fin p × V)) :
    (vectors R rows).length = if fixes rows then q^(f*moved rows) else 0 := by
  have prod (xs : List V) (ys : List (List V)) :
      (xs.flatMap fun x => ys.map (x :: ·)).length = xs.length * ys.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
          Nat.succ_mul, Nat.add_comm]
  induction rows with
  | nil => simp [vectors, fixes, moved]
  | cons row rows ih =>
    obtain ⟨a,y⟩ := row
    rw [vectors, prod, solution_count R hk, ih]
    by_cases ha : a = 0 <;> by_cases hy : y = 0 <;> cases he : fixes rows <;>
      simp [fixes, moved, nz, ha, hy, he, Nat.mul_add, Nat.pow_add]

theorem fixes_iff (rows : List (Fin p × V)) :
    fixes rows = true ↔ ∀ u ∈ rows, R.act u.1 u.2 = u.2 := by
  induction rows with
  | nil => simp [fixes]
  | cons u rows ih =>
    obtain ⟨a,y⟩ := u
    have e : (a = 0 ∨ y = 0) ↔ R.act a y = y := by
      constructor
      · rintro (h|h)
        · rw [h, R.identity]; rfl
        · rw [h, R.map_zero]
      · intro h
        by_cases ha : a = 0
        · exact .inl ha
        · exact .inr (R.no_fixed a ha y h)
    simp only [fixes, Bool.and_eq_true, decide_eq_true_eq, e, ih, List.forall_mem_cons]

def solves : List (Fin p × V) → List V → Prop
  | [], [] => True
  | (a,y) :: rows, x :: xs => normSum (R.act a) k x = y ∧ solves rows xs
  | _, _ => False

theorem vectors_spec (rows : List (Fin p × V)) (xs : List V) :
    xs ∈ vectors R rows ↔ solves R rows xs := by
  induction rows generalizing xs with
  | nil => cases xs <;> simp [vectors, solves]
  | cons u rows ih =>
    obtain ⟨a,y⟩ := u
    cases xs with
    | nil => simp [solves, vectors]
    | cons x xs =>
      simp only [solves, vectors, List.mem_flatMap, List.mem_map, solutionList, List.mem_filter,
        List.cons.injEq, R.complete, decide_eq_true_eq, ih]
      grind

theorem vectors_nodup (rows : List (Fin p × V)) : (vectors R rows).Nodup := by
  induction rows with
  | nil => simp [vectors]
  | cons u rows ih =>
    obtain ⟨a,y⟩ := u
    rw [vectors]
    exact extend_nodup ih (R.nodup.filter _)

def targets (z : V) : Nat → List (FullStep p) → List (Fin p × V)
  | _, [] => []
  | m, s :: xs =>
    (s.u, if m%2 == 1 then z else 0) ::
    (s.v, if m%2 == 1 then 0 else z) :: targets z (m/2) xs

omit [Add V] in
theorem target_fixes {z : V} (hz : z ≠ 0) (m : Nat) (xs : List (FullStep p)) :
    fixes (targets z m xs) = restricted m xs := by
  induction xs generalizing m with
  | nil => rfl
  | cons s xs ih =>
    by_cases hb : m%2 == 1 <;> simp [targets, fixes, restricted, hb, hz, ih]

omit [DecidableEq V] [Add V] in
theorem target_moved (z : V) (m : Nat) (xs : List (FullStep p)) :
    moved (targets z m xs) = fullMarks xs := by
  induction xs generalizing m with
  | nil => rfl
  | cons s xs ih => rw [targets, moved, moved, ih, fullMarks, Nat.add_assoc]

def privateVectors : List (TestPair p) → List (Fin p × V) → Int
  | [], rows => ((vectors R rows).length : Int)
  | (u,v) :: ps, rows => sigma fun w =>
    privateVectors ps ((w,0) :: (w-u,0) :: (w-v,0) :: rows)

theorem private_count (hk : p ∣ k) (ps : List (TestPair p)) (rows : List (Fin p × V)) :
    privateVectors R ps rows =
      if fixes rows then privateSum q f ps (moved rows) else 0 := by
  induction ps generalizing rows with
  | nil =>
    rw [privateVectors, vector_count R hk, privateSum]
    split <;> simp [Int.natCast_pow]
  | cons uv ps ih =>
    obtain ⟨u,v⟩ := uv
    rw [privateVectors]
    have e (w : Fin p) :
        privateVectors R ps ((w,0) :: (w-u,0) :: (w-v,0) :: rows) =
        if fixes rows then privateSum q f ps (moved rows + (nz w + nz (w-u) + nz (w-v))) else 0 := by
      rw [ih]
      simp only [fixes, or_true, decide_true, Bool.true_and, moved]
      rw [show nz w + (nz (w-u) + (nz (w-v) + moved rows)) =
        moved rows + (nz w + nz (w-u) + nz (w-v)) by omega]
    rw [sum_congr e, privateSum]
    cases h : fixes rows <;> simp

def endpointVectors (i : Instruction p) :
    List (Instruction p) → Fin p → Fin p → List (TestPair p) → List (Fin p × V) → Int
  | [], a, y, ps, rows => privateVectors R (ps ++ emit i a y) rows
  | j :: js, a, y, ps, rows =>
    sigma fun x => endpointVectors j js x y (ps ++ emit i a x) rows

theorem endpoint_count (hk : p ∣ k) (i : Instruction p) (js : List (Instruction p))
    (a y : Fin p) (ps : List (TestPair p)) (rows : List (Fin p × V)) :
    endpointVectors R i js a y ps rows =
      if fixes rows then expanded q f i js a y ps (moved rows) else 0 := by
  induction js generalizing i a ps with
  | nil => rw [endpointVectors, private_count R hk, expanded]
  | cons j js ih =>
    rw [endpointVectors, expanded]
    cases h : fixes rows <;> simp [ih, h]

-- The action, list of scalar values and nonzero entry z are common to
-- all the translations. The targets are the only argument involving m.
def translationCount (z : V) (r m : Nat) : Int :=
  sigma fun L : Fin p => sigma fun h => allSteps r fun xs =>
    endpointVectors R (eqn (h-L)) (fullProgram L r h xs) L L [] (targets z m xs)

theorem diagonal_count (hk : p ∣ k) {z : V} (hz : z ≠ 0) (r m : Nat) :
    translationCount R z r m = constrainedSum p q f r m := by
  simp only [translationCount, constrainedSum, endpoint_count R hk, target_fixes hz,
    target_moved, testWeight]

theorem diagonal_table (hk : p ∣ k) {z : V} (hz : z ≠ 0)
    (hp : 2 < p) (prime : ∀ d : Nat, d ∣ p → d = 1 ∨ d = p)
    (hq : 1 < q) (hf : 0 < f) (N : Nat) :
    ∃ B C : Nat, 0 < B ∧ 0 < C ∧
      (C : Int) = slope p (table p ((q:Int)^f)) ((q:Int)^f) (bits N) ∧
      ∀ m : Nat, m < N → translationCount R z (bits N) m = (B : Int) + C * (m : Int) := by
  obtain ⟨B,C,hB,hC,he,hm⟩ := constrained_table hp prime hq hf N
  exact ⟨B,C,hB,hC,he, fun m h => (diagonal_count R hk hz _ _).trans (hm m h)⟩

-- Even if all scalar coordinates coincide, the two positions in each
-- digit still refer to separate summands. The first positions suffice
-- to read off the mask from support alone.
def uSupport : List (Fin p × V) → List Bool
  | (_,y) :: _ :: rows => decide (y ≠ 0) :: uSupport rows
  | _ => []

omit [NeZero p] [Add V] in
theorem target_mask {z : V} (hz : z ≠ 0) (m : Nat) (xs : List (FullStep p)) :
    uSupport (targets z m xs) = mask xs.length m := by
  induction xs generalizing m with
  | nil => rfl
  | cons s xs ih =>
    rw [targets, uSupport, List.length_cons, mask, ih]
    cases e : m%2 == 1 <;> simp [hz]

omit [NeZero p] [Add V] in
theorem distinct_support {z : V} (hz : z ≠ 0) (xs : List (FullStep p)) {m n : Nat}
    (hm : m < 2^xs.length) (hn : n < 2^xs.length) (ne : m ≠ n) :
    uSupport (targets z m xs) ≠ uSupport (targets z n xs) := by
  rw [target_mask hz, target_mask hz]
  exact fun e => ne (mask_injective hm hn e)

omit [NeZero p] [Add V] [DecidableEq V] in
theorem target_length (z : V) (m : Nat) (xs : List (FullStep p)) :
    (targets z m xs).length = 2 * xs.length := by
  induction xs generalizing m with
  | nil => rfl
  | cons s xs ih =>
    rw [targets, List.length_cons, List.length_cons, ih, List.length_cons]
    omega

end Fibers

/-! ## Resource counts on unrestricted inputs -/

theorem full_program_counts (L h : Fin p) (r : Nat) (xs : List (FullStep p)) :
    let js := fullProgram L r h xs
    js.length = 7*xs.length + 1 + r%2 ∧
      (js.map copies).sum = 14*xs.length + 1 + r%2 := by
  induction xs generalizing h with
  | nil =>
    dsimp only
    rw [fullProgram]
    split <;> simp only [List.map_cons, List.map_nil, copies, List.sum_cons, List.sum_nil,
      List.length_nil, List.length_cons] <;> omega
  | cons s xs ih =>
    obtain ⟨a,b⟩ := ih s.next
    simp only [fullProgram, List.length_append, List.length_cons, List.length_nil,
      List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, copies, a, b]
    omega

theorem full_cost (L h : Fin p) (r : Nat) (xs : List (FullStep p)) (hx : xs.length = r) :
    let js := eqn (h-L) :: fullProgram L r h xs
    js.length = T r ∧ (js.map copies).sum = U r ∧
    1 + (r+1) + 3*r + (js.length-1) + 6*(js.map copies).sum = dimA r ∧
    3 * (6 * (js.map copies).sum) + 2*r = 18 * U r + 2*r := by
  obtain ⟨a,b⟩ := full_program_counts L h r xs
  rw [hx] at a b
  simp only [List.length_cons, List.map_cons, List.sum_cons, copies, a, b, dimA, T, U]
  omega

end PrimeTables
