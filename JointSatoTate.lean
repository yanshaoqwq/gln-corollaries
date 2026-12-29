import Init

/-!
# Finite multiscale bounds, supported sign tests and Walsh sums

The proofs concern finite sums. A coordinate is a family of functions on
a common sample space. No product measure or independence of observations
is assumed. Auxiliary analytic bounds enter as explicit hypotheses.
Sections Sign and Walsh treat the numerical dual certificate and the
passage from parity bounds to counts of strict sign patterns.
-/

namespace JointSatoTate

open Std Lean.Grind
open Semiring CommSemiring OrderedAdd OrderedRing
attribute [local instance] Semiring.natCast

universe u v w

/-- Sum from 0 through L, inclusive. -/
def sumTo {A : Type u} [Add A] (f : Nat → A) : Nat → A
  | 0 => f 0
  | n+1 => sumTo f n + f (n+1)

theorem sumTo_congr {A : Type u} [Add A] {L : Nat} {f g : Nat → A}
    (h : ∀ i, i ≤ L → f i = g i) : sumTo f L = sumTo g L := by
  induction L with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    rw [sumTo, sumTo, ih (fun i hi => h i (Nat.le_succ_of_le hi)), h _ (Nat.le_refl _)]

/-- Binomial coefficients by Pascal's rule, including out-of-range values. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => binom n k + binom n (k+1)

theorem binom_above (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero => cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [binom, ih k (by omega), ih (k+1) (by omega)]

theorem binom_diag (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [binom, ih, binom_above n (n+1) (by omega)]

/-- Exact shell count. The unique empty tuple has total zero. -/
def B : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | d+1, n => binom (n+d) d

theorem B_zero (d : Nat) : B d 0 = 1 := by
  cases d with
  | zero => rfl
  | succ d => simp only [B, Nat.zero_add, binom_diag]

theorem B_step (d n : Nat) : B (d+1) (n+1) = B (d+1) n + B d (n+1) := by
  cases d with
  | zero => simp only [B, binom, Nat.add_zero]
  | succ d =>
    change binom (n+1+(d+1)) (d+1) = binom (n+(d+1)) (d+1) + binom (n+1+d) d
    rw [show n+1+(d+1) = (n+1+d)+1 by omega, binom, Nat.add_comm (binom _ d),
        show n+1+d = n+(d+1) by omega]

theorem B_sum (d n : Nat) : sumTo (B d) n = B (d+1) n := by
  induction n with
  | zero => rw [sumTo, B_zero, B_zero]
  | succ n ih => rw [sumTo, ih, B_step]

theorem B_mono_level {n L : Nat} (d : Nat) (h : n ≤ L) : B (d+1) n ≤ B (d+1) L := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => rw [B_step]; exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem B_mono_dim {d e : Nat} (n : Nat) (h : d ≤ e) : B d n ≤ B e n := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k h ih =>
    cases n with
    | zero => rw [B_zero, B_zero]; exact Nat.le_refl _
    | succ n => rw [B_step k]; exact Nat.le_trans ih (Nat.le_add_left _ _)

section Sums
variable {R : Type u} [CommSemiring R]

theorem sumTo_front (f : Nat → R) (L : Nat) :
    sumTo f (L+1) = f 0 + sumTo (fun i => f (i+1)) L := by
  induction L with
  | zero => rfl
  | succ n ih => rw [sumTo, ih, add_assoc, sumTo.eq_2 (fun i => f (i+1))]

theorem sumTo_add (f g : Nat → R) (L : Nat) :
    sumTo (fun i => f i + g i) L = sumTo f L + sumTo g L := by
  induction L with
  | zero => rfl
  | succ n ih => simp only [sumTo, ih]; grind

theorem sumTo_mul (f : Nat → R) (c : R) (L : Nat) :
    sumTo (fun i => f i * c) L = sumTo f L * c := by
  induction L with
  | zero => rfl
  | succ n ih => simp only [sumTo, ih, right_distrib]

theorem mul_sumTo (c : R) (f : Nat → R) (L : Nat) :
    sumTo (fun i => c * f i) L = c * sumTo f L := by
  induction L with
  | zero => rfl
  | succ n ih => simp only [sumTo, ih, left_distrib]

theorem sumTo_const (c : R) (L : Nat) : sumTo (fun _ => c) L = ((L+1 : Nat) : R) * c := by
  induction L with
  | zero => rw [sumTo, natCast_one, one_mul]
  | succ n ih => rw [sumTo, ih, natCast_succ (n+1), right_distrib, one_mul]

theorem sumTo_rev (f : Nat → R) (L : Nat) : sumTo (fun i => f (L-i)) L = sumTo f L := by
  induction L with
  | zero => rfl
  | succ n ih =>
    rw [sumTo_front, sumTo.eq_2 f, add_comm (sumTo f n)]
    simp only [Nat.sub_zero, Nat.add_sub_add_right, ih]

theorem sumTo_cast (f : Nat → Nat) (L : Nat) :
    sumTo (fun i => (f i : R)) L = ((sumTo f L : Nat) : R) := by
  induction L with
  | zero => rfl
  | succ n ih => rw [sumTo, ih, sumTo, Semiring.natCast_add]

/-- Weighted shell sum. The second argument of f is the unspent budget. -/
def layers (d L : Nat) (f : Nat → Nat → R) : R :=
  sumTo (fun n => (B d n : R) * f n (L-n)) L

theorem layers_zero (L : Nat) (f : Nat → Nat → R) : layers 0 L f = f 0 L := by
  have hz : ∀ n m, sumTo (fun i => (B 0 i : R) * f i (m-i)) n = f 0 m := by
    intro n m
    induction n with
    | zero => rw [sumTo, B_zero, natCast_one, one_mul, Nat.sub_zero]
    | succ n ih => rw [sumTo, ih, B, natCast_zero, zero_mul, add_zero]
  exact hz L L

/-- Split off the first level. This identity counts every ordered tuple,
with no permutation factors and no exclusion of repeated levels. -/
theorem layers_step (d L : Nat) (f : Nat → Nat → R) :
    sumTo (fun i => layers d (L-i) (fun n r => f (i+n) r)) L =
      layers (d+1) L f := by
  induction L generalizing f with
  | zero => simp only [layers, sumTo, B_zero, Nat.zero_add, Nat.sub_zero]
  | succ L ih =>
    rw [sumTo_front]
    simp only [Nat.sub_zero, Nat.add_sub_add_right, Nat.zero_add]
    have h := ih (fun n r => f (n+1) r)
    simp only [Nat.succ_add] at *
    rw [h]
    unfold layers
    rw [sumTo_front, sumTo_front (fun n => (B (d+1) n : R) * f n (L+1-n))]
    simp only [B_zero, Nat.add_sub_add_right, add_assoc]
    congr 1
    rw [← sumTo_add]
    apply sumTo_congr
    intro i hi
    rw [B_step, Semiring.natCast_add, right_distrib, add_comm]

/-- The number of first exhausted angular prefixes is B_d(L+1). -/
theorem prefix_step (d L : Nat) :
    1 + sumTo (fun i => B d (L-i+1)) L = B (d+1) (L+1) := by
  rw [← B_sum, sumTo_front, B_zero, sumTo_rev (fun i => B d (i+1))]

theorem prefix_le (d L : Nat) : B d (L+1) ≤ d * B d L := by
  induction d with
  | zero => simp [B]
  | succ d ih =>
    rw [B_step, Nat.add_mul, Nat.one_mul, Nat.add_comm (d * _)]
    exact Nat.add_le_add_left (Nat.le_trans ih
      (Nat.mul_le_mul_left d (B_mono_dim L (Nat.le_succ d)))) _

end Sums
/-! ## Elementary order and finite sums -/

section Order
variable {R : Type u} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

omit [LawfulOrderLT R] in
theorem plus_nn {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x + y := by
  have h := add_le_add hx hy
  rwa [add_zero] at h

theorem product_le {a b x y : R} (ha : 0 ≤ a) (hy : 0 ≤ y)
    (hab : a ≤ b) (hxy : x ≤ y) : a * x ≤ b * y :=
  le_trans (mul_le_mul_of_nonneg_left hxy ha) (mul_le_mul_of_nonneg_right hab hy)

theorem power_nn {x : R} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x^n := by
  induction n with
  | zero => rw [pow_zero]; exact zero_le_one
  | succ n ih => rw [pow_succ]; exact mul_nonneg ih hx

omit [LawfulOrderLT R] in
theorem sumTo_le {L : Nat} {f g : Nat → R} (h : ∀ i, i ≤ L → f i ≤ g i) :
    sumTo f L ≤ sumTo g L := by
  induction L with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    rw [sumTo, sumTo]
    exact add_le_add (ih (fun i hi => h i (Nat.le_succ_of_le hi))) (h _ (Nat.le_refl _))

omit [LawfulOrderLT R] in
theorem sumTo_nn {L : Nat} {f : Nat → R} (h : ∀ i, i ≤ L → 0 ≤ f i) :
    0 ≤ sumTo f L := by
  induction L with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    rw [sumTo]
    exact plus_nn (ih (fun i hi => h i (Nat.le_succ_of_le hi))) (h _ (Nat.le_refl _))

end Order

/-! ## Products and their positive expansion -/

/-- A single target, its increments, boundary pieces and coarse majorant.
All four can depend on the same sample point as every other coordinate. -/
structure Cut (Ω : Type v) (R : Type u) where
  b : Ω → R
  g : Nat → Ω → R
  h : Nat → Ω → R
  coarse : Ω → R

/-- A term remembers the angular total n and the time level j separately. -/
structure Term (Ω : Type v) (R : Type u) where
  val : Ω → R
  n : Nat
  j : Nat

variable {Ω : Type v} {R : Type u}

/-- Flatten a family indexed by 0 through L. -/
def collect {A : Type u} (f : Nat → List A) : Nat → List A
  | 0 => f 0
  | n+1 => collect f n ++ f (n+1)

theorem mem_collect {A : Type u} {f : Nat → List A} {L : Nat} {a : A} :
    a ∈ collect f L ↔ ∃ i, i ≤ L ∧ a ∈ f i := by
  induction L with
  | zero => simp [collect]
  | succ n ih =>
    rw [collect, List.mem_append, ih]
    constructor
    · rintro (⟨i,hi,ha⟩ | ha)
      · exact ⟨i, by omega, ha⟩
      · exact ⟨n+1, by omega, ha⟩
    · rintro ⟨i,hi,ha⟩
      by_cases he : i = n+1
      · subst i; exact .inr ha
      · exact .inl ⟨i, by omega, ha⟩

/-- List sum after applying a weight, with no quotient by repeated terms. -/
def total {A : Type v} [CommSemiring R] (f : A → R) : List A → R
  | [] => 0
  | a :: l => f a + total f l

section Lists
variable {A : Type v} {C : Type w} [CommSemiring R]

theorem total_append (f : A → R) (l k : List A) :
    total f (l ++ k) = total f l + total f k := by
  induction l with
  | nil => rw [List.nil_append, total, add_comm, add_zero]
  | cons a l ih => simp only [List.cons_append, total, ih, add_assoc]

theorem total_map (f : C → R) (g : A → C) (l : List A) :
    total f (l.map g) = total (fun a => f (g a)) l := by
  induction l <;> simp_all only [List.map_nil, List.map_cons, total]

theorem total_collect (f : A → R) (g : Nat → List A) (L : Nat) :
    total f (collect g L) = sumTo (fun i => total f (g i)) L := by
  induction L with
  | zero => rfl
  | succ L ih => rw [collect, total_append, ih, sumTo]

theorem total_add (f g : A → R) (l : List A) :
    total (fun a => f a + g a) l = total f l + total g l := by
  induction l with
  | nil => rw [total, total, total, add_zero]
  | cons a l ih => simp only [total, ih]; grind

theorem total_scale (c : R) (f : A → R) (l : List A) :
    total (fun a => c * f a) l = c * total f l := by
  induction l with
  | nil => rw [total, total, mul_zero]
  | cons a l ih => simp only [total, ih, left_distrib]

end Lists

section Plans
variable [CommSemiring R]

def Term.prepend (c : Cut Ω R) (i : Nat) (p : Term Ω R) : Term Ω R :=
  ⟨fun x => c.g i x * p.val x, i + p.n, p.j⟩

/-- With no time coordinate the last factor is one. -/
def tailValue (field : Cut Ω R → Ω → R) (t : Option (Cut Ω R)) :
    List (Cut Ω R) → Ω → R
  | [], x => match t with
    | none => 1
    | some c => field c x
  | c :: cs, x => field c x * tailValue field t cs x

abbrev target := @tailValue Ω R _ Cut.b
abbrev cover := @tailValue Ω R _ Cut.coarse

/-- The lower list spends the remaining angular budget twice in time. -/
def lower (t : Option (Cut Ω R)) : List (Cut Ω R) → Nat → List (Term Ω R)
  | [], L => match t with
    | none => [⟨fun _ => 1, 0, 0⟩]
    | some c => collect (fun j => [⟨c.g j, 0, j⟩]) (2*L)
  | c :: cs, L => collect (fun i => (lower t cs (L-i)).map (Term.prepend c i)) L

/-- Extras include exactly one first-unresolved contribution at the head,
then all unresolved suffixes after choosing an increment at the head. -/
def extra (t : Option (Cut Ω R)) : List (Cut Ω R) → Nat → List (Term Ω R)
  | [], L => match t with
    | none => []
    | some c => [⟨c.h (2*L), 0, 2*L⟩]
  | c :: cs, L =>
    ⟨fun x => c.h L x * cover t cs x, L, 0⟩ ::
      collect (fun i => (extra t cs (L-i)).map (Term.prepend c i)) L

def value (l : List (Term Ω R)) (x : Ω) : R := total (fun p => p.val x) l

theorem value_prepend (c : Cut Ω R) (i : Nat) (l : List (Term Ω R)) (x : Ω) :
    value (l.map (Term.prepend c i)) x = c.g i x * value l x := by
  unfold value
  rw [total_map]
  exact total_scale _ _ _

theorem lower_step (c : Cut Ω R) (cs : List (Cut Ω R)) (t : Option (Cut Ω R))
    (L : Nat) (x : Ω) :
    value (lower t (c :: cs) L) x =
      sumTo (fun i => c.g i x * value (lower t cs (L-i)) x) L := by
  rw [lower, value, total_collect]
  apply sumTo_congr
  intro i _
  exact value_prepend _ _ _ _

theorem extra_step (c : Cut Ω R) (cs : List (Cut Ω R)) (t : Option (Cut Ω R))
    (L : Nat) (x : Ω) :
    value (extra t (c :: cs) L) x = c.h L x * cover t cs x +
      sumTo (fun i => c.g i x * value (extra t cs (L-i)) x) L := by
  rw [extra, value, total, total_collect]
  congr 1
  apply sumTo_congr
  intro i _
  exact value_prepend _ _ _ _

end Plans
section Positive
variable [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- The one-coordinate hypotheses (10) at one point. -/
structure Good (c : Cut Ω R) (x : Ω) : Prop where
  inc : ∀ i, 0 ≤ c.g i x
  edge : ∀ i, 0 ≤ c.h i x
  below : ∀ L, sumTo (fun i => c.g i x) L ≤ c.b x
  above : ∀ L, c.b x ≤ sumTo (fun i => c.g i x) L + c.h L x
  major : c.b x ≤ c.coarse x

omit [LT R] [LawfulOrderLT R] [OrderedRing R] in
theorem Good.nn {c : Cut Ω R} {x : Ω} (h : Good c x) : 0 ≤ c.b x :=
  le_trans (h.inc 0) (h.below 0)

def TimeGood (t : Option (Cut Ω R)) (x : Ω) : Prop :=
  match t with
  | none => True
  | some c => Good c x

theorem tail_major {cs : List (Cut Ω R)} {t : Option (Cut Ω R)} {x : Ω}
    (hc : ∀ c ∈ cs, Good c x) (ht : TimeGood t x) :
    0 ≤ target t cs x ∧ target t cs x ≤ cover t cs x := by
  induction cs with
  | nil =>
    cases t with
    | none => exact ⟨zero_le_one, le_refl _⟩
    | some c =>
      change Good c x at ht
      exact ⟨ht.nn, ht.major⟩
  | cons c cs ih =>
    have hh := hc c List.mem_cons_self
    obtain ⟨hn,hm⟩ := ih (fun a ha => hc a (List.mem_cons_of_mem _ ha))
    exact ⟨mul_nonneg hh.nn hn, product_le hh.nn (le_trans hn hm) hh.major hm⟩

/-- A sharp product lies between two positive sums. In particular,
the majorant on the unresolved tail is used only with a nonnegative bump. -/
theorem sandwich {cs : List (Cut Ω R)} {t : Option (Cut Ω R)} {x : Ω}
    (hc : ∀ c ∈ cs, Good c x) (ht : TimeGood t x) (L : Nat) :
    0 ≤ value (lower t cs L) x ∧ 0 ≤ value (extra t cs L) x ∧
    value (lower t cs L) x ≤ target t cs x ∧
    target t cs x ≤ value (lower t cs L) x + value (extra t cs L) x := by
  induction cs generalizing L with
  | nil =>
    cases t with
    | none =>
      simp only [lower, extra, value, total, target, tailValue, add_zero]
      exact ⟨zero_le_one, le_refl _, le_refl _, le_refl _⟩
    | some c =>
      change Good c x at ht
      simp only [lower, extra, value, total_collect, total, add_zero, target, tailValue]
      exact ⟨sumTo_nn (fun i _ => ht.inc i), ht.edge _, ht.below _, ht.above _⟩
  | cons c cs ih =>
    have hh := hc c List.mem_cons_self
    have hs := fun a ha => hc a (List.mem_cons_of_mem c (l := cs) ha)
    have recTail := ih hs
    obtain ⟨hn,hm⟩ := tail_major hs ht
    rw [lower_step, extra_step]
    refine ⟨sumTo_nn (fun i _ => mul_nonneg (hh.inc i) (recTail (L-i)).1),
      plus_nn (mul_nonneg (hh.edge L) (le_trans hn hm))
        (sumTo_nn (fun i _ => mul_nonneg (hh.inc i) (recTail (L-i)).2.1)), ?_, ?_⟩
    · calc
        _ ≤ sumTo (fun i => c.g i x * target t cs x) L :=
          sumTo_le (fun i _ => mul_le_mul_of_nonneg_left
            (recTail (L-i)).2.2.1 (hh.inc i))
        _ = sumTo (fun i => c.g i x) L * target t cs x := sumTo_mul _ _ _
        _ ≤ c.b x * target t cs x := mul_le_mul_of_nonneg_right (hh.below L) hn
    · calc
        c.b x * target t cs x ≤
            (sumTo (fun i => c.g i x) L + c.h L x) * target t cs x :=
          mul_le_mul_of_nonneg_right (hh.above L) hn
        _ = sumTo (fun i => c.g i x * target t cs x) L + c.h L x * target t cs x := by
          rw [right_distrib, sumTo_mul]
        _ ≤ sumTo (fun i => c.g i x *
              (value (lower t cs (L-i)) x + value (extra t cs (L-i)) x)) L +
              c.h L x * cover t cs x :=
          add_le_add (sumTo_le (fun i _ => mul_le_mul_of_nonneg_left
            (recTail (L-i)).2.2.2 (hh.inc i))) (mul_le_mul_of_nonneg_left hm (hh.edge L))
        _ = _ := by
          simp only [left_distrib, sumTo_add]
          rw [add_assoc, add_comm (sumTo _ L) (c.h L x * cover t cs x)]

end Positive
/-! ## Exact cost of each list -/
section Costs

variable {S : Type w} [CommSemiring R] [CommSemiring S]

/-- The price can take values in a different semiring, e.g. natural
numbers for counting, or an ordered field for geometric weights. -/
def charge (f : Nat → Nat → S) (l : List (Term Ω R)) : S :=
  total (fun p => f p.n p.j) l

def lowPrice (t : Option (Cut Ω R)) (f : Nat → Nat → S) (n r : Nat) : S :=
  match t with
  | none => f n 0
  | some _ => sumTo (f n) (2*r)

def endPrice (t : Option (Cut Ω R)) (f : Nat → Nat → S) (n r : Nat) : S :=
  match t with
  | none => 0
  | some _ => f n (2*r)

theorem charge_lower (t : Option (Cut Ω R)) (cs : List (Cut Ω R)) (L : Nat)
    (f : Nat → Nat → S) :
    charge f (lower t cs L) = layers cs.length L (lowPrice t f) := by
  induction cs generalizing L f with
  | nil =>
    rw [List.length_nil, layers_zero]
    cases t <;> simp only [charge, lower, total_collect, total, add_zero, lowPrice]
  | cons c cs ih =>
    rw [List.length_cons, ← layers_step, lower, charge, total_collect]
    apply sumTo_congr
    intro i _
    rw [total_map]
    change charge (fun n j => f (i+n) j) (lower t cs (L-i)) = _
    rw [ih]
    cases t <;> rfl

theorem charge_extra (t : Option (Cut Ω R)) (cs : List (Cut Ω R)) (L : Nat)
    (f : Nat → Nat → S) :
    charge f (extra t cs L) = (B cs.length (L+1) : S) * f L 0 +
      layers cs.length L (endPrice t f) := by
  induction cs generalizing L f with
  | nil =>
    rw [List.length_nil, layers_zero, B, natCast_zero, zero_mul, add_comm, add_zero]
    cases t <;> simp only [charge, extra, total, add_zero, endPrice]
  | cons c cs ih =>
    rw [List.length_cons, ← layers_step, extra, charge, total, total_collect]
    have hs :
        sumTo (fun i => total (fun p : Term Ω R => f p.n p.j)
          ((extra t cs (L-i)).map (Term.prepend c i))) L =
        sumTo (fun i => (B cs.length (L-i+1) : S) * f L 0 +
          layers cs.length (L-i) (fun n r => endPrice t f (i+n) r)) L := by
      apply sumTo_congr
      intro i hi
      rw [total_map]
      change charge (fun n j => f (i+n) j) (extra t cs (L-i)) = _
      rw [ih, Nat.add_sub_of_le hi]
      cases t <;> rfl
    rw [hs, sumTo_add, sumTo_mul, sumTo_cast, ← prefix_step, Semiring.natCast_add,
        natCast_one, right_distrib, one_mul, add_assoc]

end Costs
/-! ## Binomial and dyadic budgets -/

section LayerAlgebra
variable [CommSemiring R]

theorem layers_congr {d L : Nat} {f g : Nat → Nat → R}
    (h : ∀ n r, n + r = L → f n r = g n r) :
    layers d L f = layers d L g := by
  apply sumTo_congr
  intro n hn
  rw [h n (L-n) (Nat.add_sub_of_le hn)]

theorem layers_add (d L : Nat) (f g : Nat → Nat → R) :
    layers d L (fun n r => f n r + g n r) = layers d L f + layers d L g := by
  simp only [layers, left_distrib, sumTo_add]

theorem layers_scale (d L : Nat) (c : R) (f : Nat → Nat → R) :
    layers d L (fun n r => c * f n r) = c * layers d L f := by
  unfold layers
  rw [← mul_sumTo]
  apply sumTo_congr
  intro n _
  rw [mul_left_comm]

theorem layers_empty (d L : Nat) : layers d L (fun _ _ => (0 : R)) = 0 := by
  rw [show (fun _ _ : Nat => (0 : R)) = (fun _ _ => (0 : R) * 1) by rw [mul_one],
      layers_scale, zero_mul]

end LayerAlgebra

section Dyadic
variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def decay [Field S] (n : Nat) : S := (2 : S)⁻¹ ^ n

theorem two_pos : (0 : R) < 2 := by grind

theorem growth_nn (n : Nat) : (0 : R) ≤ 2^n := power_nn (le_of_lt two_pos) n

theorem decay_nn (n : Nat) : (0 : R) ≤ decay n :=
  power_nn (Field.IsOrdered.inv_nonneg_iff.mpr (le_of_lt two_pos)) n

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem decay_add (m n : Nat) : (decay (m+n) : R) = decay m * decay n := pow_add _ _ _

theorem decay_cancel (n : Nat) : (decay n : R) * 2^n = 1 := by
  unfold decay
  rw [← mul_pow, Field.inv_mul_cancel (by grind), one_pow]

theorem geometric_decay (L : Nat) :
    sumTo (fun r => (decay r : R)) L + decay L = 2 := by
  induction L with
  | zero => rw [sumTo, decay, pow_zero]; grind
  | succ L ih =>
    have hh : (decay (L+1) : R) * 2 = decay L := by
      unfold decay
      rw [pow_succ, mul_assoc, Field.inv_mul_cancel (by grind), mul_one]
    rw [sumTo]
    grind

theorem geometric_growth (L : Nat) :
    sumTo (fun n => (2 : R)^n) L + 1 = 2 * 2^L := by
  induction L with
  | zero => rw [sumTo, pow_zero]; grind
  | succ L ih => rw [sumTo, pow_succ]; grind

/-- Exact cost of the lower time levels and the final time bump together. -/
theorem geometric_time (L : Nat) :
    sumTo (fun n => (2 : R)^n * ((2*(L-n)+2 : Nat) : R)) L +
      2*(L : R) + 6 = 8 * 2^L := by
  induction L with
  | zero => rw [sumTo, pow_zero, natCast_zero]; grind
  | succ L ih =>
    rw [sumTo_front]
    simp only [Nat.add_sub_add_right, Nat.sub_zero, pow_zero, one_mul]
    have he : sumTo (fun i => (2 : R)^(i+1) * ((2*(L-i)+2 : Nat) : R)) L =
        2 * sumTo (fun i => (2 : R)^i * ((2*(L-i)+2 : Nat) : R)) L := by
      rw [← mul_sumTo]
      apply sumTo_congr
      intro i _
      rw [pow_succ, mul_comm _ (2:R), mul_assoc]
    rw [he, pow_succ, Semiring.natCast_add, Semiring.natCast_mul, natCast_succ]
    grind

theorem layers_le {d L : Nat} {f g : Nat → Nat → R}
    (h : ∀ n r, n + r = L → f n r ≤ g n r) : layers d L f ≤ layers d L g := by
  apply sumTo_le
  intro n hn
  exact mul_le_mul_of_nonneg_left (h n (L-n) (Nat.add_sub_of_le hn)) natCast_nonneg

theorem layers_bound {d : Nat} (hd : 0 < d) (L : Nat) (f : Nat → Nat → R)
    (hf : ∀ n r, 0 ≤ f n r) :
    layers d L f ≤ (B d L : R) * sumTo (fun n => f n (L-n)) L := by
  cases d with
  | zero => omega
  | succ d =>
    rw [← mul_sumTo]
    apply sumTo_le
    intro n hn
    exact mul_le_mul_of_nonneg_right (natCast_le_natCast_of_le _ _ (B_mono_level d hn)) (hf _ _)

/-- Model cost of the terminal contributions. -/
theorem budget_mass {d : Nat} (hd : 0 < d) (L : Nat) :
    layers d L (fun n r => (decay (n + 2*r) : R)) ≤ (B d L : R) * (2 * decay L) := by
  apply le_trans (layers_bound hd L _ (fun _ _ => decay_nn _))
  apply mul_le_mul_of_nonneg_left _ natCast_nonneg
  calc
    _ = sumTo (fun n => (decay (L-n) : R) * decay L) L := by
      apply sumTo_congr
      intro n hn
      rw [show n + 2*(L-n) = L-n+L by omega, decay_add]
    _ = sumTo (fun n => (decay n : R)) L * decay L := by
      rw [sumTo_mul, sumTo_rev (fun n => (decay n : R))]
    _ ≤ 2 * decay L := by
      apply mul_le_mul_of_nonneg_right _ (decay_nn _)
      have hh := geometric_decay (R := R) L
      have hn := decay_nn (R := R) L
      grind

/-- Error cost when time is absent. -/
theorem budget_angular {d : Nat} (hd : 0 < d) (L : Nat) :
    layers d L (fun n _ => (2 : R)^n) ≤ (B d L : R) * (2 * 2^L) := by
  apply le_trans (layers_bound hd L _ (fun _ _ => growth_nn _))
  apply mul_le_mul_of_nonneg_left _ natCast_nonneg
  have := geometric_growth (R := R) L
  grind

/-- The full temporal charge contains no factor growing like L. -/
theorem budget_time {d : Nat} (hd : 0 < d) (L : Nat) :
    layers d L (fun n r => (2 : R)^n * ((2*r+2 : Nat) : R)) ≤ (B d L : R) * (8 * 2^L) := by
  apply le_trans (layers_bound hd L _ (fun _ _ => mul_nonneg (growth_nn _) natCast_nonneg))
  apply mul_le_mul_of_nonneg_left _ natCast_nonneg
  have := geometric_time (R := R) L
  have : 0 ≤ (L : R) := natCast_nonneg
  grind

end Dyadic
section Aggregate
variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def massFactor (t : Option (Cut Ω R)) : R := match t with
  | none => 0
  | some _ => 2

def errorFactor (t : Option (Cut Ω R)) : R := match t with
  | none => 2
  | some _ => 8

theorem prefix_cast_le (d L : Nat) :
    (B d (L+1) : R) ≤ (d : R) * (B d L : R) := by
  rw [← Semiring.natCast_mul]
  exact natCast_le_natCast_of_le _ _ (prefix_le d L)

/-- Only the extras incur a model mass. -/
theorem mass_charge {cs : List (Cut Ω R)} (hd : 0 < cs.length) (t : Option (Cut Ω R))
    (L : Nat) :
    charge (fun n j => (decay (n+j) : R)) (extra t cs L) ≤
      ((cs.length : R) + massFactor t) * (B cs.length L : R) * decay L := by
  rw [charge_extra, Nat.add_zero]
  have hp := mul_le_mul_of_nonneg_right (prefix_cast_le (R := R) cs.length L)
    (decay_nn L)
  cases t with
  | none =>
    rw [show endPrice (none : Option (Cut Ω R)) (fun n j => (decay (n+j) : R)) =
      (fun _ _ => 0) by rfl, layers_empty, massFactor, add_zero, add_zero, add_zero]
    exact hp
  | some c =>
    rw [massFactor]
    apply le_trans (add_le_add hp (budget_mass hd L))
    exact le_of_eq (by grind)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem time_price (c : Cut Ω R) (n r : Nat) :
    lowPrice (some c) (fun i _ => (2 : R)^i) n r +
    endPrice (some c) (fun i _ => (2 : R)^i) n r = (2 : R)^n * ((2*r+2 : Nat) : R) := by
  simp only [lowPrice, endPrice, sumTo_const]
  rw [natCast_succ (2*r+1), left_distrib, mul_one, mul_comm _ ((2*r+1 : Nat) : R)]

/-- Every product incurs an observation error, including all lower pieces. -/
theorem error_charge {cs : List (Cut Ω R)} (hd : 0 < cs.length) (t : Option (Cut Ω R))
    (L : Nat) :
    charge (fun n _ => (2 : R)^n) (lower t cs L ++ extra t cs L) ≤
      ((cs.length : R) + errorFactor t) * (B cs.length L : R) * 2^L := by
  rw [charge, total_append]
  change charge (fun n _ => (2 : R)^n) (lower t cs L) +
    charge (fun n _ => (2 : R)^n) (extra t cs L) ≤ _
  rw [charge_lower, charge_extra, ← add_assoc, add_comm (layers _ _ _),
      add_assoc, ← layers_add]
  have hp := mul_le_mul_of_nonneg_right (prefix_cast_le (R := R) cs.length L)
    (growth_nn L)
  cases t with
  | none =>
    simp only [lowPrice, endPrice, add_zero, errorFactor]
    apply le_trans (add_le_add hp (budget_angular hd L))
    exact le_of_eq (by grind)
  | some c =>
    simp only [time_price, errorFactor]
    apply le_trans (add_le_add hp (budget_time hd L))
    exact le_of_eq (by grind)

end Aggregate

/-! ## Linking the generated lists to individual product estimates -/

section Validity
variable [CommSemiring R]

/-- Only these one-coordinate tests are used. A coarse majorant costs level zero. -/
inductive Piece (c : Cut Ω R) : Nat → (Ω → R) → Prop where
  | inc (i : Nat) : Piece c i (c.g i)
  | edge (i : Nat) : Piece c i (c.h i)
  | major : Piece c 0 c.coarse

/-- A single separable smooth product. No sums occur in this definition. -/
inductive Product : Option (Cut Ω R) → List (Cut Ω R) → Term Ω R → Prop where
  | unit : Product none [] ⟨fun _ => 1, 0, 0⟩
  | time {c : Cut Ω R} {j : Nat} {f : Ω → R} :
      Piece c j f → Product (some c) [] ⟨f, 0, j⟩
  | cons {c : Cut Ω R} {cs t p i f} :
      Piece c i f → Product t cs p →
      Product t (c :: cs) ⟨fun x => f x * p.val x, i+p.n, p.j⟩

theorem cover_product (t : Option (Cut Ω R)) (cs : List (Cut Ω R)) :
    Product t cs ⟨cover t cs, 0, 0⟩ := by
  induction cs with
  | nil => cases t with
    | none => exact .unit
    | some c => exact .time .major
  | cons c cs ih => exact .cons .major ih

/-- All generated terms satisfy the stronger bound 2n+j ≤ 2L. -/
def Fits (t : Option (Cut Ω R)) (cs : List (Cut Ω R)) (L : Nat) (p : Term Ω R) : Prop :=
  Product t cs p ∧ 2*p.n + p.j ≤ 2*L

theorem fits_prepend {t : Option (Cut Ω R)} {cs : List (Cut Ω R)} {L : Nat}
    {l : Nat → List (Term Ω R)} {c : Cut Ω R} {p : Term Ω R}
    (h : ∀ r, ∀ q ∈ l r, Fits t cs r q)
    (hp : p ∈ collect (fun i => (l (L-i)).map (Term.prepend c i)) L) :
    Fits t (c :: cs) L p := by
  obtain ⟨i,hi,hm⟩ := mem_collect.mp hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
  obtain ⟨hq₁,hq₂⟩ := h _ q hq
  refine ⟨.cons (.inc i) hq₁, ?_⟩
  simp only [Term.prepend]
  omega

theorem lower_fits (t : Option (Cut Ω R)) (cs : List (Cut Ω R)) (L : Nat) :
    ∀ p ∈ lower t cs L, Fits t cs L p := by
  induction cs generalizing L with
  | nil =>
    cases t with
    | none =>
      intro p hp
      simp only [lower, List.mem_singleton] at hp
      subst p
      exact ⟨.unit, Nat.zero_le _⟩
    | some c =>
      intro p hp
      rw [lower] at hp
      obtain ⟨j,hj,hp⟩ := mem_collect.mp hp
      simp only [List.mem_singleton] at hp
      subst p
      exact ⟨.time (.inc j), by simpa using hj⟩
  | cons c cs ih =>
    rw [lower]
    exact fun _ hp => fits_prepend ih hp

theorem extra_fits (t : Option (Cut Ω R)) (cs : List (Cut Ω R)) (L : Nat) :
    ∀ p ∈ extra t cs L, Fits t cs L p := by
  induction cs generalizing L with
  | nil =>
    cases t with
    | none => simp [extra]
    | some c =>
      intro p hp
      simp only [extra, List.mem_singleton] at hp
      subst p
      exact ⟨.time (.edge _), by simp⟩
  | cons c cs ih =>
    intro p hp
    rw [extra, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨.cons (.edge L) (cover_product t cs), Nat.le_refl _⟩
    · exact fits_prepend ih hp

end Validity
/-! ## Positive functionals and two-sided transfer

The domain is explicit so that a model may be defined on integrable
functions alone. Values of the map off its domain are never used.
-/

section Functional
variable [CommRing R] [LE R]

/-- The positive additive part of a linear functional. -/
structure Integral (Ω : Type v) (R : Type u) [CommRing R] [LE R] where
  dom : (Ω → R) → Prop
  run : (Ω → R) → R
  zero_dom : dom (fun _ => 0)
  add_dom : ∀ {f g}, dom f → dom g → dom (fun x => f x + g x)
  zero : run (fun _ => 0) = 0
  add : ∀ {f g}, dom f → dom g → run (fun x => f x + g x) = run f + run g
  mono : ∀ {f g}, dom f → dom g → (∀ x, f x ≤ g x) → run f ≤ run g

def Integral.onList (M : Integral Ω R) (l : List (Term Ω R)) : R :=
  total (fun p => M.run p.val) l

theorem Integral.integrate (M : Integral Ω R) {l : List (Term Ω R)}
    (hl : ∀ p ∈ l, M.dom p.val) :
    M.dom (value l) ∧ M.run (value l) = M.onList l := by
  induction l with
  | nil => exact ⟨M.zero_dom, M.zero⟩
  | cons p l ih =>
    obtain ⟨hd,he⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    have hp := hl p List.mem_cons_self
    refine ⟨M.add_dom hp hd, ?_⟩
    change M.run (fun x => p.val x + value l x) = M.run p.val + M.onList l
    rw [M.add hp hd, he]

/-- Equivalent to an absolute error of at most e in an ordered field. -/
def Near (x y e : R) : Prop := x ≤ y + e ∧ y ≤ x + e

end Functional

section Comparison
variable [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {A : Type w}

omit [LawfulOrderLT R] in
theorem total_le {f g : A → R} {l : List A} (h : ∀ a ∈ l, f a ≤ g a) :
    total f l ≤ total g l := by
  induction l with
  | nil => exact le_refl _
  | cons a l ih =>
    exact add_le_add (h a List.mem_cons_self)
      (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

omit [LawfulOrderLT R] in
theorem total_nn {f : A → R} {l : List A} (h : ∀ a ∈ l, 0 ≤ f a) :
    0 ≤ total f l := by
  induction l with
  | nil => exact le_refl _
  | cons a l ih =>
    exact plus_nn (h a List.mem_cons_self)
      (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

/-- Nonnegative weighted observations, including repetitions and zero weights. -/
def observations (l : List A) (point : A → Ω) (w : A → R) (hw : ∀ a ∈ l, 0 ≤ w a) :
    Integral Ω R where
  dom _ := True
  run f := total (fun a => w a * f (point a)) l
  zero_dom := trivial
  add_dom _ _ := trivial
  zero := by
    clear hw
    induction l <;> simp_all only [total, mul_zero, add_zero]
  add := by
    intro f g _ _
    simp only [left_distrib, total_add]
  mono := by
    intro f g _ _ h
    exact total_le (fun a ha => mul_le_mul_of_nonneg_left (h (point a)) (hw a ha))

omit [LawfulOrderLT R] in
theorem Near.widen {x y e e' : R} (h : Near x y e) (he : e ≤ e') :
    Near x y e' :=
  ⟨le_trans h.1 (add_le_right _ he), le_trans h.2 (add_le_right _ he)⟩

omit [LawfulOrderLT R] in
theorem Near.sum {f g e : A → R} {l : List A} (h : ∀ a ∈ l, Near (f a) (g a) (e a)) :
    Near (total f l) (total g l) (total e l) := by
  unfold Near
  rw [← total_add, ← total_add]
  exact ⟨total_le (fun a ha => (h a ha).1), total_le (fun a ha => (h a ha).2)⟩

theorem Near.scale {x y e c : R} (h : Near x y e) (hc : 0 ≤ c) :
    Near (c*x) (c*y) (c*e) := by
  unfold Near
  rw [← left_distrib, ← left_distrib]
  exact ⟨mul_le_mul_of_nonneg_left h.1 hc, mul_le_mul_of_nonneg_left h.2 hc⟩

omit [LT R] [LawfulOrderLT R] [OrderedRing R] [IsLinearOrder R] in
theorem Integral.bracket (M : Integral Ω R) {b : Ω → R} {l k : List (Term Ω R)}
    (hb : M.dom b) (hl : ∀ p ∈ l, M.dom p.val) (hk : ∀ p ∈ k, M.dom p.val)
    (h : ∀ x, value l x ≤ b x ∧ b x ≤ value l x + value k x) :
    M.onList l ≤ M.run b ∧ M.run b ≤ M.onList l + M.onList k := by
  obtain ⟨hd,he⟩ := M.integrate hl
  obtain ⟨hd',he'⟩ := M.integrate hk
  rw [← he, ← he', ← M.add hd hd']
  exact ⟨M.mono hd hb (fun x => (h x).1),
         M.mono hb (M.add_dom hd hd') (fun x => (h x).2)⟩

/-- Generic transfer. Only k (the extra list) needs a model mass bound.
In the reverse direction no observation error on k is necessary. -/
theorem transfer (O M : Integral Ω R) {b : Ω → R} {l k : List (Term Ω R)}
    (hb : O.dom b ∧ M.dom b)
    (h : ∀ x, value l x ≤ b x ∧ b x ≤ value l x + value k x)
    (mass err : Term Ω R → R)
    (hk : ∀ p ∈ k, M.run p.val ≤ mass p)
    (he : ∀ p ∈ l ++ k, O.dom p.val ∧ M.dom p.val ∧
      Near (O.run p.val) (M.run p.val) (err p)) :
    Near (O.run b) (M.run b) (total mass k + total err (l ++ k)) := by
  have hl := fun p hp => he p (List.mem_append_left k hp)
  have hr := fun p hp => he p (List.mem_append_right l hp)
  obtain ⟨ol,ou⟩ := O.bracket hb.1 (fun p hp => (hl p hp).1) (fun p hp => (hr p hp).1) h
  obtain ⟨ml,mu⟩ := M.bracket hb.2 (fun p hp => (hl p hp).2.1) (fun p hp => (hr p hp).2.1) h
  have le₁ : Near (O.onList l) (M.onList l) (total err l) :=
    Near.sum (fun p hp => (hl p hp).2.2)
  have le₂ : Near (O.onList k) (M.onList k) (total err k) :=
    Near.sum (fun p hp => (hr p hp).2.2)
  have mk : M.onList k ≤ total mass k := total_le hk
  rw [total_append]
  unfold Near at *
  grind

end Comparison
/-! ## Sharp target theorems -/
section Sharp
variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Qualitative cutoff and domain hypotheses. -/
structure Setup (O M : Integral Ω R) (cs : List (Cut Ω R)) (t : Option (Cut Ω R)) : Prop where
  angles : ∀ x, ∀ c ∈ cs, Good c x
  clock : ∀ x, TimeGood t x
  sharp : O.dom (target t cs) ∧ M.dom (target t cs)

/-- Analytic information on one product. -/
structure Estimate (O M : Integral Ω R) (p : Term Ω R) (mass err : R) : Prop where
  obs : O.dom p.val
  model : M.dom p.val
  small : M.run p.val ≤ mass
  close : Near (O.run p.val) (M.run p.val) err

/-- Uniform coefficients on the products that fit the budget, with explicit
linear losses in dimension. No tensor factorization of either functional. -/
theorem multiscale {O M : Integral Ω R} {cs : List (Cut Ω R)} {t : Option (Cut Ω R)}
    (s : Setup O M cs t) (hd : 0 < cs.length) (L : Nat)
    {m e : R} (hm : 0 ≤ m) (he : 0 ≤ e)
    (pieces : ∀ p, Fits t cs L p → Estimate O M p (m * decay (p.n+p.j)) (e * 2^p.n)) :
    Near (O.run (target t cs)) (M.run (target t cs))
      (m * (((cs.length : R) + massFactor t) * (B cs.length L : R) * decay L) +
       e * (((cs.length : R) + errorFactor t) * (B cs.length L : R) * 2^L)) := by
  have cuts := fun x => (sandwich (s.angles x) (s.clock x) L).2.2
  have h := transfer O M s.sharp cuts
    (fun p => m * decay (p.n+p.j)) (fun p => e * 2^p.n)
    (fun p hp => (pieces p (extra_fits t cs L p hp)).small)
    (by
      intro p hp
      have hf : Fits t cs L p := (List.mem_append.mp hp).elim
        (lower_fits t cs L p) (extra_fits t cs L p)
      have u := pieces p hf
      exact ⟨u.obs, u.model, u.close⟩)
  apply h.widen
  rw [total_scale, total_scale]
  exact add_le_add (mul_le_mul_of_nonneg_left (mass_charge hd t L) hm)
    (mul_le_mul_of_nonneg_left (error_charge hd t L) he)

/-- Single-product bounds of Section 4 with the level dependence retained. -/
theorem timed {O M : Integral Ω R} {cs : List (Cut Ω R)} {t : Cut Ω R}
    (s : Setup O M cs (some t)) (hd : 0 < cs.length) (L : Nat)
    {m e ell : R} (hm : 0 ≤ m) (he : 0 ≤ e) (hell : 0 ≤ ell)
    (pieces : ∀ p, Fits (some t) cs L p → Estimate O M p
       (m * decay (p.n+p.j)) (e * 2^p.n * (ell + (p.n : R) + (p.j : R)))) :
    Near (O.run (target (some t) cs)) (M.run (target (some t) cs))
      (m * (((cs.length : R) + 2) * (B cs.length L : R) * decay L) +
       (e * (ell + 2*(L : R))) * (((cs.length : R) + 8) * (B cs.length L : R) * 2^L)) := by
  have hL : 0 ≤ (L : R) := natCast_nonneg
  have he' : 0 ≤ e * (ell + 2*(L : R)) := mul_nonneg he (by grind)
  apply multiscale s hd L hm he'
  intro p hp
  have h := pieces p hp
  refine ⟨h.obs, h.model, h.small, h.close.widen ?_⟩
  have hj : p.n + p.j ≤ 2*L := by have := hp.2; omega
  have hj' := natCast_le_natCast_of_le (R := R) _ _ hj
  rw [Semiring.natCast_add, Semiring.natCast_mul] at hj'
  calc
    _ ≤ e * 2^p.n * (ell + 2*(L : R)) :=
      mul_le_mul_of_nonneg_left (by grind) (mul_nonneg he (growth_nn _))
    _ = _ := by grind

theorem angular {O M : Integral Ω R} {cs : List (Cut Ω R)}
    (s : Setup O M cs none) (hd : 0 < cs.length) (L : Nat)
    {m e : R} (hm : 0 ≤ m) (he : 0 ≤ e)
    (pieces : ∀ p, Fits none cs L p → Estimate O M p
      (m * decay p.n) (e * 2^p.n)) :
    Near (O.run (target none cs)) (M.run (target none cs))
      (m * ((cs.length : R) * (B cs.length L : R) * decay L) +
       e * (((cs.length : R) + 2) * (B cs.length L : R) * 2^L)) := by
  have zeroTime : ∀ (ds : List (Cut Ω R)) (p : Term Ω R), Product none ds p → p.j = 0 := by
    intro ds p hp
    generalize ht : (none : Option (Cut Ω R)) = t at hp
    induction hp with
    | unit => rfl
    | time => contradiction
    | cons _ _ ih => exact ih ht
  have h := multiscale s hd L hm he (by
    intro p hp
    rw [zeroTime cs p hp.1, Nat.add_zero]
    exact pieces p hp)
  simpa only [massFactor, errorFactor, add_zero] using h

end Sharp
/-! ## Relative forms and a hitting criterion -/

section Relative
variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem Near.relative {x D r : R} (hD : 0 < D) (h : Near x D (D*r)) :
    Near (x / D) 1 r := by
  have hs := h.scale (Field.IsOrdered.inv_nonneg_iff.mpr (le_of_lt hD))
  have hn : D ≠ 0 := by grind
  rw [← mul_assoc, Field.inv_mul_cancel hn, one_mul, mul_comm _ x, ← Field.div_eq_mul_inv] at hs
  exact hs

theorem Near.hit {x D e : R} (h : Near x D e) (he : e < D) : 0 < x := by
  have := h.2
  grind

theorem Near.hit_relative {x D e : R} (hD : 0 < D) (h : Near (x / D) 1 e)
    (he : e < 1) : 0 < x := by
  have hh := h.hit he
  have := mul_pos hh hD
  rwa [Field.div_mul_cancel (by grind : D ≠ 0)] at this

private theorem absorb_timed (d : Nat) (hd : 0 < d) : 2 * (d + 8) ≤ 18^d := by
  cases d with
  | zero => omega
  | succ d =>
    clear hd
    induction d with
    | zero => decide
    | succ d ih => rw [Nat.pow_succ]; omega

private theorem absorb_angular (d : Nat) (hd : 0 < d) : d + 2 ≤ 3^d := by
  cases d with
  | zero => omega
  | succ d =>
    clear hd
    induction d with
    | zero => decide
    | succ d ih => rw [Nat.pow_succ]; omega

/-- Absorb both prefactors once, retaining the same binomial in both terms. -/
theorem normalize {x D C e a b k w z : R} {d L : Nat} (hD : 0 < D)
    (hC : 0 ≤ C) (he : 0 ≤ e) (ha : a ≤ k^d) (hb : w*b ≤ k^d*z)
    (h : Near x D (C^d * D * (a * (B d L : R) * decay L) +
                   (C^d * D * e * w) * (b * (B d L : R) * 2^L))) :
    Near (x / D) 1 ((k*C)^d * (B d L : R) * (decay L + 2^L * e * z)) := by
  apply Near.relative hD
  apply h.widen
  have hbase := mul_nonneg (mul_nonneg (power_nn hC d) (le_of_lt hD))
    (natCast_nonneg (R := R) (a := B d L))
  have hm := mul_le_mul_of_nonneg_right ha (mul_nonneg hbase (decay_nn L))
  have hn := mul_le_mul_of_nonneg_right hb (mul_nonneg (mul_nonneg hbase he) (growth_nn L))
  rw [mul_pow]
  apply le_trans (b := k^d * (C^d * D * (B d L : R) * decay L) +
        (k^d*z) * (C^d * D * (B d L : R) * e * 2^L))
  · apply add_le_add
    · exact le_trans (le_of_eq (by grind)) hm
    · exact le_trans (le_of_eq (by grind)) hn
  · exact le_of_eq (by grind)

/-- Finite implication giving (1). D is the model mass and e is the
normalized arithmetic cost before the logarithmic factor. -/
theorem sharp_relative {O M : Integral Ω R} {cs : List (Cut Ω R)} {t : Cut Ω R}
    (s : Setup O M cs (some t)) (hd : 0 < cs.length) (L : Nat)
    {C D e ell : R} (hC : 0 ≤ C) (hD : 0 < D) (he : 0 ≤ e) (hell : 0 ≤ ell)
    (main : M.run (target (some t) cs) = D)
    (pieces : ∀ p, Fits (some t) cs L p → Estimate O M p
       (C^cs.length * D * decay (p.n+p.j))
       (C^cs.length * D * e * 2^p.n * (ell + (p.n : R) + (p.j : R)))) :
    Near (O.run (target (some t) cs) / D) 1
      ((18*C)^cs.length * (B cs.length L : R) * (decay L + 2^L * e * (ell + (L : R)))) := by
  have hm := mul_nonneg (power_nn hC cs.length) (le_of_lt hD)
  have h := timed s hd L hm (mul_nonneg hm he) hell pieces
  rw [main] at h
  have hs := natCast_le_natCast_of_le (R := R) _ _ (absorb_timed cs.length hd)
  rw [Semiring.natCast_mul, Semiring.natCast_add, Semiring.natCast_pow] at hs
  have hc : 2 * ((cs.length : R) + 8) ≤ 18^cs.length := by
    simpa only [← ofNat_eq_natCast] using hs
  have hn : 0 ≤ (cs.length : R) := natCast_nonneg
  have hl : 0 ≤ (L : R) := natCast_nonneg
  refine normalize hD hC he (by grind) ?_ h
  calc
    _ ≤ (2 * ((cs.length : R)+8)) * (ell + (L : R)) := by
      have := mul_nonneg hell (show 0 ≤ (cs.length : R)+8 by grind)
      grind
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (plus_nn hell hl)

/-- Angular relative bound with no time coordinate. -/
theorem angular_relative {O M : Integral Ω R} {cs : List (Cut Ω R)}
    (s : Setup O M cs none) (hd : 0 < cs.length) (L : Nat)
    {C P e : R} (hC : 0 ≤ C) (hP : 0 < P) (he : 0 ≤ e)
    (main : M.run (target none cs) = P)
    (pieces : ∀ p, Fits none cs L p → Estimate O M p
       (C^cs.length * P * decay p.n) (C^cs.length * P * e * 2^p.n)) :
    Near (O.run (target none cs) / P) 1
      ((3*C)^cs.length * (B cs.length L : R) * (decay L + 2^L * e)) := by
  have hm := mul_nonneg (power_nn hC cs.length) (le_of_lt hP)
  have h := angular s hd L hm (mul_nonneg hm he) pieces
  rw [main] at h
  have hs := natCast_le_natCast_of_le (R := R) _ _ (absorb_angular cs.length hd)
  rw [Semiring.natCast_add, Semiring.natCast_pow] at hs
  have hc : (cs.length : R) + 2 ≤ 3^cs.length := by
    simpa only [← ofNat_eq_natCast] using hs
  have aux := normalize (d := cs.length) (L := L) (k := (3:R)) (w := 1) (z := 1)
    (a := (cs.length : R)) (b := (cs.length : R)+2) (x := O.run (target none cs))
    hP hC he (by grind) (by grind) (by simpa only [mul_one] using h)
  simpa only [mul_one] using aux

end Relative

/-! ## A one-dimensional construction for (10) -/
namespace Cutoff

section
variable [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def increments (a : Nat → Ω → R) : Nat → Ω → R
  | 0 => a 0
  | j+1 => fun x => a (j+1) x - a j x

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem telescope (a : Nat → Ω → R) (x : Ω) (L : Nat) :
    sumTo (fun i => increments a i x) L = a L x := by
  induction L with
  | zero => rfl
  | succ L ih => rw [sumTo, ih, increments]; grind

def ofApproximants (b : Ω → R) (a h : Nat → Ω → R) : Cut Ω R :=
  ⟨b, increments a, h, fun x => a 0 x + h 0 x⟩

omit [LawfulOrderLT R] in
theorem ofApproximants_good {b : Ω → R} {a h : Nat → Ω → R} {x : Ω}
    (h0 : 0 ≤ a 0 x) (hstep : ∀ i, a i x ≤ a (i+1) x)
    (hedge : ∀ i, 0 ≤ h i x) (hl : ∀ i, a i x ≤ b x)
    (hu : ∀ i, b x ≤ a i x + h i x) : Good (ofApproximants b a h) x := by
  constructor
  · intro i
    cases i with
    | zero => exact h0
    | succ i => exact sub_nonneg_iff.mpr (hstep i)
  · exact hedge
  · intro L
    simp only [ofApproximants, telescope]
    exact hl L
  · intro L
    simp only [ofApproximants, telescope]
    exact hu L
  · exact hu 0

/-- Only the shape properties used in the pointwise argument. -/
structure Profile (φ ψ : R → R) : Prop where
  mono : ∀ {x y}, x ≤ y → φ x ≤ φ y
  nn : ∀ x, 0 ≤ φ x
  le : ∀ x, φ x ≤ 1
  off : ∀ {x}, x ≤ 0 → φ x = 0
  on : ∀ {x}, 1 ≤ x → φ x = 1
  bump : ∀ x, 0 ≤ ψ x
  near : ∀ {x}, 0 ≤ x → x ≤ 1 → 1 ≤ ψ x

/-- The indicator can take any value in [0,1] on either endpoint. -/
structure Interval (a b : R) (ind : R → R) : Prop where
  nn : ∀ x, 0 ≤ ind x
  le : ∀ x, ind x ≤ 1
  outside : ∀ x, x < a ∨ b < x → ind x = 0
  inside : ∀ x, a < x → x < b → ind x = 1

def window (φ : R → R) (a b scale : R) (i : Nat) (x : R) : R :=
  φ ((2^i * scale) * (x-a)) * φ ((2^i * scale) * (b-x))

def boundary (ψ : R → R) (a b scale : R) (i : Nat) (x : R) : R :=
  ψ ((2^i * scale) * (x-a)) + ψ ((2^i * scale) * (b-x))

theorem profile_step {φ ψ : R → R} (p : Profile φ ψ) {y : R} :
    φ y ≤ φ (2*y) := by
  rcases le_total (a := y) (b := 0) with h | h
  · rw [p.off h]; exact p.nn _
  · exact p.mono (by grind)

theorem good {φ ψ ind : R → R} {a b scale : R} (p : Profile φ ψ)
    (I : Interval a b ind) (hs : 0 ≤ scale) (x : R) :
    Good (ofApproximants ind (window φ a b scale) (boundary ψ a b scale)) x := by
  have nn : ∀ i, 0 ≤ window φ a b scale i x :=
    fun i => mul_nonneg (p.nn _) (p.nn _)
  have be : ∀ i, 0 ≤ boundary ψ a b scale i x :=
    fun i => plus_nn (p.bump _) (p.bump _)
  have sz (i : Nat) : 0 ≤ (2:R)^i * scale := mul_nonneg (power_nn (by grind) _) hs
  refine ofApproximants_good (nn 0) ?_ be ?_ ?_
  · intro i
    have step (y : R) : φ ((2^i * scale)*y) ≤ φ ((2^(i+1)*scale)*y) := by
      rw [pow_succ, show (2^i*2*scale)*y = 2*((2^i*scale)*y) by grind]
      exact profile_step p
    exact product_le (p.nn _) (p.nn _) (step _) (step _)
  · intro i
    unfold window
    by_cases ha : x ≤ a
    · rw [p.off (mul_nonpos_of_nonneg_of_nonpos (sz i) (by grind : x-a ≤ 0)), zero_mul]
      exact I.nn x
    by_cases hb : b ≤ x
    · rw [p.off (mul_nonpos_of_nonneg_of_nonpos (sz i) (by grind : b-x ≤ 0)), mul_zero]
      exact I.nn x
    rw [I.inside x (by grind) (by grind)]
    exact le_trans (product_le (p.nn _) zero_le_one (p.le _) (p.le _)) (le_of_eq (one_mul _))
  · intro i
    by_cases ho : x < a ∨ b < x
    · rw [I.outside x ho]; exact plus_nn (nn i) (be i)
    have l := mul_nonneg (sz i) (show 0 ≤ x-a by grind)
    have r := mul_nonneg (sz i) (show 0 ≤ b-x by grind)
    apply le_trans (I.le x)
    rcases le_total (a := (2^i * scale)*(x-a)) (b := 1) with hl | hl
    · have u := p.near l hl
      have v := p.bump ((2^i * scale)*(b-x))
      have w := nn i
      unfold boundary
      grind
    rcases le_total (a := (2^i * scale)*(b-x)) (b := 1) with hr | hr
    · have u := p.near r hr
      have v := p.bump ((2^i * scale)*(x-a))
      have w := nn i
      unfold boundary
      grind
    unfold window
    rw [p.on hl, p.on hr, mul_one]
    have := be i
    grind

end
end Cutoff

section Pullback
variable [CommRing R] [LE R]

def Cut.pull (c : Cut Ω R) {Y : Type w} (f : Y → Ω) : Cut Y R where
  b y := c.b (f y)
  g i y := c.g i (f y)
  h i y := c.h i (f y)
  coarse y := c.coarse (f y)

theorem Good.pull {c : Cut Ω R} {Y : Type w} {f : Y → Ω} {y : Y}
    (h : Good c (f y)) : Good (c.pull f) y :=
  ⟨h.inc, h.edge, h.below, h.above, h.major⟩

end Pullback

/-! ## A discrete sign certificate and finite norm estimates -/
section Magnitudes
variable [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]
  [OrderedRing R] [DecidableLE R]

def mag (x : R) : R := if 0 ≤ x then x else -x

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem mag_of_nn {x : R} (h : 0 ≤ x) : mag x = x := by unfold mag; simp [h]

theorem mag_of_np {x : R} (h : x ≤ 0) : mag x = -x := by
  unfold mag
  split <;> grind

theorem mag_nn (x : R) : 0 ≤ mag x := by unfold mag; split <;> grind

theorem mag_le {x y : R} : mag x ≤ y ↔ -y ≤ x ∧ x ≤ y := by
  unfold mag
  split <;> grind

theorem mag_neg (x : R) : mag (-x) = mag x := by
  unfold mag
  split <;> split <;> grind

theorem mag_mul (x y : R) : mag (x*y) = mag x * mag y := by
  rcases le_total (a := 0) (b := x) with hx | hx <;>
    rcases le_total (a := 0) (b := y) with hy | hy
  · rw [mag_of_nn (mul_nonneg hx hy), mag_of_nn hx, mag_of_nn hy]
  · rw [mag_of_np (mul_nonpos_of_nonneg_of_nonpos hx hy), mag_of_nn hx, mag_of_np hy,
        Ring.mul_neg]
  · rw [mag_of_np (mul_nonpos_of_nonpos_of_nonneg hx hy), mag_of_np hx, mag_of_nn hy,
        Ring.neg_mul]
  · rw [mag_of_nn (mul_nonneg_of_nonpos_of_nonpos hx hy), mag_of_np hx, mag_of_np hy]
    grind

theorem mag_sum {A : Type w} (f : A → R) (l : List A) :
    mag (total f l) ≤ total (fun a => mag (f a)) l := by
  induction l with
  | nil => rw [total, total, mag_of_nn (le_refl _)]; exact le_refl _
  | cons a l ih =>
    rw [total, total, mag_le]
    have ha := mag_le.mp (le_refl (mag (f a)))
    have hl := mag_le.mp ih
    grind

theorem near_iff_mag {x y e : R} : Near x y e ↔ mag (x-y) ≤ e := by
  rw [mag_le]
  unfold Near
  grind

end Magnitudes

namespace Sign
variable [Field R]

/-- p stands for π. Only 3 < p is needed. -/
def base (p : R) : R := 4 + 256 / (15*p)
def lam (p : R) : R := -3 - 32 / (5*p)
def alt (m : Nat) : R := (-1 : R)^m

/-- Character values of the proposed functional at positive ranks.
The phase for odd ranks is sin(kπ/2) = (-1)^⌊k/2⌋. -/
def dual (p : R) (k : Nat) : R :=
  if k % 2 = 0 then (if k = 2 then 4 else 0) + (k : R) * alt (k/2)
  else (if k = 1 then base p else 0) +
    alt (k/2) * (lam p + 32 / (p * ((k:R)^2 - 4)))

/-- The coefficient formula (16), before normalization by 8. -/
def coeff (p : R) (k : Nat) : R :=
  if k % 2 = 0 then
    4 * alt (k/2) * (k : R) / (p * ((k:R)^2-1) * ((k:R)^2-9))
  else if k = 1 ∨ k = 3 then 1 / 8 else 0

theorem alt_cases (n : Nat) : (alt n : R) = 1 ∨ (alt n : R) = -1 := by
  induction n with
  | zero => exact .inl (pow_zero _)
  | succ n ih =>
    unfold alt at *
    rw [pow_succ]
    grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem div_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Field.div_eq_mul_inv]
  exact mul_pos ha (Field.IsOrdered.inv_pos_iff.mpr hb)

theorem div_le {a b c : R} (hb : 0 < b) : a/b ≤ c ↔ a ≤ c*b := by
  rw [← Field.IsOrdered.mul_le_mul_iff_of_pos_right hb,
      Field.div_mul_cancel (Ne.symm (ne_of_lt hb))]

theorem dual_one {p : R} (hp : 3 < p) : dual p 1 = 1 := by
  simp only [dual, base, alt, lam, show 1%2 ≠ 0 by decide, ite_false, ite_true,
    show 1/2 = (0:Nat) by decide, pow_zero, natCast_one]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem dual_two (p : R) : dual p 2 = 2 := by
  simp only [dual, alt, show 2%2 = 0 by decide, ite_true,
    show 2/2 = (1:Nat) by decide, pow_one]
  grind

theorem dual_three {p : R} (_hp : 3 < p) : dual p 3 = 3 := by
  simp only [dual, alt, lam, show 3%2 ≠ 0 by decide, ite_false, show 3 ≠ 1 by decide,
    show 3/2 = (1:Nat) by decide, pow_one]
  grind

private theorem odd_large {p k : R} (hp : 3 < p) (hk : 7 ≤ k) :
    -k ≤ lam p + 32 / (p * (k^2-4)) ∧ lam p + 32 / (p * (k^2-4)) ≤ k := by
  have hk' : 49 ≤ k^2 := by
    have := product_le (a := (7:R)) (x := 7) (by grind) (by grind) hk hk
    grind
  have hd : 135 ≤ p * (k^2-4) := by
    have := product_le (a := (3:R)) (x := 45) (by grind) (by grind)
      (le_of_lt hp) (show 45 ≤ k^2-4 by grind)
    grind
  have h₁ : 0 < 32/(5*p) := div_pos (by grind) (by grind)
  have h₂ : 32/(5*p) ≤ 3 := (div_le (by grind : 0 < 5*p)).mpr (by grind)
  have h₃ : 0 < 32/(p*(k^2-4)) := div_pos (by grind) (by grind)
  have h₄ : 32/(p*(k^2-4)) ≤ 1 := (div_le (by grind : 0 < p*(k^2-4))).mpr (by grind)
  unfold lam
  grind

private theorem odd_five {p : R} (hp : 3 < p) :
    -5 ≤ lam p + 32 / (p * (5^2-4)) ∧ lam p + 32 / (p * (5^2-4)) ≤ 5 := by
  have he : lam p + 32 / (p * (5^2-4)) = -3 - 512/(105*p) := by
    unfold lam
    grind
  have h₁ : 0 < 512/(105*p) := div_pos (by grind) (by grind)
  have h₂ : 512/(105*p) ≤ 2 := (div_le (by grind : 0 < 105*p)).mpr (by grind)
  grind

variable [DecidableLE R]

theorem mag_alt (n : Nat) : mag (alt n : R) = 1 := by
  rcases alt_cases (R := R) n with h | h
  · rw [h, mag_of_nn zero_le_one]
  · rw [h, mag_neg, mag_of_nn zero_le_one]

theorem dual_bound {p : R} (hp : 3 < p) (k : Nat) (hk : 1 ≤ k) :
    mag (dual p k) ≤ (k : R) := by
  by_cases h₁ : k = 1
  · subst k; rw [dual_one hp, mag_of_nn zero_le_one, natCast_one]; exact le_refl _
  by_cases h₂ : k = 2
  · subst k; rw [dual_two, mag_of_nn (by grind)]; grind
  by_cases h₃ : k = 3
  · subst k; rw [dual_three hp, mag_of_nn (by grind)]; grind
  by_cases he : k%2 = 0
  · simp only [dual, he, ite_true, h₂, ite_false, AddCommMonoid.zero_add]
    rw [mag_mul, mag_alt, mag_of_nn natCast_nonneg, mul_one]
    exact le_refl _
  simp only [dual, he, ite_false, h₁, AddCommMonoid.zero_add]
  rw [mag_mul, mag_alt, one_mul, mag_le]
  by_cases h₅ : k = 5
  · subst k
    simpa only [← ofNat_eq_natCast] using odd_five hp
  have hk' := natCast_le_natCast_of_le (R := R) 7 k (by omega)
  exact odd_large hp (by grind)

omit [DecidableLE R] in
private theorem den_pos {p : R} (hp : 3 < p) {k : Nat} (hk : 4 ≤ k) :
    0 < p * ((k:R)^2 - 1) * ((k:R)^2 - 9) := by
  have hc : 4 ≤ (k:R) := by
    have := natCast_le_natCast_of_le (R := R) 4 k hk
    grind
  have hsq := product_le (a := (4:R)) (x := 4) (by grind) (by grind) hc hc
  exact mul_pos (mul_pos (by grind) (by grind)) (by grind)

omit [DecidableLE R] in
theorem coeff_two (p : R) : coeff p 2 = 8/(15*p) := by
  simp only [coeff, alt, show 2%2 = 0 by decide, ite_true, show 2/2 = (1:Nat) by decide, pow_one]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R] in
theorem coeff_even {p : R} {k : Nat} (he : k%2 = 0) :
    coeff p k = alt (k/2) * (4 * (k : R) / (p * ((k:R)^2-1) * ((k:R)^2-9))) := by
  simp only [coeff, he, ite_true, Field.div_eq_mul_inv]
  grind

/-- Equality in the rank bound after multiplication by the signed coefficient.
At k = 2 both the exceptional dual term and the negative denominator matter. -/
theorem alignment {p : R} (hp : 3 < p) (k : Nat) (hk : 1 ≤ k) :
    coeff p k * dual p k = (k:R) * mag (coeff p k) := by
  by_cases h₁ : k = 1
  · subst k
    rw [dual_one hp, mul_one, natCast_one, one_mul]
    exact (mag_of_nn (show 0 ≤ coeff p 1 from le_of_lt
      (div_pos (by grind : (0:R) < 1) (by grind : (0:R) < 8)))).symm
  by_cases h₂ : k = 2
  · subst k
    rw [dual_two, coeff_two, mag_of_nn (le_of_lt (div_pos (by grind) (by grind)))]
    grind
  by_cases h₃ : k = 3
  · subst k
    have h : 0 ≤ coeff p 3 := le_of_lt (div_pos (by grind : (0:R) < 1) (by grind : (0:R) < 8))
    rw [dual_three hp, mag_of_nn h]
    grind
  by_cases he : k%2 = 0
  · have hn := den_pos hp (k := k) (by omega)
    have hc := div_pos (show 0 < 4*(k:R) from
      mul_pos (by grind) (pos_natCast_of_pos _ hk)) hn
    rw [coeff_even he, mag_mul, mag_alt, mag_of_nn (le_of_lt hc)]
    simp only [dual, he, h₂, ite_true, ite_false, AddCommMonoid.zero_add]
    rcases alt_cases (R := R) (k/2) with h | h <;> rw [h] <;> grind
  · simp only [coeff, he, h₁, h₃, ite_false, or_self, mag_of_nn (le_refl _), zero_mul, mul_zero]

/-! Each entry stores a positive rank and whether to reflect the sign.
A tensor of dual values acts on arbitrary finite arrays of coefficients. -/
abbrev Index := List (Nat × Bool)

def rank : Index → Nat
  | [] => 1
  | (k,_) :: ks => k * rank ks

def phase (k : Nat) (neg : Bool) : R := if neg then alt (k-1) else 1

def tensor (f : Nat → R) : Index → R
  | [] => 1
  | (k,s) :: ks => phase k s * f k * tensor f ks

def valid (ks : Index) : Prop := ∀ a ∈ ks, 1 ≤ a.1

theorem phase_mag (k : Nat) (s : Bool) : mag (phase k s : R) = 1 := by
  cases s with
  | false => exact mag_of_nn zero_le_one
  | true => exact mag_alt _

theorem tensor_bound {p : R} (hp : 3 < p) (ks : Index) (hk : valid ks) :
    mag (tensor (dual p) ks) ≤ (rank ks : R) := by
  induction ks with
  | nil => rw [tensor, rank, mag_of_nn zero_le_one, natCast_one]; exact le_refl _
  | cons a ks ih =>
    rcases a with ⟨k,s⟩
    rw [tensor, rank, Semiring.natCast_mul, mag_mul, mag_mul, phase_mag, one_mul]
    exact product_le (mag_nn _) natCast_nonneg (dual_bound hp k (hk _ List.mem_cons_self))
      (ih (fun b hb => hk b (List.mem_cons_of_mem _ hb)))

theorem tensor_alignment {p : R} (hp : 3 < p) (ks : Index) (hk : valid ks) :
    tensor (coeff p) ks * tensor (dual p) ks = (rank ks : R) * mag (tensor (coeff p) ks) := by
  induction ks with
  | nil => rw [tensor, tensor, rank, mag_of_nn zero_le_one, natCast_one]
  | cons a ks ih =>
    rcases a with ⟨k,s⟩
    have ht := ih (fun b hb => hk b (List.mem_cons_of_mem _ hb))
    have hh := alignment hp k (hk _ List.mem_cons_self)
    have hph : (phase k s : R) * phase k s = 1 := by
      cases s with
      | false => exact one_mul _
      | true =>
        change (alt (k-1) : R) * alt (k-1) = 1
        rcases alt_cases (R := R) (k-1) with h | h <;> rw [h] <;> grind
    rw [tensor, tensor, rank, Semiring.natCast_mul, mag_mul, mag_mul, phase_mag]
    calc
      _ = (phase k s * phase k s) * (coeff p k * dual p k) *
          (tensor (coeff p) ks * tensor (dual p) ks) := by grind
      _ = _ := by rw [hph, hh, ht]; grind

/-- No product assumption on the coefficient array, whose entries can be signed. -/
theorem finite_dual {p : R} (hp : 3 < p) {A : Type w} (l : List A)
    (ks : A → Index) (a : A → R) (hk : ∀ i ∈ l, valid (ks i)) :
    mag (total (fun i => a i * tensor (dual p) (ks i)) l) ≤
      total (fun i => (rank (ks i) : R) * mag (a i)) l := by
  apply le_trans (mag_sum _ _)
  apply total_le
  intro i hi
  rw [mag_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (tensor_bound hp _ (hk i hi)) (mag_nn _)

/-- A telescoping remainder for normalized even rank masses, starting at k ≥ 4. -/
def denom (p x : R) : R := p * (x-3) * (x-1) * (x+1)
def remainder (p x : R) : R := 16*x*(x-2) / denom p x

omit [DecidableLE R] in
theorem denom_pos {p x : R} (hp : 3 < p) (hx : 4 ≤ x) : 0 < denom p x :=
  mul_pos (mul_pos (mul_pos (by grind) (by grind)) (by grind)) (by grind)

omit [DecidableLE R] in
private theorem remainder_step {p x : R} (hp : 3 < p) (hx : 4 ≤ x)
    (hd : 0 < p * (x^2-1) * (x^2-9)) :
    8*x * (4*x / (p * (x^2-1) * (x^2-9))) + remainder p (x+2) = remainder p x := by
  let D := p * (x^2-1) * (x^2-9)
  have h₁ : D = denom p x * (x+3) := by unfold D denom; grind
  have h₂ : D = denom p (x+2) * (x-3) := by unfold D denom; grind
  have hr : remainder p x * D = 16*x*(x-2)*(x+3) := by
    rw [h₁, remainder, ← mul_assoc, Field.div_mul_cancel (Ne.symm (ne_of_lt (denom_pos hp hx)))]
  have ht : remainder p (x+2) * D = 16*(x+2)*(x+2-2)*(x-3) := by
    rw [h₂, remainder, ← mul_assoc,
        Field.div_mul_cancel (Ne.symm (ne_of_lt (denom_pos hp (by grind : 4 ≤ x+2))))]
  have cancel {a b : R} (h : a * D = b * D) : a = b := by
    have := congrArg (fun t => t * D⁻¹) h
    have hz : D ≠ 0 := Ne.symm (ne_of_lt hd)
    simpa only [mul_assoc, Field.mul_inv_cancel hz, mul_one] using this
  apply cancel
  rw [right_distrib, hr, ht, mul_assoc (8*x), Field.div_mul_cancel (Ne.symm (ne_of_lt hd))]
  grind

def weight (p : R) (k : Nat) : R := 8 * (k:R) * mag (coeff p k)

theorem even_step {p : R} (hp : 3 < p) {k : Nat} (hk : 4 ≤ k) (he : k%2 = 0) :
    weight p k + remainder p ((k:R)+2) = remainder p (k:R) := by
  have hn := den_pos hp hk
  have hc := div_pos (show 0 < 4*(k:R) from
    mul_pos (by grind) (pos_natCast_of_pos _ (by omega))) hn
  have hk' := natCast_le_natCast_of_le (R := R) _ _ hk
  rw [weight, coeff_even he, mag_mul, mag_alt, mag_of_nn (le_of_lt hc)]
  rw [one_mul]
  exact remainder_step hp (by grind) hn

theorem odd_weights (p : R) (N : Nat) :
    sumTo (fun i => weight p (2*i+1)) (N+1) = 4 := by
  have h1 : coeff p 1 = 1/8 := rfl
  have h3 : coeff p 3 = 1/8 := rfl
  have nn : (0:R) ≤ 1/8 := le_of_lt (div_pos (by grind) (by grind))
  induction N with
  | zero =>
    change weight p 1 + weight p 3 = 4
    rw [weight, weight, h1, h3, mag_of_nn nn]
    grind
  | succ N ih =>
    have ho : coeff p (2*(N+1+1)+1) = 0 := by
      unfold coeff
      split
      · omega
      split
      · omega
      · rfl
    rw [sumTo, ih, weight, ho, mag_of_nn (le_refl _), mul_zero, add_zero]

theorem even_weights {p : R} (hp : 3 < p) (N : Nat) :
    sumTo (fun i => weight p (2*i+2)) N + remainder p ((2*N+4 : Nat) : R) =
      256 / (15*p) := by
  induction N with
  | zero =>
    change weight p 2 + remainder p ((4:Nat):R) = _
    rw [weight, coeff_two, mag_of_nn (le_of_lt (div_pos (by grind) (by grind)))]
    unfold remainder denom
    grind
  | succ N ih =>
    rw [sumTo, show 2*(N+1)+2 = 2*N+4 by omega,
      show 2*(N+1)+4 = 2*N+4+2 by omega, Semiring.natCast_add (2*N+4) 2,
      ← ofNat_eq_natCast 2, add_assoc, even_step hp (by omega) (by omega)]
    exact ih

/-- All normalized weights through rank 2N+3, separated by parity. -/
def partialNorm (p : R) (N : Nat) : R :=
  sumTo (fun i => weight p (2*i+1)) (N+1) + sumTo (fun i => weight p (2*i+2)) N

theorem norm_identity {p : R} (hp : 3 < p) (N : Nat) :
    partialNorm p N + remainder p ((2*N+4 : Nat) : R) = base p := by
  rw [partialNorm, odd_weights, add_assoc, even_weights hp]
  rfl

omit [DecidableLE R] in
theorem remainder_bound {p x : R} (hp : 3 < p) (hx : 4 ≤ x) :
    0 < remainder p x ∧ remainder p x ≤ 16/(x-3) := by
  have hD := denom_pos hp hx
  constructor
  · exact div_pos (mul_pos (by grind) (by grind)) hD
  rw [remainder, div_le hD, denom,
      show p*(x-3)*(x-1)*(x+1) = (x-3)*(p*(x-1)*(x+1)) by grind,
      ← mul_assoc, Field.div_mul_cancel (by grind : x-3 ≠ 0)]
  have h₁ := mul_le_mul_of_nonneg_right (le_of_lt hp) (by grind : 0 ≤ x-1)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (by grind : 0 ≤ x+1)
  have h₃ := product_le (a := (4:R)) (x := 4) (by grind) (by grind) hx hx
  grind

/-- Quantified form of the one-variable norm calculation, with no appeal
to a theory of infinite sums. -/
theorem norm_gap {p : R} (hp : 3 < p) (N : Nat) :
    0 < base p - partialNorm p N ∧
    base p - partialNorm p N ≤ 16 / (2*(N:R)+1) := by
  have hi := norm_identity hp N
  have hx := natCast_le_natCast_of_le (R := R) 4 (2*N+4) (by omega)
  obtain ⟨h₁,h₂⟩ := remainder_bound hp (show 4 ≤ ((2*N+4 : Nat) : R) by grind)
  have he : ((2*N+4 : Nat) : R) - 3 = 2*(N:R)+1 := by
    rw [Semiring.natCast_add, Semiring.natCast_mul]
    grind
  rw [he] at h₂
  rw [show base p - partialNorm p N = remainder p ((2*N+4 : Nat) : R) by grind]
  exact ⟨h₁,h₂⟩

end Sign

/-! ## An elementary exponential bound and a finite hitting test -/
namespace Budget

/-- A single term of the binomial expansion. -/
theorem binom_term (x n k : Nat) : binom n k * x^(n-k) ≤ (x+1)^n := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact Nat.le_refl _
    | succ k => simp [binom]
  | succ n ih =>
    cases k with
    | zero =>
      rw [binom, Nat.one_mul, Nat.sub_zero]
      exact Nat.pow_le_pow_left (Nat.le_succ x) _
    | succ k =>
      by_cases hk : k < n
      · rw [binom, Nat.add_sub_add_right, Nat.add_mul, Nat.pow_succ, Nat.mul_add,
            Nat.mul_one, Nat.add_comm ((x+1)^n*x)]
        apply Nat.add_le_add (ih k)
        have h := Nat.mul_le_mul_right x (ih (k+1))
        rwa [Nat.mul_assoc, ← Nat.pow_succ, show (n-(k+1)).succ = n-k by omega] at h
      · by_cases h : n = k
        · subst k
          rw [binom_diag, Nat.sub_self, Nat.pow_zero, Nat.one_mul]
          exact Nat.pow_pos (by omega)
        · rw [binom_above _ _ (by omega), Nat.zero_mul]
          omega

private theorem bernoulli (x n : Nat) (h : n ≤ x) :
    (x+1)^n * (x-n) ≤ x^n * x := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have h₁ : (x+1)*(x-(n+1)) ≤ (x-n)*x := by
      have he : x-n = x-(n+1)+1 := by omega
      rw [he, Nat.add_mul, Nat.add_mul, Nat.mul_comm x]
      omega
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc ( (x+1)^n)]
    exact Nat.le_trans (Nat.mul_le_mul_left _ h₁)
      (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (ih (by omega)))

theorem small_power (m : Nat) (hm : 0 < m) : (2*m+1)^m ≤ 2*(2*m)^m := by
  have h := bernoulli (2*m) m (by omega)
  rw [show 2*m-m = m by omega, ← Nat.mul_assoc, Nat.mul_comm _ 2] at h
  exact Nat.le_of_mul_le_mul_right h hm

/-- Taking k = ceil(L/d) gives a bound of the form [4(k+1)]^d.
The proof uses integer inequalities throughout. -/
theorem B_exponential {d L k : Nat} (hL : L ≤ k*d) :
    B d L ≤ (4*(k+1))^d := by
  have mono : B d L ≤ B (d+1) (k*d) :=
    Nat.le_trans (B_mono_dim _ (Nat.le_succ d)) (B_mono_level _ hL)
  apply Nat.le_trans mono
  let x := 2*(k+1)
  have hx : 0 < x := by unfold x; omega
  have h := binom_term x (k*d+d) d
  rw [Nat.add_sub_cancel, show k*d+d = (k+1)*d by rw [Nat.add_mul, Nat.one_mul],
      Nat.pow_mul (x+1)] at h
  have hs : (x+1)^(k+1) ≤ 2*x^(k+1) := small_power (k+1) (by omega)
  have hb := Nat.le_trans h (Nat.pow_le_pow_left hs d)
  have he : 2*x^(k+1) = 4*(k+1)*x^k := by rw [Nat.pow_succ]; unfold x; grind
  rw [he, Nat.mul_pow (4*(k+1)), ← Nat.pow_mul, Nat.add_mul k 1 d, Nat.one_mul] at hb
  exact Nat.le_of_mul_le_mul_right hb (Nat.pow_pos hx)

end Budget

namespace Budget

theorem square_le_pow (k : Nat) (hk : 4 ≤ k) : k*k ≤ 2^k := by
  induction hk with
  | refl => decide
  | @step n hn ih =>
    change 4 ≤ n at hn
    have h := Nat.mul_le_mul_right n hn
    rw [Nat.pow_succ, Nat.succ_mul, Nat.mul_succ]
    omega

/-- A constructive choice once an integer upper bound A on the base is given. -/
theorem choose_level (A : Nat) : ∃ k : Nat, 4*A*(4*(k+1)) ≤ 2^k := by
  let k := 32*(A+1)
  refine ⟨k, Nat.le_trans ?_ (square_le_pow k (by unfold k; omega))⟩
  calc
    _ ≤ 4*A*(4*(2*k)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by unfold k; omega))
    _ = (32*A)*k := by grind
    _ ≤ k*k := Nat.mul_le_mul_right k (by unfold k; omega)

theorem linear_cost (d k : Nat) (hd : 0 < d) : 1+k*d ≤ (2*(k+1))^d := by
  have h₂ : d ≤ 2^d := by
    induction d with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => decide
      | succ n =>
        have hn := ih (by omega)
        rw [Nat.pow_succ]; omega
  have hk : k+1 ≤ (k+1)^d := by
    simpa using Nat.pow_le_pow_right (Nat.zero_lt_succ k) (show 1 ≤ d from hd)
  rw [Nat.mul_pow]
  apply Nat.le_trans _ (Nat.mul_le_mul h₂ hk)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm d k]
  omega

variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem power_le {x y : R} (hx : 0 ≤ x) (hxy : x ≤ y) (d : Nat) : x^d ≤ y^d := by
  induction d with
  | zero => rw [pow_zero, pow_zero]; exact le_refl _
  | succ d ih =>
    rw [pow_succ, pow_succ]
    exact product_le (power_nn hx d) (le_trans hx hxy) ih hxy

/-- Cost of a dyadic interval after selecting L = kd. -/
def thresholdBase (K : R) (k : Nat) : R :=
  K * ((4*(k+1) : Nat) : R) * 2^k * ((2*(k+1) : Nat) : R)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem power_mul (x : R) (k d : Nat) : x^(k*d) = (x^k)^d := by
  induction d with
  | zero => rw [Nat.mul_zero, pow_zero, pow_zero]
  | succ n ih => rw [pow_succ, Nat.mul_succ, pow_add, ih]

theorem first_charge {K : R} {d k A : Nat} (hd : 0 < d) (hK : 0 ≤ K) (hA : K ≤ (A:R))
    (hk : 4*A*(4*(k+1)) ≤ 2^k) :
    4 * (K^d * (B d (k*d) : R) * decay (k*d)) ≤ 1 := by
  let b := 4*(k+1)
  have hb : (B d (k*d) : R) ≤ (b:R)^d := by
    rw [← Semiring.natCast_pow]
    exact natCast_le_natCast_of_le _ _ (B_exponential (Nat.le_refl _))
  have h₄ : (4:R) ≤ 4^d := by
    have h := natCast_le_natCast_of_le (R := R) 4 (4^d)
      (by simpa using Nat.pow_le_pow_right (by decide : 0 < 4) hd)
    rw [Semiring.natCast_pow] at h
    simpa only [← ofNat_eq_natCast] using h
  have hu : (4:R) * K * (b:R) ≤ (2:R)^k := by
    have h := natCast_le_natCast_of_le (R := R) _ _ hk
    rw [Semiring.natCast_mul, Semiring.natCast_mul, Semiring.natCast_pow] at h
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA (by grind : (0:R) ≤ 4)) (natCast_nonneg (a := b)))
    simpa only [← ofNat_eq_natCast] using h
  calc
    _ = 4 * (K^d * (B d (k*d) : R)) * decay (k*d) := by simp only [mul_assoc]
    _ ≤ (4^d * (K^d * (b:R)^d)) * decay (k*d) :=
      mul_le_mul_of_nonneg_right
        (product_le (by grind) (mul_nonneg (power_nn hK d) (power_nn natCast_nonneg _))
          h₄ (mul_le_mul_of_nonneg_left hb (power_nn hK d))) (decay_nn _)
    _ = ((4:R)*K*(b:R))^d * decay (k*d) := by simp only [mul_pow, mul_assoc]
    _ ≤ ((2:R)^k)^d * decay (k*d) :=
      mul_le_mul_of_nonneg_right (power_le
        (mul_nonneg (mul_nonneg (by grind) hK) natCast_nonneg) hu d) (decay_nn _)
    _ = 1 := by
      rw [mul_comm, ← power_mul, decay_cancel]

theorem second_charge {K Z Y ell : R} {d k : Nat} (hd : 0 < d) (hK : 0 ≤ K)
    (hZ : 0 ≤ Z) (hY : 0 < Y) (hell : 1 ≤ ell)
    (hsize : 4 * (thresholdBase K k)^d * Z * ell ≤ Y) :
    4 * (K^d * (B d (k*d) : R) * (2^(k*d) * (Z/Y) * (ell + ((k*d : Nat) : R)))) ≤ 1 := by
  let b := 4*(k+1)
  let c := 2*(k+1)
  have hb : (B d (k*d) : R) ≤ (b:R)^d := by
    rw [← Semiring.natCast_pow]
    exact natCast_le_natCast_of_le _ _ (B_exponential (Nat.le_refl _))
  have hl : ell + ((k*d : Nat) : R) ≤ (c:R)^d * ell := by
    have hc : 1 + ((k*d : Nat) : R) ≤ (c:R)^d := by
      have h := natCast_le_natCast_of_le (R := R) _ _ (linear_cost d k hd)
      rw [Semiring.natCast_add, natCast_one, Semiring.natCast_pow] at h
      exact h
    have h₁ := mul_le_mul_of_nonneg_right hc (by grind : 0 ≤ ell)
    have h₂ := mul_le_mul_of_nonneg_left hell (natCast_nonneg (R := R) (a := k*d))
    grind
  have hz : 0 ≤ Z/Y := by
    rw [Field.div_eq_mul_inv]
    exact mul_nonneg hZ (Field.IsOrdered.inv_nonneg_iff.mpr (le_of_lt hY))
  have hnl := plus_nn (show 0 ≤ ell by grind) (natCast_nonneg (R := R) (a := k*d))
  calc
    _ ≤ 4 * (K^d * (b:R)^d * (2^(k*d) * (Z/Y) * ((c:R)^d * ell))) := by
      apply mul_le_mul_of_nonneg_left _ (by grind)
      exact product_le (mul_nonneg (power_nn hK d) natCast_nonneg)
        (mul_nonneg (mul_nonneg (growth_nn _) hz) (le_trans hnl hl))
        (mul_le_mul_of_nonneg_left hb (power_nn hK _))
        (mul_le_mul_of_nonneg_left hl (mul_nonneg (growth_nn _) hz))
    _ = (4 * (thresholdBase K k)^d * Z * ell)/Y := by
      rw [power_mul, thresholdBase, mul_pow, mul_pow, mul_pow]
      unfold b c
      simp only [Field.div_eq_mul_inv]
      grind
    _ ≤ 1 := (Sign.div_le hY).mpr (by rw [one_mul]; exact hsize)

/-- Finite hitting implication in Corollary 2, with Y in the role of √X.
The input bound is needed only for the specified level k*d. -/
theorem hit {S D K Z Y ell : R} {d k A : Nat} (hd : 0 < d) (hD : 0 < D)
    (hK : 0 ≤ K) (hA : K ≤ (A:R)) (hk : 4*A*(4*(k+1)) ≤ 2^k)
    (hZ : 0 ≤ Z) (hY : 0 < Y) (hell : 1 ≤ ell)
    (hsize : 4 * (thresholdBase K k)^d * Z * ell ≤ Y)
    (h : Near (S/D) 1
      (K^d * (B d (k*d) : R) * (decay (k*d) + 2^(k*d) * (Z/Y) * (ell + ((k*d : Nat) : R))))) :
    0 < S := by
  have h₁ := first_charge hd hK hA hk
  have h₂ := second_charge hd hK hZ hY hell hsize
  apply h.hit_relative hD
  rw [left_distrib]
  grind

end Budget

/-! ## Real Walsh sums on the sign cube -/
namespace Walsh

abbrev Word := List Bool

/-- All words of length d, counted once. False denotes the positive sign. -/
def cube [CommSemiring R] (f : Word → R) : Nat → R
  | 0 => f []
  | d+1 => cube (fun w => f (false :: w)) d + cube (fun w => f (true :: w)) d

def cost [CommSemiring R] (b₀ b₁ : R) : Word → R
  | [] => 1
  | b :: s => (if b then b₁ else b₀) * cost b₀ b₁ s

section Algebra
variable [CommRing R]

/-- Character indexed by s. Values on words of unequal length will not
be used for the orthogonality and averaging statements. -/
def chi : Word → Word → R
  | [], _ => 1
  | _ :: _, [] => 1
  | b :: s, a :: w => (if b && a then -1 else 1) * chi s w

def synthesis (c : Word → R) (d : Nat) (w : Word) : R :=
  cube (fun s => c s * chi s w) d

theorem cube_congr {f g : Word → R} {d : Nat}
    (h : ∀ w, w.length = d → f w = g w) : cube f d = cube g d := by
  induction d generalizing f g with
  | zero => exact h [] rfl
  | succ d ih =>
    rw [cube, cube, ih (f := fun w => f (false :: w)) (g := fun w => g (false :: w))
      (fun w hw => h _ (by simp [hw])),
      ih (f := fun w => f (true :: w)) (g := fun w => g (true :: w))
      (fun w hw => h _ (by simp [hw]))]

theorem cube_const (d : Nat) (x : R) : cube (fun _ => x) d = 2^d * x := by
  induction d with
  | zero => rw [cube, pow_zero, one_mul]
  | succ d ih => rw [cube, ih, pow_succ]; grind

theorem cube_add (d : Nat) (f g : Word → R) :
    cube (fun w => f w + g w) d = cube f d + cube g d := by
  induction d generalizing f g with
  | zero => rfl
  | succ d ih => simp only [cube, ih]; grind

theorem cube_scale (d : Nat) (x : R) (f : Word → R) :
    cube (fun w => x * f w) d = x * cube f d := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih => simp only [cube, ih, left_distrib]

theorem cube_flip (d n : Nat) (f : Word → Word → R) :
    cube (fun w => cube (f w) n) d = cube (fun s => cube (fun w => f w s) d) n := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    rw [cube, ih (fun w => f (false :: w)), ih (fun w => f (true :: w))]
    simp only [cube, cube_add]

theorem cube_cost (d : Nat) (a b : R) : cube (cost a b) d = (a+b)^d := by
  induction d with
  | zero => rw [cube, cost, pow_zero]
  | succ d ih =>
    simp only [cube, cost, Bool.false_eq_true, ite_false, ite_true, cube_scale, ih, pow_succ]
    grind

theorem cost_sq (a b : R) (s : Word) : (cost a b s)^2 = cost (a^2) (b^2) s := by
  induction s with
  | nil => rw [cost, cost, one_pow]
  | cons i s ih => cases i <;> simp only [cost, mul_pow, ih, Bool.false_eq_true, ite_false, ite_true]

theorem plus (d : Nat) (c : Word → R) (w : Word) :
    synthesis c (d+1) (false :: w) =
    synthesis (fun s => c (false :: s)) d w + synthesis (fun s => c (true :: s)) d w := by
  simp [synthesis, cube, chi, one_mul]

theorem minus (d : Nat) (c : Word → R) (w : Word) :
    synthesis c (d+1) (true :: w) =
    synthesis (fun s => c (false :: s)) d w - synthesis (fun s => c (true :: s)) d w := by
  unfold synthesis
  rw [cube]
  simp only [chi, Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false, ite_true, one_mul]
  have aux (s : Word) : c (true :: s) * (-1 * chi s w) = -1 * (c (true :: s) * chi s w) :=
    mul_left_comm _ _ _
  simp only [aux, cube_scale]
  rw [Ring.neg_mul, one_mul, Ring.sub_eq_add_neg]

/-- Parseval for the unnormalized synthesis map. -/
theorem parseval (d : Nat) (c : Word → R) :
    cube (fun w => (synthesis c d w)^2) d = 2^d * cube (fun s => (c s)^2) d := by
  induction d generalizing c with
  | zero => simp only [cube, synthesis, chi, mul_one, pow_zero, one_mul]
  | succ d ih =>
    rw [cube, ← cube_add, cube.eq_2 (fun s => (c s)^2)]
    let f := synthesis (fun s => c (false :: s)) d
    let g := synthesis (fun s => c (true :: s)) d
    calc
      _ = cube (fun w => 2 * (f w ^ 2 + g w ^ 2)) d := by
        apply cube_congr
        intro w _
        rw [plus, minus]
        unfold f g
        grind
      _ = _ := by
        unfold f g
        rw [cube_scale, cube_add, ih, ih, pow_succ]
        grind

end Algebra

section Inversion
variable [CommRing R]

theorem synthesis_add (d : Nat) (c b : Word → R) (w : Word) :
    synthesis (fun s => c s + b s) d w = synthesis c d w + synthesis b d w := by
  simp only [synthesis, right_distrib, cube_add]

theorem synthesis_sub (d : Nat) (c b : Word → R) (w : Word) :
    synthesis (fun s => c s - b s) d w = synthesis c d w - synthesis b d w := by
  have h : (fun s => c s - b s) = (fun s => c s + -1*b s) := by funext s; grind
  rw [h, synthesis_add]
  unfold synthesis
  simp only [mul_assoc, cube_scale]
  grind

/-- Applying the same transform twice recovers 2^d times the input. -/
theorem inversion (d : Nat) (c : Word → R) {w : Word} (hw : w.length = d) :
    synthesis (synthesis c d) d w = 2^d * c w := by
  induction d generalizing c w with
  | zero =>
    have : w = [] := List.eq_nil_of_length_eq_zero hw
    subst w
    simp only [synthesis, cube, chi, mul_one, pow_zero, one_mul]
  | succ d ih =>
    cases w with
    | nil => contradiction
    | cons a w =>
      have hw' : w.length = d := Nat.succ.inj hw
      cases a <;>
        simp only [plus, minus, synthesis_add, synthesis_sub, ih _ hw', pow_succ] <;> grind

end Inversion

section Errors
variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
  [DecidableLE R]

omit [LawfulOrderLT R] [DecidableLE R] in
theorem cube_le {d : Nat} {f g : Word → R}
    (h : ∀ w, w.length = d → f w ≤ g w) : cube f d ≤ cube g d := by
  induction d generalizing f g with
  | zero => exact h [] rfl
  | succ d ih =>
    rw [cube, cube]
    exact add_le_add (ih (fun w hw => h _ (by simp [hw]))) (ih (fun w hw => h _ (by simp [hw])))

theorem cube_mag (d : Nat) (f : Word → R) :
    mag (cube f d) ≤ cube (fun w => mag (f w)) d := by
  induction d generalizing f with
  | zero => exact le_refl _
  | succ d ih =>
    rw [cube, cube, mag_le]
    have h₁ := mag_le.mp (ih (fun w => f (false :: w)))
    have h₂ := mag_le.mp (ih (fun w => f (true :: w)))
    grind

theorem mag_chi {R : Type u} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] [DecidableLE R] (s w : Word) : mag (chi s w : R) = 1 := by
  induction s generalizing w with
  | nil => exact mag_of_nn zero_le_one
  | cons i s ih =>
    cases w with
    | nil => exact mag_of_nn zero_le_one
    | cons a w =>
      rw [chi, mag_mul, ih, mul_one]
      split
      · rw [mag_neg, mag_of_nn zero_le_one]
      · exact mag_of_nn zero_le_one

/-- Coefficient bounds supplied by the smoothed moment estimate, by parity. -/
def Controlled (c : Word → R) (d : Nat) (e a b : R) : Prop :=
  ∀ s, s.length = d → mag (c s) ≤ e * cost a b s

theorem uniform {c : Word → R} {d : Nat} {e a b : R} (h : Controlled c d e a b)
    (w : Word) : mag (synthesis c d w) ≤ e * (a+b)^d := by
  rw [← cube_cost, ← cube_scale]
  apply le_trans (cube_mag _ _)
  apply cube_le
  intro s hs
  rw [mag_mul, mag_chi, mul_one]
  exact h s hs

theorem mean_square {c : Word → R} {d : Nat} {e a b : R} (h : Controlled c d e a b) :
    cube (fun w => (synthesis c d w)^2) d ≤ 2^d * (e^2 * (a^2+b^2)^d) := by
  rw [parseval, ← cube_cost, ← cube_scale d (e^2)]
  apply mul_le_mul_of_nonneg_left _ (growth_nn _)
  apply cube_le
  intro s hs
  rw [← cost_sq, ← mul_pow]
  have hs' := h s hs
  have hm : mag (c s)^2 = (c s)^2 := by unfold mag; split <;> grind
  rw [← hm, pow_two, pow_two]
  exact product_le (mag_nn _) (le_trans (mag_nn _) hs') hs' hs'

/-- Missing words force a squared loss of at least m^2 each. -/
theorem missing {c : Word → R} {d : Nat} {e a b m : R} (h : Controlled c d e a b)
    (miss : Word → Bool) (hm : 0 ≤ m)
    (forced : ∀ w, w.length = d → miss w = true → synthesis c d w ≤ -m) :
    m^2 * cube (fun w => if miss w then (1:R) else 0) d ≤ 2^d * (e^2 * (a^2+b^2)^d) := by
  apply le_trans _ (mean_square h)
  rw [← cube_scale]
  apply cube_le
  intro w hw
  split
  · next hmiss =>
    have hl : m ≤ -synthesis c d w := by have := forced w hw hmiss; grind
    have hs := product_le hm (le_trans hm hl) hl hl
    grind
  · rw [mul_zero]; exact sq_nonneg

end Errors

section Application
variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
  [DecidableLE R]

omit [DecidableLE R] in
theorem eight_pos (d : Nat) : 0 < (8:R)^d := by
  induction d with
  | zero => rw [pow_zero]; exact zero_lt_one
  | succ d ih => rw [pow_succ]; exact mul_pos ih (by grind)

/-- The smoothed quantity is normalized using 8f in each coordinate.
The three fields separate the common mean, parity estimates and support. -/
structure Smoothed (p m e : R) (d : Nat) (sharp : Word → R) where
  c : Word → R
  main : R
  mean : m ≤ main
  coeff : Controlled c d e 4 (256 / (15*p))
  support : ∀ w, w.length = d → main + synthesis c d w ≤ 8^d * sharp w

variable {p m e : R} {d : Nat} {sharp : Word → R}

theorem Smoothed.lower (s : Smoothed p m e d sharp) (w : Word) (hw : w.length = d) :
    m - e * (Sign.base p)^d ≤ 8^d * sharp w := by
  have hl := (mag_le.mp (uniform s.coeff w)).1
  have hh := s.support w hw
  have hm := s.mean
  unfold Sign.base
  grind

theorem Smoothed.all_hit (s : Smoothed p m e d sharp) (h : e * (Sign.base p)^d < m)
    (w : Word) (hw : w.length = d) : 0 < sharp w := by
  have he := s.lower w hw
  have hp := eight_pos (R := R) d
  exact (Field.IsOrdered.mul_lt_mul_iff_of_pos_left hp).mp (by rw [mul_zero]; grind)

theorem Smoothed.missing_bound (s : Smoothed p m e d sharp) (hm : 0 ≤ m) :
    m^2 * cube (fun w => if sharp w ≤ 0 then (1:R) else 0) d ≤
    2^d * (e^2 * (4^2 + (256/(15*p))^2)^d) := by
  have h := missing s.coeff (fun w => decide (sharp w ≤ 0)) hm (by
    intro w hw hw'
    have hn : sharp w ≤ 0 := of_decide_eq_true hw'
    have hs := s.support w hw
    have he := mul_nonpos_of_nonneg_of_nonpos (power_nn (by grind : (0:R) ≤ 8) d) hn
    have hl := s.mean
    grind)
  simpa only [decide_eq_true_eq] using h

end Application

section Cosets

def xor : Word → Word → Word
  | [], _ => []
  | _, [] => []
  | a :: u, b :: v => (a ^^ b) :: xor u v

theorem xor_length {u v : Word} {d : Nat} (hu : u.length = d) (hv : v.length = d) :
    (xor u v).length = d := by
  induction u generalizing d v with
  | nil => exact hu
  | cons a u ih =>
    cases v with
    | nil => simp at hu hv; omega
    | cons b v =>
      simp only [List.length_cons] at hu hv
      rw [xor, List.length_cons, ih (d := u.length) rfl (by omega)]
      exact hu

variable [CommRing R]

theorem cube_translate {d : Nat} {u : Word} (hu : u.length = d) (f : Word → R) :
    cube (fun v => f (xor u v)) d = cube f d := by
  induction u generalizing d f with
  | nil => subst d; rfl
  | cons a u ih =>
    subst d
    rw [List.length_cons, cube, cube]
    cases a <;> simp only [xor, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
      ih (d := u.length) rfl (fun v => f (false :: v)),
      ih (d := u.length) rfl (fun v => f (true :: v))] <;> grind

theorem chi_xor {u v : Word} {d : Nat} (hu : u.length = d) (hv : v.length = d)
    (s : Word) : (chi s (xor u v) : R) = chi s u * chi s v := by
  induction u generalizing d v s with
  | nil =>
    have : v = [] := List.eq_nil_of_length_eq_zero (by simp at hu; omega)
    subst v; cases s <;> simp only [chi, xor, mul_one]
  | cons i u ih =>
    cases v with
    | nil => simp at hu hv; omega
    | cons j v =>
      cases s with
      | nil => rw [chi, chi, chi, one_mul]
      | cons k s =>
        have hl : v.length = u.length := by simp at hu hv; omega
        rw [xor, chi, chi, chi, ih rfl hl s]
        cases i <;> cases j <;> cases k <;> simp <;> grind

/-- A linear parametrization of a subgroup. Redundant parameters are allowed. -/
structure Subspace (r d : Nat) where
  image : Word → Word
  size : ∀ w, w.length = r → (image w).length = d
  linear : ∀ u v, u.length = r → v.length = r → image (xor u v) = xor (image u) (image v)

variable {r d : Nat}

def annihilates (R : Type u) [CommRing R] (V : Subspace r d) (s : Word) : Prop :=
  ∀ u, u.length = r → (chi s (V.image u) : R) = 1

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
  [DecidableLE R]

theorem character_vanish (V : Subspace r d) (s : Word) (h : ¬ annihilates R V s) :
    cube (fun v => (chi s (V.image v) : R)) r = 0 := by
  apply Classical.byContradiction
  intro hn
  apply h
  intro u hu
  let F := fun v => (chi s (V.image v) : R)
  have he : cube F r = F u * cube F r := by
    rw [← cube_scale]
    apply Eq.trans (cube_translate hu F).symm
    apply cube_congr
    intro v hv
    unfold F
    rw [V.linear u v hu hv, chi_xor (V.size _ hu) (V.size _ hv)]
  have hm := mag_chi (R := R) s (V.image u)
  change mag (F u) = 1 at hm
  change cube F r ≠ 0 at hn
  change F u = 1
  unfold mag at hm
  split at hm
  · exact hm
  · have hneg : F u = -1 := by grind
    rw [hneg, Ring.neg_mul, one_mul] at he
    grind

open Classical in
noncomputable def dualCost (V : Subspace r d) (a b : R) : R :=
  cube (fun s => if annihilates R V s then cost a b s else 0) d

omit [LawfulOrderLT R] [DecidableLE R] [LT R] [IsLinearOrder R] [OrderedRing R] [LE R] in
theorem cube_exchange (d r : Nat) (c : Word → R) (f : Word → Word) :
    cube (fun w => synthesis c d (f w)) r =
      cube (fun s => c s * cube (fun w => chi s (f w)) r) d := by
  unfold synthesis
  rw [cube_flip r d (fun w s => c s * chi s (f w))]
  simp only [cube_scale]



end Cosets

section Average
variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]
  [OrderedRing R] [DecidableLE R]
variable {d r : Nat} {a b e : R} {c : Word → R}

theorem coset_bound (V : Subspace r d) {w : Word} (hw : w.length = d)
    (h : Controlled c d e a b) :
    mag (cube (fun v => synthesis c d (xor w (V.image v))) r) ≤
    2^r * (e * dualCost V a b) := by
  classical
  rw [cube_exchange d r c (fun v => xor w (V.image v)), dualCost,
      ← cube_scale d e, ← cube_scale d ((2:R)^r)]
  apply le_trans (cube_mag _ _)
  apply cube_le
  intro s hs
  have ht : cube (fun v => (chi s (xor w (V.image v)) : R)) r =
      chi s w * cube (fun v => chi s (V.image v)) r := by
    rw [← cube_scale]
    exact cube_congr (fun v hv => chi_xor hw (V.size _ hv) s)
  rw [ht]
  split
  · next ha =>
    have hu : cube (fun v => (chi s (V.image v) : R)) r = 2^r := by
      rw [cube_congr (g := fun _ => (1:R)) ha, cube_const, mul_one]
    rw [hu, mag_mul, mag_mul, mag_chi, mag_of_nn (growth_nn r), one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (h s hs) (growth_nn r)
  · next ha =>
    rw [character_vanish V s ha, mul_zero, mul_zero, mag_of_nn (le_refl _), mul_zero, mul_zero]
    exact le_refl _

/-- The coset conclusion follows from averaging the error. No assumption
on cancellation between errors is required. -/
theorem Smoothed.coset_hit {p m : R} {sharp : Word → R} (s : Smoothed p m e d sharp)
    (V : Subspace r d) {w : Word} (hw : w.length = d)
    (h : e * dualCost V 4 (256/(15*p)) < m) :
    ∃ v, v.length = r ∧ 0 < sharp (xor w (V.image v)) := by
  apply Classical.byContradiction
  intro hn
  have he : cube (fun v => synthesis s.c d (xor w (V.image v))) r ≤
      cube (fun _ => -m) r := by
    apply cube_le
    intro v hv
    have hh : sharp (xor w (V.image v)) ≤ 0 := by
      apply Classical.byContradiction
      intro hg
      exact hn ⟨v, hv, not_le.mp hg⟩
    have hs := s.support _ (xor_length hw (V.size v hv))
    have hm := s.mean
    have hl := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (eight_pos d)) hh
    grind
  rw [cube_const] at he
  have hb := (mag_le.mp (coset_bound V hw s.coeff)).1
  have h₂ : (0 : R) < 2^r := by
    have := pos_natCast_of_pos (R := R) (2^r) (Nat.pow_pos (by decide))
    rw [Semiring.natCast_pow] at this
    simpa only [← ofNat_eq_natCast] using this
  have := mul_lt_mul_of_pos_left h h₂
  grind

end Average
end Walsh

end JointSatoTate
