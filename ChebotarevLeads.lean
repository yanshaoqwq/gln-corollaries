import Init

/-!
# Quantitative returns for Chebotarev leads

The finite orbit argument of Theorem A, §5. Take a most populated product
box and subtract the first index in the surviving list.
This counts distinct positive differences directly.

Angles can lie in any linearly ordered commutative ring. The analytic
estimates for Artin functions are outside this module.
-/

set_option autoImplicit false

namespace ChebotarevLeads

open Std Lean.Grind
open Semiring OrderedRing
attribute [local instance] Semiring.natCast Ring.intCast

/-! ## One refinement of a partition -/

private theorem split_length (p : Nat → Bool) (xs : List Nat) :
    xs.length = (xs.filter p).length + (xs.filter (fun i => !(p i))).length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases h : p i <;> simp [h] <;> omega

/-- Keep one colour without disturbing the order of the samples. -/
theorem crowdedColour (f : Nat → Nat) (b : Nat) (xs : List Nat)
    (bound : ∀ i ∈ xs, f i < b) :
    ∃ ys : List Nat, ys.Sublist xs ∧ xs.length ≤ b * ys.length ∧
      ∀ i ∈ ys, ∀ j ∈ ys, f i = f j := by
  induction b generalizing xs with
  | zero =>
    cases xs with
    | nil => exact ⟨[], .refl _, by simp⟩
    | cons i xs => exact False.elim (Nat.not_lt_zero _ (bound i List.mem_cons_self))
  | succ b ih =>
    let p := fun i => decide (f i = b)
    let us := xs.filter p
    let vs := xs.filter (fun i => !(p i))
    have size : xs.length = us.length + vs.length := split_length p xs
    have small : ∀ i ∈ vs, f i < b := by
      intro i hi
      obtain ⟨hx, hn⟩ := List.mem_filter.mp hi
      have := bound i hx
      simp [p] at hn
      omega
    obtain ⟨ys, sub, hy, same⟩ := ih vs small
    rw [size]
    by_cases h : us.length ≤ ys.length
    · refine ⟨ys, sub.trans List.filter_sublist, ?_, same⟩
      rw [Nat.succ_mul]
      omega
    · refine ⟨us, List.filter_sublist, ?_, ?_⟩
      · have := Nat.mul_le_mul_left b (Nat.le_of_not_ge h)
        rw [Nat.succ_mul]
        omega
      · intro i hi j hj
        have hx := (List.mem_filter.mp hi).2
        have hy' := (List.mem_filter.mp hj).2
        simp [p] at hx hy'
        exact hx.trans hy'.symm

/-! ## Arcs and their lifts -/

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- A single phase increment, tolerance and number of arcs. -/
structure Phase (R : Type) where
  step : R
  width : R
  arcs : Nat

/-- The increment is reduced to one turn. The last arc may be shorter. -/
def Phase.covers (p : Phase R) (turn : R) : Prop :=
  0 ≤ p.step ∧ p.step ≤ turn ∧ 0 < p.width ∧ turn ≤ (p.arcs : R) * p.width

/-- Product of the numbers of arcs. Repeated phases are allowed. -/
def boxes : List (Phase R) → Nat
  | [] => 1
  | p :: ps => p.arcs * boxes ps

/-- Simultaneous approximation up to an integral number of turns. -/
def IsReturn (turn : R) (ps : List (Phase R)) (m : Nat) : Prop :=
  ∀ p ∈ ps, ∃ k : Int,
    -p.width < (m : R) * p.step - (k : R) * turn ∧
    (m : R) * p.step - (k : R) * turn < p.width

/-- Bounded division into half-open intervals, with no floor operation. -/
theorem locate {x d : R} (n : Nat) (lo : 0 ≤ x) (hi : x < (n : R) * d) :
    ∃ i : Nat, i < n ∧ (i : R) * d ≤ x ∧ x < (i : R) * d + d := by
  induction n with
  | zero =>
    rw [natCast_zero, zero_mul] at hi
    grind
  | succ n ih =>
    by_cases h : x < (n : R) * d
    · obtain ⟨i, hi', h₁, h₂⟩ := ih h
      exact ⟨i, by omega, h₁, h₂⟩
    · rw [natCast_succ] at hi
      exact ⟨n, Nat.lt_succ_self _, by grind, by grind⟩

/-- The least covering count costs less than eight divided by the width
when a turn is at most seven and the tolerance is at most one. -/
theorem arcBudget {turn η : R} (ht : 0 < turn) (h₇ : turn ≤ 7) (hη : η ≤ 1)
    (cap : ∃ n : Nat, turn ≤ (n : R) * η) :
    ∃ b : Nat, turn ≤ (b : R) * η ∧ (b : R) * η < 8 := by
  obtain ⟨n, hn⟩ := cap
  induction n with
  | zero =>
    rw [natCast_zero, zero_mul] at hn
    grind
  | succ n ih =>
    by_cases h : turn ≤ (n : R) * η
    · exact ih h
    · refine ⟨n + 1, hn, ?_⟩
      rw [natCast_succ]
      grind

private theorem arc_cover {turn : R} (ht : 0 < turn) {p : Phase R}
    (hp : p.covers turn) (j : Nat) :
    ∃ i : Nat, i < p.arcs ∧ ∃ q : Nat,
      (i : R) * p.width ≤ (j : R) * p.step - (q : R) * turn ∧
      (j : R) * p.step - (q : R) * turn < (i : R) * p.width + p.width := by
  obtain ⟨hs, hu, _, hb⟩ := hp
  have hj := natCast_nonneg (R := R) (a := j)
  have top : (j : R) * p.step < ((j+1 : Nat) : R) * turn := by
    rw [natCast_succ]
    have := mul_le_mul_of_nonneg_left hu hj
    grind
  obtain ⟨q, _, hl, hr⟩ := locate (j+1) (mul_nonneg hj hs) top
  obtain ⟨i, hi, h⟩ := locate (x := (j : R) * p.step - (q : R) * turn)
    (d := p.width) p.arcs (by grind) (by grind)
  exact ⟨i, hi, q, h⟩

private theorem code_lt {q a b r : Nat} (hq : q < a) (hr : r < b) :
    q * b + r < a * b := by
  have h := Nat.mul_le_mul_right b hq
  rw [Nat.succ_mul] at h
  omega

private theorem code_eq {q a b r s : Nat} (hr : r < b) (hs : s < b)
    (h : q * b + r = a * b + s) : q = a ∧ r = s := by
  by_cases l : q < a
  · have := code_lt l hr
    omega
  by_cases g : a < q
  · have := code_lt g hs
    omega
  have : q = a := by omega
  subst q
  exact ⟨rfl, by omega⟩

/-- Mixed radix labels of the whole orbit. Equal labels force a small
angular displacement in every coordinate. -/
theorem boxCodes {turn : R} (ht : 0 < turn) (ps : List (Phase R))
    (cover : ∀ p ∈ ps, p.covers turn) :
    ∃ f : Nat → Nat, (∀ j, f j < boxes ps) ∧
      ∀ i m : Nat, f i = f (i+m) → IsReturn turn ps m := by
  induction ps with
  | nil => exact ⟨fun _ => 0, by simp [boxes, IsReturn]⟩
  | cons p ps ih =>
    have h := arc_cover ht (cover p List.mem_cons_self)
    let f := fun j => Classical.choose (h j)
    have spec := fun j => Classical.choose_spec (h j)
    obtain ⟨g, bound, rest⟩ := ih (fun a ha => cover a (List.mem_cons_of_mem _ ha))
    refine ⟨fun j => f j * boxes ps + g j, fun j => code_lt (spec j).1 (bound j), ?_⟩
    intro i m same a ha
    obtain ⟨eq, tail⟩ := code_eq (bound i) (bound (i+m)) same
    rcases List.mem_cons.mp ha with rfl | htail
    · obtain ⟨q, hl, hr⟩ := (spec i).2
      obtain ⟨s, hl', hr'⟩ := (spec (i+m)).2
      unfold f at eq
      rw [← eq, Semiring.natCast_add] at hl' hr'
      refine ⟨(s : Int) - (q : Int), ?_⟩
      rw [Ring.intCast_sub, Ring.intCast_natCast, Ring.intCast_natCast]
      grind
    · exact rest i m tail a htail

/-- The same set of indices works in every coordinate. The bound also
holds for a list with no phases. -/
theorem crowdedBox {turn : R} (ht : 0 < turn) (ps : List (Phase R))
    (cover : ∀ p ∈ ps, p.covers turn) (xs : List Nat) :
    ∃ ys : List Nat, ys.Sublist xs ∧ xs.length ≤ boxes ps * ys.length ∧
      ∀ i ∈ ys, ∀ m : Nat, i + m ∈ ys → IsReturn turn ps m := by
  obtain ⟨f, bound, diff⟩ := boxCodes ht ps cover
  obtain ⟨ys, sub, size, same⟩ := crowdedColour f (boxes ps) xs (fun i _ => bound i)
  exact ⟨ys, sub, size, fun i hi m hj => diff i m (same i hi (i+m) hj)⟩

/-! ## Short returns and their frequency -/

/-- Every list includes at least one product box, even for no phases. -/
theorem boxes_pos {turn : R} (ht : 0 < turn) {ps : List (Phase R)}
    (cover : ∀ p ∈ ps, p.covers turn) : 0 < boxes ps := by
  induction ps with
  | nil => exact Nat.zero_lt_one
  | cons p ps ih =>
    refine Nat.mul_pos ?_ (ih (fun a ha => cover a (List.mem_cons_of_mem _ ha)))
    have h := (cover p List.mem_cons_self).2.2.2
    by_cases hz : p.arcs = 0
    · rw [hz, natCast_zero, zero_mul] at h
      grind
    · omega

/-- Distinct positive returns in increasing order. Their number is at least
the maximum occupancy guaranteed by averaging, less one for the anchor. -/
theorem returnBlock {turn : R} (ht : 0 < turn) {ps : List (Phase R)}
    (cover : ∀ p ∈ ps, p.covers turn) (N : Nat) :
    ∃ ms : List Nat, ms.Pairwise (· < ·) ∧
      (∀ m ∈ ms, 0 < m ∧ m ≤ N ∧ IsReturn turn ps m) ∧
      N + 1 ≤ boxes ps * (ms.length + 1) := by
  obtain ⟨ys, sub, size, hit⟩ := crowdedBox ht ps cover (List.range (N+1))
  rw [List.length_range] at size
  have inc := List.pairwise_lt_range.sublist sub
  cases ys with
  | nil => simp at size
  | cons i js =>
    obtain ⟨first, sorted⟩ := List.pairwise_cons.mp inc
    refine ⟨js.map (fun j => j-i), List.pairwise_map.mpr ?_, ?_, by simpa using size⟩
    · apply sorted.imp_of_mem
      intro a b ha _ hab
      have := first a ha
      omega
    · intro m hm
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
      have lt := first j hj
      have hj' : j ∈ i :: js := List.mem_cons_of_mem _ hj
      have := List.mem_range.mp (sub.subset hj')
      refine ⟨by omega, by omega, hit i List.mem_cons_self (j-i) ?_⟩
      rwa [Nat.add_sub_of_le (Nat.le_of_lt lt)]

private theorem drop_lower (skip base : Nat) {ms : List Nat}
    (inc : ms.Pairwise (· < ·)) (lo : ∀ m ∈ ms, base < m) :
    ∀ m ∈ ms.drop skip, base + skip < m := by
  induction skip generalizing ms base with
  | zero => simpa using lo
  | succ skip ih =>
    cases ms with
    | nil => simp
    | cons i ms =>
      obtain ⟨first, rest⟩ := List.pairwise_cons.mp inc
      have head := lo i List.mem_cons_self
      rw [List.drop_succ_cons]
      intro m hm
      have := ih i rest first m hm
      omega

/-- Losing an arbitrary fixed initial segment costs at most one return
per discarded index. The estimate holds even for a short prefix. -/
theorem lateBlock {turn : R} (ht : 0 < turn) {ps : List (Phase R)}
    (cover : ∀ p ∈ ps, p.covers turn) (N skip : Nat) :
    ∃ ms : List Nat, ms.Pairwise (· < ·) ∧
      (∀ m ∈ ms, skip < m ∧ m ≤ N ∧ IsReturn turn ps m) ∧
      N + 1 ≤ boxes ps * (ms.length + (skip + 1)) := by
  obtain ⟨ms, inc, hits, size⟩ := returnBlock ht cover N
  refine ⟨ms.drop skip, inc.sublist (List.drop_sublist _ _), ?_, ?_⟩
  · intro m hm
    have h := drop_lower skip 0 inc (fun j hj => (hits j hj).1) m hm
    exact ⟨by omega, (hits m (List.drop_subset _ _ hm)).2⟩
  · apply Nat.le_trans size
    apply Nat.mul_le_mul_left
    rw [List.length_drop]
    omega

/-- The short return in (22). -/
theorem shortReturn {turn : R} (ht : 0 < turn) {ps : List (Phase R)}
    (cover : ∀ p ∈ ps, p.covers turn) :
    ∃ m : Nat, 0 < m ∧ m ≤ boxes ps ∧ IsReturn turn ps m := by
  obtain ⟨ms, _, hit, size⟩ := returnBlock ht cover (boxes ps)
  cases ms with
  | nil =>
    simp at size
    omega
  | cons m ms => exact ⟨m, hit m List.mem_cons_self⟩

/-- For every sufficiently long prefix the proportion is at least 1/(2B).
Only centres m are counted, even when 2m also gives a usable translation. -/
theorem manyReturns {turn : R} (ht : 0 < turn) {ps : List (Phase R)}
    (cover : ∀ p ∈ ps, p.covers turn) {N : Nat} (long : 2 * boxes ps ≤ N + 1) :
    ∃ ms : List Nat, ms.Pairwise (· < ·) ∧
      (∀ m ∈ ms, 0 < m ∧ m ≤ N ∧ IsReturn turn ps m) ∧
      N + 1 ≤ 2 * boxes ps * ms.length := by
  obtain ⟨ms, inc, hit, size⟩ := returnBlock ht cover N
  refine ⟨ms, inc, hit, ?_⟩
  rw [Nat.mul_succ] at size
  rw [Nat.mul_assoc]
  omega

private theorem early_labels (f : Nat → Nat) (b : Nat) :
    ∃ L : Nat, ∀ j, f j < b → ∃ i ≤ L, f i = f j := by
  induction b with
  | zero => exact ⟨0, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ b ih =>
    obtain ⟨L, old⟩ := ih
    by_cases h : ∃ k, f k = b
    · obtain ⟨k, hk⟩ := h
      refine ⟨L+k, fun j hj => ?_⟩
      by_cases new : f j = b
      · exact ⟨k, by omega, hk.trans new.symm⟩
      · obtain ⟨i, hi, he⟩ := old j (by omega)
        exact ⟨i, by omega, he⟩
    · refine ⟨L, fun j hj => old j ?_⟩
      have : f j ≠ b := fun he => h ⟨j, he⟩
      omega

/-- Relative density for a fixed phase list in §5.4. Once each visited
box has a representative below L+1, subtract its index from the current one.
There is no uniform bound on L asserted here. -/
theorem boundedGaps {turn : R} (ht : 0 < turn) {ps : List (Phase R)}
    (cover : ∀ p ∈ ps, p.covers turn) :
    ∃ L : Nat, ∀ j : Nat, L < j →
      ∃ m : Nat, 0 < m ∧ m ≤ j ∧ j ≤ m+L ∧ IsReturn turn ps m := by
  obtain ⟨f, bound, diff⟩ := boxCodes ht ps cover
  obtain ⟨L, rep⟩ := early_labels f (boxes ps)
  refine ⟨L, fun j hj => ?_⟩
  obtain ⟨i, hi, eq⟩ := rep j (bound j)
  exact ⟨j-i, by omega, by omega, by omega, diff i (j-i) (by rwa [Nat.add_sub_of_le (by omega)])⟩

/-- Chord estimate at any nonnegative integral multiple of a return.
For the circle use the distance from exp(ix) to 1. -/
theorem IsReturn.multiple {turn : R} {ps : List (Phase R)} {m : Nat}
    (ret : IsReturn turn ps m) (cost : R → R)
    (periodic : ∀ x : R, ∀ k : Int, cost (x - (k : R) * turn) = cost x)
    (chord : ∀ x d : R, -d ≤ x → x ≤ d → cost x ≤ d)
    (t : Nat) {p : Phase R} (hp : p ∈ ps) :
    cost (((t * m : Nat) : R) * p.step) ≤ (t : R) * p.width := by
  obtain ⟨k, hl, hr⟩ := ret p hp
  have ht := natCast_nonneg (R := R) (a := t)
  have l := mul_le_mul_of_nonneg_left (le_of_lt hl) ht
  have r := mul_le_mul_of_nonneg_left (le_of_lt hr) ht
  rw [← periodic _ ((t : Int) * k), Ring.intCast_mul, Ring.intCast_natCast,
    Semiring.natCast_mul]
  apply chord <;> grind

/-- Both inequalities of (22) for the very same return. -/
theorem IsReturn.twoShifts {turn : R} {ps : List (Phase R)} {m : Nat}
    (ret : IsReturn turn ps m) (cost : R → R)
    (periodic : ∀ x : R, ∀ k : Int, cost (x - (k : R) * turn) = cost x)
    (chord : ∀ x d : R, -d ≤ x → x ≤ d → cost x ≤ d)
    {p : Phase R} (hp : p ∈ ps) :
    cost ((m : R) * p.step) ≤ p.width ∧
    cost (((2 * m : Nat) : R) * p.step) ≤ 2 * p.width := by
  constructor
  · simpa [Semiring.natCast_one, Semiring.one_mul] using ret.multiple cost periodic chord 1 hp
  · have h := ret.multiple cost periodic chord 2 hp
    grind

/-! ## Box counts for the two precision schedules -/

section Counts

variable {A : Type}

private theorem boxes_append (xs ys : List (Phase A)) :
    boxes (xs ++ ys) = boxes xs * boxes ys := by
  induction xs with
  | nil => simp [boxes]
  | cons p ps ih => rw [List.cons_append, boxes, ih, boxes, Nat.mul_assoc]

private theorem bin_product {ps : List (Phase A)} {d C : Nat}
    (cover : ∀ p ∈ ps, d * p.arcs ≤ C) :
    d ^ ps.length * boxes ps ≤ C ^ ps.length := by
  induction ps with
  | nil => simp [boxes]
  | cons p ps ih =>
    have h := Nat.mul_le_mul (cover p List.mem_cons_self)
      (ih (fun a ha => cover a (List.mem_cons_of_mem _ ha)))
    rw [List.length_cons, Nat.pow_succ, Nat.pow_succ, boxes]
    grind

/-- Common precision in (25). -/
theorem uniformBudget {ps : List (Phase A)} {b : Nat}
    (cover : ∀ p ∈ ps, p.arcs ≤ b) : boxes ps ≤ b ^ ps.length := by
  simpa using bin_product (d := 1) (ps := ps) (C := b) (by simpa using cover)

/-- All bins with indices from zero through n-1. Their order is immaterial
to the simultaneous return condition. -/
def collect (bin : Nat → List (Phase A)) : Nat → List (Phase A)
  | 0 => []
  | n + 1 => bin n ++ collect bin n

/-- To check coverage it suffices to check each bin up to the cutoff. -/
theorem mem_collect {p : Phase A} {bin : Nat → List (Phase A)} {n : Nat} :
    p ∈ collect bin n ↔ ∃ j < n, p ∈ bin j := by
  induction n with
  | zero => simp [collect]
  | succ n ih =>
    rw [collect, List.mem_append, ih]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · exact ⟨n, Nat.lt_succ_self _, h⟩
      · exact ⟨j, by omega, h⟩
    · rintro ⟨j, hj, h⟩
      by_cases hz : j = n
      · exact .inl (hz ▸ h)
      · exact .inr ⟨j, by omega, h⟩

-- A denominator-free Bernoulli estimate at k ≤ n.
private theorem bernoulli (n k : Nat) (hk : k ≤ n) :
    (2*n+1)^k * (2*n-k) ≤ (2*n)^k * (2*n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step : (2*n+1) * (2*n-(k+1)) ≤ 2*n * (2*n-k) := by
      rw [Nat.add_mul, Nat.one_mul, show 2*n-k = 2*n-(k+1)+1 by omega, Nat.mul_succ]
      omega
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_left _ step) ?_
    have := Nat.mul_le_mul_left (2*n) (ih (by omega))
    grind

-- This replaces integration of the logarithmic cost per bin.
private theorem power_step (n : Nat) : (n+1)^n ≤ 4 * n^n := by
  by_cases z : n = 0
  · simp [z]
  have hn : 0 < n := by omega
  have half : (2*n+1)^n ≤ 2 * (2*n)^n := by
    apply Nat.le_of_mul_le_mul_left _ hn
    have h := bernoulli n n (Nat.le_refl _)
    rw [show 2*n-n = n by omega] at h
    grind
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := n) (Nat.mul_pos (by decide : 0 < 4) hn))
  calc
    (4*n)^n * (n+1)^n = (4*n*(n+1))^n := (Nat.mul_pow _ _ _).symm
    _ ≤ ((2*n+1)^2)^n := Nat.pow_le_pow_left (by grind) _
    _ = ((2*n+1)^n)^2 := by rw [← Nat.pow_mul, Nat.mul_comm 2, Nat.pow_mul]
    _ ≤ (2*(2*n)^n)^2 := Nat.pow_le_pow_left half _
    _ = (4*n)^n * (4*n^n) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm n 2, Nat.pow_mul,
        show (2*n)^2 = 4*n*n by grind, Nat.mul_pow (4*n)]
      grind

private theorem weighted_budget (bin : Nat → List (Phase A)) (C u n : Nat)
    (hn : n ≤ C)
    (bounds : ∀ j < n, (bin j).length ≤ u ∧ ∀ p ∈ bin j, (j+1) * p.arcs ≤ C) :
    (n^n)^u * boxes (collect bin n) ≤ ((4*C)^n)^u := by
  induction n with
  | zero => simp [collect, boxes]
  | succ n ih =>
    have prev := ih (by omega) (fun j hj => bounds j (by omega))
    obtain ⟨hlen, hcost⟩ := bounds n (by omega)
    have last : (n+1)^u * boxes (bin n) ≤ C^u := by
      let v := u - (bin n).length
      have hv : u = v + (bin n).length := by
        unfold v
        omega
      rw [hv, Nat.pow_add, Nat.pow_add, Nat.mul_assoc]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hn v) (bin_product hcost)
    rw [collect, boxes_append, Nat.pow_succ, Nat.pow_succ]
    calc
      _ ≤ (4 * n^n * (n+1))^u * (boxes (bin n) * boxes (collect bin n)) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (power_step n)) u)
      _ = 4^u * ((n+1)^u * boxes (bin n)) * ((n^n)^u * boxes (collect bin n)) := by
        rw [Nat.mul_pow, Nat.mul_pow]
        grind
      _ ≤ 4^u * C^u * ((4*C)^n)^u := Nat.mul_le_mul (Nat.mul_le_mul_left _ last) prev
      _ = _ := by rw [← Nat.mul_pow, ← Nat.mul_pow, Nat.mul_comm]

/-- Variable precision in (26). A uniform cap u on the number of occurrences
per bin gives a constant base independent of the number n of bins. -/
theorem adaptiveBudget (bin : Nat → List (Phase A)) (a u n : Nat) (ha : 0 < a)
    (bounds : ∀ j < n, (bin j).length ≤ u ∧ ∀ p ∈ bin j, (j+1) * p.arcs ≤ a*n) :
    boxes (collect bin n) ≤ (4*a)^(n*u) := by
  have hn : n ≤ a*n := by simpa using Nat.mul_le_mul_right n ha
  have h := weighted_budget bin (a*n) u n hn bounds
  rw [← Nat.mul_assoc, Nat.mul_comm (4*a), Nat.mul_pow n, Nat.mul_pow (n^n)] at h
  have hpos : 0 < n^n := by
    cases n with
    | zero => decide
    | succ n => exact Nat.pow_pos (by omega)
  rw [Nat.pow_mul]
  exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos hpos)

end Counts

/-- Convert the tolerance in bin j to the integer cost used in adaptiveBudget.
For j ≤ |γ| < j+1 and n ≥ T the required width is at least (j+1)/n. -/
theorem binCost {p : Phase R} {j n : Nat}
    (wide : ((j+1 : Nat) : R) ≤ (n : R) * p.width)
    (rounding : (p.arcs : R) * p.width ≤ 8) : (j+1) * p.arcs ≤ 8 * n := by
  apply le_of_natCast_le_natCast (R := R)
  have h₁ := mul_le_mul_of_nonneg_right wide (natCast_nonneg (R := R) (a := p.arcs))
  have h₂ := mul_le_mul_of_nonneg_left rounding (natCast_nonneg (R := R) (a := n))
  rw [Semiring.natCast_mul, Semiring.natCast_mul]
  grind

/-! ## From local estimates to strict signs

An integral is used only on its stated domain. Monotonicity can ignore
a fixed exceptional set. In applications take the union of the null sets
of the estimates in use. The functions are functions of log time.
-/

/-- The part of integration used below. For example take the integrable
functions on the line, or a positive weighted sum on a finite set. -/
structure Integral (R : Type) [CommRing R] [LE R] where
  regular : R → Prop
  integrable : (R → R) → Prop
  value : (R → R) → R
  zero : integrable (fun _ => 0) ∧ value (fun _ => 0) = 0
  add : ∀ {f g}, integrable f → integrable g →
    integrable (fun y => f y + g y) ∧ value (fun y => f y + g y) = value f + value g
  scale : ∀ (c : R) {f}, integrable f →
    integrable (fun y => c * f y) ∧ value (fun y => c * f y) = c * value f
  mono : ∀ {f g}, integrable f → integrable g →
    (∀ y, regular y → f y ≤ g y) → value f ≤ value g

open scoped Classical

/-- Restrict to a closed interval and extend by zero. -/
noncomputable def onWindow (a b : R) (f : R → R) (y : R) : R :=
  if a ≤ y ∧ y ≤ b then f y else 0

/-- An integrable minorant of cap times the indicator of E in [a,b].
It may be negative, and its integral is at least gain. -/
def Minorant (I : Integral R) (E : R → Prop) (a b gain cap : R) : Prop :=
  ∃ f, I.integrable f ∧ gain ≤ I.value f ∧
    ∀ y, I.regular y → f y ≤ cap ∧ (0 < f y → a ≤ y ∧ y ≤ b ∧ E y)

variable {I : Integral R} {E : R → Prop} {a b gain cap : R}

/-- Positive mass forces a point off the exceptional set. -/
theorem Minorant.witness (h : Minorant I E a b gain cap) (hg : 0 < gain) :
    ∃ y, a ≤ y ∧ y ≤ b ∧ E y := by
  obtain ⟨f, hf, hm, hpoint⟩ := h
  apply Classical.byContradiction
  intro he
  have hn : I.value f ≤ I.value (fun _ => 0) := by
    apply I.mono hf I.zero.1
    intro y hy
    by_cases hp : 0 < f y
    · exact False.elim (he ⟨y, (hpoint y hy).2 hp⟩)
    · grind
  rw [I.zero.2] at hn
  grind

omit [LawfulOrderLT R] [OrderedRing R] in
/-- Enlarge the time window or the event. -/
theorem Minorant.enlarge {a' b' : R} {E' : R → Prop} (h : Minorant I E a b gain cap)
    (left : a' ≤ a) (right : b ≤ b') (inc : ∀ y, E y → E' y) :
    Minorant I E' a' b' gain cap := by
  obtain ⟨f, hf, hm, hpoint⟩ := h
  refine ⟨f, hf, hm, fun y hy => ⟨(hpoint y hy).1, ?_⟩⟩
  intro hp
  obtain ⟨hl, hr, he⟩ := (hpoint y hy).2 hp
  exact ⟨le_trans left hl, le_trans hr right, inc y he⟩

/-- Single contest in §5.1. Apply this to the score with the desired sign.
The test 2U k P - P² yields length at least 1/(U K²) when U is positive.
U bounds the second moment and K bounds the kernel. -/
theorem singleWindow {U K : R} (hU : 0 < U) (k score : R → R)
    (kernel : ∀ y, I.regular y → 0 ≤ k y ∧ k y ≤ K ∧ (0 < k y → a ≤ y ∧ y ≤ b))
    (prodOK : I.integrable (fun y => k y * score y))
    (sqOK : I.integrable (onWindow a b (fun y => score y ^ 2)))
    (mean : 1 ≤ I.value (fun y => k y * score y))
    (second : I.value (onWindow a b (fun y => score y ^ 2)) ≤ U) :
    Minorant I (fun y => 0 < score y) a b U ((U * K)^2) := by
  obtain ⟨hp, vp⟩ := I.scale (2*U) prodOK
  obtain ⟨he, ve⟩ := I.scale (-1) sqOK
  obtain ⟨hf, vf⟩ := I.add hp he
  refine ⟨_, hf, ?_, ?_⟩
  · rw [vf, vp, ve]
    have := mul_le_mul_of_nonneg_left mean (le_of_lt hU)
    grind
  · intro y hy
    obtain ⟨hk, hK, hs⟩ := kernel y hy
    have hsq : 0 ≤ (U * K)^2 := sq_nonneg
    by_cases hw : a ≤ y ∧ y ≤ b
    · rw [onWindow, ite_eq_left hw]
      have hq : 0 ≤ score y ^ 2 := sq_nonneg
      by_cases pos : 0 < score y
      · have hmul := mul_le_mul_of_nonneg_left hK (le_of_lt (mul_pos hU pos))
        have hdiff : 0 ≤ (score y - U*K)^2 := sq_nonneg
        exact ⟨by grind, fun _ => ⟨hw.1, hw.2, pos⟩⟩
      · have hmul := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_of_lt hU) hk)
          (show score y ≤ 0 by grind)
        grind
    · rw [onWindow, ite_eq_right hw]
      have hz : k y = 0 := by grind
      rw [hz, zero_mul, mul_zero, mul_zero, add_zero]
      exact ⟨hsq, by grind⟩

/-! ## One exceptional set for all comparisons -/

variable {G : Type}

/-- Unnormalized sum over group elements in (28). Real parts suffice
for real comparisons. Shift tags can be included in the index type. -/
def energy (D : G → R → R) (y : R) : List G → R
  | [] => 0
  | g :: gs => D g y ^ 2 + energy D y gs

private theorem energy_nonneg (D : G → R → R) (y : R) (gs : List G) :
    0 ≤ energy D y gs := by
  induction gs with
  | nil => exact le_refl _
  | cons g gs ih =>
    rw [energy]
    have : 0 ≤ D g y ^ 2 := sq_nonneg
    grind

/-- One energy cutoff bounds every coordinate, with no cost per contest. -/
theorem coordinateBound {D : G → R → R} {y : R} {gs : List G}
    (small : energy D y gs < 1) {g : G} (hg : g ∈ gs) : -1 < D g y ∧ D g y < 1 := by
  have sq : D g y ^ 2 < 1 := by
    induction gs with
    | nil => simp at hg
    | cons x xs ih =>
      rw [energy] at small
      rcases List.mem_cons.mp hg with h | h
      · have := energy_nonneg D y xs
        subst x
        grind
      · have : 0 ≤ D x y ^ 2 := sq_nonneg
        exact ih (by grind) h
  have aux : ∀ x : R, x ^ 2 < 1 → x < 1 := by
    intro x hx
    by_cases h : 1 ≤ x
    · have := mul_le_mul_of_nonneg_right h (show 0 ≤ x by grind)
      grind
    · grind
  have := aux (-D g y) (by grind)
  exact ⟨by grind, aux _ sq⟩

/-- Simultaneous signs in §5.2. For each ordered comparison the signed
baseline after the uniform error has margin at least two. The energy
budget is shared. The list of comparisons does not enter the loss. -/
theorem commonWindow (gs : List G) (pairs : List (G × G))
    (D : G → R → R) (score : G × G → R → R) (loss : R)
    (members : ∀ c ∈ pairs, c.1 ∈ gs ∧ c.2 ∈ gs)
    (margin : ∀ y, I.regular y → a ≤ y → y ≤ b → ∀ c ∈ pairs,
      2 + D c.1 y - D c.2 y ≤ score c y)
    (unitOK : I.integrable (onWindow a b (fun _ => 1)))
    (energyOK : I.integrable (onWindow a b (fun y => energy D y gs)))
    (length : I.value (onWindow a b (fun _ => 1)) = b-a)
    (budget : I.value (onWindow a b (fun y => energy D y gs)) ≤ loss) :
    Minorant I (fun y => ∀ c ∈ pairs, 0 < score c y) a b (b-a-loss) 1 := by
  obtain ⟨he, ve⟩ := I.scale (-1) energyOK
  obtain ⟨hf, vf⟩ := I.add unitOK he
  refine ⟨_, hf, ?_, ?_⟩
  · rw [vf, ve, length]
    grind
  · intro y hy
    by_cases hw : a ≤ y ∧ y ≤ b
    · simp only [onWindow, ite_eq_left hw]
      have := energy_nonneg D y gs
      refine ⟨by grind, fun hp => ⟨hw.1, hw.2, ?_⟩⟩
      intro c hc
      have lt : energy D y gs < 1 := by grind
      have left := (coordinateBound lt (members c hc).1).1
      have right := (coordinateBound lt (members c hc).2).2
      have h := margin y hy hw.1 hw.2 c hc
      grind
    · simp only [onWindow, ite_eq_right hw]
      grind

/-! ## Order of the signs and packing in log time -/

variable {turn H r Y : R} {ps : List (Phase R)}

/-- A loss to the right of mH precedes a win to the left of 2mH.
The two offsets may differ. The win need not be the first one. -/
theorem orderedPair {Loss Win : R → Prop} (ht : 0 < turn)
    (cover : ∀ p ∈ ps, p.covers turn) (hr : 0 ≤ r) (gap : 2*r < H)
    (hg : 0 < gain)
    (tests : ∀ m : Nat, 0 < m → IsReturn turn ps m →
      Minorant I Loss ((m : R)*H) ((m : R)*H+r) gain cap ∧
      Minorant I Win (((2*m : Nat) : R)*H-r) (((2*m : Nat) : R)*H) gain cap) :
    ∃ y z, H ≤ y ∧ y < z ∧ z ≤ 2 * (boxes ps : R) * H ∧ Loss y ∧ Win z := by
  obtain ⟨m, hm, hb, ret⟩ := shortReturn ht cover
  obtain ⟨loss, win⟩ := tests m hm ret
  obtain ⟨y, hy, hy', hL⟩ := loss.witness hg
  obtain ⟨z, hz, hz', hW⟩ := win.witness hg
  have hH : 0 ≤ H := by grind
  have lo := mul_le_mul_of_nonneg_right (natCast_le_natCast_of_le 1 m hm) hH
  have hi := mul_le_mul_of_nonneg_right (natCast_le_natCast_of_le _ _ hb) hH
  rw [Semiring.natCast_mul] at hz hz'
  exact ⟨y, z, by grind, by grind, by grind, hL, hW⟩

-- The minorants can be negative off their windows. Only the positive
-- parts must have disjoint supports.
private theorem pack (hH : 0 ≤ H) (gap : 2*r < H) (hc : 0 ≤ cap)
    (ms : List Nat) (inc : ms.Pairwise (· < ·))
    (windows : ∀ m ∈ ms, (m : R)*H+r ≤ Y ∧
      Minorant I E ((m : R)*H-r) ((m : R)*H+r) gain cap)
    (left : ∀ m ∈ ms, a ≤ (m : R)*H-r) :
    Minorant I E a Y ((ms.length : R)*gain) cap := by
  induction ms generalizing a with
  | nil =>
    refine ⟨_, I.zero.1, ?_, fun y _ => ⟨hc, by grind⟩⟩
    rw [List.length_nil, natCast_zero, zero_mul, I.zero.2]
    exact le_refl _
  | cons m ms ih =>
    obtain ⟨lt, rest⟩ := List.pairwise_cons.mp inc
    have next : ∀ j ∈ ms, ((m+1 : Nat) : R)*H-r ≤ (j : R)*H-r := by
      intro j hj
      have := mul_le_mul_of_nonneg_right (natCast_le_natCast_of_le (m+1) j (lt j hj)) hH
      grind
    have tail := ih rest (fun j hj => windows j (List.mem_cons_of_mem _ hj)) next
    obtain ⟨upper, head⟩ := windows m List.mem_cons_self
    have lower := left m List.mem_cons_self
    obtain ⟨f, hf, vf, pf⟩ := head
    obtain ⟨g, hg, vg, pg⟩ := tail
    obtain ⟨hok, hv⟩ := I.add hf hg
    refine ⟨_, hok, ?_, ?_⟩
    · rw [hv, List.length_cons, natCast_succ]
      grind
    · intro y hy
      obtain ⟨cf, sf⟩ := pf y hy
      obtain ⟨cg, sg⟩ := pg y hy
      rw [natCast_succ] at sg
      by_cases pos : 0 < f y
      · obtain ⟨l, u, e⟩ := sf pos
        have : g y ≤ 0 := by grind
        exact ⟨by grind, fun _ => ⟨le_trans lower l, le_trans u upper, e⟩⟩
      · refine ⟨by grind, fun hp => ?_⟩
        obtain ⟨l, u, e⟩ := sg (by grind)
        exact ⟨by grind, u, e⟩

/-- Indicator of the event up to log time Y, starting at zero. -/
noncomputable def observed (E : R → Prop) (Y y : R) : R :=
  if 0 ≤ y ∧ y ≤ Y ∧ E y then 1 else 0

/-- Turn the lower test into a bound on actual sign measure. -/
theorem Minorant.mass (h : Minorant I E 0 Y gain cap)
    (ok : I.integrable (observed E Y)) :
    gain ≤ cap * I.value (observed E Y) := by
  obtain ⟨f, hf, hv, pf⟩ := h
  obtain ⟨hg, vg⟩ := I.scale cap ok
  rw [← vg]
  apply le_trans hv
  apply I.mono hf hg
  intro y hy
  obtain ⟨cf, sf⟩ := pf y hy
  by_cases pos : 0 ≤ y ∧ y ≤ Y ∧ E y
  · rw [observed, ite_eq_left pos, mul_one]
    exact cf
  · rw [observed, ite_eq_right pos, mul_zero]
    grind

/-- Packing with a possibly delayed start. The skip parameter counts
initial indices where the analytic estimates need not yet hold. -/
theorem returnMassAfter (skip : Nat) (ht : 0 < turn) (cover : ∀ p ∈ ps, p.covers turn)
    (hr : 0 ≤ r) (gap : 2*r < H) (start : r ≤ Y)
    (finite : ∃ n : Nat, Y-r < (n : R)*H)
    (hg : 0 ≤ gain) (hc : 0 ≤ cap) (ok : I.integrable (observed E Y))
    (tests : ∀ m : Nat, skip < m → IsReturn turn ps m →
      Minorant I E ((m : R)*H-r) ((m : R)*H+r) gain cap) :
    (Y-r-(boxes ps : R)*H*((skip : R)+1))*gain ≤
      (boxes ps : R)*H*cap * I.value (observed E Y) := by
  obtain ⟨n, hn⟩ := finite
  obtain ⟨N, _, low, high⟩ := locate n (by grind) hn
  obtain ⟨ms, inc, hits, size⟩ := lateBlock ht cover N skip
  have hH : 0 ≤ H := by grind
  have upper : ∀ m ∈ ms, (m : R)*H+r ≤ Y ∧
      Minorant I E ((m : R)*H-r) ((m : R)*H+r) gain cap := by
    intro m hm
    obtain ⟨pos, small, hit⟩ := hits m hm
    have := mul_le_mul_of_nonneg_right (natCast_le_natCast_of_le _ _ small) hH
    exact ⟨by grind, tests m pos hit⟩
  have lower : ∀ m ∈ ms, 0 ≤ (m : R)*H-r := by
    intro m hm
    have hpos : 1 ≤ m := Nat.le_trans (Nat.succ_pos _) (hits m hm).1
    have := mul_le_mul_of_nonneg_right (natCast_le_natCast_of_le 1 m hpos) hH
    grind
  have mass := (pack hH gap hc ms inc upper lower).mass ok
  have stop := mul_le_mul_of_nonneg_right (natCast_le_natCast_of_le _ _ size) hH
  rw [Semiring.natCast_mul, natCast_succ, Semiring.natCast_add, natCast_succ] at stop
  have span : Y-r-(boxes ps : R)*H*((skip : R)+1) ≤
      (boxes ps : R)*H*(ms.length : R) := by grind
  have time := mul_le_mul_of_nonneg_right span hg
  have total := mul_le_mul_of_nonneg_left mass (mul_nonneg natCast_nonneg hH :
    0 ≤ (boxes ps : R)*H)
  grind

/-- Finite prefix bound for either strict sign. This retains the additive
loss of one box count in time units. The only large-time hypothesis is
a finite upper bound on (Y-r)/H. No doubled centres enter the packing. -/
theorem returnMass (ht : 0 < turn) (cover : ∀ p ∈ ps, p.covers turn)
    (hr : 0 ≤ r) (gap : 2*r < H) (start : r ≤ Y)
    (finite : ∃ n : Nat, Y-r < (n : R)*H)
    (hg : 0 ≤ gain) (hc : 0 ≤ cap) (ok : I.integrable (observed E Y))
    (tests : ∀ m : Nat, 0 < m → IsReturn turn ps m →
      Minorant I E ((m : R)*H-r) ((m : R)*H+r) gain cap) :
    (Y-r-(boxes ps : R)*H)*gain ≤ (boxes ps : R)*H*cap * I.value (observed E Y) := by
  simpa [natCast_zero, AddCommMonoid.zero_add, mul_one] using
    returnMassAfter 0 ht cover hr gap start finite hg hc ok tests

/-- Simultaneous prefix bound from the energy estimate (28) on one
side of every return. Use [l,u] inside [-r,r] for the signed offsets.
The number of comparisons appears only in the event and pointwise inputs. -/
theorem commonMass (ht : 0 < turn) (cover : ∀ p ∈ ps, p.covers turn)
    (hr : 0 ≤ r) (gap : 2*r < H) (start : r ≤ Y)
    (finite : ∃ n : Nat, Y-r < (n : R)*H)
    {l u loss : R} (hl : -r ≤ l) (hu : u ≤ r) (room : loss ≤ u-l)
    (gs : List G) (pairs : List (G × G)) (D : Nat → G → R → R)
    (score : G × G → R → R)
    (members : ∀ c ∈ pairs, c.1 ∈ gs ∧ c.2 ∈ gs)
    (ok : I.integrable (observed (fun y => ∀ c ∈ pairs, 0 < score c y) Y))
    (localBounds : ∀ m : Nat, 0 < m → IsReturn turn ps m →
      let a := (m : R)*H + l
      let b := (m : R)*H + u
      let unit := onWindow a b (fun _ => 1)
      let err := onWindow a b (fun y => energy (D m) y gs)
      (∀ y, I.regular y → a ≤ y → y ≤ b → ∀ c ∈ pairs,
        2 + D m c.1 y - D m c.2 y ≤ score c y) ∧
      I.integrable unit ∧ I.integrable err ∧ I.value unit = b-a ∧ I.value err ≤ loss) :
    (Y-r-(boxes ps : R)*H)*(u-l-loss) ≤ (boxes ps : R)*H *
      I.value (observed (fun y => ∀ c ∈ pairs, 0 < score c y) Y) := by
  have gain : 0 ≤ u-l-loss := by grind
  have cap : (0 : R) ≤ 1 := le_of_lt zero_lt_one
  have h := returnMass ht cover hr gap start finite gain cap ok
  rw [mul_one] at h
  apply h
  intro m hm ret
  obtain ⟨margin, unitOK, errOK, len, budget⟩ := localBounds m hm ret
  have test := commonWindow gs pairs (D m) score loss members margin unitOK errOK len budget
  rw [show (m : R)*H+u-((m : R)*H+l) = u-l by grind] at test
  exact test.enlarge (by grind) (by grind) (fun _ e => e)

/-! ## Smoothing a finite list of frequencies -/

/-- Elementary input about a rotation. Use cosine, sine and chord length
at an angle in radians. Only the chord length needs a periodicity law. -/
structure Circle (R : Type) [CommRing R] [LE R] (turn : R) where
  re : R → R
  im : R → R
  chord : R → R
  periodic : ∀ x : R, ∀ k : Int, chord (x - (k : R) * turn) = chord x
  short : ∀ x d : R, -d ≤ x → x ≤ d → chord x ≤ d
  nonneg : ∀ x, 0 ≤ chord x
  norm : ∀ x, (1 - re x)^2 + im x ^ 2 = chord x ^ 2

/-- One signed complex coefficient after smoothing, with a bound on its
modulus. Distinct occurrences can have identical phase data. -/
structure Wave (R : Type) where
  phase : Phase R
  re : R
  im : R
  bound : R

/-- The contribution to the real part after m steps. -/
def Wave.shift (c : Circle R turn) (m : Nat) (w : Wave R) : R :=
  w.re * c.re ((m : R) * w.phase.step) - w.im * c.im ((m : R) * w.phase.step)

/-- Modulus bound before applying the phase tolerance. -/
def Wave.bounded (w : Wave R) : Prop :=
  0 ≤ w.bound ∧ w.re ^ 2 + w.im ^ 2 ≤ w.bound ^ 2

/-- Allowance in the smoothed mean for one occurrence at the first shift. -/
def Wave.allowance (w : Wave R) : R := w.bound * w.phase.width

/-- Counting sum over the retained occurrences. -/
def waveSum (ws : List (Wave R)) (f : Wave R → R) : R :=
  match ws with
  | [] => 0
  | w :: rest => f w + waveSum rest f

private theorem plane_bound {x y a u v d : R} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (h : x^2 + y^2 ≤ a^2) (e : u^2 + v^2 = d^2) : x*u + y*v ≤ a*d := by
  have sq : (x*u + y*v)^2 ≤ (a*d)^2 := by
    have hn : 0 ≤ (x*v-y*u)^2 := sq_nonneg
    have hmul := mul_le_mul_of_nonneg_right h (sq_nonneg (a := d))
    calc
      _ ≤ (x*u + y*v)^2 + (x*v - y*u)^2 := by grind
      _ = (x^2 + y^2) * (u^2 + v^2) := by grind
      _ = (x^2 + y^2) * d^2 := by rw [e]
      _ ≤ a^2 * d^2 := hmul
      _ = (a*d)^2 := by grind
  have nn := mul_nonneg ha hd
  by_cases le : x*u + y*v ≤ a*d
  · exact le
  · have pos := mul_pos (show 0 < x*u + y*v - a*d by grind)
      (show 0 < x*u + y*v + a*d by grind)
    grind

/-- Total loss in the low part, using only the individual modulus bounds.
The same return works for every choice of coefficients on these phases. -/
theorem IsReturn.lowChange {ws : List (Wave R)} {m : Nat}
    (ret : IsReturn turn (ws.map Wave.phase) m) (c : Circle R turn)
    (bounds : ∀ w ∈ ws, w.bounded) (t : Nat) :
    waveSum ws Wave.re ≤ waveSum ws (Wave.shift c (t*m)) +
      (t : R) * waveSum ws Wave.allowance := by
  induction ws with
  | nil => simp [waveSum, mul_zero, add_zero]
  | cons w ws ih =>
    have tail : IsReturn turn (ws.map Wave.phase) m :=
      fun p hp => ret p (List.mem_cons_of_mem _ hp)
    have rest := ih tail (fun a ha => bounds a (List.mem_cons_of_mem _ ha))
    obtain ⟨ha, hw⟩ := bounds w List.mem_cons_self
    let x := ((t*m : Nat) : R) * w.phase.step
    have near : c.chord x ≤ (t : R) * w.phase.width :=
      ret.multiple c.chord c.periodic c.short t List.mem_cons_self
    have coeff := plane_bound ha (c.nonneg x) hw (c.norm x)
    have cost := mul_le_mul_of_nonneg_left near ha
    have one : w.re ≤ Wave.shift c (t*m) w + (t : R) * w.allowance := by
      change w.re ≤ (w.re * c.re x - w.im * c.im x) + (t : R) * (w.bound * w.phase.width)
      grind
    rw [waveSum, waveSum, waveSum]
    grind

/-- Apply the starting margin, the two truncation errors and the uniform
comparison with prime counts. Use t equal to one or two in §5.1. -/
theorem IsReturn.shiftedMean {ws : List (Wave R)} {m : Nat}
    (ret : IsReturn turn (ws.map Wave.phase) m) (c : Circle R turn)
    (bounds : ∀ w ∈ ws, w.bounded) (t : Nat) {M C tail mean : R}
    (base : M ≤ waveSum ws Wave.re + tail)
    (margin : 1 + C + 2*tail + (t : R) * waveSum ws Wave.allowance ≤ M)
    (approx : waveSum ws (Wave.shift c (t*m)) ≤ mean + C + tail) :
    1 ≤ mean := by
  have := ret.lowChange c bounds t
  grind

/-- Single-contest prefix bound. All analytic bounds here are for the
origin or for arbitrary positive translates. The good translates and
the sign measure are deduced. K bounds the kernel and U the local
second moment. For a loss use the negative of the normalized score. -/
theorem singleMass (ht : 0 < turn) (c : Circle R turn) (ws : List (Wave R))
    (cover : ∀ p ∈ ws.map Wave.phase, p.covers turn)
    (bounds : ∀ w ∈ ws, w.bounded) {M C tail U K : R} (hU : 0 < U)
    (base : M ≤ waveSum ws Wave.re + tail)
    (margin : 1 + C + 2*tail + waveSum ws Wave.allowance ≤ M)
    (hr : 0 ≤ r) (gap : 2*r < H) (start : r ≤ Y)
    (finite : ∃ n : Nat, Y-r < (n : R)*H)
    (score : R → R) (k : Nat → R → R)
    (ok : I.integrable (observed (fun y => 0 < score y) Y))
    (kernel : ∀ m : Nat, 0 < m → ∀ y, I.regular y →
      0 ≤ k m y ∧ k m y ≤ K ∧ (0 < k m y → (m : R)*H-r ≤ y ∧ y ≤ (m : R)*H+r))
    (prodOK : ∀ m : Nat, 0 < m → I.integrable (fun y => k m y * score y))
    (moments : ∀ m : Nat, 0 < m →
      let e := onWindow ((m : R)*H-r) ((m : R)*H+r) (fun y => score y ^ 2)
      I.integrable e ∧ I.value e ≤ U)
    (approx : ∀ m : Nat, 0 < m → waveSum ws (Wave.shift c m) ≤
      I.value (fun y => k m y * score y) + C + tail) :
    let B := (boxes (ws.map Wave.phase) : R)
    (Y-r-B*H)*U ≤ B*H*(U*K)^2 * I.value (observed (fun y => 0 < score y) Y) := by
  apply returnMass ht cover hr gap start finite (le_of_lt hU) sq_nonneg ok
  intro m hm ret
  have mean : 1 ≤ I.value (fun y => k m y * score y) := by
    apply ret.shiftedMean c bounds 1 base
    · rwa [natCast_one, one_mul]
    · rw [Nat.one_mul]
      exact approx m hm
  exact singleWindow hU (k m) score (kernel m hm) (prodOK m hm)
    (moments m hm).1 mean (moments m hm).2

end ChebotarevLeads
