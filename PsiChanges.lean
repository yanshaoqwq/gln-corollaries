import Init

/-!
# Finite estimates for the Chebyshev sign test

The input on frequencies is a bound on each integer coefficient of a
relation. We use it both for the constant mode and for a weighted sum
over arbitrary finite families of resonances. The sampling and sign
estimates are independent of that input.

Only ordered field arithmetic and finite lists are used. No particular
frequencies, special functions, integration or limits are constructed.
-/

set_option autoImplicit false
namespace PsiChanges

open Std Lean.Grind
open Semiring CommSemiring OrderedAdd OrderedRing Field.IsOrdered

attribute [local instance] Semiring.natCast Ring.intCast

variable {R ι α : Type} [Field R]

/-- A finite sum, retaining repeated observations. -/
def total (xs : List α) (f : α → R) : R :=
  xs.foldr (fun x s => f x + s) 0

/-- A finite product in the given coordinate order. -/
def product (xs : List α) (f : α → R) : R :=
  xs.foldr (fun x s => f x * s) 1

@[simp] private theorem total_nil (f : α → R) : total [] f = 0 := rfl

@[simp] private theorem total_cons (x : α) (xs : List α) (f : α → R) :
    total (x :: xs) f = f x + total xs f := rfl

@[simp] private theorem product_nil (f : α → R) : product [] f = 1 := rfl

@[simp] private theorem product_cons (x : α) (xs : List α) (f : α → R) :
    product (x :: xs) f = f x * product xs f := rfl

private theorem total_add (xs : List α) (f g : α → R) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp [add_zero]
  | cons x xs ih => simp only [total_cons, ih]; grind

private theorem total_right (xs : List α) (f : α → R) (a : R) :
    total xs (fun x => f x * a) = total xs f * a := by
  induction xs with
  | nil => simp [zero_mul]
  | cons x xs ih => rw [total_cons, ih, total_cons, right_distrib]

private theorem total_left (xs : List α) (f : α → R) (a : R) :
    total xs (fun x => a * f x) = a * total xs f := by
  induction xs with
  | nil => simp [mul_zero]
  | cons x xs ih => rw [total_cons, ih, total_cons, left_distrib]

private theorem total_vanish {xs : List α} {f : α → R} (h : ∀ x ∈ xs, f x = 0) :
    total xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [total_cons, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),
      add_zero]

/-! ## Two uses of bounded independence -/

/-- Frequency of a monomial with integer exponents. -/
def frequency {n : Nat} (γ : Fin n → R) (k : Fin n → Int) : R :=
  total (List.finRange n) (fun i => (k i : R) * γ i)

/-- Condition (B) with variable dimension and coefficient bound. -/
def Independent {n : Nat} (γ : Fin n → R) (m : Nat) : Prop :=
  ∀ k : Fin n → Int, (∀ i, (k i).natAbs ≤ m) →
    frequency γ k = 0 → k = fun _ => 0

variable {n : Nat} {γ : Fin n → R}

/-- Subtraction is coordinatewise, so the relevant box size is its diameter. -/
theorem frequency_sub (γ : Fin n → R) (k l : Fin n → Int) :
    frequency γ (fun i => k i - l i) = frequency γ k - frequency γ l := by
  unfold frequency
  induction List.finRange n with
  | nil => simp only [total_nil]; grind
  | cons i is ih => simp only [total_cons, Ring.intCast_sub]; grind

/-- The finite mean calculation in (5). The list of modes contains zero
once. The multiplier is the supplied monomial mean, normalized at zero
and vanishing at nonzero frequency. No rule for other resonances is needed. -/
theorem constant_mode {m : Nat} (hB : Independent γ m)
    (ks : List (Fin n → Int)) (nd : ks.Nodup) (zero : (fun _ => 0) ∈ ks)
    (cut : ∀ k ∈ ks, ∀ i, (k i).natAbs ≤ m)
    {S : Type} [Field S] (c : Fin n → Int → S) (μ : (Fin n → Int) → S)
    (unit : μ (fun _ => 0) = 1)
    (orth : ∀ k ∈ ks, frequency γ k ≠ 0 → μ k = 0) :
    total ks (fun k => μ k * product (List.finRange n) (fun i => c i (k i))) =
      product (List.finRange n) (fun i => c i 0) := by
  let term := fun k => μ k * product (List.finRange n) (fun i => c i (k i))
  have vanish (k) (hk : k ∈ ks) (ne : k ≠ fun _ => 0) : term k = 0 := by
    have hf : frequency γ k ≠ 0 := fun h => ne (hB k (cut k hk) h)
    unfold term
    rw [orth k hk hf, zero_mul]
  have atZero : term (fun _ => 0) = product (List.finRange n) (fun i => c i 0) := by
    unfold term
    rw [unit, one_mul]
  rw [← atZero]
  change total ks term = _
  clear cut orth atZero
  induction ks with
  | nil => simp at zero
  | cons k ks ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have rest (l) (hl : l ∈ ks) := vanish l (List.mem_cons_of_mem _ hl)
    rw [total_cons]
    rcases List.mem_cons.mp zero with eq | hz
    · subst k
      have h : ∀ l ∈ ks, term l = 0 := by
        intro l hl
        exact rest l hl (by intro h; rw [h] at hl; contradiction)
      rw [total_vanish h, add_zero]
    · have ne : k ≠ fun _ => 0 := fun h => fresh (h.symm ▸ hz)
      rw [vanish k List.mem_cons_self ne, ih tail hz rest]
      grind

/-- Block zero is [-r,r]. Adjacent blocks on both sides have length 2r+1. -/
def block (r : Nat) (k : Int) : Int := (k + r) / (2 * (r : Int) + 1)

/-- Both endpoints of each translated block are included. -/
theorem block_bounds (r : Nat) (k : Int) :
    let center := (2 * (r : Int) + 1) * block r k
    center - r ≤ k ∧ k ≤ center + r := by
  have h : 0 < 2 * (r : Int) + 1 := by omega
  have := Int.emod_add_mul_ediv (k + r) (2 * (r : Int) + 1)
  have := Int.emod_lt_of_pos (k + r) h
  have := Int.emod_nonneg (k + r) (show 2 * (r : Int) + 1 ≠ 0 by omega)
  unfold block
  omega

/-- Equal block labels and equal frequencies force equality under (B).
The individual orders need not be bounded. -/
theorem box_unique {r : Nat} (hB : Independent γ (2*r))
    {k l : Fin n → Int} (h : frequency γ k = frequency γ l)
    (box : ∀ i, block r (k i) = block r (l i)) : k = l := by
  have hd : ∀ i, (k i - l i).natAbs ≤ 2*r := by
    intro i
    have hk := block_bounds r (k i)
    have hl := block_bounds r (l i)
    rw [box i] at hk
    omega
  have hz := hB _ hd (by rw [frequency_sub, h]; grind)
  funext i
  have hi := congrFun hz i
  omega

/-! ## Finite sums over product boxes -/

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

omit [LawfulOrderLT R] in
private theorem total_nonneg {xs : List α} {f : α → R}
    (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ total xs f := by
  induction xs with
  | nil => exact le_refl _
  | cons x xs ih =>
    have ha := add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
    rwa [add_zero] at ha

omit [LawfulOrderLT R] in
private theorem total_mono {xs : List α} {f g : α → R}
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact le_refl _
  | cons x xs ih =>
    exact add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem product_nonneg {xs : List α} {f : α → R}
    (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ product xs f := by
  induction xs with
  | nil => simp only [product_nil]; grind
  | cons x xs ih =>
    exact mul_nonneg (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem one_term {xs : List α} {f : α → R} (h : ∀ x, 0 ≤ f x)
    {x : α} (hx : x ∈ xs) : f x ≤ total xs f := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [total_cons]
    rcases List.mem_cons.mp hx with rfl | h'
    · have := total_nonneg (xs := ys) (f := f) (fun z _ => h z)
      grind
    · have := ih h'
      have := h y
      grind

private theorem split_boxes (xs : List α) (bs : List Int) (tag : α → Int)
    (f : α → R) (hf : ∀ x, 0 ≤ f x) (cover : ∀ x ∈ xs, tag x ∈ bs) :
    total xs f ≤ total bs (fun b => total (xs.filter (fun x => tag x == b)) f) := by
  induction xs with
  | nil =>
    rw [total_nil]
    apply total_nonneg
    intro b _
    simp
  | cons x xs ih =>
    let unit := fun b => if tag x == b then f x else 0
    have hu : f x ≤ total bs unit := by
      have nn : ∀ b, 0 ≤ unit b := by
        intro b
        unfold unit
        split
        · exact hf x
        · exact le_refl _
      simpa [unit] using one_term nn (cover x List.mem_cons_self)
    have ht := ih fun y hy => cover y (List.mem_cons_of_mem _ hy)
    refine le_trans (add_le_add hu ht) ?_
    rw [← total_add]
    apply total_mono
    intro b _
    unfold unit
    rw [List.filter_cons]
    split <;> grind [total_cons]

/-- A finite sum of products is bounded by the product of the sums of
block majorants. The labels separate rows only when taken together.
The lists of labels may overcount, which allows a common cutoff. -/
theorem product_packing (axes : List ι) (xs : List α) (nd : xs.Nodup)
    (tag : ι → α → Int) (bs : ι → List Int)
    (a : ι → α → R) (w : ι → Int → R)
    (nn : ∀ i x, 0 ≤ a i x) (wn : ∀ i b, 0 ≤ w i b)
    (dom : ∀ i x, a i x ≤ w i (tag i x))
    (cover : ∀ i, ∀ x ∈ xs, tag i x ∈ bs i)
    (sep : ∀ x ∈ xs, ∀ y ∈ xs, (∀ i ∈ axes, tag i x = tag i y) → x = y) :
    total xs (fun x => product axes (fun i => a i x)) ≤
      product axes (fun i => total (bs i) (w i)) := by
  induction axes generalizing xs with
  | nil =>
    cases xs with
    | nil => simp only [total_nil, product_nil]; grind
    | cons x xs =>
      cases xs with
      | nil => simp [add_zero]
      | cons y ys =>
        have h := sep x (by simp) y (by simp) (by simp)
        exact False.elim ((List.nodup_cons.mp nd).1 (by simp [h]))
  | cons i is ih =>
    rw [product_cons]
    refine le_trans (split_boxes xs (bs i) (tag i) _
      (fun x => product_nonneg fun j _ => nn j x) (cover i)) ?_
    rw [← total_right]
    apply total_mono
    intro b _
    let ys := xs.filter (fun x => tag i x == b)
    have mem {x} (hx : x ∈ ys) : x ∈ xs ∧ tag i x = b := by
      simpa [ys] using hx
    have tail := ih ys (nd.sublist (List.filter_sublist))
      (fun j x hx => cover j x (mem hx).1) (by
        intro x hx y hy same
        apply sep x (mem hx).1 y (mem hy).1
        intro j hj
        rcases List.mem_cons.mp hj with rfl | h
        · exact (mem hx).2.trans (mem hy).2.symm
        · exact same j h)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left tail (wn i b))
    rw [← total_left]
    apply total_mono
    intro x hx
    rw [product_cons]
    have h := dom i x
    rw [(mem hx).2] at h
    exact mul_le_mul_of_nonneg_right h (product_nonneg fun j _ => nn j x)

/-! ## The axis charge in (6) -/

/-- Labels from -N through N, paired by distance from the central block. -/
def labels : Nat → List Int
  | 0 => [0]
  | N + 1 => (↑(N+1) : Int) :: -(↑(N+1) : Int) :: labels N

private theorem mem_labels {b : Int} {N : Nat} (h : b.natAbs ≤ N) : b ∈ labels N := by
  induction N with
  | zero => simp [labels, show b = 0 by omega]
  | succ N ih =>
    simp only [labels, List.mem_cons]
    by_cases h' : b.natAbs ≤ N
    · exact Or.inr (Or.inr (ih h'))
    · omega

/-- The first absolute order in the j-th positive or negative block is
41 + 81(j - 1). The second inequality suffices for the geometric sum. -/
theorem outer_order (k : Int) (h : 0 < (block 40 k).natAbs) :
    41 + 81 * ((block 40 k).natAbs - 1) ≤ k.natAbs ∧
    40 + (block 40 k).natAbs ≤ k.natAbs := by
  have := block_bounds 40 k
  omega

/-- p pairs of outer blocks are charged at the uniform ceiling L.
For the rest we keep only unit spacing in the exponent. -/
def charge (p : Nat) (L : R) (b : Int) : R :=
  if b.natAbs ≤ p then L else (17/25 : R) ^ (40 + b.natAbs)

/-- One factor in the product used for the large frequency cells. -/
def axisBound (p : Nat) (L : R) : R :=
  (1 + 2 * (p : R)) * L + 20/1000000

private theorem power_nn {x : R} (h : 0 ≤ x) (j : Nat) : 0 ≤ x^j := by
  induction j with
  | zero => rw [pow_zero]; grind
  | succ j ih => rw [pow_succ]; exact mul_nonneg ih h

private theorem power_decreasing {x : R} (h : 0 ≤ x) (u : x ≤ 1)
    {i j : Nat} (le : i ≤ j) : x^j ≤ x^i := by
  induction j with
  | zero => rw [show i = 0 by omega]; exact le_refl _
  | succ j ih =>
    by_cases he : i = j + 1
    · rw [he]; exact le_refl _
    have step := mul_le_mul_of_nonneg_left u (power_nn h j)
    rw [mul_one] at step
    rw [pow_succ]
    exact le_trans step (ih (by omega))

private theorem charge_nn {L : R} (h : 0 ≤ L) (p : Nat) (b : Int) :
    0 ≤ charge p L b := by
  unfold charge
  split
  · exact h
  · exact power_nn (by grind) _

/-- The stopping order and a geometric bound for individual coefficients
suffice to dominate all members of a block. -/
theorem order_charge {p : Nat} {L : R} {k : Int} {a : R} (h : a ≤ L)
    (tail : 41 + 81*p ≤ k.natAbs → a ≤ (17/25 : R)^k.natAbs) :
    a ≤ charge p L (block 40 k) := by
  unfold charge
  split
  · exact h
  · obtain ⟨start, slow⟩ := outer_order k (by omega)
    exact le_trans (tail (by omega)) (power_decreasing (by grind) (by grind) slow)

private theorem partial_charge (p N : Nat) (L : R) :
    total (labels N) (charge p L) + 25/4 * (17/25 : R)^(41+N) ≤
      (1 + 2 * ((min p N : Nat) : R)) * L + 25/4 * (17/25 : R)^41 := by
  induction N with
  | zero =>
    simp [labels, charge]
    grind
  | succ N ih =>
    rw [labels, total_cons, total_cons, show 41 + (N+1) = 41+N+1 by omega,
      pow_succ (17/25 : R) (41+N)]
    have hn := power_nn (show (0 : R) ≤ 17/25 by grind) (41+N)
    by_cases hN : N+1 ≤ p
    · rw [Nat.min_eq_right hN]
      rw [Nat.min_eq_right (by omega : N ≤ p)] at ih
      simp only [charge, Int.natAbs_neg, Int.natAbs_natCast, ite_eq_left hN]
      rw [natCast_succ]
      grind
    · rw [Nat.min_eq_left (by omega : p ≤ N+1)]
      rw [Nat.min_eq_left (by omega : p ≤ N)] at ih
      simp only [charge, Int.natAbs_neg, Int.natAbs_natCast, ite_eq_right hN,
        show 40 + (N + 1) = 41 + N by omega]
      grind

/-- A uniform bound for every finite cutoff, including the two tails.
The omitted geometric remainder is nonnegative. -/
theorem axis_sum (p N : Nat) {L : R} (h : 0 ≤ L) :
    total (labels N) (charge p L) ≤ axisBound p L := by
  have hs := partial_charge p N L
  have hn := power_nn (show (0 : R) ≤ 17/25 by grind) (41+N)
  have hm : ((min p N : Nat) : R) ≤ (p : R) := by
    exact natCast_le_natCast_of_le _ _ (Nat.min_le_left p N)
  have hl := mul_le_mul_of_nonneg_right hm h
  have hg : 25/4 * (17/25 : R)^41 < 20/1000000 := by grind
  unfold axisBound
  grind

private theorem product_mono {xs : List α} {f g : α → R}
    (nn : ∀ x, 0 ≤ f x) (h : ∀ x, f x ≤ g x) : product xs f ≤ product xs g := by
  induction xs with
  | nil => exact le_refl _
  | cons x xs ih =>
    rw [product_cons, product_cons]
    exact le_trans (mul_le_mul_of_nonneg_right (h x) (product_nonneg fun i _ => nn i))
      (mul_le_mul_of_nonneg_left ih (le_trans (nn x) (h x)))

private def radius (xs : List α) (f : α → Int) : Nat :=
  xs.foldr (fun x m => max (f x).natAbs m) 0

private theorem radius_le {xs : List α} (f : α → Int) {x : α} (hx : x ∈ xs) :
    (f x).natAbs ≤ radius xs f := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    change _ ≤ max (f y).natAbs (radius ys f)
    rcases List.mem_cons.mp hx with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- Finite form of the product estimate in (6). One can use any number of
coordinates subject to the same coefficient bound. No restriction on the
size of a resonant order is imposed. -/
theorem resonance_sum (hB : Independent γ 80)
    (ks : List (Fin n → Int)) (nd : ks.Nodup) (res : ∀ k ∈ ks, frequency γ k = 0)
    (a : Fin n → Int → R) (L : Fin n → R) (p : Fin n → Nat)
    (nn : ∀ i k, 0 ≤ a i k) (env : ∀ i k, a i k ≤ L i)
    (tail : ∀ i k, 41 + 81 * p i ≤ k.natAbs → a i k ≤ (17/25 : R)^k.natAbs) :
    total ks (fun k => product (List.finRange n) (fun i => a i (k i))) ≤
      product (List.finRange n) (fun i => axisBound (p i) (L i)) := by
  let tag := fun (i : Fin n) (k : Fin n → Int) => block 40 (k i)
  let bs := fun i => labels (radius ks (tag i))
  have pos (i) := le_trans (nn i 0) (env i 0)
  have pack := product_packing (List.finRange n) ks nd tag bs
    (fun i k => a i (k i)) (fun i => charge (p i) (L i))
    (fun i k => nn i (k i)) (fun i => charge_nn (pos i) (p i))
    (fun i k => order_charge (env i (k i)) (tail i (k i)))
    (fun i _ hk => mem_labels (radius_le (tag i) hk)) (by
      intro k hk l hl same
      exact box_unique (r := 40) hB ((res k hk).trans (res l hl).symm)
        (fun i => same i (List.mem_finRange i)))
  exact le_trans pack (product_mono
    (fun i => total_nonneg (fun b _ => charge_nn (pos i) (p i) b))
    (fun i => axis_sum (p i) _ (pos i)))

private theorem power_mono {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) (j : Nat) :
    a^j ≤ b^j := by
  induction j with
  | zero => rw [pow_zero, pow_zero]; exact le_refl _
  | succ j ih =>
    rw [pow_succ, pow_succ]
    exact le_trans (mul_le_mul_of_nonneg_right ih ha)
      (mul_le_mul_of_nonneg_left hab (power_nn (le_trans ha hab) j))


private theorem power_strict {a b : R} (ha : 0 ≤ a) (hab : a < b) (j : Nat) :
    a^(j+1) < b^(j+1) := by
  have pos : 0 < b^j := by
    induction j with
    | zero => rw [pow_zero]; grind
    | succ j ih => rw [pow_succ]; exact mul_pos ih (by grind)
  rw [pow_succ, pow_succ]
  have h := mul_le_mul_of_nonneg_right (power_mono ha (show a ≤ b by grind) j) ha
  have h' := (mul_lt_mul_iff_of_pos_left pos).mpr hab
  exact lt_of_le_of_lt h h'


/-! ## From the factorial estimate to geometric decay -/

/-- Factorial in the scalar field, including the empty product. -/
def factorial : Nat → R
  | 0 => 1
  | j+1 => ((j : R) + 1) * factorial j

-- This polynomial divided by 96 majorizes successive products of
-- 1+t up to total increment 1. The coefficient of degree five leaves
-- a nonnegative first-order remainder x^4 (1-x) t.
private def majorant (x : R) : R := 96 + 96*x + 48*x^2 + 16*x^3 + 4*x^4 + x^5

private theorem majorant_step {x t : R} (hx : 0 ≤ x) (h : x ≤ 1) (ht : 0 ≤ t) :
    majorant x * (1+t) ≤ majorant (x+t) := by
  have x2 := power_nn hx 2
  have x3 := power_nn hx 3
  have lin := mul_nonneg (mul_nonneg (power_nn hx 4) (show 0 ≤ 1-x by grind)) ht
  have a := mul_nonneg ht (show 0 ≤ 4+5*x+t by grind)
  have b := mul_nonneg ht (show 0 ≤ 16+16*x+10*x^2+t*(4+5*x+t) by grind)
  have rem := mul_nonneg (power_nn ht 2)
    (show 0 ≤ 48+48*x+24*x^2+10*x^3+t*(16+16*x+10*x^2+t*(4+5*x+t)) by grind)
  unfold majorant
  grind

private theorem majorant_power {t : R} (ht : 0 ≤ t) (j : Nat) (h : (j : R)*t ≤ 1) :
    96 * (1+t)^j ≤ majorant ((j : R)*t) := by
  induction j with
  | zero => unfold majorant; grind
  | succ j ih =>
    rw [natCast_succ, right_distrib, one_mul] at h ⊢
    have prev := mul_le_mul_of_nonneg_right (ih (by grind)) (show 0 ≤ 1+t by grind)
    rw [pow_succ, ← mul_assoc]
    exact le_trans prev (majorant_step (mul_nonneg natCast_nonneg ht) (by grind) ht)

private theorem power_step {x : R} (hx : 0 < x) (j : Nat) (hj : x = (j : R)) :
    (x+1)^j ≤ 68/25 * x^j := by
  have he : (1/x)*x = 1 := Field.div_mul_cancel (by grind)
  have ht : 0 ≤ 1/x := by
    apply (mul_le_mul_iff_of_pos_right hx).mp
    grind
  have eq : (j : R)*(1/x) = 1 := by rw [← hj, mul_comm, he]
  have h := majorant_power ht j (by rw [eq]; exact le_refl _)
  rw [eq] at h
  have u : (1+1/x)^j ≤ 68/25 := by unfold majorant at h; grind
  rw [show x+1 = (1+1/x)*x by rw [right_distrib, one_mul, he], mul_pow]
  exact mul_le_mul_of_nonneg_right u (power_nn (by grind) j)

/-- The elementary bound j^j ≤ 2.72^j j! without Stirling's formula. -/
theorem factorial_bound (j : Nat) : (j : R)^j ≤ (68/25 : R)^j * factorial j := by
  induction j with
  | zero => rw [factorial, pow_zero, pow_zero, mul_one]; exact le_refl _
  | succ j ih =>
    have nn := natCast_nonneg (R := R) (a := j)
    have step : ((j : R)+1)^j ≤ 68/25 * (j : R)^j := by
      cases j with
      | zero => rw [pow_zero, pow_zero]; grind
      | succ j =>
        have := natCast_nonneg (R := R) (a := j)
        exact power_step (by rw [natCast_succ]; grind) _ rfl
    rw [factorial, natCast_succ, pow_succ, pow_succ (68/25 : R)]
    have h := mul_le_mul_of_nonneg_left ih (show (0 : R) ≤ 68/25 by grind)
    have ht := mul_le_mul_of_nonneg_right (le_trans step h) (show 0 ≤ (j : R)+1 by grind)
    exact le_trans ht (le_of_eq (by grind))

/-- Conversion of a single nonnegative coefficient bound. -/
theorem factorial_decay {r a : R} {j : Nat} (hj : 0 < j) (ha : 0 ≤ a)
    (bound : a * factorial j ≤ (r/2)^j) :
    a ≤ (68/25 * r / (2*(j : R)))^j := by
  have h := natCast_lt_natCast_of_lt (R := R) 0 j hj
  have pos : 0 < (j : R) := by grind
  have jp : 0 < (j : R)^j := by
    have := power_strict (show (0 : R) ≤ 0 by grind) pos (j-1)
    rw [Nat.sub_add_cancel hj] at this
    exact lt_of_le_of_lt (power_nn (le_refl _) _) this
  have eq : 68/25 * r / (2*(j : R)) * (j : R) = 68/25 * (r/2) := by
    have hdiv : 68/25 * r / (2*(j : R)) * (2*(j : R)) = 68/25*r :=
      Field.div_mul_cancel (by grind)
    grind
  apply (mul_le_mul_iff_of_pos_right jp).mp
  rw [← mul_pow, eq, mul_pow]
  have h₁ := mul_le_mul_of_nonneg_left (factorial_bound j) ha
  have h₂ := mul_le_mul_of_nonneg_left bound (power_nn (show (0 : R) ≤ 68/25 by grind) j)
  exact le_trans h₁ (le_trans (le_of_eq (by rw [mul_left_comm])) h₂)

/-! ## Arithmetic of a frequency cell in Section 6.4 -/

/-- Squared radial factor after extracting the amplitude and the larger frequency. -/
def radial (u c : R) : R := 1 + u^2 + 2*u*c

/-- The lower endpoint of c gives the minimum after clamping its negative
to the interval for u. One of the two upper corners gives the maximum. -/
theorem radial_range [DecidableLE R] {x y u lo hi c : R}
    (hx : 0 ≤ x) (hu : x ≤ u) (hy : u ≤ y) (hl : lo ≤ c) (hr : c ≤ hi) :
    let v := if -lo ≤ x then x else if y ≤ -lo then y else -lo
    radial v lo ≤ radial u c ∧
      (radial u c ≤ radial x hi ∨ radial u c ≤ radial y hi) := by
  have un := le_trans hx hu
  have cl := mul_le_mul_of_nonneg_left hl un
  have cr := mul_le_mul_of_nonneg_left hr un
  unfold radial
  constructor
  · split
    · have := mul_nonneg (show 0 ≤ u-x by grind) (show 0 ≤ u+x+2*lo by grind)
      grind
    · split
      · have := mul_nonneg (show 0 ≤ y-u by grind) (show 0 ≤ -(u+y+2*lo) by grind)
        grind
      · have : 0 ≤ (u+lo)^2 := sq_nonneg
        grind
  · by_cases h : u+x+2*hi ≤ 0
    · left
      have := mul_nonneg (show 0 ≤ u-x by grind) (show 0 ≤ -(u+x+2*hi) by grind)
      grind
    · right
      have := mul_nonneg (show 0 ≤ y-u by grind) (show 0 ≤ y+u+2*hi by grind)
      grind

/-- The sixth power test for an upper rounding of the envelope.
The unit cap also works if the cell lower bound is nonpositive. -/
theorem rounded_envelope {r a m : R} {w : Nat} (unit : a ≤ 1)
    (env : r^2 * a^6 ≤ (4/5 : R)^6) (low : m ≤ r^2)
    (rounding : w = 1000000 ∨ 0 < m ∧ (800000 : R)^6 ≤ m * (w : R)^6) :
    a ≤ (w : R) / 1000000 := by
  rcases rounding with hw | ⟨hm, hw⟩
  · subst w
    grind
  · have pos := natCast_nonneg (R := R) (a := w)
    have hn := power_nn (show (0 : R) ≤ w / 1000000 by grind) 6
    have hh := mul_le_mul_of_nonneg_right low hn
    have h : (4/5 : R)^6 ≤ r^2 * ((w : R)/1000000)^6 := by grind
    by_cases ha : (w : R) / 1000000 < a
    case neg => grind
    have hp := power_strict (show (0 : R) ≤ w / 1000000 by grind) ha 5
    have := (mul_lt_mul_iff_of_pos_left (show 0 < r^2 by grind)).mpr hp
    grind

/-- At the first uncharged order the squared stopping test ensures that
the base in the factorial estimate is at most 0.68. -/
theorem outer_decay {r M a : R} {p j : Nat} (hr : 0 ≤ r)
    (high : r^2 ≤ M) (stop : 4*M ≤ ((41 + 81*p : Nat) : R)^2)
    (hj : 41 + 81*p ≤ j)
    (bound : a ≤ (68/25 * r / (2*(j : R)))^j) :
    a ≤ (17/25 : R)^j := by
  have nj := natCast_nonneg (R := R) (a := 41 + 81*p)
  have kj : ((41 + 81*p : Nat) : R) ≤ (j : R) := natCast_le_natCast_of_le _ _ hj
  have h : 2*r ≤ ((41 + 81*p : Nat) : R) := by
    by_cases ht : ((41 + 81*p : Nat) : R) < 2*r
    case neg => grind
    have := power_strict nj ht 1
    grind
  have hj' := natCast_lt_natCast_of_lt (R := R) 0 j (by omega)
  have pos : 0 < 2*(j : R) := by grind
  have eq : 68/25*r / (2*(j : R)) * (2*(j : R)) = 68/25*r :=
    Field.div_mul_cancel (by grind)
  refine le_trans bound (power_mono ?_ ?_ j)
  · apply (mul_le_mul_iff_of_pos_right pos).mp
    grind
  · apply (mul_le_mul_iff_of_pos_right pos).mp
    grind

/-- One finite cell for the first 100 coordinates. The hypotheses separate
the coefficient estimates, interval endpoints and rounding tests. The
right side uses the same integer weights as the certificate. -/
theorem cell_sum {γ : Fin 100 → R} (hB : Independent γ 80)
    (ks : List (Fin 100 → Int)) (nd : ks.Nodup) (res : ∀ k ∈ ks, frequency γ k = 0)
    (a : Fin 100 → Int → R) (r m M : Fin 100 → R) (w p : Fin 100 → Nat)
    (nn : ∀ i k, 0 ≤ a i k) (unit : ∀ i k, a i k ≤ 1)
    (env : ∀ i k, (r i)^2 * (a i k)^6 ≤ (4/5 : R)^6)
    (decay : ∀ i k, 41 ≤ k.natAbs →
      a i k * factorial k.natAbs ≤ (r i/2)^k.natAbs)
    (rad : ∀ i, 0 ≤ r i ∧ m i ≤ (r i)^2 ∧ (r i)^2 ≤ M i)
    (rounding : ∀ i, w i = 1000000 ∨ 0 < m i ∧ (800000 : R)^6 ≤ m i * (w i : R)^6)
    (stop : ∀ i, 4*M i ≤ ((41 + 81*p i : Nat) : R)^2) :
    total ks (fun k => product (List.finRange 100) (fun i => a i (k i))) ≤
      product (List.finRange 100)
        (fun i => ((w i : R) * (1 + 2 * (p i : R)) + 20) / 1000000) := by
  have h := resonance_sum hB ks nd res a (fun i => (w i : R) / 1000000) p nn
    (fun i k => rounded_envelope (unit i k) (env i k) (rad i).2.1 (rounding i))
    (fun i k hk => outer_decay (rad i).1 (rad i).2.2 (stop i) hk
      (factorial_decay (by omega) (nn i k) (decay i k (by omega))))
  have eq : (fun i => axisBound (p i) ((w i : R) / 1000000)) =
      (fun i => ((w i : R) * (1 + 2 * (p i : R)) + 20) / 1000000) := by
    funext i
    unfold axisBound
    grind
  rw [eq] at h
  exact h

/-- Sum of n weights starting at lo, with the right endpoint excluded. -/
def window (w : Nat → R) (lo : Nat) : Nat → R
  | 0 => 0
  | n+1 => w lo + window w (lo+1) n


/-! ## Small frequencies in (5) -/

/-- On the central square the amplitude cap 0.85 gives radius at most
20.4, for either sign of the two frequencies. -/
theorem small_radius {a c s t r : R}
    (ha : 0 ≤ a ∧ a ≤ 85/100) (hc : -1 ≤ c ∧ c ≤ 1)
    (hs : -12 ≤ s ∧ s ≤ 12) (ht : -12 ≤ t ∧ t ≤ 12)
    (hr : r^2 = a^2 * (s^2+t^2+2*s*t*c)) : r ≤ 102/5 := by
  have h : s^2+t^2+2*s*t*c ≤ 24^2 := by
    by_cases sign : 0 ≤ s*t
    · have := mul_le_mul_of_nonneg_left hc.2 sign
      have := mul_nonneg (show 0 ≤ 24-(s+t) by grind) (show 0 ≤ 24+(s+t) by grind)
      grind
    · have := mul_le_mul_of_nonneg_left hc.1 (show 0 ≤ -(s*t) by grind)
      have := mul_nonneg (show 0 ≤ 24-(s-t) by grind) (show 0 ≤ 24+(s-t) by grind)
      grind
  have := mul_le_mul_of_nonneg_left h (sq_nonneg (a := a))
  have := power_mono ha.1 ha.2 2
  have : 0 ≤ (r-102/5)^2 := sq_nonneg
  grind

/-- A finite geometric remainder. The last term records the unused part
of the budget, so no infinite sum or completeness is required. -/
theorem geometric_remainder {a : Nat → R} {q C : R} (lo n : Nat) (hq : q ≤ 1)
    (h : ∀ j, lo ≤ j → a j ≤ C*q^j) :
    (1-q)*window a lo n + C*q^(lo+n) ≤ C*q^lo := by
  induction n generalizing lo with
  | zero => rw [window, Nat.add_zero]; grind
  | succ n ih =>
    have tail := ih (lo+1) (fun j hj => h j (by omega))
    rw [pow_succ q lo] at tail
    have first := mul_le_mul_of_nonneg_left (h lo (by omega)) (show 0 ≤ 1-q by grind)
    rw [window, show lo+n.succ = lo+1+n by omega]
    grind

private theorem small_order {r a : R} {j : Nat} (hr : 0 ≤ r) (upper : r ≤ 102/5)
    (hj : 81 ≤ j) (bound : a ≤ (68/25 * r / (2*(j : R)))^j) :
    a ≤ (343/1000 : R)^j := by
  have := natCast_le_natCast_of_le (R := R) 81 j hj
  have pos : 0 < 2*(j : R) := by grind
  refine le_trans bound (power_mono ?_ ?_ j)
  · apply (mul_le_mul_iff_of_pos_right pos).mp
    rw [Field.div_mul_cancel (show 2*(j : R) ≠ 0 by grind)]
    grind
  · apply (mul_le_mul_iff_of_pos_right pos).mp
    rw [Field.div_mul_cancel (show 2*(j : R) ≠ 0 by grind)]
    grind

/-- The two tails starting at orders ±81, at any finite truncation.
Only the individual factorial estimate is needed. -/
theorem small_tail (a : Int → R) (r : R) (hr : 0 ≤ r) (upper : r ≤ 102/5)
    (nn : ∀ k, 0 ≤ a k)
    (bound : ∀ k : Int, 81 ≤ k.natAbs → a k * factorial k.natAbs ≤ (r/2)^k.natAbs)
    (n : Nat) :
    window (fun j => a j + a (- (j : Int))) 81 n < 1/(10 : R)^36 := by
  have decay (k : Int) (hk : 81 ≤ k.natAbs) :=
    small_order hr upper hk (factorial_decay (by omega) (nn k) (bound k hk))
  have rem := geometric_remainder (a := fun j => a j + a (- (j : Int))) (C := 2)
    81 n (show (343/1000 : R) ≤ 1 by grind) (by
      intro j hj
      have pos := decay j (by simpa using hj)
      have neg := decay (- (j : Int)) (by simpa using hj)
      simp only [Int.natAbs_neg, Int.natAbs_natCast] at pos neg
      grind)
  have := power_nn (show (0 : R) ≤ 343/1000 by grind) (81+n)
  grind

variable {S : Type} [Field S]

/-- Algebraic bounds needed for the modulus of a finite product.
The coefficient field need not be ordered. -/
structure Modulus (size : S → R) : Prop where
  nonneg : ∀ x, 0 ≤ size x
  zero : size 0 = 0
  one : size 1 = 1
  add : ∀ x y, size (x + y) ≤ size x + size y
  mul : ∀ x y, size (x * y) ≤ size x * size y

private theorem product_unit {size : S → R} (s : Modulus size)
    {x : α → S} (unit : ∀ i, size (x i) ≤ 1) (is : List α) :
    size (product is x) ≤ 1 := by
  induction is with
  | nil => rw [product_nil, s.one]; exact le_refl _
  | cons i is ih =>
    rw [product_cons]
    refine le_trans (s.mul _ _) ?_
    have := mul_le_mul_of_nonneg_right (unit i) (s.nonneg (product is x))
    grind

/-- Telescoping a product with bounded original factors. The partial
perturbed products stay below two under the stated total error budget. -/
theorem product_error {size : S → R} (s : Modulus size)
    (x y : α → S) (is : List α) (δ : R) (hn : 0 ≤ δ)
    (unit : ∀ i, size (x i) ≤ 1) (err : ∀ i, size (y i - x i) ≤ δ)
    (small : 2*(is.length : R)*δ ≤ 1) :
    size (product is y - product is x) ≤ 2*(is.length : R)*δ := by
  induction is with
  | nil =>
    rw [product_nil, product_nil, show (1 : S) - 1 = 0 by grind, s.zero]
    simp [natCast_zero, mul_zero, zero_mul]
  | cons i is ih =>
    rw [List.length_cons, natCast_succ] at small ⊢
    have prev := ih (by grind)
    let X := product is x
    let Y := product is y
    have hy : size Y ≤ 2 := by
      have h := s.add (Y-X) X
      rw [show Y-X+X = Y by grind] at h
      have hu := product_unit s unit is
      change size X ≤ 1 at hu
      change size (Y-X) ≤ _ at prev
      grind
    have left := le_trans (s.mul (y i - x i) Y)
      (mul_le_mul_of_nonneg_right (err i) (s.nonneg Y))
    have right := le_trans (s.mul (x i) (Y-X))
      (mul_le_mul_of_nonneg_right (unit i) (s.nonneg (Y-X)))
    have := mul_le_mul_of_nonneg_left hy hn
    change size (y i * Y - x i * X) ≤ _
    rw [show y i * Y - x i * X = (y i-x i)*Y + x i*(Y-X) by grind]
    refine le_trans (s.add _ _) ?_
    change size (Y-X) ≤ _ at prev
    grind

/-- The pointwise product error for 100 truncated factors in (5). -/
theorem hundred_factors {size : S → R} (s : Modulus size)
    (x y : Fin 100 → S) (unit : ∀ i, size (x i) ≤ 1)
    (err : ∀ i, size (y i - x i) ≤ 1/10^36) :
    size (product (List.finRange 100) y - product (List.finRange 100) x) < 1/10^32 := by
  have h := product_error s x y (List.finRange 100) (1/10^36) (by grind) unit err
    (by rw [List.length_finRange]; grind)
  rw [List.length_finRange] at h
  grind

/-- The finite triangle inequality for the expanded Fourier coefficients.
The phases may be included in the factors. The sum on the right is the
one bounded by resonance_sum and cell_sum. -/
theorem sum_products_modulus {size : S → R} (s : Modulus size)
    (ks : List (ι → Int)) (axes : List ι) (c : ι → Int → S) :
    size (total ks (fun k => product axes (fun i => c i (k i)))) ≤
      total ks (fun k => product axes (fun i => size (c i (k i)))) := by
  have row (k : ι → Int) :
      size (product axes (fun i => c i (k i))) ≤ product axes (fun i => size (c i (k i))) := by
    induction axes with
    | nil => rw [product_nil, product_nil, s.one]; exact le_refl _
    | cons i is ih =>
      rw [product_cons, product_cons]
      exact le_trans (s.mul _ _) (mul_le_mul_of_nonneg_left ih (s.nonneg _))
  induction ks with
  | nil => rw [total_nil, total_nil, s.zero]; exact le_refl _
  | cons k ks ih =>
    rw [total_cons, total_cons]
    exact le_trans (s.add _ _) (add_le_add (row k) ih)

/-! ## The finite square estimate in Section 6.2 -/

/-- Weighted second moment about zero. -/
def squareMean (xs : List α) (w f : α → R) : R :=
  total xs (fun x => w x * (f x)^2)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- Exact contribution of a finite orthogonal family. -/
theorem orthogonal_square (xs : List α) (w : α → R) (is : List ι) (nd : is.Nodup)
    (f : ι → α → R)
    (orth : ∀ i ∈ is, ∀ j ∈ is, i ≠ j → total xs (fun x => w x * f i x * f j x) = 0) :
    squareMean xs w (fun x => total is (fun i => f i x)) =
      total is (fun i => squareMean xs w (f i)) := by
  induction is with
  | nil =>
    unfold squareMean
    rw [total_nil (α := ι)]
    apply total_vanish
    intro x _
    simp only [total_nil]
    grind
  | cons i is ih =>
    obtain ⟨fresh, nd'⟩ := List.nodup_cons.mp nd
    have tail := ih nd' (fun j hj k hk => orth j (by simp [hj]) k (by simp [hk]))
    have each (j) (hj : j ∈ is) :=
      orth i List.mem_cons_self j (List.mem_cons_of_mem _ hj) (by intro h; subst j; contradiction)
    let g := fun x => total is (fun j => f j x)
    have cross : total xs (fun x => w x * f i x * g x) = 0 := by
      unfold g
      clear tail ih nd nd' orth fresh
      induction is with
      | nil =>
        apply total_vanish
        intro x _
        rw [total_nil, mul_zero]
      | cons j js ih =>
        simp only [total_cons, left_distrib]
        rw [total_add, each j List.mem_cons_self,
          ih (fun k hk => each k (List.mem_cons_of_mem _ hk)), add_zero]
    have expand : (fun x => w x * (f i x + g x)^2) =
        fun x => w x * (f i x)^2 + w x * (g x)^2 + 2 * (w x * f i x * g x) := by
      funext x
      grind
    rw [total_cons, ← tail]
    change total xs (fun x => w x * (f i x + g x)^2) = _
    rw [expand, total_add, total_add, total_left, cross, mul_zero, add_zero]
    rfl

/-- Combining a finite part of RMS at most A with a uniformly bounded
remainder of size B. Completing a square avoids any cross-term assumption. -/
theorem rms_tail (xs : List α) (w f t : α → R) (A B : R)
    (hw : ∀ x ∈ xs, 0 ≤ w x) (norm : total xs w = 1)
    (ha : 0 < A) (hb : 0 < B) (finite : squareMean xs w f ≤ A^2)
    (tail : ∀ x ∈ xs, -B ≤ t x ∧ t x ≤ B) :
    squareMean xs w (fun x => f x + t x) ≤ (A+B)^2 := by
  have comp : A*B * squareMean xs w (fun x => f x + t x) ≤
      (A+B) * (B * squareMean xs w f + A * (total xs w * B^2)) := by
    unfold squareMean
    rw [← total_left, ← total_right, ← total_left, ← total_left, ← total_add, ← total_left]
    apply total_mono
    intro x hx
    have ht := tail x hx
    have bound : (t x)^2 ≤ B^2 := by
      have := mul_nonneg (show 0 ≤ B - t x by grind) (show 0 ≤ B + t x by grind)
      grind
    have sq : 0 ≤ (B*f x - A*t x)^2 := sq_nonneg
    have := mul_le_mul_of_nonneg_left bound
      (show 0 ≤ (A+B)*A from mul_nonneg (by grind) (by grind))
    have pt : A*B*(f x+t x)^2 ≤ (A+B)*(B*(f x)^2 + A*B^2) := by grind
    exact le_trans (le_of_eq (by grind : A*B*(w x*(f x+t x)^2) = w x*(A*B*(f x+t x)^2)))
      (le_trans (mul_le_mul_of_nonneg_left pt (hw x hx)) (le_of_eq (by grind)))
  rw [norm] at comp
  apply (mul_le_mul_iff_of_pos_left (mul_pos ha hb)).mp
  have := mul_le_mul_of_nonneg_left finite
    (show 0 ≤ (A+B)*B from mul_nonneg (by grind) (by grind))
  grind

/-- Rescale an unnormalized RMS bound. In (2), use σ equal to
the square root of the variance, or include d in σ for the sign test. -/
theorem rescale_square (xs : List α) (w f : α → R) (σ ε : R)
    (pos : 0 < σ) (h : squareMean xs w f ≤ (ε*σ)^2) :
    squareMean xs w (fun x => f x / σ) ≤ ε^2 := by
  apply (mul_le_mul_iff_of_pos_right (mul_pos pos pos)).mp
  unfold squareMean
  rw [← total_right]
  have cancel : (fun x => w x * (f x / σ)^2 * (σ*σ)) =
      (fun x => w x * (f x)^2) := by
    funext x
    have eq : f x / σ * σ = f x := Field.div_mul_cancel (by grind)
    calc
      _ = w x * (f x / σ * σ)^2 := by grind
      _ = _ := by rw [eq]
  rw [cancel]
  exact le_trans h (le_of_eq (by grind))

/-! ## Rational error allowances in Section 6.4 -/

/-- Product of the first j positive odd integers. -/
def oddProduct : Nat → R
  | 0 => 1
  | j+1 => (2*(j : R)+1) * oddProduct j

/-- The square bound by 33!! suffices for the derivative allowance at d = 0.01. -/
theorem derivative_allowance {t : R} (h : t^2 ≤ oddProduct 17) :
    2*t*(1+(1/100 : R)^2)^9/17 < 4*10^8 := by
  simp only [oddProduct] at h
  have : 0 ≤ (t-3*10^9)^2 := sq_nonneg
  grind

/-- The stated one-panel Hermite error, multiplied by 2 times 8 times 12
for the two directions, stays below the quadrature budget. -/
theorem panel_allowance {D : R} (h : D ≤ 4*10^8) :
    2*8*12 * (D*(3/2)^17 /
      (factorial 16 * 17 * (factorial 16 / (factorial 8 : R)^2)^2)) < 1/10^7 := by
  simp only [factorial]
  grind

/-! ## The sign test in units of d

Here a and b are the full observations divided by d, and x and y are the
corresponding truncations divided by d. The profile is given on that scale.
-/

/-- Scalar inputs for the Gaussian comparison. Only the nonnegative half
of the two profiles needs quantitative bounds. -/
structure Profile (g q : R → R) : Prop where
  odd : ∀ x, g (-x) = -g x
  even : ∀ x, q (-x) = q x
  range : ∀ x, 0 ≤ x → 0 ≤ g x ∧ g x ≤ 1
  upperTail : ∀ x, 0 ≤ x → 1 - g x ≤ q x
  slope : ∀ x, 0 ≤ x → g x ≤ 4*x/5
  tangent : ∀ x, 0 ≤ x → x^2 ≤ 2 → 18/25 * (33/25 - x^2/2) ≤ q x

variable {g q : R → R}

/-- The quadratic comparison in (3), using the tangent at 16/25.
The square of r-1 already gives enough slack. -/
theorem tangent_comparison {r z : R} (h : 18/25 * (33/25 - r^2/2) ≤ z) :
    1 + 4*r/5 ≤ 3/2 * z + r^2 := by
  have : 0 ≤ (r-1)^2 := sq_nonneg
  have : 0 ≤ r^2 := sq_nonneg
  grind

private theorem positive_loss (hp : Profile g q) {a : R} (ha : 0 ≤ a) (x : R) :
    1 - g x ≤ 3/2 * q x + (a-x)^2 := by
  have sq : 0 ≤ (a-x)^2 := sq_nonneg
  by_cases hx : 0 ≤ x
  · have hu := (hp.range x hx).2
    have ht := hp.upperTail x hx
    grind
  · have hr : 0 ≤ -x := by grind
    have ho := hp.odd x
    have he := hp.even x
    have hu := (hp.range (-x) hr).2
    have ht := hp.upperTail (-x) hr
    have hd : (-x)^2 ≤ (a-x)^2 := by
      have := mul_nonneg ha (show 0 ≤ a-2*x by grind)
      grind
    by_cases small : (-x)^2 ≤ 2
    · have := tangent_comparison (hp.tangent (-x) hr small)
      have := hp.slope (-x) hr
      grind
    · grind

/-- The signed one-coordinate inequality (3). Both signs are allowed at zero. -/
theorem coordinate_loss (hp : Profile g q) {s a : R} (hs : s = 1 ∨ s = -1)
    (ha : 0 ≤ s*a) (x : R) :
    1 - s*g x ≤ 3/2 * q x + (a-x)^2 := by
  rcases hs with rfl | rfl
  · simpa only [one_mul] using positive_loss hp (a := a) (by grind) x
  · have := positive_loss hp (a := -a) (by grind) (-x)
    rw [hp.odd, hp.even] at this
    grind

private theorem profile_range (hp : Profile g q) (x : R) : -1 ≤ g x ∧ g x ≤ 1 := by
  by_cases hx : 0 ≤ x
  · have := hp.range x hx
    grind
  · have := hp.range (-x) (by grind)
    have := hp.odd x
    grind

private theorem product_loss {s t u v : R} (hs : s = 1 ∨ s = -1)
    (ht : t = 1 ∨ t = -1) (hu : -1 ≤ u ∧ u ≤ 1) (hv : -1 ≤ v ∧ v ≤ 1) :
    s*t - u*v ≤ (1-s*u) + (1-t*v) := by
  have h₁ := mul_nonneg (show 0 ≤ 1-u by grind) (show 0 ≤ 1-v by grind)
  have h₂ := mul_nonneg (show 0 ≤ 1+u by grind) (show 0 ≤ 1+v by grind)
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> grind

variable [DecidableLT R]

/-- A tie never counts as a strict sign change. -/
def change (a b : R) : R := if a*b < 0 then 1 else 0

private def signAt (a b : R) : R :=
  if a < 0 then -1 else if 0 < a then 1 else if b < 0 then -1 else 1

private theorem signAt_spec (a b : R) :
    (signAt a b = 1 ∨ signAt a b = -1) ∧ 0 ≤ signAt a b * a := by
  unfold signAt
  split
  · grind
  split
  · grind
  split <;> grind

private theorem change_eq (a b : R) :
    signAt a b * signAt b a = 1 - 2*change a b := by
  have h := mul_nonneg_iff (a := a) (b := b)
  unfold signAt change
  grind

/-- The soft pair test costs two one-coordinate losses. The tie choice
matches the other observation, even when that observation is negative. -/
theorem pair_test (hp : Profile g q) (a b x y : R) :
    (1 - g x*g y)/2 ≤ change a b +
      3/2 * ((q x + q y)/2) + ((a-x)^2 + (b-y)^2)/2 := by
  obtain ⟨hs, ha⟩ := signAt_spec a b
  obtain ⟨ht, hb⟩ := signAt_spec b a
  have hx := coordinate_loss hp hs ha x
  have hy := coordinate_loss hp ht hb y
  have h := product_loss hs ht (profile_range hp x) (profile_range hp y)
  rw [change_eq] at h
  grind

/-- Full and truncated observations, all on the same normalized scale. -/
structure Trial (R : Type) where
  a : R
  b : R
  x : R
  y : R

/-- Contribution to P. -/
def soft (g : R → R) (t : Trial R) : R := (1 - g t.x * g t.y)/2

/-- Mean of the two marginal contributions to Q. -/
def near (q : R → R) (t : Trial R) : R := (q t.x + q t.y)/2

/-- Average squared truncation error in units of d squared. -/
def loss (t : Trial R) : R := ((t.a-t.x)^2 + (t.b-t.y)^2)/2

/-- Indicator of the event being counted. -/
def hit (t : Trial R) : R := change t.a t.b

/-- Finite weighted expectation. Normalization is unnecessary in (4). -/
def mean (ts : List (Trial R)) (w f : Trial R → R) : R :=
  total ts (fun t => w t * f t)

/-- The finite version of (4), without any independence of the tails
or equality assumption on the two marginal laws. -/
theorem sign_estimate (hp : Profile g q) (ts : List (Trial R))
    (w : Trial R → R) (hw : ∀ t ∈ ts, 0 ≤ w t) :
    mean ts w (soft g) - 3/2 * mean ts w (near q) - mean ts w loss ≤ mean ts w hit := by
  have h : mean ts w (soft g) ≤
      mean ts w hit + 3/2 * mean ts w (near q) + mean ts w loss := by
    unfold mean
    rw [← total_left, ← total_add, ← total_add]
    apply total_mono
    intro t ht
    have hl := mul_le_mul_of_nonneg_left (pair_test hp t.a t.b t.x t.y) (hw t ht)
    unfold soft hit near loss
    grind
  grind

omit [DecidableLT R] in
/-- Transfer the two coordinate error bounds to the loss used in (4). -/
theorem loss_budget (ts : List (Trial R)) (w : Trial R → R) (ε : R)
    (one : squareMean ts w (fun t => t.a-t.x) ≤ ε^2)
    (two : squareMean ts w (fun t => t.b-t.y) ≤ ε^2) :
    mean ts w loss ≤ ε^2 := by
  have h : (fun t => w t * loss t) =
      fun t => (1/2) * (w t * (t.a-t.x)^2 + w t * (t.b-t.y)^2) := by
    funext t
    unfold loss
    grind
  unfold mean
  rw [h, total_left, total_add]
  unfold squareMean at one two
  grind

/-! ## Error budget at the end of Section 3 -/

omit [DecidableLT R] in
/-- The two logarithms enter only through upper bounds. The variable z
stands for √(2/π). -/
theorem integration_budget {P Q Pstar Qstar pi L H z : R}
    (hpi : 25/8 ≤ pi) (hL : 0 ≤ L ∧ L ≤ 4) (hH : H ≤ 18) (hz : z^2 * pi ≤ 2)
    (hp : 217/1000 < Pstar) (hq : Qstar < 961/100000)
    (ep : Pstar - P ≤ 1/10000000 + 1/10000000 +
        4/100000 * L * (1+H) / pi^2 + 1/100000000)
    (eq : Q - Qstar ≤ 1/10000000 + 1/10000000 +
        1/100 * z * 638/100000 + 1/100000000) :
    2166/10000 < P ∧ Q < 967/100000 := by
  have p2 : (25/8 : R)^2 ≤ pi^2 := power_mono (by grind) hpi 2
  have pos : 0 < pi^2 := by grind
  have hlog := mul_le_mul_of_nonneg_left hH hL.1
  have mid : 4/100000 * L * (1+H) / pi^2 < 32/100000 := by
    apply (mul_lt_mul_iff_of_pos_right pos).mp
    rw [Field.div_mul_cancel (show pi^2 ≠ 0 by grind)]
    grind
  have hroot : z ≤ 4/5 := by
    have := mul_le_mul_of_nonneg_left hpi (sq_nonneg (a := z))
    have : 0 ≤ (z - 4/5)^2 := sq_nonneg
    grind
  grind

/-- With the two marginal means combined, the normalized mean square
budget in (2) is (0.00080 / 0.010)². -/
theorem finite_margin (hp : Profile g q) (ts : List (Trial R)) (w : Trial R → R)
    (hw : ∀ t ∈ ts, 0 ≤ w t)
    (p : 2166/10000 < mean ts w (soft g)) (u : mean ts w (near q) < 967/100000)
    (e : mean ts w loss ≤ ((80/100000)/(1/100))^2) :
    195695/1000000 < mean ts w hit := by
  have := sign_estimate hp ts w hw
  grind

omit [DecidableLT R] in
/-- Exact division by the sampling step and the comparison with a
supplied first ordinate bound. The result concerns scalar parameters. -/
theorem rate_comparison {prob pi first : R}
    (h : 195695/1000000 ≤ prob) (hp : 25/8 ≤ pi) (hf : first ≤ 14135/1000) :
    93/10 < prob / (21/1000) ∧ 2*first/pi < 93/10 := by
  constructor
  · grind
  · apply (mul_lt_mul_iff_of_pos_right (show 0 < pi by grind)).mp
    rw [Field.div_mul_cancel (show pi ≠ 0 by grind)]
    grind

/-! ## Finite sampling in Section 1 -/

/-- A witness for m strict alternations, starting at i and ending at or
before last. Intermediate zero observations can simply be skipped. -/
inductive Alternates (f : Nat → R) (last : Nat) : Nat → Nat → Prop where
  | point {i : Nat} (inside : i ≤ last) (nz : f i ≠ 0) :
      Alternates f last i 0
  | step {i j m : Nat} (later : i < j) (opposite : f i * f j < 0)
      (tail : Alternates f last j m) : Alternates f last i (m+1)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLT R] in
private theorem window_add (w : Nat → R) (i m n : Nat) :
    window w i (m+n) = window w i m + window w (i+m) n := by
  induction m generalizing i with
  | zero => simp [window]; grind
  | succ m ih =>
    rw [Nat.succ_add, window, window, ih, show i+1+m = i+m.succ by omega, add_assoc]

omit [DecidableLT R] in
private theorem window_nonneg {w : Nat → R} (hw : ∀ i, 0 ≤ w i) (i n : Nat) :
    0 ≤ window w i n := by
  induction n generalizing i with
  | zero => exact le_refl _
  | succ n ih =>
    rw [window]
    have := hw i
    have := ih (i+1)
    grind

omit [LawfulOrderLT R] [DecidableLT R] in
private theorem window_mono {w v : Nat → R} {i n : Nat}
    (h : ∀ j, i ≤ j → j < i+n → w j ≤ v j) :
    window w i n ≤ window v i n := by
  induction n generalizing i with
  | zero => exact le_refl _
  | succ n ih =>
    rw [window, window]
    exact add_le_add (h i (by omega) (by omega))
      (ih (fun j hj hj' => h j (by omega) (by omega)))

omit [DecidableLT R] in
private theorem start_ne {f : Nat → R} {last i m : Nat}
    (alt : Alternates f last i m) : f i ≠ 0 := by
  cases alt with
  | point _ h => exact h
  | step _ h _ =>
    intro he
    rw [he, zero_mul] at h
    grind

omit [DecidableLT R] in
private theorem extend_pair {f : Nat → R} {last i j k m : Nat}
    (early : i < j) (opp : f i * f j < 0) (late : j ≤ k)
    (alt : Alternates f last k m) :
    ∃ l, i ≤ l ∧ Alternates f last l (m+1) := by
  by_cases hk : f i * f k < 0
  · exact ⟨i, Nat.le_refl _, .step (by omega) hk alt⟩
  · have ne : j ≠ k := by intro e; subst k; contradiction
    have nz := start_ne alt
    have hj : f j * f k < 0 := by
      have := mul_nonneg_iff (a := f i) (b := f j)
      have := mul_nonneg_iff (a := f i) (b := f k)
      have := mul_nonneg_iff (a := f j) (b := f k)
      grind
    exact ⟨j, by omega, .step (by omega) hj alt⟩

/-- Weight of the strict changes among starts in [lo,lo+n). Each interval
may have a different right endpoint. -/
def sampled (f w : Nat → R) (stop : Nat → Nat) (lo n : Nat) : R :=
  window (fun i => w i * change (f i) (f (stop i))) lo n

/-- The finite covering inequality behind (1). A first strict change uses
at most D weight of starts before its right endpoint. Any alternation
witness starting at or beyond that endpoint can be extended to the left
by one change, so the induction loses only one from the cap. -/
theorem sampling_bound (f w : Nat → R) (stop : Nat → Nat) (lo n last : Nat)
    (D W : R) (hd : 0 ≤ D) (hW : 0 ≤ W) (hw : ∀ i, 0 ≤ w i)
    (span : ∀ i, lo ≤ i → i < lo+n → i < stop i ∧ stop i ≤ last ∧
      window w i (stop i - i) ≤ D)
    (cap : ∀ i m, lo ≤ i → Alternates f last i m → (m : R) ≤ W) :
    sampled f w stop lo n ≤ D * W := by
  induction n using Nat.strongRecOn generalizing lo W with
  | ind n ih =>
    cases n with
    | zero => exact mul_nonneg hd hW
    | succ n =>
      obtain ⟨later, inside, width⟩ := span lo (by omega) (by omega)
      by_cases opp : f lo * f (stop lo) < 0
      · have nz : f (stop lo) ≠ 0 := by
          intro he
          rw [he, mul_zero] at opp
          grind
        have one := cap lo 1 (by omega) (.step later opp (.point inside nz))
        have lower : 0 ≤ W - 1 := by grind
        let d := stop lo - lo
        let cut := min d (n+1)
        let v := fun i => w i * change (f i) (f (stop i))
        have short : cut ≤ d := Nat.min_le_left _ _
        have fit : cut ≤ n+1 := Nat.min_le_right _ _
        have front : window v lo cut ≤ D := by
          have h : window v lo cut ≤ window w lo cut := by
            apply window_mono
            intro j _ _
            have := hw j
            unfold v change
            split <;> grind
          have h' := window_add w lo cut (d-cut)
          rw [Nat.add_sub_of_le short] at h'
          have := window_nonneg hw (lo+cut) (d-cut)
          change window w lo d ≤ D at width
          grind
        have back : window v (lo+cut) (n+1-cut) ≤ D * (W - 1) := by
          by_cases endHere : n+1 ≤ d
          · rw [show n+1-cut = 0 by unfold cut; omega, window]
            exact mul_nonneg hd lower
          · have he : lo+cut = stop lo := by unfold cut d; omega
            apply ih (n+1-cut) (by omega) (lo+cut) (W-1) lower
            · intro j h₁ h₂
              exact span j (by omega) (by omega)
            · intro k m hk alt
              obtain ⟨l, hl, ha⟩ := extend_pair later opp (by omega) alt
              have := cap l (m+1) hl ha
              rw [natCast_succ] at this
              grind
        have whole := window_add v lo cut (n+1-cut)
        rw [Nat.add_sub_of_le fit] at whole
        change window v lo (n+1) ≤ _
        rw [whole]
        grind
      · have tail := ih n (by omega) (lo+1) W hW
          (fun j hj h => span j (by omega) (by omega))
          (fun j m hj => cap j m (by omega))
        unfold sampled at *
        rw [window, change, ite_eq_right opp, mul_zero]
        grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLT R] in
private theorem unit_window (i n : Nat) : window (fun _ => (1 : R)) i n = (n : R) := by
  induction n generalizing i with
  | zero => simp [window, natCast_zero]
  | succ n ih => rw [window, ih, natCast_succ]; grind

/-- A uniform grid with stride h. There are n starts, so the last
observation used has index lo + n + h - 1 when n is positive. -/
theorem grid_bound (f : Nat → R) (lo h n : Nat) (hh : 0 < h)
    (W : R) (hn : 0 ≤ W)
    (cap : ∀ i m, lo ≤ i → Alternates f (lo+n+h-1) i m → (m : R) ≤ W) :
    sampled f (fun _ => 1) (fun i => i+h) lo n ≤ (h : R) * W := by
  refine sampling_bound f _ _ lo n _ _ W natCast_nonneg hn (fun _ => by grind) ?_ cap
  intro i _ hi
  exact ⟨by omega, by omega, by rw [unit_window, Nat.add_sub_cancel_left]; exact le_refl _⟩

/-- A model pair counts only if it clears both sides of the error margin. -/
def buffered (ε a b : R) : R :=
  if (ε < a ∧ b < -ε) ∨ (a < -ε ∧ ε < b) then 1 else 0

/-- Uniform approximation on the sampled segment permits the open test
of Section 1 without any assumption about observations at zero. -/
theorem buffered_grid (f model : Nat → R) (lo h n : Nat) (hh : 0 < h)
    (ε W : R) (hn : 0 ≤ W)
    (approx : ∀ i, lo ≤ i → i < lo+n+h → -ε ≤ f i - model i ∧ f i - model i ≤ ε)
    (cap : ∀ i m, lo ≤ i → Alternates f (lo+n+h-1) i m → (m : R) ≤ W) :
    window (fun i => buffered ε (model i) (model (i+h))) lo n ≤ (h : R) * W := by
  refine le_trans ?_ (grid_bound f lo h n hh W hn cap)
  unfold sampled
  apply window_mono
  intro i hi hi'
  have := approx i hi (by omega)
  have := approx (i+h) (by omega) (by omega)
  have := mul_nonneg_iff (a := f i) (b := f (i+h))
  unfold buffered change
  split <;> split <;> grind

/-- Consecutive trials built from full data f and a truncation x. -/
def grid (f x : Nat → R) (h lo : Nat) : Nat → List (Trial R)
  | 0 => []
  | n+1 => ⟨f lo, f (lo+h), x lo, x (lo+h)⟩ :: grid f x h (lo+1) n

omit [LE R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem grid_mean (f x : Nat → R) (c : R) (h lo n : Nat) :
    mean (grid f x h lo n) (fun _ => c) hit =
      c * sampled f (fun _ => 1) (fun i => i+h) lo n := by
  unfold mean sampled
  induction n generalizing lo with
  | zero => simp [grid, window, mul_zero]
  | succ n ih =>
    rw [grid, total_cons, ih, window, one_mul, left_distrib]
    rfl

omit [DecidableLT R] in
private theorem nat_positive {n : Nat} (hn : 0 < n) : (0 : R) < n := by
  have := natCast_lt_natCast_of_lt (R := R) 0 n hn
  grind

/-- A finite consequence of the test and the sampling inequality together.
The duration is the number of starts times the mesh, excluding the final
stride. The conclusion supplies an actual witness for the sampled signal. -/
theorem grid_alternations (hp : Profile g q) (f x : Nat → R) (lo h n : Nat)
    (hh : 0 < h) (hn : 0 < n) (mesh : R) (hm : 0 ≤ mesh)
    (step : (h : R) * mesh = 21/1000)
    (p : 2166/10000 < mean (grid f x h lo n) (fun _ => 1/(n : R)) (soft g))
    (u : mean (grid f x h lo n) (fun _ => 1/(n : R)) (near q) < 967/100000)
    (e : mean (grid f x h lo n) (fun _ => 1/(n : R)) loss ≤ ((80/100000)/(1/100))^2) :
    ∃ i m, lo ≤ i ∧ Alternates f (lo+n+h-1) i m ∧ 93/10 * ((n : R)*mesh) < (m : R) := by
  have pn : (0 : R) < n := nat_positive hn
  have eq : (1/(n : R)) * n = 1 := Field.div_mul_cancel (by grind)
  have hw : 0 ≤ 1/(n : R) := by
    apply (mul_le_mul_iff_of_pos_right pn).mp
    grind
  have htest := finite_margin hp _ _ (fun _ _ => hw) p u e
  rw [grid_mean] at htest
  have low := (mul_lt_mul_iff_of_pos_right pn).mpr htest
  have cancel (y : R) : 1/(n : R)*y*n = y := by
    rw [mul_assoc, mul_comm y, ← mul_assoc, eq, one_mul]
  rw [cancel] at low
  let W := 93/10 * ((n : R)*mesh)
  have wn : 0 ≤ W := mul_nonneg (by grind) (mul_nonneg natCast_nonneg hm)
  have upper : (h : R)*W < 195695/1000000 * (n : R) := by
    calc
      (h : R)*W = 93/10 * ((n : R)*((h : R)*mesh)) := by unfold W; grind
      _ < _ := by rw [step]; grind
  apply Classical.byContradiction
  intro no
  have bound : ∀ i m, lo ≤ i → Alternates f (lo+n+h-1) i m → (m : R) ≤ W := by
    intro i m hi alt
    have : ¬W < (m : R) := fun ht => no ⟨i, m, hi, alt, ht⟩
    grind
  have := grid_bound f lo h n hh W wn bound
  grind

end PsiChanges
