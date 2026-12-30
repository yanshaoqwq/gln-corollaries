import Init

/-!
Finite verification for *A gap in the orders of finite groups with
unequal higher-root counts*. Only Init is needed.

* Law.primitive_order and root_facts start from the actual root counts.
* GroupInputs is a hypothesis, with the local data specified in
  OrderData, Incidence, Target, Kernel and their component records.
  short_gap, endpoint_iff, fermat and mersenne use this hypothesis.
* Quaternion.attain and Plus.attain prove the two attainments directly
  for powers of two at the corresponding neighbor. The concrete group
  checks values7 and values31 are independent of GroupInputs.
* degree_transfer takes the correspondence with field degrees as input.

The numerical argument precedes the finite group implementation so
its dependencies on the written group theory can be read separately.
-/

namespace HigherRootMinima

def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

structure OddPrime (p : Nat) : Prop where
  prime : Prime p
  odd : p % 2 = 1

def TwoPower (n : Nat) : Prop := ∃ a : Nat, n = 2 ^ a

def lower (p : Nat) := 16 * p * (p - 1)
def upper (p : Nat) := 16 * p * (p + 1)

variable {p m g n a b : Nat}

theorem checkPrime {u : Nat} (hu : 2 ≤ u)
    (h : (List.range (u + 1)).all (fun i => decide (i ∣ u → i = 1 ∨ i = u)) = true) :
    Prime u := by
  refine ⟨hu, fun i hi => ?_⟩
  have e := Nat.le_of_dvd (by omega : 0 < u) hi
  exact of_decide_eq_true ((List.all_eq_true.mp h) i (List.mem_range.mpr (by omega))) hi

theorem Prime.coprime (hp : Prime p) (h : ¬p ∣ a) : Nat.Coprime p a := by
  rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | he
  · exact h1
  · exact False.elim (h (he ▸ Nat.gcd_dvd_right p a))

theorem Prime.small (hp : Prime p) (ha : 0 < a) (lt : a < p) : Nat.Coprime p a :=
  hp.coprime (fun h => Nat.not_le_of_lt lt (Nat.le_of_dvd ha h))

theorem OddPrime.three (hp : OddPrime p) : 3 ≤ p := by
  have := hp.prime.1
  have := hp.odd
  omega

theorem OddPrime.two (hp : OddPrime p) : Nat.Coprime p 2 :=
  hp.prime.small (by decide) (Nat.lt_of_succ_le hp.three)

theorem TwoPower.pos (h : TwoPower n) : 0 < n := by
  obtain ⟨k, rfl⟩ := h
  exact Nat.pow_pos (by decide)

theorem TwoPower.divide8 (h : TwoPower (8 * n)) : TwoPower n := by
  obtain ⟨k, he⟩ := h
  have hk : 3 ≤ k := by
    apply Classical.byContradiction; intro lt
    have := Nat.pow_lt_pow_right (a := 2) (by decide) (Nat.lt_of_not_le lt)
    have := Nat.pow_pos (n := k) (by decide : 0 < 2)
    omega
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.pow_add] at he
  exact ⟨j, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) he⟩

theorem TwoPower.sixteen (h : TwoPower n) (hn : 8 < n) : 16 ∣ n := by
  obtain ⟨k, rfl⟩ := h
  have hk : 4 ≤ k := by
    apply Classical.byContradiction; intro lt
    have := Nat.pow_le_pow_right (by decide : 2 > 0) (show k ≤ 3 by omega)
    omega
  exact Nat.pow_dvd_pow 2 hk

theorem TwoPower.quarter (h : TwoPower a) (ha : 2 * a < b) (hb : TwoPower b) :
    4 * a ≤ b := by
  obtain ⟨i, rfl⟩ := h
  obtain ⟨j, rfl⟩ := hb
  have ij : 2 + i ≤ j := by
    apply Classical.byContradiction; intro lt
    have e := Nat.pow_le_pow_right (by decide : 2 > 0) (show j ≤ 1 + i by omega)
    rw [Nat.pow_add] at e
    omega
  have := Nat.pow_le_pow_right (by decide : 2 > 0) ij
  rw [Nat.pow_add] at this
  exact this

theorem notBoth (hp : 7 ≤ p) (hm : TwoPower (p - 1)) (hu : TwoPower (p + 1)) :
    False := by
  have aux : ∀ v, 4 ≤ v → TwoPower v → 4 ∣ v := by
    rintro v hv ⟨i, rfl⟩
    have hi : 2 ≤ i := by
      apply Classical.byContradiction; intro lt
      have := Nat.pow_lt_pow_right (a := 2) (by decide) (Nat.lt_of_not_le lt)
      omega
    exact Nat.pow_dvd_pow 2 hi
  have := aux _ (by omega : 4 ≤ p - 1) hm
  have := aux _ (by omega : 4 ≤ p + 1) hu
  omega

/-! ## The majority argument (§7), keeping only the order information

Remove the unique full coset of size 2h. Every other entry is at most
h. A loss from h is at least h/2, so two losses are impossible. This
makes the excess the smallest coset fiber, without a rank calculation.
-/

private theorem sum_bound {h : Nat} {l : List Nat} (cap : ∀ v ∈ l, v ≤ h) :
    l.sum ≤ l.length * h := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := cap a (by simp)
    have := ih (fun b hb => cap b (by simp [hb]))
    rw [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem loss_bound {h : Nat} {l : List Nat} (cap : ∀ v ∈ l, v ≤ h)
    {v : Nat} (hv : v ∈ l) : l.sum + h ≤ l.length * h + v := by
  induction l with
  | nil => simp at hv
  | cons a l ih =>
    have ha := cap a (by simp)
    have hl : ∀ b ∈ l, b ≤ h := fun b hb => cap b (by simp [hb])
    rw [List.sum_cons, List.length_cons, Nat.succ_mul]
    rcases List.mem_cons.mp hv with rfl | ht
    · have := sum_bound hl
      omega
    · have := ih hl ht
      omega

theorem majority_excess {h : Nat} (h2 : TwoPower (2*h)) (l : List Nat)
    (fib : ∀ v ∈ l, v ≤ h ∧ (v = 0 ∨ TwoPower v))
    (maj : l.length * h < h + l.sum) :
    ∃ t, TwoPower t ∧ h + l.sum = l.length * h + t ∧
      t ≤ h ∧ ∀ v ∈ l, t ≤ v := by
  have hh : TwoPower h := by
    obtain ⟨i, hi⟩ := h2
    cases i with
    | zero => simp at hi; omega
    | succ i =>
      rw [Nat.pow_succ, Nat.mul_comm] at hi
      exact ⟨i, Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hi⟩
  induction l with
  | nil => exact ⟨h, hh, by simp, Nat.le_refl _, by simp⟩
  | cons v l ih =>
    obtain ⟨hv, vp⟩ := fib v (by simp)
    have fl : ∀ w ∈ l, w ≤ h ∧ (w = 0 ∨ TwoPower w) :=
      fun w hw => fib w (by simp [hw])
    rw [List.length_cons, Nat.succ_mul, List.sum_cons] at maj ⊢
    have cap : ∀ w ∈ l, w ≤ h := fun w hw => (fl w hw).1
    have := sum_bound cap
    by_cases eq : v = h
    · obtain ⟨t, ht, he, le, bd⟩ := ih fl (by omega)
      refine ⟨t, ht, by omega, le, ?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · omega
      · exact bd w hw
    · have vp := vp.resolve_left (by omega)
      have qv := vp.quarter (by omega : 2*v < 2*h) h2
      have full : ∀ w ∈ l, w = h := by
        intro w hw
        have := loss_bound cap hw
        obtain ⟨lw, wp⟩ := fl w hw
        apply Classical.byContradiction; intro ne
        have wp := wp.resolve_left (by omega)
        have := wp.quarter (by omega : 2*w < 2*h) h2
        omega
      have sum : ∀ s : List Nat, (∀ w ∈ s, w = h) → s.sum = s.length * h := by
        intro s
        induction s with
        | nil => simp
        | cons w s ih =>
          intro hs
          have := hs w (by simp)
          have := ih (fun a ha => hs a (by simp [ha]))
          rw [List.sum_cons, List.length_cons, Nat.succ_mul]
          omega
      have := sum l full
      refine ⟨v, vp, by omega, hv, ?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Nat.le_refl _
      · rw [full w hw]; exact hv

/-- Local coset data. A full coset is implicit. Other cosets may be empty.
An occupied x-fiber is as large as the y-fiber in its coset if both occur. -/
structure Cosets (n ax ay : Nat) where
  h : Nat
  rows : List Nat
  size : n = 2*h + 2*(rows.length*h)
  pow : TwoPower (2*h)
  mass : ay = 2*h + rows.sum
  fibers : ∀ v ∈ rows, v ≤ h ∧ (v = 0 ∨ TwoPower v)
  other : ax ≠ 0 → ∃ v ∈ 2*h :: rows, v ≤ ax

theorem strict_order {ax ay : Nat} (hp : OddPrime p) (large : 7 ≤ p)
    (pn : TwoPower n) (diff : ay = ax + 4*p) (lt : n < 8*p)
    (c : Cosets n ax ay) : ax = 0 ∧ n = 8*(p-1) ∧ TwoPower (p-1) := by
  have hn := c.size
  have hy := c.mass
  obtain ⟨t, pt, ht, th, tv⟩ := majority_excess c.pow c.rows c.fibers (by omega)
  have zero : ax = 0 := by
    apply Classical.byContradiction; intro ne
    obtain ⟨v, hv, le⟩ := c.other ne
    rcases List.mem_cons.mp hv with rfl | hrow
    · omega
    · have := tv v hrow
      omega
  have dvd := pn.sixteen (by omega)
  have odd := hp.odd
  have four : t = 4 := by
    obtain ⟨k, rfl⟩ := pt
    by_cases hi : 3 ≤ k
    · have : 8 ∣ 2 ^ k := Nat.pow_dvd_pow 2 hi
      omega
    · have := Nat.pow_lt_pow_right (a := 2) (by decide) (show k < 3 by omega)
      omega
  have e : n = 8*(p-1) := by omega
  exact ⟨zero, e, TwoPower.divide8 (e ▸ pn)⟩


/-! ## Order cutoffs (§4). The cyclic exception comes *before* cancellation. -/

def cutoff (p : Nat) := if p = 3 then 96 else if p = 5 then 320 else 24*p*p

theorem cutoff_bounds (hp : OddPrime p) :
    cutoff p ≤ 24*p*p ∧ cutoff p < 4*p*p*p ∧ cutoff p < 2*p^4 := by
  have l := hp.three
  have o := hp.odd
  unfold cutoff
  split
  · subst p; decide
  split
  · subst p; decide
  have h7 : 7 ≤ p := by omega
  have pos : 0 < p*p := Nat.mul_pos (by omega) (by omega)
  have e : 49 ≤ p*p := Nat.mul_le_mul h7 h7
  have k := (Nat.mul_lt_mul_right pos).mpr (show 24 < 4*p by omega)
  have j := (Nat.mul_lt_mul_right pos).mpr (show 24 < p*p by omega)
  have inc : p^4 ≤ 2*p^4 := by omega
  refine ⟨Nat.le_refl _, by simpa only [Nat.mul_assoc] using k, Nat.lt_of_lt_of_le ?_ inc⟩
  rw [show p^4 = p*p*(p*p) by grind]
  simpa only [Nat.mul_assoc] using j

theorem upper_inside (h : 7 ≤ p) : upper p < cutoff p := by
  have := (Nat.mul_lt_mul_left (show 0 < p by omega)).mpr (show 16*(p+1) < 24*p by omega)
  simp only [upper, cutoff, ite_eq_right (by omega : p ≠ 3), ite_eq_right (by omega : p ≠ 5)]
  rwa [show 16*p*(p+1) = p*(16*(p+1)) by grind, show 24*p*p = p*(24*p) by grind]

theorem square_exception (hm : 0 < m) (hg : 0 < g)
    (root : 2*p*m ∣ g) (lt : g < 4*p*p*p) (sq : p^2 ∣ m) :
    m = p^2 ∧ g = 2*p^3 := by
  have hpm := Nat.le_of_dvd hg root
  have mlt : m < p^2 * 2 := Nat.lt_of_mul_lt_mul_left
    (show 2*p*m < 2*p*(p^2*2) from Nat.lt_of_le_of_lt hpm
      (by rw [show 2*p*(p^2*2) = 4*p*p*p by grind]; exact lt))
  obtain ⟨k, hk⟩ := sq
  have klt := Nat.lt_of_mul_lt_mul_left (hk ▸ mlt : p^2*k < p^2*2)
  have kpos : k ≠ 0 := by intro h; simp [h] at hk; omega
  have he : m = p^2 := by rw [hk, show k = 1 by omega, Nat.mul_one]
  rw [he, show 2*p*p^2 = 2*p^3 by grind] at root
  obtain ⟨s, hs⟩ := root
  have slt : s < 2 := Nat.lt_of_mul_lt_mul_left
    (show 2*p^3*s < 2*p^3*2 by rw [← hs, show 2*p^3*2 = 4*p*p*p by grind]; exact lt)
  have sp : s ≠ 0 := by intro h; simp [h] at hs; omega
  exact ⟨he, by rw [hs, show s = 1 by omega, Nat.mul_one]⟩

/-- Numerical counterexamples to inferring exact p-adic order two
without first ruling out a primitive root generating the whole group. -/
theorem exceptional_numbers :
    2*7*49 = 686 ∧ 686 < upper 7 ∧ 7^3 ∣ 686 ∧
    2*11*121 = 2662 ∧ 2662 < cutoff 11 ∧ 11^3 ∣ 2662 := by decide

theorem exact_square (hp : OddPrime p) (hm : 2 ≤ m) (hg : 0 < g)
    (root : 2*p*m ∣ g) (proper : g ≠ 2*p*m) (lt : g < cutoff p)
    (prod : m = p → p^4 ∣ g) (pm : p ∣ m) :
    p^2 ∣ g ∧ ¬p^3 ∣ g ∧ ∃ s, g = 2*p*m*s ∧ s < p := by
  have h3 := hp.three
  have lt3 := Nat.lt_trans lt (cutoff_bounds hp).2.1
  have nm : ¬p^2 ∣ m := by
    intro sq
    obtain ⟨e1, e2⟩ := square_exception (by omega) hg root lt3 sq
    exact proper (by rw [e1, e2]; grind)
  have ne : m ≠ p := by
    intro he
    have even := Nat.dvd_trans (Nat.dvd_mul_right 2 p) (Nat.dvd_trans
      (Nat.dvd_mul_right (2*p) m) root)
    have := Nat.le_of_dvd hg ((hp.two.symm.pow_right 4).mul_dvd_of_dvd_of_dvd even (prod he))
    have := (cutoff_bounds hp).2.2
    omega
  obtain ⟨k, rfl⟩ := pm
  have ck : Nat.Coprime p k := hp.prime.coprime (fun d =>
    nm (by rw [Nat.pow_two]; exact Nat.mul_dvd_mul_left _ d))
  have k2 : 2 ≤ k := by
    have : k ≠ 0 := by intro h; simp [h] at hm
    have : k ≠ 1 := by intro h; simp [h] at ne
    omega
  obtain ⟨s, rfl⟩ := root
  have he : 2*p*(p*k)*s = p^2*(2*k*s) := by grind
  have spos : 0 < s := by
    have : s ≠ 0 := by intro h; simp [h] at hg
    omega
  have slt : s < p := by
    have le := Nat.mul_le_mul_left (p^2) (Nat.mul_le_mul_right s
      (show 4 ≤ 2*k by omega))
    apply Nat.lt_of_mul_lt_mul_left (a := p^2*4)
    rw [Nat.mul_assoc, show p^2*4*p = 4*p*p*p by grind]
    rw [he] at lt3
    exact Nat.lt_of_le_of_lt le lt3
  refine ⟨⟨2*k*s, he⟩, ?_, s, rfl, slt⟩
  intro h
  rw [he, show p^3 = p^2*p by grind] at h
  have d := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by omega)) h
  have := ((hp.two.mul_right ck).mul_right (hp.prime.small spos slt)).eq_one_of_dvd d
  omega

/-- Products of cyclic subgroups in a Sylow subgroup, after removing p². -/
structure Products (m v : Nat) : Prop where
  binary : m = 2 ∨ m = 4 ∨ m = 8 → 8*m ∣ v
  three : m = 3 ∨ m = 9 → 6*m ∣ v
  other : m = 5 ∨ m = 7 ∨ m = 11 → 2*m*m ∣ v

theorem small_cofactor {v : Nat} (hm : 2 ≤ m) (hv : 0 < v) (lt : v < 24)
    (div : 2*m ∣ v) (prod : Products m v) :
    (m = 2 ∧ v = 16) ∨ (m = 3 ∧ v = 18) ∨ (m = 6 ∧ v = 12) ∨ (m = 10 ∧ v = 20) := by
  have := Nat.le_of_dvd hv div
  have em : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨
      m = 9 ∨ m = 10 ∨ m = 11 := by omega
  rcases em with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first
    | omega
    | have := prod.binary (by decide); omega
    | have := prod.three (by decide); omega
    | have := prod.other (by decide); omega

/-- l is the number of Sylow p-subgroups. -/
theorem small_sylow {v l : Nat} (hp : OddPrime p) (large : 7 ≤ p)
    (hv : v = 16 ∨ v = 18) (hl : 1 < l) (dv : l ∣ v) (dp : p ∣ l - 1) :
    (p = 7 ∧ v = 16 ∧ l = 8) ∨ (p = 17 ∧ v = 18 ∧ l = 18) := by
  have := Nat.le_of_dvd (by omega : 0 < v) dv
  have := Nat.le_of_dvd (by omega : 0 < l - 1) dp
  have odd := hp.odd
  have ne : p ≠ 9 ∧ p ≠ 15 := by
    constructor <;> intro h <;> subst p <;> have := hp.prime.2 3 (by decide) <;> omega
  have ep : p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 := by omega
  obtain ⟨k, hk⟩ := dv
  have hk2 : 7*k ≤ 18 := Nat.le_trans (Nat.mul_le_mul_right k (show 7 ≤ l by omega))
    (by omega)
  have ek : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases ek with rfl|rfl|rfl <;> rcases ep with rfl|rfl|rfl|rfl <;> omega

/-! ## Lift counts when the Sylow p-subgroup has order p²

The two normal types have different weights. We retain the projected
counts and lift multiplicities separately. In the nonnormal branch
the two exceptional Sylow counts need the central intersection argument.
-/

structure Lift (p : Nat) where
  one : Nat
  line : Nat
  plane : Nat

namespace Lift
def base (u : Lift p) := u.one + u.line + u.plane
def total (u : Lift p) := u.one + p*u.line + p^2*u.plane
def cyclic (u : Lift p) := p*u.one + p^2*u.plane

theorem residue (u : Lift p) (hp : 1 ≤ p) : p-1 ∣ u.total - u.base ∧ u.base ≤ u.total := by
  have e : u.total = u.base + (p-1)*(u.line + (p+1)*u.plane) := by
    unfold total base
    generalize u.one = a, u.line = b, u.plane = c
    generalize h : p-1 = k
    rw [show p = k+1 by omega]
    grind
  rw [e]
  exact ⟨by rw [Nat.add_sub_cancel_left]; exact Nat.dvd_mul_right _ _, by omega⟩

theorem cyclic_equal (u v : Lift p) (hp : 1 < p)
    (lu : u.line = 0) (lv : v.line = 0) (eq : u.total = v.total)
    (beq : u.base = v.base) : u.cyclic = v.cyclic := by
  have big : 1 < p^2 := by
    have : 2*2 ≤ p*p := Nat.mul_le_mul hp hp
    rw [Nat.pow_two]; omega
  have aux (w : Lift p) (h : w.line = 0) :
      w.total = w.base + (p^2-1)*w.plane := by
    unfold total base
    rw [h, Nat.mul_zero, Nat.add_zero]
    conv => lhs; rw [show p^2 = 1 + (p^2-1) by omega, Nat.add_mul, Nat.one_mul]
    omega
  rw [aux u lu, aux v lv, beq] at eq
  have e := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p^2-1) (Nat.add_left_cancel eq)
  unfold base at beq
  have : u.one = v.one := by omega
  rw [cyclic, cyclic, this, e]
end Lift

def Projected (m a b : Nat) :=
  (m = 2 → 4 ∣ a ∧ 4 ∣ b ∧ a + b ≤ 15) ∧ (m = 3 → a ≤ 6 ∧ b ≤ 6) ∧ 0 < a ∧ 0 < b

theorem projected_equal {x y : Lift p} (hp : 7 ≤ p) (hm : m = 2 ∨ m = 3)
    (bd : Projected m x.base y.base) (eq : x.total = y.total) :
    x.base = y.base := by
  obtain ⟨ht, ho, hx, hy⟩ := bd
  have close : x.base < y.base + (p-1) ∧ y.base < x.base + (p-1) := by
    rcases hm with e|e
    · obtain ⟨_,_,_⟩ := ht e
      omega
    · obtain ⟨_,_⟩ := ho e
      omega
  obtain ⟨⟨a, ea⟩, la⟩ := x.residue (by omega)
  obtain ⟨⟨b, eb⟩, lb⟩ := y.residue (by omega)
  rcases Nat.lt_trichotomy a b with lt|e|gt
  · have := Nat.mul_le_mul_left (p-1) (show a+1 ≤ b from lt)
    rw [Nat.mul_succ] at this
    omega
  · rw [e] at ea; omega
  · have := Nat.mul_le_mul_left (p-1) (show b+1 ≤ a from gt)
    rw [Nat.mul_succ] at this
    omega

/-- The elementary case uses r_p as the common multiplier.
The cyclic case has only the one- and p²-lift types for squares. -/
structure NormalLifts (p m s t u v : Nat) where
  x : Lift p
  y : Lift p
  counts : x.total = s ∧ y.total = s
  projected : Projected m x.base y.base
  weights : (u = x.base*t ∧ v = y.base*t) ∨
    (x.line = 0 ∧ y.line = 0 ∧ u = x.cyclic ∧ v = y.cyclic)

theorem normal_lifts_impossible {s t u v : Nat} (hp : 7 ≤ p) (hm : m = 2 ∨ m = 3)
    (lt : u < v) (c : NormalLifts p m s t u v) : False := by
  have eq := c.counts.1.trans c.counts.2.symm
  have beq := projected_equal hp hm c.projected eq
  rcases c.weights with ⟨hu,hv⟩ | ⟨hx,hy,hu,hv⟩
  · rw [beq] at hu; omega
  · have := c.x.cyclic_equal c.y (by omega) hx hy eq beq
    omega

/-- When the action on the common line at 7 has index two,
C_G(D)/D has eight distinct subgroups of order seven. On exhausting
the remaining places with a Sylow 2-subgroup, use its nontrivial
action by a group of order seven. The involution count excludes 1. -/
structure SevenAction where
  quotient : Nat
  size : 2*7*quotient = 16*7*7
  action : quotient = 8*(7-1)+8 →
    ∃ fixed invol : Nat,
      1 ≤ fixed ∧ fixed < 8 ∧ 7 ∣ 8-fixed ∧
      0 < invol ∧ invol + 3 ≤ 8 ∧ (fixed = 1 → 7 ∣ invol)

theorem seven_action_impossible (a : SevenAction) : False := by
  have := a.size
  obtain ⟨f,i,_,_,_,_,_,orb⟩ := a.action (by omega)
  have := orb (by omega)
  omega

/-- The union of l abelian Sylow subgroups intersecting in the same
line lies in its centralizer. Each primitive square root has weight p
once the line is central. At m=3 one other root has weight t. -/
structure Intersection (p r l m s t u v : Nat) where
  index : Nat
  positive : 1 ≤ index
  union : index*(p+l*(p*p-p)) ≤ r*p*p
  action : p = 7 → index = 2 → SevenAction
  weights : index = 1 →
    let z := if m = 3 then 1 else 0
    u = (s-z)*p+z*t ∧ v = (s-z)*p+z*t

theorem common_line {r l s t u v : Nat}
    (cls : (p = 7 ∧ r = 16 ∧ l = 8) ∨ (p = 17 ∧ r = 18 ∧ l = 18))
    (c : Intersection p r l m s t u v) : u = v := by
  have h := c.union
  have pos := c.positive
  have cent : c.index = 1 := by
    rcases cls with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · by_cases two : c.index = 2
      · exact False.elim (seven_action_impossible (c.action rfl two))
      omega
    · omega
  have w := c.weights cent
  exact w.1.trans w.2.symm

/-- The mixed m=6,10 cases need only the one-sided central torsion
bound. For m=3 the exceptional square has weight r_p at both targets. -/
structure SquareSylow (p m s t u v r : Nat) where
  prod : Products m r
  mixed : (m = 6 ∨ m = 10) → ∃ w, s*w ≤ u ∧ v = s*w
  l : Nat
  sylow : 1 ≤ l ∧ l ∣ r ∧ p ∣ l-1
  normal : l = 1 → m = 2 ∨ m = 3 → NormalLifts p m s t u v
  common : ((p = 7 ∧ r = 16 ∧ l = 8) ∨ (p = 17 ∧ r = 18 ∧ l = 18)) →
    Intersection p r l m s t u v

theorem square_sylow_impossible {s t u v r : Nat} (hp : OddPrime p) (hm : 2 ≤ m)
    (hr : 0 < r) (div : 2*m ∣ r) (lt : r*p*p < cutoff p) (sep : u < v)
    (c : SquareSylow p m s t u v r) : False := by
  have h3 := hp.three
  have odd := hp.odd
  have high := Nat.lt_of_lt_of_le lt (cutoff_bounds hp).1
  have low := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right high)
  have cases := small_cofactor hm hr low div c.prod
  by_cases mix : m = 6 ∨ m = 10
  · obtain ⟨w, _, _⟩ := c.mixed mix; omega
  have large : 7 ≤ p := by
    by_cases e : p = 3
    · subst p; unfold cutoff at lt; simp at lt; omega
    by_cases f : p = 5
    · subst p; unfold cutoff at lt; simp at lt; omega
    omega
  obtain ⟨h1,h2,h3'⟩ := c.sylow
  by_cases one : c.l = 1
  · exact normal_lifts_impossible large (by omega) sep (c.normal one (by omega))
  have cls := small_sylow hp large (by omega : r = 16 ∨ r = 18) (by omega) h2 h3'
  exact Nat.ne_of_lt sep (common_line cls (c.common cls))

/-! ## Reduction to one copy of p and the centralizer counts (§4.4) -/

structure OrderData (p m g s t u v : Nat) where
  product : m = p → p^4 ∣ g
  cyclic : p ∣ m → p^2 ∣ g → ¬p^3 ∣ g → ∀ i, g = 2*p*m*i →
    ∃ l, l ≤ i ∧ (l = 1 ∨ p < l) ∧ (l = 1 → u = p*s ∧ v = p*s)
  square : ¬p ∣ m → ∀ r, g = r*p*p → ¬p ∣ r → SquareSylow p m s t u v r

theorem order_cutoff {s t u v : Nat} (hp : OddPrime p) (hg : 0 < g)
    (lt : g < cutoff p) (sep : u < v) (valid : 2 ≤ m ∧ 2*p*m ∣ g ∧ g ≠ 2*p*m)
    (c : OrderData p m g s t u v) :
    ¬p ∣ m ∧ p ∣ g ∧ ¬p^2 ∣ g := by
  have h3 := hp.three
  obtain ⟨hm,root,proper⟩ := valid
  have pm : ¬p ∣ m := by
    intro h
    obtain ⟨d, nd, i, gi, si⟩ := exact_square hp hm hg root proper lt c.product h
    obtain ⟨l, _, _, e⟩ := c.cyclic h d nd i gi
    obtain ⟨_,_⟩ := e (by omega)
    omega
  refine ⟨pm, Nat.dvd_trans (Nat.dvd_mul_left p 2)
    (Nat.dvd_trans (Nat.dvd_mul_right _ _) root), ?_⟩
  intro sq
  obtain ⟨r, gr⟩ := sq
  have ge : g = r*p*p := by rw [gr]; grind
  have rp : 0 < r := by
    have : r ≠ 0 := by intro e; simp [e] at ge; omega
    omega
  have div : 2*m ∣ r := by
    have d := root
    rw [ge, show 2*p*m = 2*m*p by grind] at d
    have e := Nat.dvd_of_mul_dvd_mul_right (by omega : 0 < p) d
    exact (hp.two.mul_right (hp.prime.coprime pm)).symm.dvd_of_dvd_mul_right e
  have pr : ¬p ∣ r := by
    intro h
    have big := Nat.le_of_dvd rp
      ((hp.two.mul_right (hp.prime.coprime pm)).symm.mul_dvd_of_dvd_of_dvd div h)
    have lo := Nat.mul_le_mul_right p (show 4 ≤ 2*m by omega)
    have bd := Nat.mul_le_mul_right p (Nat.mul_le_mul_right p (Nat.le_trans lo big))
    have := Nat.lt_trans lt (cutoff_bounds hp).2.1
    omega
  exact square_sylow_impossible hp hm rp div (ge ▸ lt) sep (c.square pm r ge pr)

/-- Written incidence inputs in (13). The common l counts the Sylow
subgroups centralized by each target. A multiple of p is recorded
on each side of the square congruence. -/
structure Incidence (p m g n s u v ax ay : Nat) where
  l : Nat
  xp : Nat
  yp : Nat
  squares : s = ax + p*xp ∧ s = ay + p*yp
  finals : u = s + (p-1)*l*ax ∧ v = s + (p-1)*l*ay
  odd : m % 2 = 1 → 1 ≤ ax ∧ m*ay ≤ n
  even : m % 2 = 0 → 2 ∣ ax ∧ 2 ∣ ay
  cap : 4*ay ≤ 3*n
  high : 2*n < 3*ay → TwoPower n ∧ 4*ay = 3*n ∧ ax = 0
  nonnormal : Prop
  index : nonnormal → p*(p+1)*n ≤ g
  normal : ¬nonnormal → l = 1

theorem incidence_step {s u v ax ay : Nat} (sep : u < v)
    (c : Incidence p m g n s u v ax ay) : ∃ d, 0 < d ∧ ay = ax + p*d := by
  obtain ⟨hu,hv⟩ := c.finals
  have more : ax < ay := Nat.lt_of_mul_lt_mul_left
    (show (p-1)*c.l*ax < (p-1)*c.l*ay by omega)
  obtain ⟨hx,hy⟩ := c.squares
  have diff : p*c.yp < p*c.xp := by omega
  have lt := Nat.lt_of_mul_lt_mul_left diff
  refine ⟨c.xp-c.yp, by omega, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

theorem nonnormal_size (hp : OddPrime p) (h : p*(p+1)*n < cutoff p) :
    (p = 3 ∧ n < 8) ∨ (p = 5 ∧ 3*n < 32) ∨
    (p = 7 ∧ n ≤ 20) ∨ (11 ≤ p ∧ n < 24) := by
  have l := hp.three
  have o := hp.odd
  by_cases e : p = 3
  · subst p; simp [cutoff] at h; omega
  by_cases f : p = 5
  · subst p; simp [cutoff] at h; omega
  by_cases k : p = 7
  · subst p; simp [cutoff] at h; omega
  have ne : p ≠ 9 := by intro a; subst p; have := hp.prime.2 3 (by decide); omega
  have lo := Nat.mul_le_mul_right n (Nat.mul_le_mul_left p (Nat.le_succ p))
  have lt := Nat.lt_of_le_of_lt lo (Nat.lt_of_lt_of_le h (cutoff_bounds hp).1)
  rw [show 24*p*p = p*p*24 by grind] at lt
  have := Nat.lt_of_mul_lt_mul_left lt
  omega

theorem normality {s u v ax ay : Nat} (hp : OddPrime p) (hm : 2 ≤ m) (lt : g < cutoff p)
    (sep : u < v) (c : Incidence p m g n s u v ax ay) : ¬c.nonnormal := by
  intro hn
  have bound := nonnormal_size hp (Nat.lt_of_le_of_lt (c.index hn) lt)
  obtain ⟨d, hd, delta⟩ := incidence_step sep c
  have lowerD := Nat.mul_le_mul_left p hd
  rw [Nat.mul_one] at lowerD
  by_cases odd : m % 2 = 1
  · obtain ⟨hx,hy⟩ := c.odd odd
    have := Nat.mul_le_mul_right ay (show 3 ≤ m by omega)
    omega
  obtain ⟨hx,hy⟩ := c.even (by omega)
  have po := hp.odd
  have nd : d ≠ 1 := by intro e; rw [e, Nat.mul_one] at delta; omega
  have := Nat.mul_le_mul_left p (show 2 ≤ d by omega)
  have := c.cap
  have pn := (c.high (by omega)).1
  have := pn.sixteen (by omega)
  omega

/-! ## Centralizer and quotient estimates (§5)

For odd m and index at most two, the orbit argument works for any
prime power m. The exceptional quotient bounds at (m,j)=(3,1),(3,3)
use the three-quarters lemma and, for j=3, the Sylow argument in §5.1.
-/

structure Target (m n ax ay : Nat) where
  j : Nat
  index : 1 ≤ j
  odd : m%2 = 1 → 1 ≤ ax ∧ j*m*ay ≤ n
  oddOrbits : m%2 = 1 → m < 12 → j ≤ 2 →
    ∃ q, 3 ≤ q ∧ q ∣ m ∧ q ∣ ay-ax
  quotient : m = 3 → j = 1 ∨ j = 3 → 4*(j*m)*ay ≤ 3*n
  even : m%2 = 0 → 2 ∣ ax ∧ 2 ∣ ay ∧ j*m*(1+ay/2) ≤ n
  productFree : 4 ∣ m → j*m*ay ≤ n
  four : m = 4 → j = 1 → 4 ∣ ay-ax
  twice : m = 6 ∨ m = 10 → j = 1 → n < m*(2+ay) →
    (4 ∣ ay-ax) ∨ (m/2 ∣ ay-ax)
  involutions : m = 2 → 8 ∣ n ∧ 4 ∣ ay-ax

theorem target_order {ax ay d : Nat} (hp : OddPrime p) (hm : 2 ≤ m)
    (pm : ¬p ∣ m) (lt : n < 12*p) (hd : 0 < d) (diff : ay = ax + p*d)
    (c : Target m n ax ay) : m = 2 := by
  have lp := hp.three
  have odd := hp.odd
  have cm := hp.prime.coprime pm
  have dj : ay-ax = p*d := by omega
  have ji := c.index
  have lm : m ≤ c.j*m := by simpa using Nat.mul_le_mul_right m ji
  have lo := Nat.mul_le_mul_left p hd
  rw [Nat.mul_one] at lo
  by_cases eo : m%2 = 1
  · obtain ⟨hx,cap⟩ := c.odd eo
    have b := Nat.mul_le_mul_left (c.j*m) (show p ≤ ay by omega)
    have h12 := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt b
      (Nat.lt_of_le_of_lt cap lt))
    have l3 := Nat.mul_le_mul_right ay (show 3 ≤ c.j*m by omega)
    have d4 : d < 4 := Nat.lt_of_mul_lt_mul_left (a := p) (by omega)
    have j2 : c.j ≤ 2 := by
      apply Classical.byContradiction; intro ne
      have := Nat.mul_le_mul_right m (show 3 ≤ c.j by omega)
      have := Nat.mul_le_mul_left c.j (show 3 ≤ m by omega)
      have := c.quotient (by omega) (by omega)
      simp only [show c.j = 3 by omega, show m = 3 by omega] at this
      omega
    obtain ⟨q, hq, qm, qd⟩ := c.oddOrbits eo (by omega) j2
    rw [dj] at qd
    have qle := Nat.le_of_dvd hd ((cm.coprime_dvd_right qm).symm.dvd_of_dvd_mul_left qd)
    have := Nat.mul_le_mul_right ay (show 3 ≤ c.j*m by omega)
    rw [show d = 3 by omega] at diff
    have j1 : c.j = 1 := by
      apply Classical.byContradiction; intro ne
      have := Nat.mul_le_mul_right m (show 2 ≤ c.j by omega)
      have := Nat.mul_le_mul_right ay (show 6 ≤ c.j*m by omega)
      omega
    have m3 : m = 3 := by
      apply Classical.byContradiction; intro ne
      have := Nat.mul_le_mul_right ay (show 4 ≤ c.j*m by omega)
      omega
    have := c.quotient m3 (.inl j1)
    simp only [j1, m3] at this
    omega
  obtain ⟨hx,hy,cap⟩ := c.even (by omega)
  have nd : d ≠ 1 := by intro e; rw [e, Nat.mul_one] at diff; omega
  have d2 := Nat.mul_le_mul_left p (show 2 ≤ d by omega)
  have b := Nat.mul_le_mul_left (c.j*m) (show p ≤ 1+ay/2 by omega)
  have h12 := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt b
    (Nat.lt_of_le_of_lt cap lt))
  by_cases two : m = 2
  · exact two
  have j1 : c.j = 1 := by
    by_cases f : m = 4
    · have := c.productFree (by omega)
      have := Nat.mul_le_mul_left c.j (show 4 ≤ m by omega)
      by_cases h : 2 ≤ c.j
      · have := Nat.mul_le_mul_right ay (show 8 ≤ c.j*m by omega); omega
      omega
    have := Nat.mul_le_mul_left c.j (show 6 ≤ m by omega)
    omega
  have ay4 : ay < 4*p := by
    by_cases f : m = 4
    · have := c.productFree (by omega)
      have := Nat.mul_le_mul_right ay (show 4 ≤ c.j*m by omega)
      omega
    have := Nat.mul_le_mul_right (1+ay/2) (show 6 ≤ c.j*m by omega)
    omega
  have d4 := Nat.lt_of_mul_lt_mul_left (a := p) (show p*d < p*4 by omega)
  have de : d = 2 := by
    by_cases e : d = 3
    · rw [e] at diff; omega
    omega
  rw [de] at diff dj
  have mf : m ≠ 4 ∧ m ≠ 8 := by
    constructor
    · intro e; have := c.four e j1; omega
    · intro e
      have := c.productFree (by omega)
      have := Nat.mul_le_mul_right ay (show 8 ≤ c.j*m by omega)
      omega
  have l := Nat.mul_le_mul_right (2+ay) (show 6 ≤ m by omega)
  rcases c.twice (by omega) j1 (by omega) with h|h
  · omega
  · rw [dj] at h
    have dv : m/2 ∣ m := ⟨2, by omega⟩
    have := Nat.le_of_dvd (by decide : 0 < 2)
      ((cm.coprime_dvd_right dv).symm.dvd_of_dvd_mul_left h)
    omega

def CentralBound (n ay : Nat) := 3*ay ≤ n ∨ 4*ay ≤ n

/-- The conclusion in high is furnished by the large-fiber lemma,
including the vanishing of the competing fiber. -/
theorem sharp_counts {ax ay d : Nat} (hp : OddPrime p) (large : 7 ≤ p) (lt : n < 12*p)
    (pn : ¬p ∣ n) (hd : 0 < d) (diff : ay = ax + p*d)
    (four : 4 ∣ ay-ax) (cap : 4*ay ≤ 3*n)
    (high : 2*n < 3*ay → 4*ay = 3*n ∧ ax = 0) :
    d = 4 ∧ 6*p < n ∧ ¬CentralBound n ay := by
  have np : ¬3 ∣ p := by intro h; have := hp.prime.2 3 h; omega
  have e : ay-ax = p*d := by omega
  rw [e] at four
  have cop : Nat.Coprime 4 p := hp.two.symm.pow_left 2
  have dd := cop.dvd_of_dvd_mul_left four
  have d4 := Nat.mul_le_mul_left p (show 4 ≤ d by omega)
  have d9 := Nat.lt_of_mul_lt_mul_left (a := p) (show p*d < p*9 by omega)
  have exactD : d = 4 := by
    by_cases e8 : d = 8
    · rw [e8] at diff; obtain ⟨_,_⟩ := high (by omega); omega
    omega
  rw [exactD] at diff
  have notSmall : 6*p ≤ n := by
    apply Classical.byContradiction; intro h
    obtain ⟨_,_⟩ := high (by omega)
    omega
  have ne : n ≠ 6*p := fun he => pn (he.symm ▸ Nat.dvd_mul_left p 6)
  unfold CentralBound
  exact ⟨exactD, by omega, by omega⟩


/-! ## Odd divisors of the kernel (§6)

In the three-part an orbit records its length and one d_y(Q).
Fixed orbits use the *new* Sylow subgroup containing a root of x.
-/

structure Orbit where
  len : Nat
  weight : Nat
  even : 2 ∣ weight
  action : len = 1 ∨ 2 ∣ len
  fixed : len = 1 → 4 ∣ weight

def orbitSum (L : List Orbit) := (L.map (fun o => o.len*o.weight)).sum

theorem orbit_four (L : List Orbit) : 4 ∣ orbitSum L := by
  induction L with
  | nil => exact Nat.dvd_zero _
  | cons o L ih =>
    change 4 ∣ o.len*o.weight + orbitSum L
    refine Nat.dvd_add ?_ ih
    rcases o.action with e | e
    · rw [e,Nat.one_mul]; exact o.fixed e
    · exact Nat.mul_dvd_mul e o.even

structure Mixed (p q n ax ay : Nat) where
  x : Nat
  y : Nat
  ex : Nat
  ey : Nat
  counts : x = ax + (q-1)*ex ∧ y = ay + (q-1)*ey
  bounds : x ≤ n ∧ y ≤ n
  rotation : q ∣ x ∧ q ∣ y
  congr : x % p = y % p
  even : 2 ∣ ex ∧ 2 ∣ ey
  free : 4 ∣ ax
  root : 0 < x → 0 < ax
  three : q = 3 → 0 < ax → 4 ∣ ex ∧ ∃ L, ey = orbitSum L

private theorem diff_dvd {a b k : Nat} (h : a % k = b % k) : k ∣ a-b := by
  have ea := Nat.mod_add_div a k
  have eb := Nat.mod_add_div b k
  rw [← ea, ← eb, h, Nat.add_sub_add_left, ← Nat.mul_sub_left_distrib]
  exact Nat.dvd_mul_right _ _

private theorem mixed_bound {x y q : Nat} (hp : OddPrime p) (hq : OddPrime q)
    (lt : q < p) (bd : x < 12*p) (hx : 4 ∣ x) (hy : 4 ∣ y)
    (qx : q ∣ x) (qy : q ∣ y) (eq : x % p = y % p) : x ≤ y := by
  have cq := hp.prime.small (Nat.lt_of_succ_le (Nat.le_trans (by decide) hq.three)) lt
  have f : 4 ∣ x-y := Nat.dvd_sub hx hy
  have g : q ∣ x-y := Nat.dvd_sub qx qy
  have d := (hp.two.pow_right 2 |>.mul_right cq).mul_dvd_of_dvd_of_dvd
    (diff_dvd eq) ((hq.two.symm.pow_left 2).mul_dvd_of_dvd_of_dvd f g)
  by_cases le : x ≤ y
  · exact le
  have v := Nat.le_of_dvd (by omega : 0 < x-y) d
  have := Nat.mul_le_mul_left p (show 12 ≤ 2^2*q from Nat.mul_le_mul_left 4 hq.three)
  omega

theorem no_small_odd {q ax ay : Nat} (hp : OddPrime p) (hq : OddPrime q)
    (lt : q < p) (bound : n < 12*p) (diff : ay = ax + 4*p)
    (c : Mixed p q n ax ay) : False := by
  obtain ⟨hx,hy⟩ := c.counts
  obtain ⟨bx,by'⟩ := c.bounds
  obtain ⟨qx,qy⟩ := c.rotation
  obtain ⟨ex,ey⟩ := c.even
  have q3 := hq.three
  have even : 2 ∣ q-1 := by have := hq.odd; omega
  have dx : 4 ∣ c.x := by rw [hx]; exact Nat.dvd_add c.free (Nat.mul_dvd_mul even ex)
  have dy : 4 ∣ c.y := by
    rw [hy]; simp only [diff]
    exact Nat.dvd_add (Nat.dvd_add c.free (Nat.dvd_mul_right _ _)) (Nat.mul_dvd_mul even ey)
  have eq := Nat.le_antisymm
    (mixed_bound hp hq lt (by omega) dx dy qx qy c.congr)
    (mixed_bound hp hq lt (by omega) dy dx qy qx c.congr.symm)
  have e : (q-1)*(c.ex-c.ey) = 4*p := by rw [Nat.mul_sub_left_distrib]; omega
  obtain ⟨k, hk⟩ : 2 ∣ c.ex-c.ey := Nat.dvd_sub ex ey
  rw [hk, show (q-1)*(2*k) = 2*((q-1)*k) by grind,
    show 4*p = 2*(2*p) by grind] at e
  have d : q-1 ∣ 2*p := ⟨k, (Nat.eq_of_mul_eq_mul_left (by decide) e).symm⟩
  have := Nat.le_of_dvd (by decide : 0 < 2)
    ((hp.prime.small (by omega : 0 < q-1) (by omega)).symm.dvd_of_dvd_mul_right d)
  have three : q = 3 := by omega
  have xp := c.root (by omega)
  obtain ⟨ex4, L, eL⟩ := c.three three xp
  have ey4 : 4 ∣ c.ey := eL.symm ▸ orbit_four L
  have := hp.odd
  simp only [three] at hx hy
  omega

structure BigLift (q ax ay : Nat) where
  a : Nat
  b : Nat
  u : Nat
  v : Nat
  counts : ax = a + q*u ∧ ay = b + q*v
  cap : a ≤ 6 ∧ b ≤ 6
  pair : 2 ∣ u ∧ 2 ∣ v

theorem no_large_odd {q ax ay : Nat} (hp : OddPrime p) (large : 7 ≤ p)
    (hq : OddPrime q) (lt : p < q) (bound : n < 12*p) (hn : 0 < n)
    (eight : 8 ∣ n) (div : q ∣ n) (diff : ay = ax + 4*p)
    (lift : n = 8*q → 8 < q → BigLift q ax ay) : False := by
  have po := hp.odd
  have qo := hq.odd
  obtain ⟨k,hk⟩ := (hq.two.symm.pow_left 3).mul_dvd_of_dvd_of_dvd eight div
  have ek : k = 1 := by
    by_cases z : k = 0
    · simp [z] at hk; omega
    by_cases hi : 2 ≤ k
    · have := Nat.mul_le_mul_left (2^3*q) hi; omega
    omega
  have eq : n = 8*q := by rw [hk,ek,Nat.mul_one]
  let c := lift eq (by omega)
  obtain ⟨hx,hy⟩ := c.counts
  obtain ⟨_,_⟩ := c.cap
  obtain ⟨_,_⟩ := c.pair
  by_cases le : c.v ≤ c.u + 2
  · have := Nat.mul_le_mul_left q le
    rw [Nat.mul_add] at this
    omega
  have := Nat.mul_le_mul_left q (show c.u + 4 ≤ c.v by omega)
  rw [Nat.mul_add] at this
  omega

private theorem prime_divisor (hn : 2 ≤ n) : ∃ q, Prime q ∧ q ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases pn : Prime n
    · exact ⟨n, pn, Nat.dvd_refl _⟩
    apply Classical.byContradiction; intro h
    apply pn
    refine ⟨hn, fun d hd => ?_⟩
    have := Nat.le_of_dvd (by omega : 0 < n) hd
    have nz : d ≠ 0 := by intro e; simp [e] at hd; omega
    by_cases low : 2 ≤ d ∧ d < n
    · obtain ⟨q, pq, qd⟩ := ih d low.2 low.1
      exact False.elim (h ⟨q, pq, Nat.dvd_trans qd hd⟩)
    omega

theorem only_two (hn : 0 < n) (no : ∀ q, OddPrime q → q ∣ n → False) : TwoPower n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases one : n = 1
    · exact ⟨0,one⟩
    obtain ⟨q, pq, qd⟩ := prime_divisor (by omega : 2 ≤ n)
    have ev : 2 ∣ q := by
      apply Classical.byContradiction; intro ne
      exact no q ⟨pq, by omega⟩ qd
    obtain ⟨m,hm⟩ := Nat.dvd_trans ev qd
    obtain ⟨i,hi⟩ := ih m (by omega) (by omega)
      (fun r hr d => no r hr (Nat.dvd_trans d ⟨2, by omega⟩))
    exact ⟨i+1, by rw [Nat.pow_succ, ← hi]; omega⟩


/-! ## From whole cosets to the majority calculation

Each row gives (number of y-roots, number of x-roots). On an occupied
coset the square map is an affine translate of 1+α. Equal sizes of its
nonempty fibers and divisibility by the coset size are the local inputs.
Faithfulness says at most one row can be full at y.
-/

structure Table (n ax ay : Nat) where
  h : Nat
  pow : TwoPower (2*h)
  rows : List (Nat × Nat)
  size : n = rows.length*(2*h)
  xsum : ax = (rows.map Prod.snd).sum
  ysum : ay = (rows.map Prod.fst).sum
  equal : ∀ r ∈ rows, r.1 ≠ 0 → r.2 ≠ 0 → r.1 = r.2
  fibers : ∀ r ∈ rows, r.1 = 0 ∨ r.1 ∣ 2*h
  unique : (rows.map Prod.fst).Pairwise fun a b => a ≠ 2*h ∨ b ≠ 2*h

private theorem remove_full {d : Nat} {l : List Nat} (full : d ∈ l)
    (unique : l.Pairwise (fun a b => a ≠ d ∨ b ≠ d)) :
    ∃ r : List Nat, l.length = r.length + 1 ∧ l.sum = d + r.sum ∧
      d ∉ r ∧ ∀ v, v ∈ l ↔ v ∈ d :: r := by
  induction l with
  | nil => simp at full
  | cons a l ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp unique
    by_cases eq : a = d
    · subst a
      exact ⟨l,rfl,rfl,fun hd => by simpa using first d hd,fun _ => Iff.rfl⟩
    obtain ⟨r,lr,sr,dr,mem⟩ := ih ((List.mem_cons.mp full).resolve_left (Ne.symm eq)) rest
    refine ⟨a::r,by simp [lr],by simp [sr,Nat.add_left_comm],by simp [Ne.symm eq,dr],?_⟩
    intro v
    simp only [List.mem_cons,mem]
    simp [or_left_comm]

private theorem row_witness (l : List (Nat × Nat))
    (uniform : ∀ r ∈ l, r.1 ≠ 0 → r.2 ≠ 0 → r.1 = r.2)
    (pos : (l.map Prod.snd).sum ≠ 0) :
    ∃ v ∈ l.map Prod.fst, v ≤ (l.map Prod.snd).sum := by
  induction l with
  | nil => simp at pos
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons] at pos ⊢
    by_cases e : a.2 = 0
    · obtain ⟨v,hv,le⟩ := ih (fun r hr => uniform r (by simp [hr])) (by omega)
      exact ⟨v, List.mem_cons_of_mem _ hv, by omega⟩
    have := uniform a (by simp)
    exact ⟨a.1, by simp, by omega⟩

theorem Table.toCosets {ax ay : Nat} (t : Table n ax ay) (maj : n < 2*ay) :
    Nonempty (Cosets n ax ay) := by
  let l := t.rows.map Prod.fst
  have size : n = l.length*(2*t.h) := by simp [l,t.size]
  have sy : ay = l.sum := t.ysum
  have pos := t.pow.pos
  have nonfull (v : Nat) (hv : v ∈ l) (ne : v ≠ 2*t.h) :
      v ≤ t.h ∧ (v = 0 ∨ TwoPower v) := by
    obtain ⟨r,hr,he⟩ := List.mem_map.mp hv
    have dv : v = 0 ∨ v ∣ 2*t.h := he ▸ t.fibers r hr
    rcases dv with z|d
    · exact ⟨by omega,.inl z⟩
    obtain ⟨k,hk⟩ := d
    have k2 : 2 ≤ k := by
      by_cases z : k = 0
      · simp [z] at hk; omega
      by_cases o : k = 1
      · simp [o] at hk; omega
      omega
    have := Nat.mul_le_mul_left v k2
    have vp : 0 < v := by
      by_cases z : v = 0
      · simp [z] at hk; omega
      omega
    refine ⟨by omega,.inr (only_two vp ?_)⟩
    intro q hq h
    obtain ⟨i,hi⟩ := t.pow
    have div : q ∣ 2^i := hi ▸ Nat.dvd_trans h (show v ∣ 2*t.h from ⟨k,hk⟩)
    have := (hq.two.pow_right i).eq_one_of_dvd div
    have := hq.three
    omega
  have full : 2*t.h ∈ l := by
    apply Classical.byContradiction; intro no
    have b := sum_bound (h := t.h) (l := l) (fun v hv =>
      (nonfull v hv (fun e => no (e ▸ hv))).1)
    rw [show l.length*(2*t.h) = 2*(l.length*t.h) by grind] at size
    omega
  obtain ⟨r,lr,sr,dr,mem⟩ := remove_full full t.unique
  refine ⟨⟨t.h,r,?_,t.pow,by omega,?_,?_⟩⟩
  · exact size.trans (by rw [lr]; grind)
  · intro v hv
    exact nonfull v ((mem v).mpr (List.mem_cons_of_mem _ hv)) (fun e => dr (e ▸ hv))
  · intro axp
    have eq := t.xsum
    obtain ⟨v,hv,le⟩ := row_witness t.rows t.equal (by omega)
    exact ⟨v,(mem v).mp hv,by omega⟩

/-! ## Combining the local inputs

Here n is |J|, equal to |N| once P is normal. The conditions on mixed
exponents are required only after proving that the sign subgroup is the
whole complement and the y-fiber forces centrality.
-/

structure Kernel (p m g n ax ay : Nat) where
  index : Nat
  positive : 1 ≤ index
  order : g = p*(2*n*index)
  coprime : ¬p ∣ n
  target : Target m n ax ay
  noncentral : Prop
  centralizer : m = 2 → noncentral → CentralBound n ay
  mixed : m = 2 → ¬noncentral → index = 1 →
    ∀ q, OddPrime q → q ∣ n → q < p → Mixed p q n ax ay
  big : m = 2 → ∀ q, OddPrime q → p < q → n = 8*q → 8 < q → BigLift q ax ay
  table : m = 2 → ¬noncentral → TwoPower n → Table n ax ay

/-- s,t are the two common counts and u,v the final counts. -/
structure LocalData (p g : Nat) where
  m : Nat
  s : Nat
  t : Nat
  u : Nat
  v : Nat
  sep : u < v
  ord : OrderData p m g s t u v
  n : Nat
  ax : Nat
  ay : Nat
  central : ¬p ∣ m → p ∣ g → ¬p^2 ∣ g → Incidence p m g n s u v ax ay
  sign : ∀ (h : ¬p ∣ m) (d : p ∣ g) (e : ¬p^2 ∣ g),
    ¬(central h d e).nonnormal → Kernel p m g n ax ay

structure Wide (p g m n ax ay : Nat) : Prop where
  large : 7 ≤ p
  target : m = 2
  order : g = 2*p*n
  power : TwoPower n
  lowerBound : 6*p < n
  upperBound : n < 12*p
  primeTo : ¬p ∣ n
  eight : 8 ∣ n
  difference : ay = ax + 4*p
  rows : n < 2*ay → Nonempty (Cosets n ax ay)

theorem wide_step {s u v ax ay : Nat} (hp : OddPrime p) (lt : g < cutoff p)
    (hm : 2 ≤ m) (pm : ¬p ∣ m) (sep : u < v)
    (c : Incidence p m g n s u v ax ay) (k : Kernel p m g n ax ay) :
    Wide p g m n ax ay := by
  have po := hp.odd
  have h3 := hp.three
  have size := k.order
  have low := Nat.mul_le_mul_left (2*n) k.positive
  rw [Nat.mul_one] at low
  have gn := Nat.mul_le_mul_left p low
  have hi := Nat.lt_of_lt_of_le lt (cutoff_bounds hp).1
  rw [show 24*p*p = p*(24*p) by grind] at hi
  have kn := Nat.lt_of_mul_lt_mul_left (show p*(2*n*k.index) < p*(24*p) by omega)
  have bound : n < 12*p := by omega
  obtain ⟨d,hd,delta⟩ := incidence_step sep c
  have mt := target_order hp hm pm bound hd delta k.target
  obtain ⟨eight, four⟩ := k.target.involutions mt
  have cap := c.cap
  have large : 7 ≤ p := by
    have dv : 4 ∣ d := (show Nat.Coprime 4 p from hp.two.symm.pow_left 2).dvd_of_dvd_mul_left
      (show 4 ∣ p*d by rw [← show ay-ax = p*d by omega]; exact four)
    have := Nat.mul_le_mul_left p (show 4 ≤ d by omega)
    by_cases e : p = 3
    · subst p; simp [cutoff] at lt; omega
    by_cases f : p = 5
    · subst p; simp [cutoff] at lt; omega
    omega
  obtain ⟨dd,lb,cb⟩ := sharp_counts hp large bound k.coprime hd delta four cap
    (fun e => (c.high e).2)
  have cent := fun h => cb (k.centralizer mt h)
  have idx : k.index = 1 := by
    have := k.positive
    by_cases bad : 2 ≤ k.index
    · have := Nat.mul_le_mul_left (2*n) bad; omega
    omega
  have order : g = 2*p*n := size.trans (by rw [idx,Nat.mul_one]; grind)
  have diff : ay = ax + 4*p := by rw [dd] at delta; omega
  have pow := only_two (by omega : 0 < n) (by
    intro q hq qn
    rcases Nat.lt_trichotomy q p with l|e|r
    · exact no_small_odd hp hq l bound diff (k.mixed mt cent idx q hq qn l)
    · exact k.coprime (e ▸ qn)
    · exact no_large_odd hp large hq r bound (by omega) eight qn diff (k.big mt q hq r))
  exact ⟨large, mt, order, pow, lb, bound, k.coprime, eight, diff,
    (k.table mt cent pow).toCosets⟩

def Valid (c : LocalData p g) : Prop := 2 ≤ c.m ∧ 2*p*c.m ∣ g ∧ g ≠ 2*p*c.m

theorem wide (hp : OddPrime p) (hg : 0 < g) (lt : g < cutoff p) (c : LocalData p g) (valid : Valid c) :
    Wide p g c.m c.n c.ax c.ay := by
  obtain ⟨pm,pg,p2⟩ := order_cutoff hp hg lt c.sep valid c.ord
  let i := c.central pm pg p2
  have norm := normality hp valid.1 lt c.sep i
  exact wide_step hp lt valid.1 pm c.sep i (c.sign pm pg p2 norm)

/-- In the normal case xp and yp in (13) count roots in the
inverting coset of the sign subgroup. This recovers (14) and (3). -/
theorem outside_counts (hp : OddPrime p) (hg : 0 < g) (lt : g < cutoff p)
    (c : LocalData p g) (valid : Valid c) :
    ∃ bx by' : Nat, c.s = c.ax + p*bx ∧ c.s = c.ay + p*by' ∧
      c.u = p*(c.ax+bx) ∧ c.v = p*(c.ay+by') ∧ bx = by'+4 := by
  obtain ⟨pm,pg,p2⟩ := order_cutoff hp hg lt c.sep valid c.ord
  let i := c.central pm pg p2
  have hl := i.normal (normality hp valid.1 lt c.sep i)
  have diff := (wide hp hg lt c valid).difference
  have h3 := hp.three
  obtain ⟨sx,sy⟩ := i.squares
  obtain ⟨fx,fy⟩ := i.finals
  have e (a b s u : Nat) (sq : s = a + p*b) (last : u = s + (p-1)*i.l*a) :
      u = p*(a+b) := by
    rw [last,sq,hl,Nat.mul_one,Nat.mul_add,Nat.sub_mul,Nat.one_mul]
    have := Nat.mul_le_mul_right a (show 1 ≤ p by omega)
    rw [Nat.one_mul] at this
    omega
  refine ⟨i.xp,i.yp,sx,sy,e _ _ _ _ sx fx,e _ _ _ _ sy fy,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < p)
  rw [Nat.mul_add]
  omega

/-- No two different powers of two can both be in the strict wide window. -/
theorem unique_power (ha : TwoPower a) (hb : TwoPower b)
    (aa : 6*p < a) (ab : a < 12*p) (ba : 6*p < b) (bb : b < 12*p) : a = b := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  rcases Nat.lt_trichotomy i j with h|e|h
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ j from h)
    rw [Nat.pow_succ] at this; omega
  · rw [e]
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show j+1 ≤ i from h)
    rw [Nat.pow_succ] at this; omega

theorem gap (hp : OddPrime p) (large : 7 ≤ p) (hg : 0 < g)
    (lt : g < upper p) (c : LocalData p g) (valid : Valid c) :
    c.ax = 0 ∧ TwoPower (p-1) ∧ g = lower p := by
  have w := wide hp hg (Nat.lt_trans lt (upper_inside large)) c valid
  have e := w.order
  have small : c.n < 8*(p+1) := Nat.lt_of_mul_lt_mul_left
    (show 2*p*c.n < 2*p*(8*(p+1)) from e ▸
      (show g < 2*p*(8*(p+1)) by rw [show 2*p*(8*(p+1)) = upper p by unfold upper; grind]; exact lt))
  have ne : c.n ≠ 8*p := fun h => w.primeTo (h.symm ▸ Nat.dvd_mul_left p 8)
  have := w.eight
  have diff := w.difference
  obtain ⟨data⟩ := w.rows (by omega)
  obtain ⟨z, order, pow⟩ := strict_order hp large w.power diff (by omega) data
  exact ⟨z,pow,e.trans (by rw [order]; unfold lower; grind)⟩

theorem endpoint (hp : OddPrime p) (large : 7 ≤ p) (c : LocalData p (upper p)) (valid : Valid c) :
    TwoPower (p+1) := by
  have pos : 0 < upper p := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  have w := wide hp pos (upper_inside large) c valid
  have eq := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*p)
    (show 2*p*c.n = 2*p*(8*(p+1)) from w.order.symm.trans (by unfold upper; grind))
  exact TwoPower.divide8 (eq ▸ w.power)

/-! ## Finite groups and root fibers

A census is a list with exactly one occurrence of each point. The
product census gives iterated sums, including on the concrete groups.
-/

def hit {A : Type} [DecidableEq A] (x y : A) : Nat := if x = y then 1 else 0

section
variable {A B : Type} [DecidableEq A] [DecidableEq B]

@[simp] theorem hit_same (x : A) : hit x x = 1 := by simp [hit]
theorem hit_miss {x y : A} (h : x ≠ y) : hit x y = 0 := by simp [hit,h]

@[simp] theorem hit_pair (x y : A) (z w : B) :
    hit (x,z) (y,w) = hit x y * hit z w := by
  by_cases h : x = y <;> simp [hit,h]

structure Census (A : Type) [DecidableEq A] where
  list : List A
  once : ∀ a, (list.map fun x => hit x a).sum = 1

namespace Census

def total (s : Census A) (f : A → Nat) := (s.list.map f).sum
def card (s : Census A) := s.list.length

@[simp] theorem point (s : Census A) (a : A) : s.total (fun x => hit x a) = 1 := s.once a

theorem congr (s : Census A) {f g : A → Nat} (h : ∀ x, f x = g x) :
    s.total f = s.total g := congrArg s.total (funext h)

theorem add (s : Census A) (f g : A → Nat) :
    s.total (fun x => f x + g x) = s.total f + s.total g := by
  unfold total
  induction s.list with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons]; omega

@[simp] theorem mulLeft (s : Census A) (k : Nat) (f : A → Nat) :
    s.total (fun x => k * f x) = k * s.total f := by
  unfold total
  induction s.list with
  | nil => simp
  | cons a l ih => simp [ih,Nat.mul_add]

@[simp] theorem mulRight (s : Census A) (f : A → Nat) (k : Nat) :
    s.total (fun x => f x * k) = s.total f * k := by
  simpa only [Nat.mul_comm k] using s.mulLeft k f

@[simp] theorem const (s : Census A) (k : Nat) :
    s.total (fun _ => k) = s.card * k := by
  unfold total card
  induction s.list with
  | nil => simp
  | cons a l ih => simp [ih,Nat.succ_mul,Nat.add_comm]

omit [DecidableEq A] in
private theorem rect (l : List A) (t : Census B) (f : A × B → Nat) :
    ((l.flatMap (fun a => t.list.map (fun b => (a,b)))).map f).sum =
    (l.map fun a => t.total (fun b => f (a,b))).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,
      List.map_cons,List.sum_cons,List.map_map]; rfl

def prod (s : Census A) (t : Census B) : Census (A × B) where
  list := s.list.flatMap fun a => t.list.map (fun b => (a,b))
  once := by
    rintro ⟨a,b⟩
    rw [rect]
    change s.total (fun x => t.total (fun y => hit (x,y) (a,b))) = 1
    simp

theorem iter (s : Census A) (t : Census B) (f : A × B → Nat) :
    (s.prod t).total f = s.total (fun a => t.total (fun b => f (a,b))) :=
  rect s.list t f

@[simp] theorem card_prod (s : Census A) (t : Census B) : (s.prod t).card = s.card*t.card := by
  simpa using s.iter t (fun _ => 1)

private theorem list_once (a : A) (l : List A) (h : l.Nodup) :
    (l.map (fun x => hit x a)).sum = if a ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp h
    by_cases e : x = a
    · subst x; simp [ih ht,hn]
    · simp [hit_miss e,ih ht,Ne.symm e]

def fin (n : Nat) : Census (Fin n) where
  list := List.finRange n
  once a := by rw [list_once a _ (List.nodup_finRange n)]; simp

def bit : Census Bool where
  list := [false,true]
  once := by intro a; cases a <;> decide

@[simp] theorem card_fin (n : Nat) : (fin n).card = n := by simp [card,fin]
@[simp] theorem card_bit : bit.card = 2 := rfl
theorem splitBit (f : Bool → Nat) : bit.total f = f false + f true := by simp [bit,total]

theorem swap (s : Census A) (t : Census B) (f : A → B → Nat) :
    s.total (fun a => t.total (f a)) = t.total (fun b => s.total (fun a => f a b)) := by
  unfold total
  induction s.list with
  | nil => exact ((t.const 0).trans (Nat.mul_zero _)).symm
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    exact (t.add (f a) (fun b => (l.map (fun x => f x b)).sum)).symm

theorem reindex (s : Census A) (u : A → A) (inv : ∀ a, u (u a) = a) (f : A → Nat) :
    s.total (fun x => f (u x)) = s.total f := by
  have e : ∀ a b, hit b (u a) * f (u a) = hit a (u b) * f b := by
    intro a b
    by_cases h : b = u a
    · subst b; simp [inv]
    have ne : a ≠ u b := by intro h'; rw [h',inv] at h; exact h rfl
    rw [hit_miss h,hit_miss ne,Nat.zero_mul,Nat.zero_mul]
  have k := s.swap s (fun a b => hit b (u a) * f (u a))
  simp only [mulRight,point,Nat.one_mul] at k
  simpa only [e,mulRight,point,Nat.one_mul] using k

end Census

structure Law (A : Type) where
  unit : A
  op : A → A → A
  assoc : ∀ x y z, op (op x y) z = op x (op y z)
  left : ∀ x, op unit x = x
  right : ∀ x, op x unit = x
  inverse : ∀ x, ∃ y, op x y = unit

namespace Law

def prod (g : Law A) (h : Law B) : Law (A × B) where
  unit := (g.unit,h.unit)
  op x y := (g.op x.1 y.1,h.op x.2 y.2)
  assoc x y z := Prod.ext (g.assoc _ _ _) (h.assoc _ _ _)
  left x := Prod.ext (g.left _) (h.left _)
  right x := Prod.ext (g.right _) (h.right _)
  inverse x := by
    obtain ⟨a,ha⟩ := g.inverse x.1
    obtain ⟨b,hb⟩ := h.inverse x.2
    exact ⟨(a,b), Prod.ext ha hb⟩

def power (g : Law A) (x : A) : Nat → A
  | 0 => g.unit
  | k+1 => g.op (g.power x k) x

omit [DecidableEq A] in
@[simp] theorem one (g : Law A) (x : A) : g.power x 1 = x := g.left _
omit [DecidableEq A] in
@[simp] theorem two (g : Law A) (x : A) : g.power x 2 = g.op x x := by
  change g.op (g.power x 1) x = _
  rw [one]

omit [DecidableEq A] in
theorem even (g : Law A) (x : A) (k : Nat) :
    g.power x (2*k) = g.power (g.op x x) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,power,power,ih,g.assoc,power]


def roots (g : Law A) (s : Census A) (j : Nat) (z : A) :=
  s.total fun x => hit (g.power x j) z

theorem prod_roots (g : Law A) (h : Law B) (s : Census A) (t : Census B)
    (j : Nat) (x : A) (y : B) :
    (g.prod h).roots (s.prod t) j (x,y) = g.roots s j x * h.roots t j y := by
  have e (a : A) (b : B) : (g.prod h).power (a,b) j = (g.power a j,h.power b j) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [power,ih]; rfl
  simp only [roots,Census.iter,e,hit_pair,Census.mulLeft,Census.mulRight]

theorem odd_swap (g : Law A) (s : Census A) (u : A → A) (x : A)
    (inv : ∀ a, u (u a) = a) (sq : ∀ a, g.op (u a) (u a) = g.op a a)
    (mul : ∀ a b, g.op a (u b) = u (g.op a b)) (k : Nat) :
    g.roots s (2*k+1) x = g.roots s (2*k+1) (u x) := by
  unfold roots
  rw [← s.reindex u inv (fun a => hit (g.power a (2*k+1)) (u x))]
  apply s.congr
  intro a
  rw [power,even,power,even,sq,mul]
  have eq (b : A) : u b = u x ↔ b = x :=
    ⟨fun e => by simpa only [inv] using congrArg u e, congrArg u⟩
  simp [hit,eq]

end Law

def Squarefree (j : Nat) : Prop := ∀ d, 2 ≤ d → ¬d*d ∣ j

def Property (g : Law A) (s : Census A) (x y : A) (p : Nat) : Prop :=
  (∃ m, 0 < m ∧ g.power x m = g.unit ∧ g.power y m = g.unit ∧
    ∀ i, 0 < i → i < m → g.power x i ≠ g.unit ∧ g.power y i ≠ g.unit) ∧
  (∀ j, 0 < j → j < 2*p → Squarefree j → g.roots s j x = g.roots s j y) ∧
  g.roots s (2*p) x < g.roots s (2*p) y

def Attained (p n : Nat) : Prop :=
  ∃ (A : Type) (inst : DecidableEq A), letI := inst
    ∃ (g : Law A) (s : Census A) (x y : A), s.card = n ∧ Property g s x y p

end

/-! ## Cyclic coordinates. All moduli are positive. -/
namespace Cyc
variable {h k : Nat} [NeZero n]

omit [NeZero n] in
theorem assoc (a b c : Fin n) : a+b+c = a+(b+c) := by
  apply Fin.ext
  simp only [Fin.val_add,Nat.add_mod_mod,Nat.mod_add_mod,Nat.add_assoc]

omit [NeZero n] in
theorem comm (a b : Fin n) : a+b = b+a := by
  apply Fin.ext
  simp only [Fin.val_add,Nat.add_comm]

@[simp] theorem negAdd (a : Fin n) : -a + a = 0 := by
  by_cases z : a = 0
  · subst a; apply Fin.ext; rw [Fin.val_add, Fin.val_neg, ite_eq_left (by rfl)]; simp
  apply Fin.ext
  simp [Fin.val_add,Fin.val_neg,z,Nat.sub_add_cancel (Nat.le_of_lt a.isLt)]

@[simp] theorem addNeg (a : Fin n) : a + -a = 0 := by rw [comm,negAdd]

theorem inverse_unique {a b : Fin n} (e : a+b = 0) : b = -a := by
  have := congrArg (fun z => -a + z) e
  simpa only [← assoc,negAdd,Fin.zero_add,Fin.add_zero] using this

@[simp] theorem doubleNeg (a : Fin n) : - -a = a := (inverse_unique (negAdd a)).symm
@[simp] theorem negZero : -(0 : Fin n) = 0 := (inverse_unique (Fin.add_zero _)).symm

omit [NeZero n] in
theorem shuffle (a b c d : Fin n) : a+b+(c+d) = a+c+(b+d) := by
  rw [assoc, ← assoc b c, comm b c, assoc,assoc]

@[simp] theorem negSum (a b : Fin n) : -(a+b) = -a + -b :=
  (inverse_unique (by rw [shuffle,addNeg,addNeg,Fin.add_zero])).symm

def act (b : Bool) (x : Fin n) := if b then -x else x
omit [NeZero n] in
@[simp] theorem act_false (x : Fin n) : act false x = x := rfl
omit [NeZero n] in
@[simp] theorem act_true (x : Fin n) : act true x = -x := rfl
@[simp] theorem act_add (b : Bool) (x y : Fin n) :
    act b (x+y) = act b x + act b y := by cases b <;> simp
@[simp] theorem act_twice (a b : Bool) (x : Fin n) :
    act a (act b x) = act (a ^^ b) x := by cases a <;> cases b <;> simp
@[simp] theorem act_zero (b : Bool) : act b (0 : Fin n) = 0 := by cases b <;> simp

def scale (k : Nat) (x : Fin n) : Fin n := Fin.ofNat n (k*x.val)

@[simp] theorem val_scale (k : Nat) (x : Fin n) : (scale k x).val = k*x.val % n := rfl

@[simp] theorem scale_zero (x : Fin n) : scale 0 x = 0 := by apply Fin.ext; simp
@[simp] theorem scale_null (k : Nat) : scale k (0 : Fin n) = 0 := by apply Fin.ext; simp
theorem scale_succ (k : Nat) (x : Fin n) : scale (k+1) x = scale k x + x := by
  apply Fin.ext
  simp only [Fin.val_add,val_scale,Nat.mod_add_mod,Nat.succ_mul]

theorem scale_add (k : Nat) (x y : Fin n) : scale k (x+y) = scale k x + scale k y := by
  apply Fin.ext
  simp only [Fin.val_add,val_scale,Nat.mul_mod_mod,Nat.add_mod_mod,Nat.mod_add_mod,Nat.mul_add]

theorem scale_eq_zero (cop : Nat.Coprime n k) (x : Fin n) :
    scale k x = 0 ↔ x = 0 := by
  constructor
  · intro e
    have dv := cop.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero
      (show k*x.val % n = 0 from congrArg Fin.val e))
    apply Fin.ext
    by_cases h : x.val = 0
    · exact h
    have := Nat.le_of_dvd (by omega : 0 < x.val) dv
    omega
  · intro e; rw [e, scale_null]

theorem scale_cancel (cop : Nat.Coprime n k) (x y : Fin n) (e : scale k y = y) :
    hit (scale k x) y = hit x y := by
  have iff : scale k x = y ↔ x = y := by
    constructor
    · intro h
      have h1 := scale_add k y (-y)
      rw [addNeg,scale_null,e] at h1
      have h2 : scale k (x + -y) = 0 := by rw [scale_add,h]; exact h1.symm
      have h3 := inverse_unique ((scale_eq_zero cop _).mp h2)
      simpa using congrArg Neg.neg h3.symm
    · intro h; rw [h,e]
  simp [hit,iff]

omit [NeZero n] in
theorem under_two (x : Fin n) : (x+x).val =
    if 2*x.val < n then 2*x.val else 2*x.val - n := by
  rw [Fin.val_add, ← Nat.two_mul]
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

variable [NeZero h]

def mid (h : Nat) [NeZero h] : Fin (2*h) := ⟨h, by have := NeZero.ne h; omega⟩

@[simp] theorem mid_val : (mid h).val = h := rfl
@[simp] theorem mid_ne : mid h ≠ 0 := fun e => NeZero.ne h (congrArg Fin.val e)

@[simp] theorem mid_twice : mid h + mid h = 0 := by
  apply Fin.ext; simp [under_two]

@[simp] theorem mid_neg : -mid h = mid h := (inverse_unique mid_twice).symm

@[simp] theorem act_mid (b : Bool) : act b (mid h) = mid h := by cases b <;> simp

theorem scale_mid (odd : k%2 = 1) : scale k (mid h) = mid h := by
  have dbl (t : Nat) : scale (2*t) (mid h) = 0 := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ,scale_succ,scale_succ,ih,Fin.zero_add,mid_twice]
  rw [show k = 2*(k/2)+1 by omega,scale_succ,dbl,Fin.zero_add]

theorem mid_doubled : ∀ i : Fin (2*h), scale h (i+i) = 0 := by
  intro i
  apply Fin.ext
  simp only [val_scale,Fin.val_add,Fin.val_zero,Nat.mul_mod_mod]
  rw [show h*(i.val+i.val) = 2*h*i.val by grind, Nat.mul_mod_right]

end Cyc

namespace Cyc
variable {h k : Nat} [NeZero h]

private theorem two_points {n : Nat} (f : Fin n → Fin n) (z u v : Fin n)
    (ne : u ≠ v) (eq : ∀ i, f i = z ↔ i = u ∨ i = v) :
    (Census.fin n).total (fun i => hit (f i) z) = 2 := by
  have e : (fun i => hit (f i) z) = fun i => hit i u + hit i v := by
    funext i
    by_cases a : i = u
    · subst i; simp [hit,eq,ne]
    by_cases b : i = v
    · subst i; simp [hit,eq,Ne.symm ne]
    simp [hit,eq,a,b]
  rw [e,Census.add,Census.point,Census.point]

theorem doubles_zero :
    (Census.fin (2*h)).total (fun i => hit (i+i) 0) = 2 := by
  refine two_points (fun i => i+i) 0 0 (mid h) (Ne.symm mid_ne) ?_
  intro i
  rw [Fin.ext_iff, Fin.ext_iff (a := i) (b := 0), Fin.ext_iff (a := i) (b := mid h),
    under_two, mid_val, Fin.val_zero]
  split <;> omega

theorem doubles_mid_even (he : h%2 = 0) :
    (Census.fin (2*h)).total (fun i => hit (i+i) (mid h)) = 2 := by
  have hp := NeZero.ne h
  let u : Fin (2*h) := ⟨h/2, by omega⟩
  let v : Fin (2*h) := ⟨h+h/2, by omega⟩
  refine two_points (fun i => i+i) _ u v ?_ ?_
  · intro e
    have := congrArg Fin.val e
    change h/2 = h+h/2 at this
    omega
  intro i
  rw [Fin.ext_iff,Fin.ext_iff (a := i) (b := u), Fin.ext_iff (a := i) (b := v),
    under_two,mid_val]
  change _ ↔ i.val = h/2 ∨ i.val = h+h/2
  split <;> omega

theorem doubles_mid_odd (ho : h%2 = 1) :
    (Census.fin (2*h)).total (fun i => hit (i+i) (mid h)) = 0 := by
  have e (i : Fin (2*h)) : hit (i+i) (mid h) = 0 := by
    apply hit_miss
    intro hi
    have := congrArg Fin.val hi
    rw [under_two,mid_val] at this
    split at this <;> omega
  simp [e]

theorem odd_doubles (hp : OddPrime p) [NeZero p] :
    (Census.fin p).total (fun i => hit (i+i) 0) = 1 := by
  have e (i : Fin p) : hit (i+i) 0 = hit i 0 := by
    have e1 : scale 2 i = i+i := by
      rw [show 2 = 0+1+1 by rfl,scale_succ,scale_succ,scale_zero,Fin.zero_add]
    rw [← e1]
    exact scale_cancel hp.two i _ (scale_null _)
  simp [e]

end Cyc

theorem earlier_even {k : Nat} (hp : OddPrime p) (h : 0 < 2*k) (lt : 2*k < 2*p)
    (sf : Squarefree (2*k)) : k%2 = 1 ∧ Nat.Coprime p k := by
  have := sf 2 (by decide)
  exact ⟨by omega,hp.prime.small (by omega) (by omega)⟩

theorem neighbor_coprime {h k : Nat} (power : TwoPower h) (odd : k%2 = 1) :
    Nat.Coprime (2*h) k := by
  obtain ⟨i,rfl⟩ := power
  have c : Nat.Coprime 2 k :=
    (show Prime 2 by exact checkPrime (by decide) (by decide)).coprime (by omega)
  exact c.mul_left (c.pow_left i)

theorem twice_squarefree (hp : OddPrime p) : Squarefree (2*p) := by
  intro d hd h
  have nd : ¬p ∣ d := by
    intro dv
    have dvd := Nat.dvd_trans (Nat.mul_dvd_mul dv dv) h
    have := Nat.le_of_dvd (by decide : 0 < 2)
      (Nat.dvd_of_mul_dvd_mul_right (by have := hp.three; omega : 0 < p) dvd)
    have := hp.three
    omega
  have cop := hp.prime.coprime nd
  have := Nat.le_of_dvd (by decide : 0 < 2) (cop.symm.mul_left cop.symm |>.dvd_of_dvd_mul_right h)
  have := Nat.mul_le_mul hd hd
  omega

/-! ## The quaternion factors for the lower endpoint (§8.1) -/

namespace Quaternion
open Cyc
abbrev Q (h : Nat) := Bool × Fin (2*h)
variable {h k : Nat} [NeZero h]

def mul (x y : Q h) : Q h :=
  (x.1 ^^ y.1, x.2 + act x.1 y.2 + (if x.1 && y.1 then mid h else 0))

theorem assoc (x y z : Q h) : mul (mul x y) z = mul x (mul y z) := by
  obtain ⟨b,i⟩ := x
  obtain ⟨c,j⟩ := y
  obtain ⟨d,k⟩ := z
  cases b <;> cases c <;> cases d <;> simp [mul,Cyc.assoc]
  all_goals simp [← Cyc.assoc,Cyc.comm]

def law (h : Nat) [NeZero h] : Law (Q h) where
  unit := (false,0)
  op := mul
  assoc := assoc
  left := by rintro ⟨b,i⟩; simp [mul]
  right := by rintro ⟨b,i⟩; simp [mul]
  inverse := by
    rintro ⟨b,i⟩
    cases b
    · exact ⟨(false,-i),by simp [mul]⟩
    · exact ⟨(true,i+mid h),by simp [mul,← Cyc.assoc]⟩

def census (h : Nat) := Census.bit.prod (Census.fin (2*h))
def negOne (h : Nat) [NeZero h] : Q h := (false,mid h)

@[simp] theorem size (h : Nat) : (census h).card = 4*h := by simp [census]; omega

theorem rotation (i : Fin (2*h)) (k : Nat) :
    (law h).power (false,i) k = (false,scale k i) := by
  induction k with
  | zero => simp [Law.power,law]
  | succ k ih =>
    rw [Law.power,ih]
    change mul _ _ = _
    simp [mul,scale_succ]

theorem square (b : Bool) (i : Fin (2*h)) :
    mul (b,i) (b,i) = (false, if b then mid h else i+i) := by
  cases b <;> simp [mul]

theorem counts (k : Nat) (z : Fin (2*h)) :
    (law h).roots (census h) (2*k) (false,z) =
      (Census.fin (2*h)).total (fun i => hit (scale k (i+i)) z) +
      (2*h)*hit (scale k (mid h)) z := by
  unfold Law.roots census
  rw [Census.iter,Census.splitBit]
  simp only [Law.even,show (law h).op = mul by rfl,square,rotation,
    Bool.false_eq_true,↓reduceIte,hit_pair,hit_same,Nat.one_mul,Census.const,Census.card_fin]

end Quaternion

namespace Quaternion
open Cyc
variable {h k : Nat} [NeZero h]

def twist (x : Q h) : Q h := (x.1,x.2 + mid h)

theorem swap (k : Nat) :
    (law h).roots (census h) (2*k+1) (law h).unit =
    (law h).roots (census h) (2*k+1) (negOne h) := by
  have e : twist (law h).unit = negOne h := by simp [law,twist,negOne]
  rw [← e]
  apply Law.odd_swap
  · rintro ⟨b,i⟩
    simp [twist,Cyc.assoc]
  · rintro ⟨b,i⟩
    change mul (b,i+mid h) (b,i+mid h) = mul (b,i) (b,i)
    rw [square,square,Cyc.shuffle i (mid h) i (mid h),mid_twice,Fin.add_zero]
  · rintro ⟨b,i⟩ ⟨c,j⟩
    change mul _ _ = twist (mul _ _)
    cases b <;> cases c <;> simp [mul,twist,Cyc.assoc]

theorem regular (odd : k%2 = 1) (cop : Nat.Coprime (2*h) k) :
    (law h).roots (census h) (2*k) (law h).unit = 2 ∧
    (law h).roots (census h) (2*k) (negOne h) =
      (if h%2 = 0 then 2 else 0) + 2*h := by
  have mz := scale_mid (h := h) odd
  change (law h).roots _ _ (false,0) = _ ∧ (law h).roots _ _ (false,mid h) = _
  rw [counts,counts,mz,hit_miss mid_ne,hit_same,Nat.mul_zero,Nat.add_zero,Nat.mul_one]
  have e (i : Fin (2*h)) := scale_cancel cop i 0 (scale_null _)
  have f (i : Fin (2*h)) := scale_cancel cop i _ mz
  simp only [e,f,doubles_zero,true_and,Nat.add_right_cancel_iff]
  split
  · exact doubles_mid_even (by assumption)
  · exact doubles_mid_odd (by omega)

theorem last (hp : OddPrime p) [NeZero p] :
    (law p).roots (census p) (2*p) (law p).unit = 2*p ∧
    (law p).roots (census p) (2*p) (negOne p) = 2*p := by
  change (law p).roots _ _ (false,0) = _ ∧ (law p).roots _ _ (false,mid p) = _
  rw [counts, counts]
  simp [mid_doubled, scale_mid hp.odd, hit_miss mid_ne,hit_miss (Ne.symm mid_ne)]

theorem neg_sq : (law h).op (negOne h) (negOne h) = (law h).unit := by
  change mul _ _ = (false,0)
  simp [negOne,mul]

theorem neg_ne : negOne h ≠ (law h).unit := by
  intro e
  exact mid_ne (congrArg Prod.snd e)

theorem attain (hp : OddPrime p) (pow : TwoPower (p-1)) : Attained p (lower p) := by
  have h3 := hp.three
  have po := hp.odd
  haveI : NeZero p := ⟨by omega⟩
  haveI : NeZero (p-1) := ⟨by omega⟩
  let a := law p
  let b := law (p-1)
  let s := census p
  let t := census (p-1)
  refine ⟨Q p × Q (p-1), inferInstance, a.prod b, s.prod t,
    (negOne p,b.unit), (a.unit,negOne (p-1)), ?_, ?_, ?_, ?_⟩
  · simp only [s,t,Census.card_prod,size,lower]
    grind
  · refine ⟨2, by decide, ?_, ?_, ?_⟩
    · rw [Law.two]; exact Prod.ext neg_sq (b.left _)
    · rw [Law.two]; exact Prod.ext (a.left _) neg_sq
    · intro i lo hi
      rw [show i = 1 by omega,Law.one,Law.one]
      exact ⟨fun e => neg_ne (congrArg Prod.fst e), fun e => neg_ne (congrArg Prod.snd e)⟩
  · intro j lo hi sf
    rw [Law.prod_roots,Law.prod_roots]
    dsimp only [a,b,s,t]
    by_cases odd : j%2 = 1
    · rw [show j = 2*(j/2)+1 by omega,swap,swap (h := p)]
    obtain ⟨k,rfl⟩ : ∃ k, j = 2*k := ⟨j/2,by omega⟩
    obtain ⟨ko,ck⟩ := earlier_even hp lo hi sf
    have c2 : Nat.Coprime 2 k :=
      (show Prime 2 by exact checkPrime (by decide) (by decide)).coprime (by omega)
    obtain ⟨e1,e2⟩ := regular ko (c2.mul_left ck)
    obtain ⟨e3,e4⟩ := regular ko (neighbor_coprime pow ko)
    rw [e1,e2,e3,e4,ite_eq_right (by omega : ¬p%2 = 0),ite_eq_left (by omega : (p-1)%2 = 0)]
    omega
  · rw [Law.prod_roots,Law.prod_roots]
    dsimp only [a,b,s,t]
    obtain ⟨e1,e2⟩ := last hp
    obtain ⟨e3,e4⟩ := regular po (neighbor_coprime pow po)
    rw [e1,e2,e3,e4,ite_eq_left (by omega : (p-1)%2 = 0), Nat.mul_lt_mul_left (by omega : 0 < 2*p)]
    omega

end Quaternion

/-! ## The upper endpoint (§8.2)

Coordinates (e,c,d) encode u^(c+2d) v^e. The carry into d includes
the inversion of u by v. The remaining coordinates are w and a.
-/
namespace Plus
open Cyc

abbrev Bits := Bool × Bool × Bool
abbrev Element (p h : Nat) := Bits × Fin p × Fin (2*h)

def bits (x y : Bits) : Bits :=
  (x.1 ^^ y.1, x.2.1 ^^ y.2.1, x.2.2 ^^ y.2.2 ^^ ((x.1 ^^ x.2.1) && y.2.1))

def empty : Bits := (false,false,false)

theorem bits_assoc (x y z : Bits) : bits (bits x y) z = bits x (bits y z) := by
  have id : ∀ a b c d e f g h i : Bool,
      bits (bits (a,b,c) (d,e,f)) (g,h,i) = bits (a,b,c) (bits (d,e,f) (g,h,i)) := by
    decide
  exact id x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2 z.1 z.2.1 z.2.2

def flip (x : Bits) : Bits := (x.1,x.2.1,x.2.2 ^^ ((x.1 ^^ x.2.1) && x.2.1))
theorem bits_inverse (x : Bits) : bits x (flip x) = empty := by
  have e : ∀ a b c : Bool, bits (a,b,c) (flip (a,b,c)) = empty := by decide
  exact e x.1 x.2.1 x.2.2

variable {h k : Nat} [NeZero p] [NeZero h]

omit [NeZero p] [NeZero h] in
def mul (x y : Element p h) : Element p h :=
  (bits x.1 y.1,x.2.1 + act x.1.1 y.2.1,x.2.2 + act x.1.2.1 y.2.2)

theorem assoc (x y z : Element p h) : mul (mul x y) z = mul x (mul y z) := by
  simp only [mul,bits_assoc,Cyc.assoc,act_add,act_twice]
  rfl

def law (p h : Nat) [NeZero p] [NeZero h] : Law (Element p h) where
  unit := (empty,0,0)
  op := mul
  assoc := assoc
  left := by rintro ⟨⟨a,b,c⟩,i,j⟩; simp [empty,mul,bits]
  right := by rintro ⟨⟨a,b,c⟩,i,j⟩; simp [empty,mul,bits]
  inverse := by
    rintro ⟨x,i,j⟩
    exact ⟨(flip x, act x.1 (-i), act x.2.1 (-j)), by simp [mul,bits_inverse]⟩

def census (p h : Nat) : Census (Element p h) :=
  (Census.bit.prod (Census.bit.prod Census.bit)).prod
    ((Census.fin p).prod (Census.fin (2*h)))

theorem size (p h : Nat) : (census p h).card = 16*p*h := by
  simp only [census,Census.card_prod,Census.card_bit,Census.card_fin]
  grind

def x (p h : Nat) [NeZero p] [NeZero h] : Element p h := (empty,0,mid h)
def y (p h : Nat) [NeZero p] [NeZero h] : Element p h := ((false,false,true),0,0)

omit [NeZero p] [NeZero h] in
def twist (z : Element p h) : Element p h :=
  ((z.1.1,z.1.2.1,!z.1.2.2),z.2.1,z.2.2 + mid h)

theorem square (e c d : Bool) (w : Fin p) (a : Fin (2*h)) :
    mul ((e,c,d),w,a) ((e,c,d),w,a) =
    ((false,false,!e && c),if e then 0 else w+w,if c then 0 else a+a) := by
  cases e <;> cases c <;> simp [mul,bits]

theorem odd_swap (k : Nat) :
    (law p h).roots (census p h) (2*k+1) (x p h) =
    (law p h).roots (census p h) (2*k+1) (y p h) := by
  have xy : twist (x p h) = y p h := by simp [twist,x,y,empty]
  rw [← xy]
  refine Law.odd_swap _ _ twist _ ?_ ?_ ?_ _
  · rintro ⟨⟨a,b,c⟩,w,i⟩
    simp [twist,Cyc.assoc]
  · rintro ⟨⟨a,b,c⟩,w,i⟩
    change mul ((a,b,!c),w,i+mid h) ((a,b,!c),w,i+mid h) =
      mul ((a,b,c),w,i) ((a,b,c),w,i)
    rw [square,square,shuffle i (mid h) i (mid h),mid_twice,Fin.add_zero]
  · rintro ⟨⟨a,b,c⟩,w,i⟩ ⟨⟨d,e,f⟩,z,j⟩
    change mul _ _ = twist (mul _ _)
    simp [mul,bits,twist,Cyc.assoc]

def toggle (k : Nat) (d : Bool) := decide (k%2 = 1) && d

theorem toggle_succ (k : Nat) (d : Bool) : toggle (k+1) d = (toggle k d ^^ d) := by
  by_cases odd : k%2 = 1
  · simp [toggle,odd,show (k+1)%2 = 0 by omega]
  simp [toggle,odd,show (k+1)%2 = 1 by omega]

theorem rotation (d : Bool) (w : Fin p) (a : Fin (2*h)) (k : Nat) :
    (law p h).power ((false,false,d),w,a) k =
      ((false,false,toggle k d),scale k w,scale k a) := by
  induction k with
  | zero => simp [Law.power,law,empty,toggle]
  | succ k ih =>
    rw [Law.power,ih]
    change mul _ _ = _
    simp [mul,bits,toggle_succ,scale_succ]

theorem even (odd : k%2 = 1) (e c d : Bool) (w : Fin p) (a : Fin (2*h)) :
    (law p h).power ((e,c,d),w,a) (2*k) =
    ((false,false,!e && c),if e then 0 else scale k (w+w),
      if c then 0 else scale k (a+a)) := by
  rw [Law.even,show (law p h).op = mul by rfl,square,rotation]
  cases e <;> cases c <;> simp [toggle,odd]

end Plus

namespace Plus
open Cyc
variable {h k : Nat} [NeZero p] [NeZero h]

def wCount (p k : Nat) [NeZero p] :=
  (Census.fin p).total (fun i => hit (scale k (i+i)) 0)

private theorem bit01 : hit false true = 0 := rfl

theorem counts (odd : k%2 = 1) (he : h%2 = 0) (cop : Nat.Coprime (2*h) k) :
    (law p h).roots (census p h) (2*k) (x p h) = 4*wCount p k + 4*p ∧
    (law p h).roots (census p h) (2*k) (y p h) = 4*h*wCount p k := by
  have f (i : Fin (2*h)) := scale_cancel cop i _ (scale_mid (h := h) odd)
  have z : hit (0 : Fin (2*h)) (mid h) = 0 := hit_miss (Ne.symm mid_ne)
  simp only [Law.roots,census,x,y,empty,Census.iter,Census.splitBit,even odd,
    Bool.not_true,Bool.not_false,Bool.false_and,Bool.true_and, Bool.false_eq_true,
    ↓reduceIte,hit_pair,hit_same,bit01,Nat.one_mul,Nat.zero_mul,Nat.mul_zero,
    Nat.mul_one,Nat.add_zero,Nat.zero_add,f,z,Census.const,Census.card_fin,
    Census.mulLeft,Census.mulRight,doubles_mid_even he,wCount]
  constructor <;> grind

theorem regular (hp : OddPrime p) (cop : Nat.Coprime p k) : wCount p k = 1 := by
  have e (i : Fin p) := scale_cancel cop i 0 (scale_null _)
  simp only [wCount,e,odd_doubles hp]

theorem last : wCount p p = p := by
  have e (i : Fin p) : scale p i = 0 := by
    apply Fin.ext; rw [val_scale,Nat.mul_mod_right,Fin.val_zero]
  simp [wCount,e]

theorem last_counts (hp : OddPrime p) (pow : TwoPower (p+1)) :
    (law p (p+1)).roots (census p (p+1)) (2*p) (x p (p+1)) = 8*p ∧
    (law p (p+1)).roots (census p (p+1)) (2*p) (y p (p+1)) = 4*p*(p+1) := by
  have po := hp.odd
  obtain ⟨a,b⟩ := counts (p := p) po (show (p+1)%2 = 0 by omega) (neighbor_coprime pow po)
  rw [last] at a b
  exact ⟨by omega,b.trans (by grind)⟩

omit [NeZero p] in
theorem attain (hp : OddPrime p) (pow : TwoPower (p+1)) : Attained p (upper p) := by
  have h3 := hp.three
  have po := hp.odd
  haveI : NeZero p := ⟨by omega⟩
  refine ⟨Element p (p+1),inferInstance,law p (p+1),census p (p+1),x p (p+1),y p (p+1),
    size _ _, ?_, ?_, ?_⟩
  · refine ⟨2,by decide,?_,?_,?_⟩
    · rw [Law.two]
      change mul _ _ = (empty,0,0)
      simp [x,empty,mul,bits]
    · rw [Law.two]
      change mul _ _ = (empty,0,0)
      simp [y,empty,mul,bits]
    · intro i lo hi
      rw [show i = 1 by omega,Law.one,Law.one]
      exact ⟨fun e => mid_ne (congrArg (fun t => t.2.2) e), fun e =>
        Bool.noConfusion (congrArg (fun t => t.1.2.2) e)⟩
  · intro j lo hi sf
    by_cases odd : j%2 = 1
    · rw [show j = 2*(j/2)+1 by omega]; exact odd_swap _
    obtain ⟨k,rfl⟩ : ∃ k, j = 2*k := ⟨j/2,by omega⟩
    obtain ⟨ko,ck⟩ := earlier_even hp lo hi sf
    obtain ⟨a,b⟩ := counts (p := p) ko (show (p+1)%2 = 0 by omega)
      (neighbor_coprime pow ko)
    rw [a,b,regular hp ck]
    omega
  · obtain ⟨a,b⟩ := last_counts hp pow
    rw [a,b,show 8*p = 4*p*2 by omega,Nat.mul_lt_mul_left (by omega : 0 < 4*p)]
    omega

end Plus


namespace Plus
open Cyc
variable {h : Nat} [NeZero p] [NeZero h]

/-- At exponent p, the two low bits of the powered element exclude
every coset except e=c=0. The w-coordinate is then unrestricted. -/
theorem prime_count (hp : OddPrime p) (pow : TwoPower h) :
    (law p h).roots (census p h) p (x p h) = p ∧
    (law p h).roots (census p h) p (y p h) = p := by
  have po := hp.odd
  have cop := neighbor_coprime pow po
  have ep : p = 2*(p/2)+1 := by omega
  have bitsPower (e c d : Bool) (w : Fin p) (i : Fin (2*h)) :
      ((law p h).power ((e,c,d),w,i) p).1.1 = e ∧
      ((law p h).power ((e,c,d),w,i) p).1.2.1 = c := by
    have aux (k : Nat) :
        ((law p h).power ((e,c,d),w,i) (2*k+1)).1.1 = e ∧
        ((law p h).power ((e,c,d),w,i) (2*k+1)).1.2.1 = c := by
      rw [Law.power,Law.even,show (law p h).op = mul by rfl,square,rotation]
      simp [mul,bits]
    have r := aux (p/2)
    rw [← ep] at r
    exact r
  have f (e c d : Bool) (w : Fin p) (i : Fin (2*h)) :
      hit ((law p h).power ((e,c,d),w,i) p) (x p h) =
      hit e false * hit c false * hit d false * hit i (mid h) := by
    obtain ⟨be,bc⟩ := bitsPower e c d w i
    by_cases ne : e ≠ false
    · rw [hit_miss ne,Nat.zero_mul,Nat.zero_mul,Nat.zero_mul]
      exact hit_miss (fun z => ne (be.symm.trans (congrArg (fun a => a.1.1) z)))
    by_cases nc : c ≠ false
    · rw [hit_miss nc,Nat.mul_zero,Nat.zero_mul,Nat.zero_mul]
      exact hit_miss (fun z => nc (bc.symm.trans (congrArg (fun a => a.1.2.1) z)))
    have ew : scale p w = 0 := by apply Fin.ext; rw [val_scale,Nat.mul_mod_right,Fin.val_zero]
    rw [show e = false from Classical.byContradiction ne,
      show c = false from Classical.byContradiction nc,rotation]
    simp [x,empty,toggle,po,ew,scale_cancel cop i _ (scale_mid po)]
  have count : (law p h).roots (census p h) p (x p h) = p := by
    simp only [Law.roots,census,Census.iter,Census.splitBit,f,
      show hit true false = 0 by rfl,hit_same,Nat.zero_mul,Nat.one_mul,Nat.mul_zero,
      Census.point,Census.const,Census.card_fin,Nat.add_zero,Nat.mul_one]
  refine ⟨count,?_⟩
  have both (j : Nat) (hj : j = 2*(p/2)+1) :
      (law p h).roots (census p h) j (x p h) = (law p h).roots (census p h) j (y p h) := by
    rw [hj]; exact odd_swap _
  exact (both p ep).symm.trans count

end Plus

/-! ## Concrete checks in the constructed groups -/

def Values (p n s f g : Nat) [NeZero p] : Prop :=
  let h := p+1
  let G := Plus.law p h
  let C := Plus.census p h
  let X := Plus.x p h
  let Y := Plus.y p h
  C.card = n ∧ G.roots C 2 X = s ∧ G.roots C 2 Y = s ∧
    G.roots C p X = p ∧ G.roots C p Y = p ∧
    G.roots C (2*p) X = f ∧ G.roots C (2*p) Y = g

theorem values [NeZero p] (hp : OddPrime p) (pow : TwoPower (p+1)) :
    Values p (upper p) (4*(p+1)) (8*p) (4*p*(p+1)) := by
  have po := hp.odd
  obtain ⟨a,b⟩ := Plus.counts (p := p) (k := 1) (by decide)
    (show (p+1)%2 = 0 by omega) (Nat.coprime_one_right _)
  rw [Plus.regular hp (Nat.coprime_one_right p)] at a b
  obtain ⟨px,py⟩ := Plus.prime_count hp pow
  exact ⟨Plus.size _ _, a.trans (by omega), b.trans (by omega),px,py,Plus.last_counts hp pow⟩

theorem prime7 : OddPrime 7 := ⟨checkPrime (by decide) (by decide),by decide⟩
theorem prime31 : OddPrime 31 := ⟨checkPrime (by decide) (by decide),by decide⟩

theorem values7 : Values 7 896 32 56 224 := values prime7 ⟨3,rfl⟩
theorem values31 : Values 31 15872 128 248 3968 := values prime31 ⟨5,rfl⟩

theorem built7 : Attained 7 896 := Plus.attain prime7 ⟨3,rfl⟩
theorem built31 : Attained 31 15872 := Plus.attain prime31 ⟨5,rfl⟩

/-! ## A primitive root at 2p and the proper order divisor

We use the two subcounts killed by pm and 2m. Inclusion-exclusion
avoids a general squarefree inversion theorem.
-/
section Primitive
open Classical
variable {A B : Type} {i j k d : Nat}

private theorem bezout (x y : Nat) :
    ∃ a b c e : Nat, x*a + y*b = x.gcd y + x*c + y*e := by
  induction x, y using Nat.gcd.induction with
  | H0 y => exact ⟨0,1,0,0,by simp⟩
  | H1 x y hx ih =>
    obtain ⟨a,b,c,e,h⟩ := ih
    refine ⟨b+y/x*c,a,e+y/x*a,c,?_⟩
    rw [Nat.gcd_rec]
    have r := Nat.mod_add_div y x
    calc
      x*(b+y/x*c) + y*a = (y%x*a + x*b) + x*(y/x*c) + x*(y/x*a) := by
        conv => lhs; arg 2; arg 1; rw [← r]
        grind
      _ = _ := by
        rw [h]
        conv => rhs; arg 2; arg 1; rw [← r]
        grind

private theorem unit_relation (x y : Nat) (xx : 0 < x) (yy : 0 < y)
    (cop : Nat.Coprime x y) : ∃ a b : Nat, x*a = 1+y*b := by
  obtain ⟨a,b,c,e,h⟩ := bezout x y
  rw [cop.gcd_eq_one] at h
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
  obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
  refine ⟨a+y*c+(y+1)*b,(x+1)*c+e+x*b,?_⟩
  calc
    _ = ((x+1)*a+(y+1)*b) + (x+1)*y*c + x*(y+1)*b := by grind
    _ = _ := by rw [h]; grind

namespace Law
variable (G : Law A)

theorem pow_add (x : A) (a b : Nat) :
    G.power x (a+b) = G.op (G.power x a) (G.power x b) := by
  induction b with
  | zero => exact (G.right _).symm
  | succ b ih => rw [Nat.add_succ,power,ih,G.assoc]; rfl

@[simp] theorem unit_power (a : Nat) : G.power G.unit a = G.unit := by
  induction a with
  | zero => rfl
  | succ a ih => rw [power,ih,G.left]

theorem pow_mul (x : A) (a b : Nat) :
    G.power x (a*b) = G.power (G.power x a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.mul_succ,pow_add,ih,power]

theorem power_mod {x : A} (h : G.power x d = G.unit) (i : Nat) :
    G.power x (i%d) = G.power x i := by
  conv => rhs; arg 3; rw [← Nat.mod_add_div i d]
  rw [pow_add,pow_mul,h,unit_power,G.right]

theorem power_unit {x : A} (h : G.power x d = G.unit) (hd : d ∣ i) :
    G.power x i = G.unit := by
  obtain ⟨j,rfl⟩ := hd
  rw [pow_mul,h,unit_power]

def Exact (x : A) (d : Nat) := ∀ i, G.power x i = G.unit ↔ d ∣ i

theorem exact_of_least {x : A} (pos : 0 < m) (h : G.power x m = G.unit)
    (least : ∀ i, 0 < i → i < m → G.power x i ≠ G.unit) : G.Exact x m := by
  intro i
  refine ⟨fun e => Nat.dvd_of_mod_eq_zero ?_, G.power_unit h⟩
  by_cases z : i%m = 0
  · exact z
  exact False.elim (least _ (by omega) (Nat.mod_lt i pos) ((G.power_mod h i).trans e))

theorem pow_recover {x : A} (h : G.power x d = G.unit)
    (e : k*i = 1+d*j) : G.power (G.power x k) i = x := by
  rw [← G.pow_mul,e,pow_add,pow_mul,h,unit_power,G.right,G.one]

theorem torsion {x : A} (h : G.power x d = G.unit) (hd : 0 < d)
    (e : G.power x k = G.unit) (hk : 0 < k) (cop : Nat.Coprime k d) : x = G.unit := by
  obtain ⟨a,b,r⟩ := unit_relation k d hk hd cop
  rw [← G.pow_recover h r,e,unit_power]

end Law

namespace Census
variable [DecidableEq A] [DecidableEq B]

noncomputable def mass (s : Census A) (P : A → Prop) :=
  s.total fun a => if P a then 1 else 0

theorem mass_congr (s : Census A) {P Q : A → Prop} (h : ∀ a, P a ↔ Q a) :
    s.mass P = s.mass Q := by rw [show P = Q from funext fun a => propext (h a)]

theorem mass_zero (s : Census A) {P : A → Prop} (h : ∀ a, ¬P a) : s.mass P = 0 := by
  simp [mass,h]

theorem witness (s : Census A) {P : A → Prop} (h : 0 < s.mass P) : ∃ a, P a := by
  apply Classical.byContradiction; intro ne
  have := s.mass_zero (P := P) (fun a e => ne ⟨a,e⟩)
  omega

theorem mass_true (s : Census A) : s.mass (fun _ => True) = s.card := by simp [mass]

theorem mass_total (s : Census A) (P : A → Prop) :
    s.mass P + s.mass (fun x => ¬P x) = s.card := by
  unfold mass
  rw [← add,← Nat.mul_one s.card,← const]
  apply congr
  intro a
  by_cases h : P a <;> simp [h]

theorem mass_sum (s : Census A) (P Q : A → Prop) :
    s.mass P + s.mass Q = s.mass (fun a => P a ∨ Q a) + s.mass (fun a => P a ∧ Q a) := by
  unfold mass
  rw [← add,← add]
  apply congr
  intro a
  by_cases h : P a <;> by_cases k : Q a <;> simp [h,k]

theorem mass_bij (s : Census A) (t : Census B) {P : A → Prop} {Q : B → Prop}
    (f : A → B) (g : B → A) (toQ : ∀ a, P a → Q (f a) ∧ g (f a) = a)
    (toP : ∀ b, Q b → P (g b) ∧ f (g b) = b) : s.mass P = t.mass Q := by
  let w (a : A) (b : B) := if P a then hit b (f a) else 0
  have eq (a : A) (b : B) : w a b = if Q b then hit a (g b) else 0 := by
    unfold w hit
    have h : (P a ∧ b = f a) ↔ (Q b ∧ a = g b) := by
      constructor
      · rintro ⟨pa,rfl⟩; exact ⟨(toQ _ pa).1,(toQ _ pa).2.symm⟩
      · rintro ⟨qb,rfl⟩; exact ⟨(toP _ qb).1,(toP _ qb).2.symm⟩
    grind
  have h1 (a : A) : t.total (w a) = if P a then 1 else 0 := by
    by_cases h : P a <;> simp [w,h]
  have h2 (b : B) : s.total (fun a => w a b) = if Q b then 1 else 0 := by
    by_cases h : Q b <;> simp [eq,h]
  simpa only [h1,h2,mass] using s.swap t w
end Census


namespace Law
variable (G : Law A)
variable [DecidableEq A] (S : Census A)

theorem root_mass (j : Nat) (z : A) :
    S.mass (fun x => G.power x j = z) = G.roots S j z := by
  unfold Census.mass roots
  apply S.congr
  intro x
  by_cases h : G.power x j = z <;> simp [hit,h]

def Part (q d m : Nat) (z w : A) :=
  G.power w (q*d) = z ∧ G.power w (d*m) = G.unit

theorem part_count {q : Nat} (hq : 0 < q) (hd : 0 < d) (hm : 0 < m)
    (cop : Nat.Coprime q (d*m)) {z : A} (ez : G.Exact z m) :
    S.mass (G.Part q d m z) = G.roots S d z := by
  obtain ⟨i,j,h⟩ := unit_relation q (d*m) hq (Nat.mul_pos hd hm) cop
  rw [← G.root_mass]
  apply S.mass_bij S (fun w => G.power w q) (fun v => G.power v i)
  · rintro w ⟨r,t⟩
    exact ⟨by rw [← G.pow_mul]; exact r, G.pow_recover t h⟩
  · intro v r
    have t : G.power v (d*m) = G.unit := by
      rw [G.pow_mul,r]; exact (ez _).mpr (Nat.dvd_refl _)
    have inv := G.pow_recover t (show i*q = 1+d*m*j by rw [Nat.mul_comm]; exact h)
    refine ⟨⟨?_,?_⟩,inv⟩
    · rw [G.pow_mul _ q d, inv, r]
    · rw [← G.pow_mul, Nat.mul_comm i, G.pow_mul, t, unit_power]

theorem part_empty {q : Nat} (hq : 2 ≤ q) (hm : 0 < m)
    (div : q ∣ m) {z : A} (ez : G.Exact z m) :
    S.mass (G.Part q d m z) = 0 := by
  apply S.mass_zero
  rintro w ⟨r,t⟩
  obtain ⟨k,rfl⟩ := div
  have ek : G.power z k = G.unit := by
    rw [← r,← G.pow_mul,show q*d*k = d*(q*k) by grind]
    exact t
  have kp : 0 < k := by
    by_cases e : k = 0
    · simp [e] at hm
    omega
  have le := Nat.le_of_dvd kp ((ez _).mp ek)
  have := Nat.mul_le_mul_right k hq
  omega

theorem part_equal {q : Nat} (hq : Prime q) (hd : 0 < d) (hm : 0 < m)
    (cop : Nat.Coprime q d) {x y : A} (ex : G.Exact x m) (ey : G.Exact y m)
    (eq : G.roots S d x = G.roots S d y) :
    S.mass (G.Part q d m x) = S.mass (G.Part q d m y) := by
  by_cases div : q ∣ m
  · rw [G.part_empty S hq.1 hm div ex, G.part_empty S hq.1 hm div ey]
  have c := cop.mul_right (hq.coprime div)
  have := hq.1
  rw [G.part_count S (by omega) hd hm c ex,G.part_count S (by omega) hd hm c ey,eq]

theorem both_count (hp : OddPrime p) (hm : 0 < m) {z : A} (ez : G.Exact z m) :
    S.mass (fun w => G.Part 2 p m z w ∧ G.Part p 2 m z w) =
      if Nat.Coprime (2*p) m then 1 else 0 := by
  have h3 := hp.three
  have odd := hp.odd
  have e : S.mass (fun w => G.Part 2 p m z w ∧ G.Part p 2 m z w) =
      S.mass (G.Part (2*p) 1 m z) := by
    apply S.mass_congr
    intro w
    simp only [Part,Nat.mul_one,Nat.one_mul,Nat.mul_comm p 2]
    constructor
    · rintro ⟨⟨r,h⟩,_,k⟩
      have ep : p*m = 2*m*(p/2)+m := by
        conv => lhs; arg 1; rw [show p = 2*(p/2)+1 by omega]
        grind
      rw [ep,G.pow_add,G.pow_mul,k,unit_power,G.left] at h
      exact ⟨r,h⟩
    · rintro ⟨r,h⟩
      exact ⟨⟨r,G.power_unit h (Nat.dvd_mul_left _ _)⟩,r,G.power_unit h (Nat.dvd_mul_left _ _)⟩
  rw [e]
  split
  next hc =>
    have cop : Nat.Coprime (2*p) (1*m) := by simpa using hc
    rw [G.part_count S (by omega) (by decide) hm cop ez]
    simp [roots]
  next nc =>
    apply S.mass_zero
    rintro w ⟨r,t⟩
    rw [Nat.mul_one] at r
    rw [Nat.one_mul] at t
    have empty (q : Nat) (hq : 2 ≤ q) (div : q ∣ m) (dv : q ∣ 2*p) : False := by
      obtain ⟨k,hk⟩ := div
      obtain ⟨j,hj⟩ := dv
      have dz : m ∣ k := (ez _).mp (by
        rw [← r,← G.pow_mul,show 2*p*k = m*j by rw [hj,hk]; grind,G.pow_mul,t,unit_power])
      have kp : 0 < k := by
        by_cases a : k = 0
        · simp [a] at hk; omega
        omega
      have := Nat.mul_le_mul_right k hq
      have := Nat.le_of_dvd kp dz
      omega
    have two : Prime 2 := checkPrime (by decide) (by decide)
    exact nc ((two.coprime (fun dv => empty 2 two.1 dv (Nat.dvd_mul_right _ _))).mul_left
      (hp.prime.coprime (fun dv => empty p hp.prime.1 dv (Nat.dvd_mul_left _ _))))

theorem primitive (hp : OddPrime p) (hm : 0 < m) {x y : A}
    (ex : G.Exact x m) (ey : G.Exact y m)
    (sq : G.roots S 2 x = G.roots S 2 y) (pr : G.roots S p x = G.roots S p y)
    (sep : G.roots S (2*p) x < G.roots S (2*p) y) :
    ∃ w, G.power w (2*p) = y ∧ G.power w (p*m) ≠ G.unit ∧
      G.power w (2*m) ≠ G.unit := by
  have h3 := hp.three
  have two : Prime 2 := checkPrime (by decide) (by decide)
  have a := G.part_equal S two (by omega) hm hp.two.symm ex ey pr
  have b := G.part_equal S hp.prime (by decide) hm hp.two ex ey sq
  have compare (z : A) (ez : G.Exact z m) :
      S.mass (G.Part 2 p m z) + S.mass (G.Part p 2 m z) =
      S.mass (fun w => G.power w (2*p) = z ∧
        (G.power w (p*m) = G.unit ∨ G.power w (2*m) = G.unit)) +
        (if Nat.Coprime (2*p) m then 1 else 0) := by
    rw [Census.mass_sum,G.both_count S hp hm ez]
    apply congrArg (fun a => a + _)
    apply S.mass_congr
    intro w
    simp only [Part,Nat.mul_comm p 2]
    grind
  have decomp (z : A) (ez : G.Exact z m) :
      S.mass (G.Part 2 p m z) + S.mass (G.Part p 2 m z) +
      S.mass (fun w => G.power w (2*p) = z ∧
        G.power w (p*m) ≠ G.unit ∧ G.power w (2*m) ≠ G.unit) =
      G.roots S (2*p) z + (if Nat.Coprime (2*p) m then 1 else 0) := by
    rw [compare z ez,Nat.add_right_comm,← G.root_mass]
    apply congrArg (fun a => a + _)
    unfold Census.mass
    rw [← Census.add]
    apply S.congr
    intro w
    grind
  have := decomp x ex
  have := decomp y ey
  apply S.witness
  omega

end Law


namespace Law
variable (G : Law A)

theorem exact_primitive (hp : OddPrime p) {w y : A}
    (ey : G.Exact y m) (r : G.power w (2*p) = y)
    (nt : G.power w (p*m) ≠ G.unit) (np : G.power w (2*m) ≠ G.unit) :
    G.Exact w (2*p*m) := by
  have h3 := hp.three
  have full : G.power w (2*p*m) = G.unit := by
    rw [G.pow_mul,r]; exact (ey _).mpr (Nat.dvd_refl _)
  intro i
  refine ⟨fun e => ?_,G.power_unit full⟩
  have mi : m ∣ i := (ey _).mp (by
    rw [← r, ← G.pow_mul,Nat.mul_comm,G.pow_mul,e,unit_power])
  obtain ⟨k,rfl⟩ := mi
  rw [Nat.mul_comm (2*p) m]
  apply Nat.mul_dvd_mul_left
  by_cases zero : k = 0
  · rw [zero]; exact Nat.dvd_zero _
  have kpos : 0 < k := by omega
  have force (q b : Nat) (hq : Prime q) (fac : q*b = 2*p)
      (ne : G.power w (b*m) ≠ G.unit) : q ∣ k := by
    apply Classical.byContradiction
    intro nd
    apply ne
    have := hq.1
    apply G.torsion (d := q) _ (by omega) _ kpos (hq.coprime nd).symm
    · rw [← G.pow_mul,show b*m*q = 2*p*m by rw [← fac]; grind,full]
    · rw [← G.pow_mul,show b*m*k = m*k*b by grind,G.pow_mul,e,unit_power]
  exact hp.two.symm.mul_dvd_of_dvd_of_dvd
    (force 2 p (checkPrime (by decide) (by decide)) rfl nt)
    (force p 2 hp.prime (Nat.mul_comm _ _) np)

theorem cancelR {x y z : A} (e : G.op x z = G.op y z) : x = y := by
  obtain ⟨t,ht⟩ := G.inverse z
  have h := congrArg (fun u => G.op u t) e
  simpa only [G.assoc,ht,G.right] using h

theorem cancelL {x y z : A} (e : G.op z x = G.op z y) : x = y := by
  obtain ⟨t,ht⟩ := G.inverse z
  have l : G.op t z = G.unit := G.cancelR (z := t) (by rw [G.assoc,ht,G.right,G.left])
  have h := congrArg (fun u => G.op t u) e
  simpa only [← G.assoc,l,G.left] using h

def OrbitOf (w a b : A) : Prop := ∃ i, G.op a (G.power w i) = b

theorem orbit_refl (w a : A) : G.OrbitOf w a a := ⟨0,G.right a⟩

theorem orbit_trans {w a b c : A} (ab : G.OrbitOf w a b) (bc : G.OrbitOf w b c) :
    G.OrbitOf w a c := by
  obtain ⟨i,rfl⟩ := ab
  obtain ⟨j,rfl⟩ := bc
  exact ⟨i+j, by rw [G.pow_add,G.assoc]⟩

theorem orbit_symm {w a b : A} (order : G.Exact w d) (pos : 0 < d)
    (ab : G.OrbitOf w a b) : G.OrbitOf w b a := by
  obtain ⟨i,rfl⟩ := ab
  have lt := Nat.mod_lt i pos
  have e := (order _).mpr (Nat.dvd_refl _)
  refine ⟨d-i%d, ?_⟩
  rw [← G.power_mod e i,G.assoc,← G.pow_add,Nat.add_sub_of_le (Nat.le_of_lt lt),e,G.right]

noncomputable def reprOf (w a : A) : A :=
  Classical.choose (show ∃ b, G.OrbitOf w a b from ⟨a,G.orbit_refl w a⟩)

theorem repr_mem (w a : A) : G.OrbitOf w a (G.reprOf w a) :=
  Classical.choose_spec (show ∃ b, G.OrbitOf w a b from ⟨a,G.orbit_refl w a⟩)

theorem repr_eq {w a b : A} (order : G.Exact w d) (pos : 0 < d)
    (ab : G.OrbitOf w a b) : G.reprOf w a = G.reprOf w b := by
  have he : G.OrbitOf w a = G.OrbitOf w b := by
    funext c
    exact propext ⟨G.orbit_trans (G.orbit_symm order pos ab),G.orbit_trans ab⟩
  unfold reprOf
  have aux (P Q : A → Prop) (p : ∃ x, P x) (q : ∃ x, Q x) (eq : P = Q) :
      Classical.choose p = Classical.choose q := by subst Q; rfl
  exact aux _ _ _ _ he

theorem range_inj {w : A} (ord : G.Exact w d) (a : A) (i j : Fin d)
    (eq : G.op a (G.power w i.val) = G.op a (G.power w j.val)) : i = j := by
  have e := G.cancelL eq
  have aux (i j : Fin d) (h : G.power w i.val = G.power w j.val) : j.val ≤ i.val := by
    apply Nat.le_of_not_lt
    intro lt
    have unit : G.power w (j.val-i.val) = G.unit := G.cancelL (z := G.power w i.val)
      (by rw [← G.pow_add,Nat.add_sub_of_le (Nat.le_of_lt lt),G.right,h])
    have := Nat.le_of_dvd (by omega : 0 < j.val-i.val) ((ord _).mp unit)
    omega
  exact Fin.ext (Nat.le_antisymm (aux _ _ e.symm) (aux _ _ e))

variable [DecidableEq A] (S : Census A)

theorem orbit_mass {w : A} (ord : G.Exact w d) (pos : 0 < d) (a : A) :
    S.mass (G.OrbitOf w a) = d := by
  let f (i : Fin d) := G.op a (G.power w i.val)
  have onto (x : A) (h : G.OrbitOf w a x) : ∃ i, f i = x := by
    obtain ⟨i,rfl⟩ := h
    refine ⟨⟨i%d,Nat.mod_lt _ pos⟩,?_⟩
    dsimp [f]
    rw [G.power_mod ((ord d).mpr (Nat.dvd_refl _))]
  let g (x : A) : Fin d := if h : G.OrbitOf w a x then Classical.choose (onto x h)
    else ⟨0,pos⟩
  have inv (x : A) (hx : G.OrbitOf w a x) : f (g x) = x := by
    simp only [g,dite_eq_left hx]
    exact Classical.choose_spec (onto _ hx)
  have orig (i : Fin d) : G.OrbitOf w a (f i) := ⟨i.val,rfl⟩
  have e := (Census.fin d).mass_bij S (P := fun _ => True) (Q := G.OrbitOf w a) f g
    (fun i _ => ⟨orig i,G.range_inj ord a _ _ (inv _ (orig i))⟩)
    (fun x hx => ⟨trivial,inv x hx⟩)
  simpa only [Census.mass_true,Census.card_fin] using e.symm

theorem order_divides {w : A} (ord : G.Exact w d) (pos : 0 < d) : d ∣ S.card := by
  let R := G.reprOf w
  have orbit (b : A) : S.mass (fun a => R a = b) = d*hit (R b) b := by
    by_cases hb : R b = b
    · rw [hb,hit_same,Nat.mul_one,← G.orbit_mass S ord pos b]
      apply S.mass_congr
      intro a
      constructor
      · intro h
        have h' : G.OrbitOf w a (R a) := G.repr_mem w a
        rw [h] at h'
        exact G.orbit_symm ord pos h'
      · intro h
        exact (G.repr_eq ord pos h).symm.trans hb
    · rw [hit_miss hb,Nat.mul_zero]
      apply S.mass_zero
      intro a e
      apply hb
      have ee : R a = R (R a) := G.repr_eq ord pos (G.repr_mem w a)
      rw [e] at ee
      exact ee.symm
  have col (b : A) : S.total (fun a => hit b (R a)) = d*hit (R b) b := by
    rw [← orbit]
    unfold Census.mass
    apply S.congr
    intro x
    by_cases e : R x = b <;> simp [hit,e,Ne.symm]
  have h := S.swap S (fun a b => hit b (R a))
  simp only [Census.point,Census.const,Nat.mul_one,col,Census.mulLeft] at h
  exact ⟨_,h⟩

end Law


namespace Census
variable [DecidableEq A] (S : Census A)

theorem all_of_mass {P : A → Prop} (h : S.mass P = S.card) (x : A) : P x := by
  have e := S.mass_total P
  have z : S.mass (fun a => ¬P a) = 0 := by omega
  apply Classical.byContradiction; intro ne
  have lm (l : List A) : (l.map fun a => hit a x).sum ≤
      (l.map fun a => if ¬P a then 1 else 0).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
      refine Nat.add_le_add ?_ ih
      by_cases eq : a = x
      · subst a; simp [ne]
      · rw [hit_miss eq]; omega
  have hle := lm S.list
  rw [S.once] at hle
  have v : S.total (fun a => if ¬P a then 1 else 0) = S.mass (fun a => ¬P a) := by
    unfold mass
    apply S.congr
    intro a
    by_cases pa : P a <;> simp [pa]
  exact Nat.not_le_of_lt (by omega : S.total (fun a => if ¬P a then 1 else 0) < 1) hle
end Census

namespace Law
variable (G : Law A) [DecidableEq A] (S : Census A)

/-- In a cyclic group generated by w of order k*m, every element
killed by m has a k-th root. Translation gives a common fiber size. -/
theorem cyclic_counts {w : A} (ord : G.Exact w (k*m)) (hm : 0 < m)
    (gen : ∀ x, ∃ i, G.power w i = x) (z : A) (hz : G.power z m = G.unit) :
    G.roots S k z = G.roots S k G.unit := by
  obtain ⟨i,hi⟩ := gen z
  have d : k ∣ i := Nat.dvd_of_mul_dvd_mul_right hm ((ord (i*m)).mp
    (by rw [G.pow_mul,hi,hz]))
  obtain ⟨j,rfl⟩ := d
  let t := G.power w j
  have ht : G.power t k = z := by rw [show t = G.power w j by rfl,← G.pow_mul,Nat.mul_comm]; exact hi
  have dist (a b : A) : G.power (G.op a b) k = G.op (G.power a k) (G.power b k) := by
    obtain ⟨i,rfl⟩ := gen a
    obtain ⟨l,rfl⟩ := gen b
    rw [← G.pow_add,← G.pow_mul,← G.pow_mul,← G.pow_mul,Nat.add_mul,G.pow_add]
  obtain ⟨u,hu⟩ := G.inverse t
  have htu : G.op u t = G.unit :=
    G.cancelR (z := u) (by rw [G.assoc,hu,G.right,G.left])
  rw [← G.root_mass,← G.root_mass]
  apply S.mass_bij S (G.op u) (G.op t)
  · intro a ha
    constructor
    · rw [dist,ha,← ht,← dist,htu,unit_power]
    · rw [← G.assoc,hu,G.left]
  · intro b hb
    constructor
    · rw [dist,hb,G.right,ht]
    · rw [← G.assoc,htu,G.left]

theorem primitive_order (hp : OddPrime p) (hm : 0 < m) {x y : A}
    (ex : G.Exact x m) (ey : G.Exact y m)
    (sq : G.roots S 2 x = G.roots S 2 y) (pr : G.roots S p x = G.roots S p y)
    (sep : G.roots S (2*p) x < G.roots S (2*p) y) :
    2 ≤ m ∧ 2*p*m ∣ S.card ∧ S.card ≠ 2*p*m := by
  have h3 := hp.three
  have pos : 0 < 2*p*m := Nat.mul_pos (by omega) hm
  have ux := (ex m).mpr (Nat.dvd_refl _)
  have uy := (ey m).mpr (Nat.dvd_refl _)
  obtain ⟨w,r,nt,np⟩ := G.primitive S hp hm ex ey sq pr sep
  have ord := G.exact_primitive hp ey r nt np
  refine ⟨?_, G.order_divides S ord pos, ?_⟩
  · by_cases e : m = 1
    · rw [e,G.one] at ux uy
      rw [ux,uy] at sep; omega
    omega
  intro eq
  have gen (a : A) : ∃ i, G.power w i = a := by
    have h := (G.orbit_mass S ord pos G.unit).trans eq.symm
    obtain ⟨i,he⟩ := S.all_of_mass h a
    exact ⟨i, (G.left _).symm.trans he⟩
  rw [G.cyclic_counts S ord hm gen x ux,G.cyclic_counts S ord hm gen y uy] at sep
  omega

end Law


end Primitive


/-! ## Justification of the table inputs from the coset square formula

D is the abelian subgroup and W is the ambient group. In a coset with
representative u, f(a) = (au)², and delta(a) = a α(a). Distinct
actions give distinct delta functions by cancellation. We use just
the translation identity and that distinctness.
-/
section Affine
open Classical
variable {D W : Type} (H : Law D) (J : Law W)

structure Row where
  f : D → W
  delta : D → W
  translate : ∀ a b, f (H.op a b) = J.op (delta a) (f b)

namespace Row

variable {H J} [DecidableEq D] (S : Census D) (r : Row H J)
noncomputable def fiber (z : W) : Nat := S.mass fun a => r.f a = z

theorem common {z : W} (nz : r.fiber S z ≠ 0) :
    r.fiber S z = S.mass (fun a => r.delta a = J.unit) := by
  obtain ⟨b,hb⟩ := S.witness (P := fun a => r.f a = z) (Nat.pos_of_ne_zero nz)
  obtain ⟨u,hu⟩ := H.inverse b
  have hub : H.op u b = H.unit :=
    H.cancelR (z := u) (by rw [H.assoc,hu,H.right,H.left])
  unfold fiber
  symm
  apply S.mass_bij S (fun a => H.op a b) (fun v => H.op v u)
  · intro a ha
    exact ⟨by rw [r.translate,ha,J.left,hb],by rw [H.assoc,hu,H.right]⟩
  · intro v hv
    have e : H.op (H.op v u) b = v := by rw [H.assoc,hub,H.right]
    refine ⟨J.cancelR (z := r.f b) ?_,e⟩
    rw [← r.translate,e,hv,J.left,hb]

theorem equal (x y : W) (hx : r.fiber S x ≠ 0) (hy : r.fiber S y ≠ 0) :
    r.fiber S x = r.fiber S y := (r.common S hx).trans (r.common S hy).symm

theorem full (x : W) (pos : 0 < S.card) (h : r.fiber S x = S.card) :
    r.delta = fun _ => J.unit := by
  have z := r.common S (z := x) (by omega)
  funext a
  exact S.all_of_mass (h := z.symm.trans h) a

variable [DecidableEq W] (T : Census W)

theorem mass : T.total (r.fiber S) = S.card := by
  have e (z : W) : r.fiber S z = S.total (fun a => hit z (r.f a)) := by
    unfold fiber Census.mass
    apply S.congr
    intro a
    by_cases he : r.f a = z <;> simp [hit,he,Ne.symm]
  have h := S.swap T (fun a z => hit z (r.f a))
  rw [show r.fiber S = fun z => S.total (fun a => hit z (r.f a)) from funext e]
  simpa using h.symm

include T in
theorem divides (x : W) (hx : r.fiber S x ≠ 0) : r.fiber S x ∣ S.card := by
  have e (y : W) : r.fiber S y = r.fiber S x * (if r.fiber S y = 0 then 0 else 1) := by
    by_cases z : r.fiber S y = 0
    · simp [z]
    simp [r.equal S y x z hx,hx]
  refine ⟨T.total (fun y => if r.fiber S y = 0 then 0 else 1),?_⟩
  rw [← Census.mulLeft,← r.mass S T]
  exact T.congr e

end Row

variable [DecidableEq D] [DecidableEq W]

/-- No divisibility or majority assumption on individual rows. -/
theorem affine_table (S : Census D) (T : Census W) {h : Nat}
    (hs : S.card = 2*h) (pow : TwoPower S.card) (x y : W)
    (L : List (Row H J)) (faithful : L.Pairwise fun r s => r.delta ≠ s.delta) :
    Nonempty (Table (L.length*S.card)
      (L.map (fun r => r.fiber S x)).sum (L.map (fun r => r.fiber S y)).sum) := by
  let v (r : Row H J) := (r.fiber S y,r.fiber S x)
  refine ⟨⟨h,hs ▸ pow,L.map v,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [List.length_map,hs]
  · rw [List.map_map]; rfl
  · rw [List.map_map]; rfl
  · intro a ha
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp ha
    exact r.equal S y x
  · intro a ha
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp ha
    by_cases z : r.fiber S y = 0
    · exact .inl z
    exact .inr (hs ▸ r.divides S T y z)
  · rw [List.map_map,List.pairwise_map]
    apply List.Pairwise.imp _ faithful
    intro r s ne
    change r.fiber S y ≠ 2*h ∨ s.fiber S y ≠ 2*h
    rw [← hs]
    by_cases a : r.fiber S y = S.card
    · exact .inr fun b => ne ((r.full S y pow.pos a).trans (s.full S y pow.pos b).symm)
    exact .inl a

end Affine

/-! ## The two smaller primitive root orders and cyclic subgroups -/
section Smaller
open Classical

variable {A : Type} {q k : Nat}

private theorem extend_unit (hq : Prime q) (ha : Nat.Coprime a m) :
    ∃ b j, b = a+m*j ∧ Nat.Coprime b (q*m) := by
  by_cases div : q ∣ a
  · have qm : ¬q ∣ m := by
      intro h
      have := (ha.coprime_dvd_left div).eq_one_of_dvd h
      have := hq.1
      omega
    have ne : ¬q ∣ a+m := fun h => qm ((Nat.dvd_add_iff_right div).mpr h)
    have am : Nat.Coprime (a+m) m := by
      let d := Nat.gcd (a+m) m
      have dm : d ∣ m := Nat.gcd_dvd_right _ _
      have da : d ∣ a := (Nat.dvd_add_iff_left dm).mpr (Nat.gcd_dvd_left _ _)
      exact (ha.coprime_dvd_left da).eq_one_of_dvd dm
    exact ⟨a+m,1, by omega,(hq.coprime ne).symm.mul_right am⟩
  exact ⟨a,0, by simp,(hq.coprime div).symm.mul_right ha⟩

namespace Law

variable (G : Law A)

theorem exact_prime {u x : A} (hq : Prime q) (ex : G.Exact x m)
    (r : G.power u q = x) (ne : G.power u m ≠ G.unit) : G.Exact u (q*m) := by
  have hq2 := hq.1
  have kill : G.power u (q*m) = G.unit := by
    rw [G.pow_mul,r]; exact (ex _).mpr (Nat.dvd_refl _)
  intro i
  refine ⟨fun e => ?_, G.power_unit kill⟩
  have d : m ∣ i := (ex _).mp (by rw [← r,← G.pow_mul,Nat.mul_comm,G.pow_mul,e,unit_power])
  obtain ⟨k,rfl⟩ := d
  rw [Nat.mul_comm q m]
  apply Nat.mul_dvd_mul_left
  by_cases z : k = 0
  · rw [z]; exact Nat.dvd_zero _
  apply Classical.byContradiction; intro nd
  rw [Nat.mul_comm,G.pow_mul] at kill
  rw [G.pow_mul] at e
  exact ne (G.torsion kill (by omega) e (by omega) (hq.coprime nd).symm)

theorem conjugate_power (a b x : A) (ab : G.op a b = G.unit)
    (ba : G.op b a = G.unit) (i : Nat) :
    G.power (G.op (G.op a x) b) i = G.op (G.op a (G.power x i)) b := by
  induction i with
  | zero => change G.unit = G.op (G.op a G.unit) b; rw [G.right,ab]
  | succ i ih =>
    rw [power,ih]
    change _ = G.op (G.op a (G.op (G.power x i) x)) b
    rw [← G.assoc _ _ b, G.assoc (G.op a (G.power x i)) b (G.op a x),
      ← G.assoc b a x,ba,G.left,G.assoc a]

theorem power_coprime {x y : A} (hm : 0 < m) (ey : G.Exact y m)
    (hx : G.power x m = G.unit) (e : G.power x k = y) : Nat.Coprime k m := by
  let d := Nat.gcd k m
  obtain ⟨i,hi⟩ : d ∣ k := Nat.gcd_dvd_left _ _
  obtain ⟨j,hj⟩ : d ∣ m := Nat.gcd_dvd_right _ _
  have dpos : 0 < d := by
    by_cases z : d = 0
    · simp [z] at hj; omega
    omega
  have jpos : 0 < j := by
    by_cases z : j = 0
    · simp [z] at hj; omega
    omega
  have mj : m ∣ j := (ey _).mp (by
    rw [← e,← G.pow_mul,show k*j = m*i from
      calc k*j = d*i*j := by rw [hi]
           _ = d*j*i := by grind
           _ = m*i := by rw [← hj],G.pow_mul,hx,unit_power])
  have := Nat.le_of_dvd jpos mj
  have le : d ≤ 1 := Nat.le_of_mul_le_mul_right (by rw [← hj,Nat.one_mul]; omega) jpos
  exact show d = 1 by omega

variable [DecidableEq A] (S : Census A)

theorem match_prime (hq : Prime q) (hm : 0 < m) {x y v : A}
    (ex : G.Exact x m) (ey : G.Exact y m)
    (eq : G.roots S q x = G.roots S q y)
    (r : G.power v q = y) (ne : G.power v m ≠ G.unit) :
    ∃ u, G.power u q = x ∧ G.Exact u (q*m) := by
  have one : G.roots S 1 x = G.roots S 1 y := by simp [roots]
  have same := G.part_equal S hq (by decide) hm (Nat.coprime_one_right _) ex ey one
  let f (z u : A) := G.power u q = z ∧ G.power u m ≠ G.unit
  have split (z : A) : S.mass (G.Part q 1 m z) + S.mass (f z) = G.roots S q z := by
    rw [← G.root_mass]
    unfold Census.mass
    rw [← Census.add]
    apply S.congr
    intro a
    simp only [Part,f,Nat.mul_one,Nat.one_mul]
    grind
  have pos : 0 < S.mass (f y) := by
    have h := S.mass_total (f y)
    by_cases zero : S.mass (f y) = 0
    · have bad := S.all_of_mass (P := fun a => ¬f y a) (by omega) v
      exact False.elim (bad ⟨r,ne⟩)
    omega
  have := split x
  have := split y
  obtain ⟨u,hu,nu⟩ := S.witness (P := f x) (by omega)
  exact ⟨u,hu,G.exact_prime hq ex hu nu⟩

theorem conjugate_counts (a b x : A) (ab : G.op a b = G.unit)
    (ba : G.op b a = G.unit) (k : Nat) :
    G.roots S k x = G.roots S k (G.op (G.op a x) b) := by
  have inv (c d z : A) (dc : G.op d c = G.unit) :
      G.op (G.op d (G.op (G.op c z) d)) c = z := by
    rw [← G.assoc d _ d,← G.assoc d c z,dc,G.left,G.assoc,dc,G.right]
  rw [← G.root_mass,← G.root_mass]
  apply S.mass_bij S (fun v => G.op (G.op a v) b) (fun v => G.op (G.op b v) a)
  · intro v hv
    exact ⟨by rw [G.conjugate_power a b v ab ba,hv],inv _ _ _ ba⟩
  · intro v hv
    exact ⟨by rw [G.conjugate_power b a v ba ab,hv,inv _ _ _ ba],inv _ _ _ ab⟩

theorem generator_counts (hp : OddPrime p) (hm : 0 < m) {x y : A}
    (ex : G.Exact x m) (ey : G.Exact y m) (e : G.power x k = y) :
    G.roots S (2*p) x = G.roots S (2*p) y := by
  have h3 := hp.three
  have hx := (ex m).mpr (Nat.dvd_refl _)
  have hy := (ey m).mpr (Nat.dvd_refl _)
  have cop := G.power_coprime hm ey hx e
  obtain ⟨a,i,hi,ca⟩ := extend_unit (checkPrime (u := 2) (by decide) (by decide)) cop
  obtain ⟨b,j,hj,cb⟩ := extend_unit hp.prime ca
  have xy : G.power x b = y := by
    rw [hj,hi,G.pow_add,G.pow_add,G.pow_mul x m i,G.pow_mul x (2*m) j,
      G.power_unit hx (Nat.dvd_mul_left m 2),hx,unit_power,unit_power,G.right,G.right,e]
  rw [show p*(2*m) = 2*p*m by grind] at cb
  have bp : 0 < b := by
    by_cases z : b = 0
    · rw [z,Nat.coprime_zero_left] at cb
      have := Nat.mul_le_mul_left (2*p) (show 1 ≤ m by omega)
      omega
    omega
  obtain ⟨i,j,h⟩ := unit_relation b (2*p*m) bp (Nat.mul_pos (by omega) hm) cb
  have inv (z : A) (hz : G.power z (2*p*m) = G.unit) := G.pow_recover hz h
  have rev (z : A) (hz : G.power z (2*p*m) = G.unit) :=
    G.pow_recover hz (show i*b = 1+2*p*m*j by rw [Nat.mul_comm]; exact h)
  have yx : G.power y i = x := by
    rw [← xy]; exact inv x (G.power_unit hx (Nat.dvd_mul_left m (2*p)))
  rw [← G.root_mass,← G.root_mass]
  apply S.mass_bij S (fun z => G.power z b) (fun z => G.power z i)
  · intro z hz
    exact ⟨by rw [← G.pow_mul,Nat.mul_comm,G.pow_mul,hz,xy],
      inv z (by rw [G.pow_mul,hz,hx])⟩
  · intro z hz
    exact ⟨by rw [← G.pow_mul,Nat.mul_comm,G.pow_mul,hz,yx],
      rev z (by rw [G.pow_mul,hz,hy])⟩

end Law
end Smaller

/-- Input to the subgroup product arguments in §4.1, derived below.
The last line rules out a conjugate of x being any power of y. -/
structure RootFacts {A : Type} (G : Law A) (p m : Nat) (x y : A) : Prop where
  primitive : ∃ w, G.power w (2*p) = y ∧ G.Exact w (2*p*m)
  sqX : ∃ w, G.power w 2 = x ∧ G.Exact w (2*m)
  sqY : ∃ w, G.power w 2 = y ∧ G.Exact w (2*m)
  pX : ∃ w, G.power w p = x ∧ G.Exact w (p*m)
  pY : ∃ w, G.power w p = y ∧ G.Exact w (p*m)
  distinct : ∀ a b, G.op a b = G.unit → G.op b a = G.unit →
    ∀ j, G.op (G.op a x) b ≠ G.power y j

theorem root_facts {A : Type} [DecidableEq A] (G : Law A) (S : Census A)
    (hp : OddPrime p) (hm : 0 < m) {x y : A} (ex : G.Exact x m) (ey : G.Exact y m)
    (sq : G.roots S 2 x = G.roots S 2 y) (pr : G.roots S p x = G.roots S p y)
    (sep : G.roots S (2*p) x < G.roots S (2*p) y) : RootFacts G p m x y := by
  obtain ⟨w,r,nt,np⟩ := G.primitive S hp hm ex ey sq pr sep
  have two : Prime 2 := checkPrime (by decide) (by decide)
  have ry : G.power (G.power w p) 2 = y := by rw [← G.pow_mul,Nat.mul_comm,r]
  have sy : G.power (G.power w 2) p = y := by rw [← G.pow_mul,r]
  rw [G.pow_mul] at nt np
  refine ⟨⟨w,r,G.exact_primitive hp ey r (by rw [G.pow_mul]; exact nt)
    (by rw [G.pow_mul]; exact np)⟩,G.match_prime S two hm ex ey sq ry nt,
    ⟨_,ry,G.exact_prime two ey ry nt⟩,G.match_prime S hp.prime hm ex ey pr sy np,
    ⟨_,sy,G.exact_prime hp.prime ey sy np⟩,?_⟩
  intro a b ab ba j e
  have ord : G.Exact (G.op (G.op a x) b) m := by
    intro i
    rw [G.conjugate_power a b x ab ba,← ex i]
    constructor
    · intro h
      apply G.cancelL (z := a)
      apply G.cancelR (z := b)
      rw [h,G.right,ab]
    · intro h; rw [h,G.right,ab]
  have eq := G.generator_counts S hp hm ey ord e.symm
  exact Nat.ne_of_lt sep ((G.conjugate_counts S a b x ab ba (2*p)).trans eq.symm)

/-! ## Connecting the local data to the two minima

GroupInputs is the external step. It must work for every actual
finite witness below the cutoff, with the actual orders and counts.
There is no built-in assumption about admissible orders or minima.
-/

def GroupInputs (p : Nat) : Prop :=
  ∀ (A : Type) [DecidableEq A] (G : Law A) (S : Census A) (x y : A) (m : Nat),
    S.card < cutoff p → 2 ≤ m → 2*p*m ∣ S.card → S.card ≠ 2*p*m →
    RootFacts G p m x y → G.power x m = G.unit → G.power y m = G.unit →
    (∀ i, 0 < i → i < m → G.power x i ≠ G.unit ∧ G.power y i ≠ G.unit) →
    (∀ j, 0 < j → j < 2*p → Squarefree j → G.roots S j x = G.roots S j y) →
    G.roots S 2 x = G.roots S 2 y → G.roots S p x = G.roots S p y →
    G.roots S (2*p) x < G.roots S (2*p) y →
    ∃ c : LocalData p S.card, c.m = m ∧ c.s = G.roots S 2 x ∧ c.t = G.roots S p x ∧
      c.u = G.roots S (2*p) x ∧ c.v = G.roots S (2*p) y

theorem Attained.positive (att : Attained p g) : 0 < g := by
  obtain ⟨A,inst,G,S,x,y,size,_⟩ := att
  letI := inst
  have hitx := S.once x
  rw [← size]
  unfold Census.card
  cases he : S.list with
  | nil => simp [he] at hitx
  | cons a l => simp

theorem Attained.localData (att : Attained p g) (hp : OddPrime p)
    (inputs : GroupInputs p) (lt : g < cutoff p) : ∃ c : LocalData p g, Valid c := by
  obtain ⟨A,inst,G,S,x,y,rfl,⟨m,pos,xm,ym,least⟩,earlier,sep⟩ := att
  letI := inst
  have h3 := hp.three
  have sf := twice_squarefree hp
  have sq := earlier 2 (by decide) (by omega) (fun d hd h =>
    sf d hd (Nat.dvd_trans h (Nat.dvd_mul_right _ _)))
  have pr := earlier p (by omega) (by omega) (fun d hd h =>
    sf d hd (Nat.dvd_trans h (Nat.dvd_mul_left _ _)))
  have ex := G.exact_of_least pos xm (fun j a b => (least j a b).1)
  have ey := G.exact_of_least pos ym (fun j a b => (least j a b).2)
  obtain ⟨hm,root,proper⟩ := G.primitive_order S hp pos ex ey sq pr sep
  have facts := root_facts G S hp pos ex ey sq pr sep
  obtain ⟨c,mc,_⟩ := inputs A G S x y m lt hm root proper facts xm ym least earlier sq pr sep
  refine ⟨c,?_⟩
  unfold Valid
  rw [mc]
  exact ⟨hm,root,proper⟩

theorem short_gap (hp : OddPrime p) (large : 7 ≤ p) (inputs : GroupInputs p)
    (att : Attained p g) (lt : g < upper p) : TwoPower (p-1) ∧ g = lower p := by
  obtain ⟨c,valid⟩ := att.localData hp inputs (Nat.lt_trans lt (upper_inside large))
  exact (gap hp large att.positive lt c valid).2

theorem endpoint_iff (hp : OddPrime p) (large : 7 ≤ p) (inputs : GroupInputs p) :
    Attained p (upper p) ↔ TwoPower (p+1) := by
  refine ⟨fun att => ?_,Plus.attain hp⟩
  obtain ⟨c,valid⟩ := att.localData hp inputs (upper_inside large)
  exact endpoint hp large c valid

theorem lower_lt_upper (hp : OddPrime p) : lower p < upper p := by
  have := hp.three
  exact (Nat.mul_lt_mul_left (by omega : 0 < 16*p)).mpr (by omega : p-1 < p+1)

theorem lower_bound (hp : OddPrime p) (inputs : GroupInputs p)
    (att : Attained p g) : lower p ≤ g := by
  by_cases large : 7 ≤ p
  · by_cases lt : g < upper p
    · exact Nat.le_of_eq (short_gap hp large inputs att lt).2.symm
    have := lower_lt_upper hp
    omega
  have small : lower p = cutoff p := by
    have := hp.three
    have := hp.odd
    rcases (show p = 3 ∨ p = 5 by omega) with rfl|rfl <;> decide
  rw [small]
  apply Classical.byContradiction; intro ne
  obtain ⟨c,valid⟩ := att.localData hp inputs (by omega)
  exact large (wide hp att.positive (by omega) c valid).large

def Minimum (p g : Nat) := Attained p g ∧ ∀ n, Attained p n → g ≤ n

theorem fermat (hp : OddPrime p) (pow : TwoPower (p-1)) (inputs : GroupInputs p) :
    Minimum p (lower p) :=
  ⟨Quaternion.attain hp pow, fun _ => lower_bound hp inputs⟩

theorem mersenne (hp : OddPrime p) (large : 7 ≤ p) (pow : TwoPower (p+1))
    (inputs : GroupInputs p) : Minimum p (upper p) := by
  refine ⟨Plus.attain hp pow, fun n att => ?_⟩
  apply Nat.le_of_not_lt
  intro lt
  exact notBoth large (short_gap hp large inputs att lt).1 pow

theorem neither (hp : OddPrime p) (large : 7 ≤ p) (inputs : GroupInputs p)
    (lo : ¬TwoPower (p-1)) (hi : ¬TwoPower (p+1)) (att : Attained p g) : upper p < g := by
  rcases Nat.lt_trichotomy g (upper p) with l|e|r
  · exact False.elim (lo (short_gap hp large inputs att l).1)
  · exact False.elim (hi ((endpoint_iff hp large inputs).mp (e ▸ att)))
  · exact r

theorem window (hp : OddPrime p) (inputs : GroupInputs p)
    (pow : TwoPower n) (lo : 6*p < n) (hi : n < 12*p)
    (att : Attained p g) (lt : g < cutoff p) : g = 2*p*n := by
  obtain ⟨c,valid⟩ := att.localData hp inputs lt
  have w := wide hp att.positive lt c valid
  have e := unique_power w.power pow w.lowerBound w.upperBound lo hi
  exact w.order.trans (congrArg (fun v => 2*p*v) e)


theorem lower_iff (hp : OddPrime p) (large : 7 ≤ p) (inputs : GroupInputs p) :
    Attained p (lower p) ↔ TwoPower (p-1) :=
  ⟨fun att => (short_gap hp large inputs att (lower_lt_upper hp)).1,Quaternion.attain hp⟩

theorem TwoPower.times8 (pow : TwoPower n) : TwoPower (8*n) := by
  obtain ⟨k,rfl⟩ := pow
  exact ⟨3+k, by rw [Nat.pow_add]⟩

theorem fermat_window (hp : OddPrime p) (large : 7 ≤ p) (pow : TwoPower (p-1))
    (inputs : GroupInputs p) (lt : g < 24*p*p) : Attained p g ↔ g = lower p := by
  have eq : cutoff p = 24*p*p := by
    simp [cutoff,show p ≠ 3 by omega,show p ≠ 5 by omega]
  constructor
  · intro att
    have e := window hp inputs pow.times8 (by omega) (by omega) att (eq.symm ▸ lt)
    exact e.trans (by unfold lower; grind)
  · intro e; rw [e]; exact Quaternion.attain hp pow

theorem mersenne_window (hp : OddPrime p) (large : 7 ≤ p) (pow : TwoPower (p+1))
    (inputs : GroupInputs p) (lt : g < 24*p*p) : Attained p g ↔ g = upper p := by
  have eq : cutoff p = 24*p*p := by
    simp [cutoff,show p ≠ 3 by omega,show p ≠ 5 by omega]
  constructor
  · intro att
    have e := window hp inputs pow.times8 (by omega) (by omega) att (eq.symm ▸ lt)
    exact e.trans (by unfold upper; grind)
  · intro e; rw [e]; exact Plus.attain hp pow

/-- The same arithmetic gives necessary orders in two further
windows. No realization of these two orders is used here. -/
theorem window11 (inputs : GroupInputs 11) (att : Attained 11 g) (lt : g < 2904) :
    g = 2816 :=
  window ⟨checkPrime (by decide) (by decide),by decide⟩ inputs
    (n := 128) ⟨7,rfl⟩ (by decide) (by decide) att lt
theorem window13 (inputs : GroupInputs 13) (att : Attained 13 g) (lt : g < 4056) :
    g = 3328 :=
  window ⟨checkPrime (by decide) (by decide),by decide⟩ inputs
    (n := 128) ⟨7,rfl⟩ (by decide) (by decide) att lt

theorem minimum3 (inputs : GroupInputs 3) : Minimum 3 96 :=
  fermat ⟨checkPrime (by decide) (by decide),by decide⟩ ⟨1,rfl⟩ inputs
theorem minimum5 (inputs : GroupInputs 5) : Minimum 5 320 :=
  fermat ⟨checkPrime (by decide) (by decide),by decide⟩ ⟨2,rfl⟩ inputs
theorem minimum7 (inputs : GroupInputs 7) : Minimum 7 896 :=
  mersenne prime7 (by decide) ⟨3,rfl⟩ inputs
theorem minimum17 (inputs : GroupInputs 17) : Minimum 17 4352 :=
  fermat ⟨checkPrime (by decide) (by decide),by decide⟩ ⟨4,rfl⟩ inputs
theorem minimum31 (inputs : GroupInputs 31) : Minimum 31 15872 :=
  mersenne prime31 (by decide) ⟨5,rfl⟩ inputs

theorem window7 (inputs : GroupInputs 7) (att : Attained 7 g) (lt : g < 1176) : g = 896 :=
  window prime7 inputs (n := 64) ⟨6,rfl⟩ (by decide) (by decide) att lt
theorem window31 (inputs : GroupInputs 31) (att : Attained 31 g) (lt : g < 23064) :
    g = 15872 :=
  window prime31 inputs (n := 256) ⟨8,rfl⟩ (by decide) (by decide) att lt

/-- The field interpretation requires a separate correspondence for
the intended degree predicate, including its orientation convention. -/
theorem degree_transfer (degree : Nat → Prop) (bridge : ∀ n, degree n ↔ Attained p n)
    (minimum : Minimum p g) : degree g ∧ ∀ n, degree n → g ≤ n :=
  ⟨(bridge g).mpr minimum.1, fun n hn => minimum.2 n ((bridge n).mp hn)⟩


/-! ## Consistency checks at the endpoints

These are numerical records, separate from the construction proofs.
They check that the indicated values satisfy the local requirements.
They do not produce GroupInputs, which quantifies over every witness.
-/

def Fits (p g n ax s u v : Nat) : Prop :=
  ∃ c : LocalData p g, Valid c ∧ c.m = 2 ∧ c.n = n ∧ c.ax = ax ∧ c.ay = s ∧
    c.s = s ∧ c.t = p ∧ c.u = u ∧ c.v = v

private theorem fit {ax s : Nat} (hp : OddPrime p) (hn : 8 ≤ n) (pow : TwoPower n)
    (div : 8 ∣ n) (four : 4 ∣ ax) (diff : s = ax + 4*p) (cap : 3*s ≤ 2*n)
    (table : Table n ax s) :
    Fits p (2*p*n) n ax s (s+(p-1)*1*ax) (s+(p-1)*1*s) := by
  have h3 := hp.three
  have nodiv (q : Nat) (hq : OddPrime q) : ¬q ∣ n := by
    obtain ⟨k,e⟩ := pow
    rw [e]
    intro d
    have := (hq.two.pow_right k).eq_one_of_dvd d
    have := hq.three
    omega
  have pm : ¬p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have pn := nodiv p hp
  have cp := hp.prime.coprime pn
  have np2 : ¬p*p ∣ 2*p*n := by
    rw [show 2*p*n = p*(2*n) by grind]
    intro h
    have := (hp.two.mul_right cp).eq_one_of_dvd
      (Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < p) h)
    omega
  have valid : 2 ≤ 2 ∧ 2*p*2 ∣ 2*p*n ∧ 2*p*n ≠ 2*p*2 := by
    refine ⟨by decide,Nat.mul_dvd_mul_left _ (by omega),?_⟩
    intro e
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*p) e
    omega
  have e : s+(p-1)*1*ax < s+(p-1)*1*s := Nat.add_lt_add_left
    ((Nat.mul_lt_mul_left (by omega : 0 < (p-1)*1)).mpr (by omega)) s
  let ord : OrderData p 2 (2*p*n) s p (s+(p-1)*1*ax) (s+(p-1)*1*s) := {
    product := by intro h; omega
    cyclic := fun h => False.elim (pm h)
    square := fun _ r he _ => False.elim (np2 ⟨r,he.trans (by grind)⟩) }
  let inc : Incidence p 2 (2*p*n) n s (s+(p-1)*1*ax) (s+(p-1)*1*s) ax s := {
    l := 1, xp := 4, yp := 0
    squares := ⟨by omega,by simp⟩
    finals := ⟨rfl,rfl⟩
    odd := by intro h; omega
    even := by intro; omega
    cap := by omega
    high := by intro; omega
    nonnormal := False
    index := False.elim
    normal := fun _ => rfl }
  let tar : Target 2 n ax s := {
    j := 1
    index := Nat.le_refl 1
    odd := by intro h; omega
    oddOrbits := by intro h; omega
    quotient := by intro h; omega
    even := by intro; omega
    productFree := by intro; omega
    four := by intro; omega
    twice := by intro; omega
    involutions := fun _ => ⟨div,by omega⟩ }
  let kern : Kernel p 2 (2*p*n) n ax s := {
    index := 1, positive := Nat.le_refl 1
    order := by grind
    coprime := pn
    target := tar
    noncentral := False
    centralizer := fun _ => False.elim
    mixed := fun _ _ _ q hq dv _ => False.elim (nodiv q hq dv)
    big := fun _ q hq _ eq _ => False.elim (nodiv q hq ⟨8,eq.trans (Nat.mul_comm 8 q)⟩)
    table := fun _ _ _ => table }
  exact ⟨⟨2,s,p,_,_,e,ord,n,ax,s,fun _ _ _ => inc,fun _ _ _ _ => kern⟩,
    valid,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fits7 : Fits 7 896 64 4 32 56 224 := by
  apply fit (n := 64) (s := 32) (ax := 4) prime7 (by decide) ⟨6,rfl⟩
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨16,⟨5,rfl⟩,[(0,4),(32,0)],rfl,rfl,rfl,by simp,by simp,by decide⟩

theorem fits31 : Fits 31 15872 256 4 128 248 3968 := by
  apply fit (n := 256) (s := 128) (ax := 4) prime31 (by decide) ⟨8,rfl⟩
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨64,⟨7,rfl⟩,[(0,4),(128,0)],rfl,rfl,rfl,by simp,by simp,by decide⟩

theorem fits17 : Fits 17 4352 128 0 68 68 1156 := by
  have hp : OddPrime 17 := ⟨checkPrime (by decide) (by decide), by decide⟩
  apply fit (n := 128) (s := 68) (ax := 0) hp (by decide) ⟨7,rfl⟩
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨32,⟨6,rfl⟩,[(4,0),(64,0)],rfl,rfl,rfl,by simp,by simp,by decide⟩

end HigherRootMinima
