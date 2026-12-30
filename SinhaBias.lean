import Init

/-!
# Finite identities for Sinha's greatest prime factor race

The race starts at 2. All upper bounds are inclusive. Smooth cofactors
start at 1 and may be divisible by the outer prime. The analytic weights
remain arbitrary, including the weight on the base of a prime power.
-/

set_option autoImplicit false

namespace SinhaBias

open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

section Sums

variable {R : Type} [Semiring R]

/-- Sum over the positive integers through the indicated endpoint. -/
def upto : Nat → (Nat → R) → R
  | 0, _ => 0
  | n+1, f => upto n f + f (n+1)

private theorem zero_add (x : R) : 0 + x = x := by
  rw [Semiring.add_comm, Semiring.add_zero]

private theorem upto_congr {n : Nat} {f g : Nat → R}
    (h : ∀ i, 0 < i → i ≤ n → f i = g i) : upto n f = upto n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [upto, upto, ih (fun i hi hi' => h i hi (by omega)), h _ (by omega) (by omega)]

private theorem upto_zero (n : Nat) : upto n (fun _ => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [upto, ih, Semiring.add_zero]

private theorem upto_add (n : Nat) (f g : Nat → R) :
    upto n (fun i => f i + g i) = upto n f + upto n g := by
  induction n with
  | zero => rw [upto, upto, upto, Semiring.add_zero]
  | succ n ih =>
    rw [upto, upto, upto, ih, Semiring.add_assoc, ← Semiring.add_assoc (upto n g),
      Semiring.add_comm (upto n g) (f _), Semiring.add_assoc, ← Semiring.add_assoc]

private theorem upto_mul_left (n : Nat) (a : R) (f : Nat → R) :
    upto n (fun i => a * f i) = a * upto n f := by
  induction n with
  | zero => rw [upto, upto, Semiring.mul_zero]
  | succ n ih => rw [upto, upto, ih, Semiring.left_distrib]

private theorem upto_swap (n m : Nat) (f : Nat → Nat → R) :
    upto n (fun i => upto m (f i)) = upto m (fun j => upto n (fun i => f i j)) := by
  induction n with
  | zero => simp only [upto, upto_zero]
  | succ n ih => simp only [upto, ih, upto_add]

private theorem upto_cast (n : Nat) (f : Nat → Nat) :
    (↑(upto n f) : R) = upto n (fun i => (↑(f i) : R)) := by
  induction n with
  | zero => exact Semiring.natCast_zero
  | succ n ih => rw [upto, upto, Semiring.natCast_add, ih]

private theorem upto_ones (n : Nat) : upto n (fun _ => (1 : Nat)) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [upto, ih]

private theorem upto_point {i n : Nat} (hi : 0 < i) (hin : i ≤ n) (v : R) :
    upto n (fun j => if j = i then v else 0) = v := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [upto]
    by_cases h : n+1 = i
    · have hz : upto n (fun j => if j = i then v else 0) = upto n (fun _ => 0) :=
        upto_congr fun j _ hj => ite_eq_right (by omega)
      rw [hz, upto_zero, ite_eq_left h, zero_add]
    · rw [ih (by omega), ite_eq_right h, Semiring.add_zero]

private theorem upto_shift (m n : Nat) (f : Nat → R) :
    upto (m+n) f = upto m f + upto n (fun i => f (m+i)) := by
  induction n with
  | zero => rw [Nat.add_zero, upto, Semiring.add_zero]
  | succ n ih =>
    rw [Nat.add_succ, upto, ih, upto, Semiring.add_assoc, Nat.add_assoc]

end Sums

section Primes

/-- Primality by positive divisors. -/
def Prime (p : Nat) : Prop := 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem prime_two : Prime 2 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  have := Nat.pos_of_dvd_of_pos hd (by decide : 0 < 2)
  omega

private theorem Prime.coprime {p a : Nat} (hp : Prime p) (h : ¬ p ∣ a) :
    Nat.Coprime p a := by
  rcases hp.2 _ (Nat.gcd_dvd_left p a) with he | he
  · exact Nat.coprime_iff_gcd_eq_one.mpr he
  · exact False.elim (h (he ▸ Nat.gcd_dvd_right p a))

theorem Prime.dvd_product {p a b : Nat} (hp : Prime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  by_cases hb : p ∣ b
  · exact Or.inr hb
  exact False.elim (Nat.not_coprime_of_dvd_of_dvd hp.1 (Nat.dvd_refl _) h
    ((hp.coprime ha).mul_right (hp.coprime hb)))

private theorem exists_prime_divisor (n : Nat) (hn : 1 < n) :
    ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n
    · obtain ⟨d, hd, hd1, hdn⟩ := h
      have := Nat.le_of_dvd (by omega : 0 < n) hd
      have := Nat.pos_of_dvd_of_pos hd (by omega : 0 < n)
      obtain ⟨p, hp, hpd⟩ := ih d (by omega) (by omega)
      exact ⟨p, hp, Nat.dvd_trans hpd hd⟩
    · refine ⟨n, ⟨hn, fun d hd => ?_⟩, Nat.dvd_refl _⟩
      by_cases h1 : d = 1
      · exact Or.inl h1
      · exact Or.inr (Classical.byContradiction fun hne => h ⟨d, hd, h1, hne⟩)

private theorem bounded_max (A : Nat → Prop) (n : Nat) (h : ∃ i, A i ∧ i ≤ n) :
    ∃ i, A i ∧ ∀ j, A j → j ≤ n → j ≤ i := by
  induction n with
  | zero =>
    obtain ⟨i, hi, _⟩ := h
    exact ⟨i, hi, fun j _ hj => by omega⟩
  | succ n ih =>
    by_cases he : A (n+1)
    · exact ⟨n+1, he, fun _ _ hj => hj⟩
    · have lower : ∀ j, A j → j ≤ n+1 → j ≤ n := by
        intro j hj hjn
        have : j ≠ n+1 := fun e => he (e ▸ hj)
        omega
      obtain ⟨j, hj, hjn⟩ := h
      obtain ⟨i, hi, hi'⟩ := ih ⟨j, hj, lower _ hj hjn⟩
      exact ⟨i, hi, fun k hk hkn => hi' k hk (lower _ hk hkn)⟩

private theorem exists_largest (n : Nat) (hn : 1 < n) :
    ∃ p, Prime p ∧ p ∣ n ∧ ∀ q, Prime q → q ∣ n → q ≤ p := by
  obtain ⟨q, hq, hd⟩ := exists_prime_divisor n hn
  have bound : ∀ d, d ∣ n → d ≤ n := fun _ => Nat.le_of_dvd (by omega)
  obtain ⟨p, ⟨hp, hd'⟩, hm⟩ := bounded_max (fun r => Prime r ∧ r ∣ n) n
    ⟨q, ⟨hq, hd⟩, bound q hd⟩
  exact ⟨p, hp, hd', fun r hr hrd => hm r ⟨hr, hrd⟩ (bound r hrd)⟩

/-- Largest prime divisor, with the auxiliary value 1 below 2. -/
noncomputable def P (n : Nat) : Nat :=
  if h : 1 < n then Classical.choose (exists_largest n h) else 1

theorem P_spec {n : Nat} (hn : 1 < n) :
    Prime (P n) ∧ P n ∣ n ∧ ∀ q, Prime q → q ∣ n → q ≤ P n := by
  rw [P, dite_eq_left hn]
  exact Classical.choose_spec (exists_largest n hn)

theorem P_one : P 1 = 1 := by rw [P, dite_eq_right (by decide)]

/-- Smoothness is stated in terms of all prime divisors. -/
def Smooth (m p : Nat) : Prop := ∀ q, Prime q → q ∣ m → q ≤ p

theorem smooth_iff {m p : Nat} (hm : 0 < m) (hp : 0 < p) :
    Smooth m p ↔ P m ≤ p := by
  by_cases h : 1 < m
  · exact ⟨fun hs => hs _ (P_spec h).1 (P_spec h).2.1,
      fun he q hq hd => Nat.le_trans ((P_spec h).2.2 _ hq hd) he⟩
  · have e : m = 1 := by omega
    subst m
    rw [P_one]
    exact ⟨fun _ => hp, fun he q _ hd => Nat.le_trans (Nat.le_of_dvd hm hd) he⟩

theorem largest_of_smooth {p m : Nat} (hp : Prime p) (hm : 0 < m) (hs : Smooth m p) :
    P (p * m) = p := by
  have hn := Nat.lt_of_lt_of_le hp.1 (Nat.le_mul_of_pos_right p hm)
  obtain ⟨hq, hd, hmax⟩ := P_spec hn
  refine Nat.le_antisymm ?_ (hmax p hp (Nat.dvd_mul_right p m))
  rcases hq.dvd_product hd with h | h
  · exact Nat.le_of_dvd (Nat.lt_trans Nat.zero_lt_one hp.1) h
  · exact hs _ hq h

/-- Removing one copy of the largest prime leaves a smooth integer.
There is no coprimality condition on the cofactor. -/
theorem largest_fiber {n p : Nat} (hp : Prime p) :
    (1 < n ∧ P n = p) ↔ ∃ m, 0 < m ∧ Smooth m p ∧ p * m = n := by
  constructor
  · rintro ⟨hn, rfl⟩
    have he := Nat.mul_div_cancel' (P_spec hn).2.1
    refine ⟨n / P n, ?_, ?_, he⟩
    · apply (Nat.le_div_iff_mul_le (Nat.lt_trans Nat.zero_lt_one hp.1)).mpr
      rw [Nat.one_mul]
      exact Nat.le_of_dvd (by omega) (P_spec hn).2.1
    · intro q hq hd
      apply (P_spec hn).2.2 _ hq
      exact Nat.dvd_trans hd ⟨P n, by rw [Nat.mul_comm, he]⟩
  · rintro ⟨m, hm, hs, rfl⟩
    exact ⟨Nat.lt_of_lt_of_le hp.1 (Nat.le_mul_of_pos_right p hm), largest_of_smooth hp hm hs⟩

end Primes

section Powers

private theorem smooth_power {p : Nat} (hp : Prime p) (k : Nat) : Smooth (p^k) p := by
  intro q hq
  induction k with
  | zero =>
    rw [Nat.pow_zero]
    intro hd
    exact Nat.le_trans (Nat.le_of_dvd Nat.zero_lt_one hd) (Nat.le_of_lt hp.1)
  | succ k ih =>
    rw [Nat.pow_succ]
    intro hd
    rcases hq.dvd_product hd with h | h
    · exact ih h
    · exact Nat.le_of_dvd (Nat.lt_trans Nat.zero_lt_one hp.1) h

theorem largest_prime_power {p k : Nat} (hp : Prime p) (hk : 0 < k) :
    P (p^k) = p := by
  cases k with
  | zero => omega
  | succ k =>
    rw [Nat.pow_succ, Nat.mul_comm]
    exact largest_of_smooth hp (Nat.pow_pos (Nat.lt_trans Nat.zero_lt_one hp.1))
      (smooth_power hp k)

private theorem pow_injective {p : Nat} (hp : Prime p) {i j : Nat} (e : p^i = p^j) :
    i = j := by
  have hi : ¬ i < j := fun h => Nat.ne_of_lt (Nat.pow_lt_pow_right hp.1 h) e
  have hj : ¬ j < i := fun h => Nat.ne_of_lt (Nat.pow_lt_pow_right hp.1 h) e.symm
  omega

theorem prime_power_unique {p q i j : Nat} (hp : Prime p) (hq : Prime q)
    (hi : 0 < i) (hj : 0 < j) (e : p^i = q^j) : p = q ∧ i = j := by
  have he : p = q := by
    calc
      p = P (p^i) := (largest_prime_power hp hi).symm
      _ = P (q^j) := congrArg P e
      _ = q := largest_prime_power hq hj
  subst q
  exact ⟨rfl, pow_injective hp e⟩

/-- The omitted class of the race consists exactly of powers of two. -/
theorem largest_two_iff (n : Nat) :
    (1 < n ∧ P n = 2) ↔ ∃ k, 0 < k ∧ 2^k = n := by
  constructor
  · induction n using Nat.strongRecOn with
    | ind n ih =>
      intro h
      obtain ⟨m, hm, hs, he⟩ := (largest_fiber prime_two).mp h
      by_cases h1 : 1 < m
      · have h2 := (P_spec h1).1.1
        have hle := (smooth_iff hm (by decide : 0 < 2)).mp hs
        obtain ⟨k, _, hk⟩ := ih m (by omega) ⟨h1, by omega⟩
        exact ⟨k+1, by omega, by rw [Nat.pow_succ, hk, Nat.mul_comm, he]⟩
      · exact ⟨1, Nat.zero_lt_one, by omega⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨Nat.pow_lt_pow_right (by decide : 1 < 2) hk, largest_prime_power prime_two hk⟩

end Powers

open Classical
noncomputable section

section Reindex

variable {R : Type} [Semiring R]

/-- Count an injective image in a positive interval by inserting an equality
test, then interchanging the two sums. -/
private theorem sum_image (n m : Nat) (e : Nat → Nat) (A B : Nat → Prop)
    [DecidablePred A] [DecidablePred B] (f : Nat → R)
    (bounds : ∀ i, 0 < i → i ≤ m → A i → 0 < e i ∧ e i ≤ n)
    (inj : ∀ i j, e i = e j → i = j)
    (image : ∀ j, 0 < j → j ≤ n →
      (B j ↔ ∃ i, 0 < i ∧ i ≤ m ∧ A i ∧ e i = j)) :
    upto n (fun j => if B j then f j else 0) =
      upto m (fun i => if A i then f (e i) else 0) := by
  let t (j i : Nat) := if A i then (if j = e i then f j else 0) else (0 : R)
  calc
    _ = upto n (fun j => upto m (t j)) := by
      apply upto_congr
      intro j hj hjn
      by_cases hb : B j
      · obtain ⟨i, hi, him, ha, he⟩ := (image j hj hjn).mp hb
        rw [ite_eq_left hb, ← upto_point hi him (f j)]
        apply upto_congr
        intro k _ _
        by_cases hk : k = i
        · subst k
          simp only [t, ha, he, ↓reduceIte]
        · have hne : j ≠ e k := fun h => hk (inj k i (h.symm.trans he.symm))
          simp only [t, hk, hne, ↓reduceIte, ite_self]
      · rw [ite_eq_right hb, ← upto_zero (R := R) m]
        apply upto_congr
        intro i hi him
        by_cases ha : A i
        · have hne : j ≠ e i := fun h => hb ((image j hj hjn).mpr ⟨i, hi, him, ha, h.symm⟩)
          simp only [t, ha, hne, ↓reduceIte]
        · simp only [t, ha, ↓reduceIte]
    _ = upto m (fun i => upto n (fun j => t j i)) := upto_swap n m t
    _ = _ := by
      apply upto_congr
      intro i hi him
      by_cases ha : A i
      · obtain ⟨hp, hn⟩ := bounds i hi him ha
        rw [ite_eq_left ha, ← upto_point hp hn (f (e i))]
        apply upto_congr
        intro j _ _
        by_cases he : j = e i
        · subst j
          simp only [t, ha, ↓reduceIte]
        · simp only [t, ha, he, ↓reduceIte]
      · simp only [t, ha, ↓reduceIte, upto_zero]

/-- Sum over the primes through n. -/
def primeSum (n : Nat) (f : Nat → R) : R :=
  upto n (fun p => if Prime p then f p else 0)

private theorem primeSum_congr {n : Nat} {f g : Nat → R}
    (h : ∀ p, Prime p → p ≤ n → f p = g p) : primeSum n f = primeSum n g := by
  apply upto_congr
  intro p _ hpn
  by_cases hp : Prime p
  · rw [ite_eq_left hp, ite_eq_left hp, h _ hp hpn]
  · rw [ite_eq_right hp, ite_eq_right hp]

private theorem primeSum_add (n : Nat) (f g : Nat → R) :
    primeSum n (fun p => f p + g p) = primeSum n f + primeSum n g := by
  unfold primeSum
  rw [← upto_add]
  apply upto_congr
  intro p _ _
  by_cases hp : Prime p <;> simp only [hp, ↓reduceIte, Semiring.add_zero]

private theorem prime_fibers (n : Nat) (F : Nat → Nat → R) :
    upto n (fun j => if 1 < j then F (P j) j else 0) =
    primeSum n (fun p => upto n (fun j => if 1 < j ∧ P j = p then F p j else 0)) := by
  let t (j p : Nat) := if Prime p then (if 1 < j ∧ P j = p then F p j else 0) else (0 : R)
  calc
    _ = upto n (fun j => upto n (t j)) := by
      apply upto_congr
      intro j hj hjn
      by_cases h : 1 < j
      · obtain ⟨hp, hd, _⟩ := P_spec h
        have hp0 := Nat.lt_trans Nat.zero_lt_one hp.1
        have hpn := Nat.le_trans (Nat.le_of_dvd hj hd) hjn
        rw [ite_eq_left h, ← upto_point hp0 hpn (F (P j) j)]
        apply upto_congr
        intro q _ _
        by_cases he : q = P j
        · subst q
          simp only [t, hp, h, and_self, ↓reduceIte]
        · simp only [t, he, Ne.symm he, and_false, ↓reduceIte, ite_self]
      · simp only [t, h, false_and, ↓reduceIte, ite_self, upto_zero]
    _ = upto n (fun p => upto n (fun j => t j p)) := upto_swap n n t
    _ = _ := by
      apply upto_congr
      intro p _ _
      by_cases hp : Prime p <;> simp only [t, hp, ↓reduceIte, upto_zero]

end Reindex

section Regroup

variable {R : Type} [Semiring R]

/-- Number of positive p-smooth integers at most z. -/
def psi (z p : Nat) : Nat := upto z (fun m => if Smooth m p then 1 else 0)

/-- The auxiliary value P(1) does not enter this sum. -/
def largestSum (n : Nat) (a : Nat → R) : R :=
  upto n (fun j => if 1 < j then a (P j) else 0)

private theorem sum_fiber (n p : Nat) (hp : Prime p) (f : Nat → R) :
    upto n (fun j => if 1 < j ∧ P j = p then f j else 0) =
    upto (n/p) (fun m => if Smooth m p then f (p*m) else 0) := by
  have hp0 := Nat.lt_trans Nat.zero_lt_one hp.1
  refine sum_image n (n/p) (fun m => p*m) (fun m => Smooth m p)
    (fun j => 1 < j ∧ P j = p) f ?_ (fun _ _ => Nat.mul_left_cancel hp0) ?_
  · intro m hm hmn _
    refine ⟨Nat.mul_pos hp0 hm, ?_⟩
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hp0).mp hmn
  · intro j _ hj
    rw [largest_fiber hp]
    constructor
    · rintro ⟨m, hm, hs, rfl⟩
      refine ⟨m, hm, (Nat.le_div_iff_mul_le hp0).mpr ?_, hs, rfl⟩
      rw [Nat.mul_comm]
      exact hj
    · rintro ⟨m, hm, _, hs, he⟩
      exact ⟨m, hm, hs, he⟩

/-- Arbitrary weights on the pair consisting of the largest prime
and the cofactor after removing one copy. -/
theorem weighted_regroup (n : Nat) (F : Nat → Nat → R) :
    upto n (fun j => if 1 < j then F (P j) (j / P j) else 0) =
    primeSum n (fun p => upto (n/p) (fun m => if Smooth m p then F p m else 0)) := by
  rw [prime_fibers n (fun p j => F p (j/p))]
  apply primeSum_congr
  intro p hp _
  rw [sum_fiber n p hp (fun j => F p (j/p))]
  apply upto_congr
  intro m _ _
  rw [Nat.mul_div_cancel_left m (Nat.lt_trans Nat.zero_lt_one hp.1)]

/-- The prime times smooth-count formula, including repeated primes. -/
theorem largestSum_eq (n : Nat) (a : Nat → R) :
    largestSum n a = primeSum n (fun p => a p * ↑(psi (n/p) p)) := by
  unfold largestSum
  rw [weighted_regroup n (fun p _ => a p)]
  apply primeSum_congr
  intro p _ _
  rw [psi, upto_cast, ← upto_mul_left]
  apply upto_congr
  intro m _ _
  by_cases h : Smooth m p <;>
    simp only [h, ↓reduceIte, Semiring.natCast_zero, Semiring.natCast_one,
      Semiring.mul_zero, Semiring.mul_one]

end Regroup

/-- The jump at p uses the new endpoint on the right. -/
theorem psi_jump (n : Nat) {p : Nat} (hp : Prime p) :
    psi n p = psi n (p-1) + psi (n/p) p := by
  have hp1 := hp.1
  unfold psi
  rw [← sum_fiber n p hp (fun _ => (1 : Nat)), ← upto_add]
  apply upto_congr
  intro j hj _
  rw [smooth_iff hj (by omega : 0 < p), smooth_iff hj (by omega : 0 < p-1)]
  by_cases h : 1 < j
  · split <;> split <;> split <;> omega
  · have he : j = 1 := by omega
    subst j
    rw [P_one]
    split <;> split <;> split <;> omega

/-- Every positive integer up to the smoothness bound is included. -/
theorem psi_full {n p : Nat} (h : n ≤ p) : psi n p = n := by
  apply Eq.trans _ (upto_ones n)
  apply upto_congr
  intro j hj hjn
  apply ite_eq_left
  intro q _ hd
  exact Nat.le_trans (Nat.le_of_dvd hj hd) (Nat.le_trans hjn h)

section Cofactors

variable {R : Type} [Semiring R]

private theorem upto_truncate {m n : Nat} (h : m ≤ n) (f : Nat → R) :
    upto m f = upto n (fun i => if i ≤ m then f i else 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [upto_shift]
  have tail : upto k (fun i => if m+i ≤ m then f (m+i) else 0) = 0 := by
    apply Eq.trans _ (upto_zero k)
    exact upto_congr fun i hi _ => ite_eq_right (by omega)
  rw [tail, Semiring.add_zero]
  exact upto_congr fun i _ hi => (ite_eq_left hi).symm

/-- In the reverse order the prime interval is closed at both ends.
In particular, the lower endpoint is P(m) even if it divides m. -/
theorem weighted_by_cofactor (n : Nat) (F : Nat → Nat → R) :
    upto n (fun j => if 1 < j then F (P j) (j / P j) else 0) =
    upto n (fun m => primeSum (n/m) (fun p => if P m ≤ p then F p m else 0)) := by
  rw [weighted_regroup]
  let t (p m : Nat) := if Prime p then
    (if m*p ≤ n then (if P m ≤ p then F p m else 0) else 0) else (0 : R)
  calc
    _ = upto n (fun p => upto n (t p)) := by
      apply upto_congr
      intro p hp0 _
      by_cases hp : Prime p
      · simp only [hp, ↓reduceIte]
        rw [upto_truncate (Nat.div_le_self n p)]
        apply upto_congr
        intro m hm _
        simp only [t, hp, ↓reduceIte, smooth_iff hm hp0, Nat.le_div_iff_mul_le hp0]
      · simp only [t, hp, ↓reduceIte, upto_zero]
    _ = upto n (fun m => upto n (fun p => t p m)) := upto_swap n n t
    _ = _ := by
      apply upto_congr
      intro m hm _
      rw [primeSum, upto_truncate (Nat.div_le_self n m)]
      apply upto_congr
      intro p _ _
      by_cases hp : Prime p
      · simp only [t, hp, ↓reduceIte, Nat.le_div_iff_mul_le hm, Nat.mul_comm p m]
      · simp only [t, hp, ↓reduceIte, ite_self]

end Cofactors

section Race

/-- The real primitive character modulo four. -/
def chi4 (n : Nat) : Int :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

def classCount (n r : Nat) : Nat :=
  upto n (fun j => if 1 < j ∧ P j % 4 = r then 1 else 0)

def D (n : Nat) : Int := largestSum n chi4

theorem race_signed (n : Nat) : (classCount n 3 : Int) - classCount n 1 = -D n := by
  have eq : D n + (classCount n 3 : Int) = (classCount n 1 : Int) := by
    unfold D largestSum classCount
    rw [upto_cast, upto_cast, ← upto_add]
    apply upto_congr
    intro j _ _
    unfold chi4
    split <;> simp_all only [true_and, false_and, ↓reduceIte]
    all_goals repeat' first | split | omega
  omega

theorem race_by_primes (n : Nat) :
    (classCount n 3 : Int) - classCount n 1 =
      -primeSum n (fun p => chi4 p * ↑(psi (n/p) p)) := by
  rw [race_signed, D, largestSum_eq]

private theorem prime_residues {p : Nat} (hp : Prime p) :
    p = 2 ∨ p % 4 = 1 ∨ p % 4 = 3 := by
  by_cases he : p % 2 = 0
  · rcases hp.2 2 (Nat.dvd_of_mod_eq_zero he) with h | h
    · omega
    · exact Or.inl h.symm
  · omega

private theorem count_twos (n : Nat) :
    upto n (fun j => if 1 < j ∧ P j = 2 then 1 else 0) = n.log2 := by
  calc
    _ = upto n.log2 (fun k => if True then (1 : Nat) else 0) := by
      refine sum_image n n.log2 (fun k => 2^k) (fun _ => True)
        (fun j => 1 < j ∧ P j = 2) (fun _ => 1) ?_
        (fun _ _ h => pow_injective prime_two h) ?_
      · intro k hk hkn _
        have hn : n ≠ 0 := by
          intro e
          rw [e, Nat.log2_zero] at hkn
          omega
        exact ⟨Nat.pow_pos (by decide), (Nat.le_log2 hn).mp hkn⟩
      · intro j hj hjn
        rw [largest_two_iff]
        constructor
        · rintro ⟨k, hk, rfl⟩
          exact ⟨k, hk, (Nat.le_log2 (by omega : n ≠ 0)).mpr hjn, trivial, rfl⟩
        · rintro ⟨k, hk, _, _, he⟩
          exact ⟨k, hk, he⟩
    _ = _ := by simp only [↓reduceIte, upto_ones]

/-- The cofactor 1 contributes one in addition to the positive powers. -/
theorem psi_two {n : Nat} (hn : 0 < n) : psi n 2 = 1 + n.log2 := by
  calc
    _ = upto n (fun j => if j = 1 then 1 else 0) +
        upto n (fun j => if 1 < j ∧ P j = 2 then 1 else 0) := by
      rw [← upto_add]
      apply upto_congr
      intro j hj _
      rw [smooth_iff hj (by decide : 0 < 2)]
      by_cases h : 1 < j
      · have := (P_spec h).1.1
        split <;> split <;> split <;> omega
      · have he : j = 1 := by omega
        subst j
        rw [P_one]
        split <;> split <;> split <;> omega
    _ = _ := by rw [upto_point Nat.zero_lt_one hn, count_twos]

/-- Inclusive endpoint check. Each power of two lies outside both classes. -/
theorem race_mass (n : Nat) :
    classCount n 1 + classCount n 3 + n.log2 = n - 1 := by
  have total : upto n (fun j => if 1 < j then 1 else 0) = n - 1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [upto, ih]
      split <;> omega
  rw [← count_twos n, ← total, classCount, classCount, ← upto_add, ← upto_add]
  apply upto_congr
  intro j _ _
  by_cases h : 1 < j
  · have := prime_residues (P_spec h).1
    simp only [h, true_and, ↓reduceIte]
    split <;> split <;> split <;> omega
  · simp only [h, false_and, ↓reduceIte, Nat.add_zero]

end Race

section Character

theorem chi4_mul (a b : Nat) : chi4 (a*b) = chi4 a * chi4 b := by
  unfold chi4
  rw [Nat.mul_mod]
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rcases ha with h | h | h | h <;> rcases hb with k | k | k | k <;> rw [h, k] <;> decide

theorem chi4_pow (p k : Nat) : chi4 (p^k) = chi4 p ^ k := by
  induction k with
  | zero =>
    rw [Nat.pow_zero, Int.pow_zero]
    rfl
  | succ k ih => rw [Nat.pow_succ, chi4_mul, ih, Int.pow_succ]

/-- At 2 every positive power vanishes. For odd primes the sign
of an odd power is that of the base. Even powers contribute one. -/
theorem chi4_prime_power {p k : Nat} (hp : Prime p) (hk : 0 < k) :
    chi4 (p^k) = if p = 2 then 0 else if k % 2 = 0 then 1 else chi4 p := by
  rw [chi4_pow]
  by_cases he : p = 2
  · subst p
    cases k with
    | zero => omega
    | succ k =>
      rw [ite_eq_left rfl, Int.pow_succ, show chi4 2 = 0 from rfl, Int.mul_zero]
  · rw [ite_eq_right he]
    have sq : chi4 p * chi4 p = 1 := by
      rcases (prime_residues hp).resolve_left he with h | h
      · simp [chi4, h]
      · simp [chi4, h]
    clear hk
    induction k with
    | zero => exact Int.pow_zero _
    | succ k ih =>
      rw [Int.pow_succ, ih]
      by_cases h : k % 2 = 0
      · rw [ite_eq_left h, ite_eq_right (show (k+1)%2 ≠ 0 by omega), Int.one_mul]
      · rw [ite_eq_right h, ite_eq_left (show (k+1)%2 = 0 by omega), sq]

theorem chi4_prime_square {p : Nat} (hp : Prime p) :
    chi4 (p^2) = if p = 2 then 0 else 1 :=
  chi4_prime_power hp (by decide : 0 < 2)

end Character

section Mangoldt

variable {R : Type} [Semiring R]

def IsPrimePower (j : Nat) : Prop :=
  ∃ p k : Nat, Prime p ∧ 0 < k ∧ p^k = j

/-- The von Mangoldt weight with an arbitrary base weight in place of log. -/
def mangoldt (ell : Nat → R) (j : Nat) : R :=
  if IsPrimePower j then ell (P j) else 0

private theorem power_gt_one {p k : Nat} (hp : Prime p) (hk : 0 < k) :
    1 < p^k := by
  have h := Nat.pow_lt_pow_right hp.1 hk
  rw [Nat.pow_zero] at h
  exact h

private theorem exponent_bound {n p k : Nat} (hp : Prime p) (h : p^k ≤ n) :
    k ≤ n.log2 := by
  have hle := Nat.le_trans (Nat.pow_le_pow_left hp.1 k) h
  have hpos : 0 < 2^k := Nat.pow_pos (by decide)
  exact (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le hpos hle))).mpr hle

theorem mangoldt_prime_power (ell : Nat → R) {p k : Nat} (hp : Prime p) (hk : 0 < k) :
    mangoldt ell (p^k) = ell p := by
  have h : IsPrimePower (p^k) := ⟨p, k, hp, hk, rfl⟩
  rw [mangoldt, ite_eq_left h, largest_prime_power hp hk]

private theorem sum_power_fiber (n p : Nat) (hp : Prime p) (f : Nat → R) :
    upto n (fun j => if (1 < j ∧ P j = p) ∧ IsPrimePower j then f j else 0) =
    upto n.log2 (fun k => if p^k ≤ n then f (p^k) else 0) := by
  refine sum_image n n.log2 (fun k => p^k) (fun k => p^k ≤ n)
    (fun j => (1 < j ∧ P j = p) ∧ IsPrimePower j) f ?_
    (fun _ _ => pow_injective hp) ?_
  · intro k _ _ h
    exact ⟨Nat.pow_pos (Nat.lt_trans Nat.zero_lt_one hp.1), h⟩
  · intro j _ hjn
    constructor
    · rintro ⟨⟨_, he⟩, q, k, hq, hk, rfl⟩
      rw [largest_prime_power hq hk] at he
      subst q
      exact ⟨k, hk, exponent_bound hp hjn, hjn, rfl⟩
    · rintro ⟨k, hk, _, _, rfl⟩
      exact ⟨⟨power_gt_one hp hk, largest_prime_power hp hk⟩, p, k, hp, hk, rfl⟩

/-- The power expansion starts from an integer sum. The exponent bound
is automatic, and each integer in the support occurs once. -/
theorem mangoldt_regroup (n : Nat) (ell w : Nat → R) :
    upto n (fun j => mangoldt ell j * w j) =
    primeSum n (fun p => upto n.log2 (fun k =>
      if p^k ≤ n then ell p * w (p^k) else 0)) := by
  let F (p j : Nat) := if IsPrimePower j then ell p * w j else 0
  calc
    _ = upto n (fun j => if 1 < j then F (P j) j else 0) := by
      apply upto_congr
      intro j _ _
      by_cases h : IsPrimePower j
      · have hj : 1 < j := by
          obtain ⟨p, k, hp, hk, rfl⟩ := h
          exact power_gt_one hp hk
        simp only [mangoldt, F, h, hj, ↓reduceIte]
      · simp only [mangoldt, F, h, ↓reduceIte, ite_self, Semiring.zero_mul]
    _ = _ := by
      rw [prime_fibers n F]
      apply primeSum_congr
      intro p hp _
      rw [← sum_power_fiber n p hp (fun j => ell p * w j)]
      apply upto_congr
      intro j _ _
      by_cases h : 1 < j ∧ P j = p
      · simp only [F, h, true_and, ↓reduceIte]
      · simp only [h, false_and, ↓reduceIte]

end Mangoldt

section Subtraction

variable {R : Type} [CommRing R]

/-- Twist of the integer sum. The test weight w includes any normalization
at the integer, independently of the base weight ell. -/
def twistedSum (n : Nat) (ell w : Nat → R) : R :=
  upto n (fun j => mangoldt ell j * ((chi4 j : R) * w j))

def signedPrimes (n : Nat) (ell w : Nat → R) : R :=
  primeSum n (fun p => ell p * ((chi4 p : R) * w p))

def oddSquares (n : Nat) (ell w : Nat → R) : R :=
  primeSum n (fun p => if p ≠ 2 ∧ p^2 ≤ n then ell p * w (p^2) else 0)

/-- Exponents start at 3. The cutoff is at the power, and the only
negative terms from the character come from odd exponents. -/
def higherPowers (n : Nat) (ell w : Nat → R) : R :=
  primeSum n (fun p => upto n.log2 (fun i =>
    if p ≠ 2 ∧ p^(2+i) ≤ n then
      ell p * ((if (2+i)%2 = 0 then 1 else (chi4 p : R)) * w (p^(2+i)))
    else 0))

private theorem split_powers (n p : Nat) (hp : Prime p) (hpn : p ≤ n) (ell w : Nat → R) :
    upto n.log2 (fun k => if p^k ≤ n then ell p * ((chi4 (p^k) : R) * w (p^k)) else 0) =
    ell p * ((chi4 p : R) * w p) +
    (if p ≠ 2 ∧ p^2 ≤ n then ell p * w (p^2) else 0) +
    upto n.log2 (fun i =>
      if p ≠ 2 ∧ p^(2+i) ≤ n then
        ell p * ((if (2+i)%2 = 0 then 1 else (chi4 p : R)) * w (p^(2+i)))
      else 0) := by
  let f (k : Nat) := if p^k ≤ n then ell p * ((chi4 (p^k) : R) * w (p^k)) else 0
  have hz (k : Nat) (hk : n.log2 < k) : f k = 0 :=
    ite_eq_right (fun h => Nat.not_le_of_lt hk (exponent_bound hp h))
  -- Two trailing zeros allow us to split off 1 and 2 even for small n.
  have pad : upto n.log2 f = upto (2+n.log2) f := by
    rw [Nat.add_comm 2, upto, upto, hz _ (by omega), hz _ (by omega),
      Semiring.add_zero, Semiring.add_zero]
  have h1 : f 1 = ell p * ((chi4 p : R) * w p) := by
    simp only [f, Nat.pow_one, hpn, ↓reduceIte]
  have h2 : f 2 = if p ≠ 2 ∧ p^2 ≤ n then ell p * w (p^2) else 0 := by
    unfold f
    rw [chi4_prime_square hp]
    by_cases h : p = 2
    · simp only [h, ne_eq, not_true_eq_false, false_and, ↓reduceIte, Ring.intCast_zero,
        Semiring.zero_mul, Semiring.mul_zero, ite_self]
    · simp only [h, ne_eq, not_false_eq_true, true_and, ↓reduceIte, Ring.intCast_one,
        Semiring.one_mul]
  rw [pad, upto_shift, upto, upto, upto, zero_add, h1, h2]
  congr 1
  apply upto_congr
  intro i _ _
  unfold f
  rw [chi4_prime_power hp (by omega : 0 < 2+i)]
  by_cases h : p = 2
  · simp only [h, ne_eq, not_true_eq_false, false_and, ↓reduceIte, Ring.intCast_zero,
      Semiring.zero_mul, Semiring.mul_zero, ite_self]
  · simp only [h, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
    by_cases he : (2+i)%2 = 0
    · simp only [he, ↓reduceIte, Ring.intCast_one]
    · simp only [he, ↓reduceIte]

/-- Exact subtraction in the sign convention of D. -/
theorem subtract_squares (n : Nat) (ell w : Nat → R) :
    signedPrimes n ell w = twistedSum n ell w - oddSquares n ell w - higherPowers n ell w := by
  have h : twistedSum n ell w = signedPrimes n ell w + oddSquares n ell w +
      higherPowers n ell w := by
    unfold twistedSum signedPrimes oddSquares higherPowers
    rw [mangoldt_regroup n ell (fun j => (chi4 j : R) * w j), ← primeSum_add, ← primeSum_add]
    exact primeSum_congr fun p hp hpn => split_powers n p hp hpn ell w
  rw [h]
  grind

end Subtraction

section Euler

variable {K : Type} [Field K]

/-- Euler product through n. Each local factor is (1-u p)⁻¹. -/
def euler (u : Nat → K) : Nat → K
  | 0 => 1
  | n+1 => if Prime (n+1) then euler u n * (1-u (n+1))⁻¹ else euler u n

/-- At a prime the jump is a multiple of the value after the jump. -/
theorem euler_jump (u : Nat → K) {p : Nat} (hp : Prime p) (hu : u p ≠ 1) :
    euler u p - euler u (p-1) = u p * euler u p := by
  cases p with
  | zero =>
    have := hp.1
    omega
  | succ n =>
    rw [Nat.succ_sub_one, euler, ite_eq_left hp]
    have nz : 1 - u (n+1) ≠ 0 := by grind
    have cancel := Field.mul_inv_cancel nz
    grind

private theorem primeSum_succ (n : Nat) (b : Nat → K) :
    primeSum (n+1) b = primeSum n b + if Prime (n+1) then b (n+1) else 0 := by
  rw [primeSum, primeSum, upto]

/-- Finite partial summation with a moving Euler product. Setting b to
zero outside a single block leaves only partial sums of b in that block. -/
theorem euler_partial_summation (n : Nat) (u b : Nat → K)
    (hu : ∀ p, Prime p → p ≤ n → u p ≠ 1) :
    primeSum n (fun p => b p * euler u p) =
      primeSum n b * euler u n -
      primeSum n (fun p => primeSum (p-1) b * (u p * euler u p)) := by
  induction n with
  | zero =>
    simp only [primeSum, upto, Semiring.zero_mul]
    grind
  | succ n ih =>
    rw [primeSum_succ, primeSum_succ, primeSum_succ,
      ih (fun p hp hpn => hu p hp (by omega))]
    by_cases hp : Prime (n+1)
    · have jump := euler_jump u hp (hu _ hp (Nat.le_refl _))
      simp only [hp, ↓reduceIte, Nat.succ_sub_one] at jump ⊢
      grind
    · simp only [euler, hp, ↓reduceIte, Semiring.add_zero]

end Euler

section Triangle

variable {R : Type} [Semiring R]

/-- The interval is (a, a+m]. Zero coefficients may mask any unwanted indices. -/
def block (a m : Nat) (b : Nat → R) : R := upto m (fun i => b (a+i))

def strictBlock (a m : Nat) (b c : Nat → R) : R :=
  block a m (fun p => b p * block a m (fun q => if p < q then c q else 0))

private theorem block_congr {a m : Nat} {b c : Nat → R}
    (h : ∀ p, a < p → p ≤ a+m → b p = c p) : block a m b = block a m c :=
  upto_congr fun i hi him => h (a+i) (by omega) (by omega)

private theorem block_split (a m n : Nat) (b : Nat → R) :
    block a (m+n) b = block a m b + block (a+m) n b := by
  unfold block
  rw [upto_shift]
  simp only [Nat.add_assoc]

private theorem block_zero (a m : Nat) : block a m (fun _ => (0 : R)) = 0 := upto_zero m

private theorem block_add (a m : Nat) (b c : Nat → R) :
    block a m (fun i => b i + c i) = block a m b + block a m c :=
  upto_add m (fun i => b (a+i)) (fun i => c (a+i))

private theorem upto_mul_right (m : Nat) (b : Nat → R) (v : R) :
    upto m (fun i => b i * v) = upto m b * v := by
  induction m with
  | zero => rw [upto, upto, Semiring.zero_mul]
  | succ m ih => rw [upto, upto, ih, Semiring.right_distrib]

private theorem block_mul_right (a m : Nat) (b : Nat → R) (v : R) :
    block a m (fun i => b i * v) = block a m b * v :=
  upto_mul_right m (fun i => b (a+i)) v

/-- The part strictly beyond the block factors out of the p sum. -/
theorem strict_tail_split (a m n : Nat) (b c : Nat → R) :
    block a m (fun p => b p * upto (a+m+n) (fun q => if p < q then c q else 0)) =
      strictBlock a m b c + block a m b * block (a+m) n c := by
  unfold strictBlock
  rw [← block_mul_right, ← block_add]
  apply block_congr
  intro p hp hp'
  let f (q : Nat) := if p < q then c q else 0
  have low : upto a f = 0 := by
    rw [← upto_zero (R := R) a]
    exact upto_congr fun q _ hq => ite_eq_right (by omega)
  have high : block (a+m) n f = block (a+m) n c :=
    block_congr fun q hq _ => ite_eq_left (by omega)
  have decomp : upto (a+m+n) f = upto a f + block a m f + block (a+m) n f := by
    rw [upto_shift (a+m) n, upto_shift a m]
    rfl
  rw [decomp, low, zero_add, high, Semiring.left_distrib]

/-- A strict triangle is two smaller strict triangles and one rectangle.
All pairs on the diagonal remain excluded at every subdivision. -/
theorem strict_block_split (a m n : Nat) (b c : Nat → R) :
    strictBlock a (m+n) b c = strictBlock a m b c +
      block a m b * block (a+m) n c + strictBlock (a+m) n b c := by
  let F (p : Nat) := b p * block a (m+n) (fun q => if p < q then c q else 0)
  have left : block a m F = strictBlock a m b c + block a m b * block (a+m) n c := by
    unfold strictBlock
    rw [← block_mul_right, ← block_add]
    apply block_congr
    intro p _ hp
    have high : block (a+m) n (fun q => if p < q then c q else 0) = block (a+m) n c :=
      block_congr fun q hq _ => ite_eq_left (by omega)
    unfold F
    rw [block_split, high, Semiring.left_distrib]
  have right : block (a+m) n F = strictBlock (a+m) n b c := by
    apply block_congr
    intro p hp _
    have low : block a m (fun q => if p < q then c q else 0) = block a m (fun _ => 0) :=
      block_congr fun q _ hq => ite_eq_right (by omega)
    unfold F
    rw [block_split, low, block_zero, zero_add]
  apply (block_split a m n F).trans
  rw [left, right]

end Triangle

section Fourier

variable {K : Type} [Field K]

/-- The period in the cutoff identity is positive by construction. -/
def RootOfOrder (z : K) (m : Nat) : Prop :=
  z^m = 1 ∧ ∀ d, 0 < d → d < m → z^d ≠ 1

private theorem powers_comm (z : K) (i j : Nat) : (z^i)^j = (z^j)^i := by
  have nested (a b : Nat) : (z^a)^b = z^(a*b) := by
    induction b with
    | zero => rw [Nat.mul_zero, Semiring.pow_zero, Semiring.pow_zero]
    | succ b ih => rw [Semiring.pow_succ, ih, Nat.mul_succ, Semiring.pow_add]
  rw [nested, nested, Nat.mul_comm]

private theorem geometric (u : K) (m : Nat) :
    (u-1) * upto m (fun t => u^t) = u^(m+1) - u := by
  induction m with
  | zero =>
    rw [upto, Semiring.pow_one]
    grind
  | succ m ih =>
    rw [upto, Semiring.left_distrib, ih, Semiring.pow_succ u (m+1)]
    grind

private theorem root_sum {z : K} {m e : Nat} (hz : RootOfOrder z m)
    (he : 0 < e) (he' : e < 2*m) :
    upto m (fun t => (z^t)^e) = if e = m then (↑m : K) else 0 := by
  have flip : upto m (fun t => (z^t)^e) = upto m (fun t => (z^e)^t) :=
    upto_congr fun t _ _ => powers_comm z t e
  rw [flip]
  by_cases h : e = m
  · rw [ite_eq_left h, h, hz.1, ← upto_ones m, upto_cast, upto_ones]
    apply upto_congr
    intro i _ _
    rw [Semiring.one_pow, Semiring.natCast_one]
  · rw [ite_eq_right h]
    have hne : z^e ≠ 1 := by
      by_cases hlt : e < m
      · exact hz.2 e he hlt
      · have heq : e = m + (e-m) := by omega
        rw [heq, Semiring.pow_add, hz.1, Semiring.one_mul]
        exact hz.2 _ (by omega) (by omega)
    have hm : (z^e)^m = 1 := by rw [powers_comm, hz.1, Semiring.one_pow]
    have hs := geometric (z^e) m
    rw [Semiring.pow_succ, hm, Semiring.one_mul] at hs
    grind

/-- Fourier coefficients for the positive gaps 1 through L.
The two phase shifts together contribute a full period. -/
def stepCoeff (L : Nat) (u : K) : K := upto L (fun d => u^(L+1-d))

/-- Exact grid inversion with no half weight at zero. The period 2L+1
keeps all negative differences apart from positive differences. -/
theorem strict_kernel {z : K} {L x y : Nat} (hz : RootOfOrder z (2*L+1))
    (hx : x ≤ L) (hy : y ≤ L) :
    upto (2*L+1) (fun t => stepCoeff L (z^t) * ((z^t)^(L-x) * (z^t)^y)) =
      if x < y then (↑(2*L+1 : Nat) : K) else 0 := by
  -- For a gap d the exponent is 2L+1 + y - x - d, strictly between 0 and 2M.
  let M := 2*L+1
  let f (t d : Nat) := (z^t)^(L+1-d) * ((z^t)^(L-x) * (z^t)^y)
  calc
    _ = upto M (fun t => upto L (f t)) := by
      apply upto_congr
      intro t _ _
      exact (upto_mul_right L (fun d => (z^t)^(L+1-d)) _).symm
    _ = upto L (fun d => upto M (fun t => f t d)) := upto_swap M L f
    _ = upto L (fun d => if d = y-x then (↑M : K) else 0) := by
      apply upto_congr
      intro d hd hd'
      have hpos : 0 < (L+1-d) + ((L-x) + y) := by omega
      have hlt : (L+1-d) + ((L-x) + y) < 2*(2*L+1) := by omega
      simp only [f, ← Semiring.pow_add]
      rw [root_sum hz hpos hlt]
      have he : ((L+1-d) + ((L-x) + y) = 2*L+1) ↔ d = y-x := by omega
      simp only [he, M]
    _ = _ := by
      by_cases h : x < y
      · rw [ite_eq_left h]
        exact upto_point (by omega : 0 < y-x) (by omega : y-x ≤ L) _
      · rw [ite_eq_right h]
        apply Eq.trans _ (upto_zero L)
        exact upto_congr fun d hd _ => ite_eq_right (show d ≠ y-x by omega)

private theorem separate (m n T : Nat) (w : Nat → K) (A B : Nat → Nat → K) :
    upto T (fun t => w t * (upto m (A t) * upto n (B t))) =
    upto m (fun p => upto n (fun q => upto T (fun t => w t * (A t p * B t q)))) := by
  let f (t p q : Nat) := w t * (A t p * B t q)
  calc
    _ = upto T (fun t => upto m (fun p => upto n (f t p))) := by
      apply upto_congr
      intro t _ _
      simp only [f, upto_mul_left, upto_mul_right]
    _ = upto m (fun p => upto T (fun t => upto n (f t p))) :=
      upto_swap T m (fun t p => upto n (f t p))
    _ = _ := upto_congr fun p _ _ => upto_swap T n (fun t => f t p)

/-- Exact separation for two atomic sums on a common grid. Repetitions
are allowed, including ties between the two sets of positions. -/
theorem strict_fourier {L : Nat} {z : K} (hz : RootOfOrder z (2*L+1))
    (m n : Nat) (x y : Nat → Nat) (b c : Nat → K)
    (hx : ∀ p, 0 < p → p ≤ m → x p ≤ L)
    (hy : ∀ q, 0 < q → q ≤ n → y q ≤ L) :
    (↑(2*L+1 : Nat) : K) * upto m (fun p => b p *
      upto n (fun q => if x p < y q then c q else 0)) =
    upto (2*L+1) (fun t => stepCoeff L (z^t) *
      (upto m (fun p => b p * (z^t)^(L-x p)) *
       upto n (fun q => c q * (z^t)^(y q)))) := by
  rw [separate m n (2*L+1) (fun t => stepCoeff L (z^t))
    (fun t p => b p * (z^t)^(L-x p)) (fun t q => c q * (z^t)^(y q)), ← upto_mul_left]
  apply upto_congr
  intro p hp hpm
  rw [← upto_mul_left n, ← upto_mul_left n]
  apply upto_congr
  intro q hq hqn
  let f (t : Nat) := stepCoeff L (z^t) * ((z^t)^(L-x p) * (z^t)^(y q))
  symm
  calc
    _ = upto (2*L+1) (fun t => b p * c q * f t) := by
      apply upto_congr
      intro t _ _
      unfold f
      grind
    _ = _ := by
      rw [upto_mul_left, strict_kernel hz (hx p hp hpm) (hy q hq hqn)]
      split <;> grind

/-- Consecutive positions in a single block need no ordering hypotheses. -/
theorem strict_block_fourier (a m : Nat) (b c : Nat → K) {z : K}
    (hz : RootOfOrder z (2*m+1)) :
    (↑(2*m+1 : Nat) : K) * strictBlock a m b c =
    upto (2*m+1) (fun t => stepCoeff m (z^t) *
      (upto m (fun p => b (a+p) * (z^t)^(m-p)) *
       upto m (fun q => c (a+q) * (z^t)^q))) := by
  have h := strict_fourier hz m m (fun p => p) (fun q => q) (fun p => b (a+p))
    (fun q => c (a+q)) (fun _ _ hp => hp) (fun _ _ hq => hq)
  simpa only [strictBlock, block, Nat.add_lt_add_iff_left] using h

end Fourier

end

end SinhaBias
