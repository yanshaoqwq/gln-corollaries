import Init

/-!
# Two independent relations between three powers

For the direct count in *Prescribing the three radicals of a primitive sum*.
The Pascal recurrences in §4 produce the evaluated relations directly.
The two coordinates of a row are the actual summands, including their
prescribed powers. Their sum supplies the third summand with reversed sign.

The indices i, b, k give degree i + b + k - 1. The left block contains
u^(i+b), the right block contains v^(k+b), and the signed sum contains
(u+v)^(i+k-1). Increasing b by one and decreasing i by one keeps the
degree fixed and changes the relative sign. This proves independence at
positive arguments without dividing by a polynomial.

See independent_power_rows for (10), rounded_separation for the power
saving in (5) and simultaneous_windows for the finite square sieve.
The last theorem starts with primitive pairs passing local tests.
The production of these pairs and the asymptotic counts are outside
this file.
-/

set_option autoImplicit false

namespace RadicalCounts

/-! ## A pair of triangular recurrences -/

/-- The boundary entry with indices b and n is the Pascal coefficient
    at (b,n) times u^b w^n. We only need its defining recursion. -/
def edge (u w : Int) : Nat → Nat → Int
  | 0, n => w ^ n
  | b+1, 0 => u ^ (b+1)
  | b+1, n+1 => u * edge u w b (n+1) + w * edge u w (b+1) n

/-- Propagate the left boundary into the quadrant with weights u and v. -/
def block (u v : Int) (b : Nat) : Nat → Nat → Int
  | 0, 0 => 0
  | 0, k+1 => edge u (u+v) b k
  | _+1, 0 => 0
  | i+1, k+1 => u * block u v b i (k+1) + v * block u v b (i+1) k

/-- The sign depends only on the middle index. -/
def joined (u v : Int) (b i k : Nat) : Int :=
  block u v b i k + (-1)^b * block v u b k i

private theorem block_zero (u v : Int) (b i : Nat) : block u v b i 0 = 0 := by
  cases i <;> rw [block]

private theorem join_left (u v : Int) (b k : Nat) :
    joined u v b 0 (k+1) = edge u (u+v) b k := by
  simp only [joined, block_zero, block, Int.mul_zero, Int.add_zero]

private theorem join_right (u v : Int) (b i : Nat) :
    joined u v b (i+1) 0 = (-1)^b * edge v (u+v) b i := by
  simp only [joined, block_zero, block, Int.zero_add, Int.add_comm v u]

private theorem join_origin (u v : Int) (b : Nat) : joined u v b 0 0 = 0 := by
  simp only [joined, block_zero, Int.mul_zero, Int.add_zero]

private theorem join_step (u v : Int) (b i k : Nat) :
    joined u v b (i+1) (k+1) =
      u * joined u v b i (k+1) + v * joined u v b (i+1) k := by
  unfold joined
  rw [block, block]
  grind only

/-- At middle index zero the two blocks give a split of a single power. -/
theorem joined_zero (u v : Int) (i k : Nat) (h : 0 < i+k) :
    joined u v 0 i k = (u+v)^(i+k-1) := by
  induction i generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rw [join_left, edge, Nat.zero_add, Nat.add_sub_cancel]
  | succ i hi =>
    induction k with
    | zero => simp only [join_right, edge, Int.pow_zero, Int.one_mul,
        Nat.add_zero, Nat.add_sub_cancel]
    | succ k hk =>
      rw [join_step, hi _ (by omega), hk (by omega),
          show i+1+(k+1)-1 = (i+k)+1 by omega,
          show i+(k+1)-1 = i+k by omega, show i+1+k-1 = i+k by omega,
          Int.pow_succ]
      grind only

private theorem right_step (u v : Int) (b i : Nat) :
    joined u v (b+1) (i+1) 0 =
      -v * joined u v b (i+1) 0 + (u+v) * joined u v (b+1) i 0 := by
  cases i with
  | zero =>
    rw [join_right, join_right, join_origin, edge, Int.pow_succ, Int.pow_succ v]
    have hz : edge v (u+v) b 0 = v^b := by
      cases b <;> simp only [edge, Int.pow_zero]
    rw [hz]
    grind only
  | succ i =>
    rw [join_right, join_right, join_right, edge, Int.pow_succ]
    grind only

/-- Changing the middle index trades one step of the recurrence for a
    factor of u+v. This is the cancellation needed for the third power. -/
theorem joined_step (u v : Int) (b i k : Nat) :
    joined u v (b+1) i (k+1) =
      u * joined u v b i (k+1) + (u+v) * joined u v (b+1) i k := by
  induction i generalizing k with
  | zero =>
    cases k with
    | zero =>
      rw [join_left, join_left, join_origin, edge, Int.pow_succ]
      have hz : edge u (u+v) b 0 = u^b := by
        cases b <;> simp only [edge, Int.pow_zero]
      rw [hz]
      grind only
    | succ k => rw [join_left, join_left, join_left, edge]
  | succ i hi =>
    induction k with
    | zero =>
      rw [join_step, join_step u v b, hi, right_step]
      grind only
    | succ k hk =>
      have h := join_step u v (b+1) i k
      rw [hk] at h
      rw [join_step, join_step u v b, hi, hk]
      grind only


/-! ## Divisibility, signs and height -/

private theorem power_step {u x : Int} {n : Nat} (h : u^n ∣ x) :
    u^(n+1) ∣ u*x := by
  rw [Int.pow_succ, Int.mul_comm (u^n)]
  exact Int.mul_dvd_mul_left u h

private theorem power_weaken {u x : Int} {m n : Nat} (h : m ≤ n)
    (hd : u^n ∣ x) : u^m ∣ x := by
  apply Int.dvd_trans _ hd
  rw [← Nat.add_sub_of_le h, Int.pow_add]
  exact Int.dvd_mul_right _ _

private theorem edge_powers (u w : Int) (b n : Nat) :
    u^b ∣ edge u w b n ∧ w^n ∣ edge u w b n := by
  induction b generalizing n with
  | zero =>
    rw [edge, Int.pow_zero]
    exact ⟨Int.one_dvd _, Int.dvd_refl _⟩
  | succ b hb =>
    induction n with
    | zero =>
      rw [edge, Int.pow_zero]
      exact ⟨Int.dvd_refl _, Int.one_dvd _⟩
    | succ n hn =>
      rw [edge]
      exact ⟨Int.dvd_add (power_step (hb _).1) (Int.dvd_mul_of_dvd_right hn.1),
        Int.dvd_add (Int.dvd_mul_of_dvd_right (hb _).2) (power_step hn.2)⟩

/-- The left and reflected blocks supply the first two prescribed powers. -/
theorem block_power (u v : Int) (b i k : Nat) : u^(i+b) ∣ block u v b i k := by
  induction i generalizing k with
  | zero =>
    cases k with
    | zero =>
      rw [block]
      exact Int.dvd_zero _
    | succ k =>
      rw [block, Nat.zero_add]
      exact (edge_powers _ _ _ _).1
  | succ i hi =>
    induction k with
    | zero =>
      rw [block]
      exact Int.dvd_zero _
    | succ k hk =>
      rw [block]
      apply Int.dvd_add _ (Int.dvd_mul_of_dvd_right hk)
      rw [Nat.succ_add]
      exact power_step (hi _)

/-- The cancellation of the two blocks gives the full third exponent,
    also when either boundary index is zero. -/
theorem joined_power (u v : Int) (b i k : Nat) :
    (u+v)^(i+k-1) ∣ joined u v b i k := by
  induction b generalizing k with
  | zero =>
    by_cases h : 0 < i+k
    · rw [joined_zero u v i k h]
      exact Int.dvd_refl _
    · rw [show i+k-1 = 0 by omega, Int.pow_zero]
      exact Int.one_dvd _
  | succ b hb =>
    induction k with
    | zero =>
      cases i with
      | zero =>
        rw [join_origin]
        exact Int.dvd_zero _
      | succ i =>
        rw [join_right, Nat.add_zero, Nat.add_sub_cancel]
        exact Int.dvd_mul_of_dvd_right (edge_powers v (u+v) _ i).2
    | succ k hk =>
      rw [joined_step]
      apply Int.dvd_add (Int.dvd_mul_of_dvd_right (hb _))
      exact power_weaken (by omega : i+(k+1)-1 ≤ i+k-1+1) (power_step hk)

private theorem edge_pos {u w : Int} (hu : 0 < u) (hw : 0 < w) (b n : Nat) :
    0 < edge u w b n := by
  induction b generalizing n with
  | zero =>
    rw [edge]
    exact Int.pow_pos hw
  | succ b hb =>
    induction n with
    | zero =>
      rw [edge]
      exact Int.pow_pos hu
    | succ n hn =>
      rw [edge]
      exact Int.add_pos (Int.mul_pos hu (hb _)) (Int.mul_pos hw hn)

private theorem block_pos {u v : Int} (hu : 0 < u) (hv : 0 < v) (b i k : Nat) :
    0 < block u v b i (k+1) := by
  induction i generalizing k with
  | zero =>
    rw [block]
    exact edge_pos hu (Int.add_pos hu hv) _ _
  | succ i hi =>
    induction k with
    | zero =>
      rw [block, block_zero, Int.mul_zero, Int.add_zero]
      exact Int.mul_pos hu (hi _)
    | succ k hk =>
      rw [block]
      exact Int.add_pos (Int.mul_pos hu (hi _)) (Int.mul_pos hv hk)

private theorem linear_bound {u v x y : Int} {D T : Nat}
    (hu : u.natAbs ≤ D) (hv : v.natAbs ≤ D) (hx : x.natAbs ≤ T) (hy : y.natAbs ≤ T) :
    (u*x + v*y).natAbs ≤ T * (2*D) := by
  apply Nat.le_trans (Int.natAbs_add_le _ _)
  rw [Int.natAbs_mul, Int.natAbs_mul]
  apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul hu hx) (Nat.mul_le_mul hv hy))
  exact Nat.le_of_eq (by grind only)

private theorem pure_bound {u : Int} {D : Nat} (hu : u.natAbs ≤ D) (n : Nat) :
    (u^n).natAbs ≤ (2*D)^n := by
  rw [Int.natAbs_pow]
  exact Nat.pow_le_pow_left (by omega) _

private theorem edge_bound {u w : Int} {D : Nat} (hu : u.natAbs ≤ D)
    (hw : w.natAbs ≤ D) (b n : Nat) : (edge u w b n).natAbs ≤ (2*D)^(b+n) := by
  induction b generalizing n with
  | zero =>
    rw [edge, Nat.zero_add]
    exact pure_bound hw _
  | succ b hb =>
    induction n with
    | zero =>
      rw [edge, Nat.add_zero]
      exact pure_bound hu _
    | succ n hn =>
      rw [edge, show b+1+(n+1) = b+1+n+1 by omega, Nat.pow_succ, Nat.succ_add b n]
      rw [Nat.succ_add] at hn
      exact linear_bound hu hw (hb (n+1)) hn

/-- A uniform height estimate at signed arguments. Each step raises the
    degree by one and costs at most twice the largest absolute argument. -/
theorem block_bound {u v : Int} {D : Nat} (hu : u.natAbs ≤ D)
    (hv : v.natAbs ≤ D) (hw : (u+v).natAbs ≤ D) (b i k : Nat) :
    (block u v b i k).natAbs ≤ (2*D)^(i+k-1+b) := by
  induction i generalizing k with
  | zero =>
    cases k with
    | zero =>
      rw [block]
      exact Nat.zero_le _
    | succ k =>
      rw [block, Nat.zero_add, Nat.add_sub_cancel, Nat.add_comm k b]
      exact edge_bound hu hw b k
  | succ i hi =>
    induction k with
    | zero =>
      rw [block]
      exact Nat.zero_le _
    | succ k hk =>
      have h := hi (k+1)
      rw [show i+(k+1)-1+b = i+k+b by omega] at h
      rw [show i+1+k-1+b = i+k+b by omega] at hk
      rw [block, show i+1+(k+1)-1+b = i+k+b+1 by omega, Nat.pow_succ]
      exact linear_bound hu hv h hk


/-! ## The two rows in (10) -/

/-- A signed solution with a common height bound on all three summands.
    In (10) the two coordinates include their prescribed powers.
    Their sum is the negative of the third signed entry. -/
structure Row (u v : Int) (p q r H : Nat) (x y : Int) : Prop where
  first : u^p ∣ x
  second : v^q ∣ y
  third : (u+v)^r ∣ x+y
  left_bound : x.natAbs ≤ H
  right_bound : y.natAbs ≤ H
  sum_bound : (x+y).natAbs ≤ H

/-- Independence is tested on the first two actual summands. -/
def IndependentRows (u v : Int) (p q r H : Nat) : Prop :=
  ∃ x y z t : Int, Row u v p q r H x y ∧ Row u v p q r H z t ∧ x*t ≠ z*y

private theorem make_row {u v x y : Int} {p q r H : Nat}
    (hp : u^p ∣ x) (hq : v^q ∣ y) (hr : (u+v)^r ∣ x+y)
    (hx : x.natAbs ≤ H) (hy : y.natAbs ≤ H) :
    Row u v p q r (2*H) x y := by
  have := Int.natAbs_add_le x y
  exact ⟨hp, hq, hr, by omega, by omega, by omega⟩

private theorem signed_block_row {u v : Int} {D p q r M : Nat} (hD : 0 < D)
    (hu : u.natAbs ≤ D) (hv : v.natAbs ≤ D) (hw : (u+v).natAbs ≤ D)
    (b i k : Nat) (hp : p ≤ i+b) (hq : q ≤ k+b) (hr : r ≤ i+k-1)
    (hm : i+k-1+b ≤ M) :
    Row u v p q r (2*(2*D)^M) (block u v b i k) ((-1)^b * block v u b k i) := by
  have h := Nat.pow_le_pow_right (by omega : 0 < 2*D) hm
  apply make_row (power_weaken hp (block_power _ _ _ _ _))
    (Int.dvd_mul_of_dvd_right (power_weaken hq (block_power _ _ _ _ _)))
    (power_weaken hr (joined_power u v b i k))
  · exact Nat.le_trans (block_bound hu hv hw b i k) h
  · rw [Int.natAbs_mul, Int.natAbs_pow, show (-1 : Int).natAbs = 1 by decide,
        Nat.one_pow, Nat.one_mul]
    rw [Int.add_comm] at hw
    rw [Nat.add_comm i k] at h
    exact Nat.le_trans (block_bound hv hu hw b k i) h

/-- Balanced case with degrees B+ℓ, A+ℓ, A+B. One row has an extra
    factor u+v and the other has an extra factor v. The opposite relative
    signs certify independence even for ℓ = 1. -/
theorem balanced_rows {u v : Int} (hu : 0 < u) (hv : 0 < v)
    {D : Nat} (hw : (u+v).natAbs ≤ D) (A B ℓ : Nat)
    (hB : 0 < B) (hl : 0 < ℓ) :
    IndependentRows u v (B+ℓ) (A+ℓ) (A+B) (2*(2*D)^(A+B+ℓ)) := by
  have hD : 0 < D := by omega
  have hu' : u.natAbs ≤ D := by omega
  have hv' : v.natAbs ≤ D := by omega
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hl)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hB)
  refine ⟨_, _, _, _,
    signed_block_row hD hu' hv' hw b (j+2) (A+1) (by omega) (by omega) (by omega) (by omega),
    signed_block_row hD hu' hv' hw (b+1) (j+1) (A+1) (by omega) (by omega) (by omega)
      (by omega), ?_⟩
  have hpos := Int.add_pos
    (Int.mul_pos (block_pos hu hv b (j+2) A) (block_pos hv hu (b+1) (A+1) j))
    (Int.mul_pos (block_pos hu hv (b+1) (j+1) A) (block_pos hv hu b (A+1) (j+1)))
  intro he
  apply Int.mul_ne_zero (Int.pow_ne_zero (m := b) (by decide : (-1 : Int) ≠ 0))
    (Int.ne_of_gt hpos)
  rw [Int.pow_succ] at he
  grind only

/-- If the third degree dominates, split that power and use the elementary
    cancellation in the other row. This includes zero exponents. -/
theorem dominant_sum_rows {u v : Int} {D : Nat}
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : u+v ≠ 0)
    (hU : u.natAbs ≤ D) (hV : v.natAbs ≤ D) (hW : (u+v).natAbs ≤ D)
    {p q r : Nat} (hr : p+q ≤ r) :
    IndependentRows u v p q r (2*(2*D)^r) := by
  have hD : 0 < D := by omega
  have hc : (u^p * v^q).natAbs ≤ (2*D)^r := by
    rw [Int.natAbs_mul]
    apply Nat.le_trans (Nat.mul_le_mul (pure_bound hU p) (pure_bound hV q))
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by omega) hr
  have cancel : Row u v p q r (2*(2*D)^r) (u^p * v^q) (-(u^p * v^q)) := by
    apply make_row (Int.dvd_mul_right _ _) (Int.dvd_neg.mpr (Int.dvd_mul_left _ _))
    · rw [Int.add_right_neg]
      exact Int.dvd_zero _
    · exact hc
    · rwa [Int.natAbs_neg]
  refine ⟨_, _, _, _, cancel,
    signed_block_row hD hU hV hW 0 (p+1) (r-p) (by omega) (by omega) (by omega)
      (by omega), ?_⟩
  have hn : joined u v 0 (p+1) (r-p) ≠ 0 := by
    rw [joined_zero u v _ _ (by omega)]
    exact Int.pow_ne_zero hw
  intro he
  apply Int.mul_ne_zero (Int.mul_ne_zero (Int.pow_ne_zero (m := p) hu)
    (Int.pow_ne_zero (m := q) hv)) hn
  unfold joined
  grind only

private theorem swap_row {u v x y : Int} {p q r H : Nat}
    (h : Row v u q p r H y x) : Row u v p q r H x y := by
  refine ⟨h.second, h.first, ?_, h.right_bound, h.left_bound, ?_⟩
  · rw [Int.add_comm u v, Int.add_comm x y]
    exact h.third
  · rw [Int.add_comm]
    exact h.sum_bound

private theorem swap_rows {u v : Int} {p q r H : Nat}
    (h : IndependentRows v u q p r H) : IndependentRows u v p q r H := by
  obtain ⟨x,y,z,t,h₁,h₂,hn⟩ := h
  exact ⟨y,x,t,z,swap_row h₁, swap_row h₂, fun he => hn (by grind only)⟩

private theorem move_sum {u v x y : Int} {p q r H : Nat}
    (h : Row (u+v) (-v) r q p H x y) : Row u v p q r H (x+y) (-y) := by
  have he : u+v + -v = u := by omega
  have hf : x+y + -y = x := by omega
  refine ⟨he ▸ h.third, ?_, ?_, h.sum_bound, ?_, ?_⟩
  · have hy := Int.natAbs_dvd_natAbs.mpr h.second
    rw [Int.natAbs_pow, Int.natAbs_neg] at hy
    rw [Int.dvd_neg, ← Int.natAbs_dvd_natAbs, Int.natAbs_pow]
    exact hy
  · rw [hf]
    exact h.first
  · rw [Int.natAbs_neg]
    exact h.right_bound
  · rw [hf]
    exact h.left_bound

private theorem dominant_first {u v : Int} (hu : 0 < u) (hv : 0 < v)
    {p q r : Nat} (hp : q+r ≤ p) :
    IndependentRows u v p q r (2*(2*(u+v).natAbs)^p) := by
  have h := dominant_sum_rows (u := u+v) (v := -v) (D := (u+v).natAbs)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (p := r) (q := q) (by omega : r+q ≤ p)
  obtain ⟨x,y,z,t,h₁,h₂,hn⟩ := h
  exact ⟨_,_,_,_,move_sum h₁, move_sum h₂, fun he => hn (by grind only)⟩

/-- The degree budget in §4. Only the parity of the sum matters. -/
def degree (p q r : Nat) := max ((p+q+r)/2) (max p (max q r))

/-- Integer specialization of (10) for every positive pair of bases. The
    exponent of the height bound is exactly M, even at triangle equality. -/
theorem independent_power_rows {u v : Int} (hu : 0 < u) (hv : 0 < v)
    (p q r : Nat) (he : (p+q+r)%2 = 0) :
    IndependentRows u v p q r (2*(2*(u+v).natAbs)^degree p q r) := by
  unfold degree
  by_cases hp : q+r ≤ p
  · rw [show max ((p+q+r)/2) (max p (max q r)) = p by omega]
    exact dominant_first hu hv hp
  by_cases hq : p+r ≤ q
  · rw [show max ((p+q+r)/2) (max p (max q r)) = q by omega]
    apply swap_rows
    rw [Int.add_comm u v]
    exact dominant_first hv hu hq
  by_cases hr : p+q ≤ r
  · rw [show max ((p+q+r)/2) (max p (max q r)) = r by omega]
    exact dominant_sum_rows (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hr
  let e := (p+q+r)/2
  have heq : e = (p+q+r)/2 := rfl
  have h := balanced_rows hu hv (Nat.le_refl _) (e-p) (e-q) (e-r)
    (by omega) (by omega)
  rw [show e-q+(e-r) = p by omega,
      show e-p+(e-r) = q by omega,
      show e-p+(e-q) = r by omega,
      show r+(e-r) = max ((p+q+r)/2) (max p (max q r)) by omega] at h
  exact h


/-! ## From the identities to the size of every signed solution -/

/-- The three divisibilities in §4, allowing zero forms. -/
structure Conditions (A B C : Nat) (h k : Int) : Prop where
  first : (A : Int) ∣ h
  second : (B : Int) ∣ k
  third : (C : Int) ∣ h+k

/-- The modulus product divides the determinant. Neither vector needs to
    be primitive. The last factor uses the sum of the two coordinates. -/
theorem determinant_multiple {A B C : Nat} {h k x y : Int}
    (hab : A.Coprime B) (hac : A.Coprime C) (hbc : B.Coprime C)
    (s : Conditions A B C h k) (t : Conditions A B C x y) :
    A*B*C ∣ (h*y - x*k).natAbs := by
  apply (hac.mul_left hbc).mul_dvd_of_dvd_of_dvd
  · apply hab.mul_dvd_of_dvd_of_dvd
    · exact Int.natAbs_dvd_natAbs.mpr (Int.dvd_sub
        (Int.dvd_mul_of_dvd_left s.first) (Int.dvd_mul_of_dvd_left t.first))
    · exact Int.natAbs_dvd_natAbs.mpr (Int.dvd_sub
        (Int.dvd_mul_of_dvd_right t.second) (Int.dvd_mul_of_dvd_right s.second))
  · rw [show h*y - x*k = h*(x+y) - x*(h+k) by grind only]
    exact Int.natAbs_dvd_natAbs.mpr (Int.dvd_sub
      (Int.dvd_mul_of_dvd_right t.third) (Int.dvd_mul_of_dvd_right s.third))

private theorem compare_row {A B C H : Nat} {h k x y : Int}
    (hab : A.Coprime B) (hac : A.Coprime C) (hbc : B.Coprime C)
    (s : Conditions A B C h k) (t : Conditions A B C x y)
    (hx : x.natAbs ≤ H) (hy : y.natAbs ≤ H) (hn : h*y ≠ x*k) :
    A*B*C ≤ (h.natAbs + k.natAbs) * H := by
  have hpos : 0 < (h*y - x*k).natAbs :=
    Int.natAbs_pos.mpr (fun he => hn (Int.sub_eq_zero.mp he))
  apply Nat.le_trans (Nat.le_of_dvd hpos (determinant_multiple hab hac hbc s t))
  apply Nat.le_trans (Int.natAbs_sub_le _ _)
  rw [Int.natAbs_mul, Int.natAbs_mul, Nat.add_mul, Nat.mul_comm x.natAbs]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hy) (Nat.mul_le_mul_left _ hx)

private theorem one_det_ne {h k x y z t : Int} (hn : h ≠ 0 ∨ k ≠ 0)
    (hd : x*t ≠ z*y) : h*y ≠ x*k ∨ h*t ≠ z*k := by
  by_cases he : h*y = x*k
  · right
    intro hf
    apply hd
    cases hn with
    | inl hh => exact Int.eq_of_mul_eq_mul_left hh (by grind only)
    | inr hk => exact Int.eq_of_mul_eq_mul_left hk (by grind only)
  · exact Or.inl he

private theorem row_conditions {u v p q r H : Nat} {x y : Int}
    (h : Row u v p q r H x y) : Conditions (u^p) (v^q) ((u+v)^r) x y := by
  constructor
  · rw [Int.natCast_pow]
    exact h.first
  · rw [Int.natCast_pow]
    exact h.second
  · rw [Int.natCast_pow, Int.natCast_add]
    exact h.third

/-- Finite version of the determinant argument for (5). It applies even
    on h = 0, k = 0 or h+k = 0. The solution itself may have a common divisor. -/
theorem power_separation {u v : Nat} (hu : 0 < u) (hv : 0 < v) (hc : u.Coprime v)
    {p q r : Nat} (he : (p+q+r)%2 = 0) {h k : Int} (hn : h ≠ 0 ∨ k ≠ 0)
    (s : Conditions (u^p) (v^q) ((u+v)^r) h k) :
    u^p * v^q * (u+v)^r ≤
      (h.natAbs + k.natAbs) * (2*(2*(u+v))^degree p q r) := by
  have ac : u.Coprime (u+v) := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_self_add_right]
    exact hc
  have bc : v.Coprime (u+v) := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_add_self_right]
    exact hc.symm
  have hr := independent_power_rows (u := (u : Int)) (v := (v : Int))
    (by omega) (by omega) p q r he
  rw [← Int.natCast_add, Int.natAbs_natCast] at hr
  obtain ⟨x,y,z,t,s₁,s₂,hd⟩ := hr
  rcases one_det_ne hn hd with h₁ | h₂
  · exact compare_row (hc.pow p q) (ac.pow p r) (bc.pow q r) s (row_conditions s₁)
      s₁.left_bound s₁.right_bound h₁
  · exact compare_row (hc.pow p q) (ac.pow p r) (bc.pow q r) s (row_conditions s₂)
      s₂.left_bound s₂.right_bound h₂

/-- The fixed bases L, L+1, 2L+1 of §4, in the maximum norm. -/
theorem consecutive_separation {L : Nat} (hL : 0 < L) {p q r : Nat}
    (he : (p+q+r)%2 = 0) {h k : Int} (hn : h ≠ 0 ∨ k ≠ 0)
    (s : Conditions (L^p) ((L+1)^q) ((2*L+1)^r) h k) :
    L^p * (L+1)^q * (2*L+1)^r ≤
      max h.natAbs k.natAbs * (4*(2*(2*L+1))^degree p q r) := by
  have hc : L.Coprime (L+1) := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_self_add_right, Nat.gcd_one_right]
  rw [show 2*L+1 = L+(L+1) by omega] at s ⊢
  apply Nat.le_trans (power_separation hL (by omega) hc he hn s)
  have hmax : h.natAbs + k.natAbs ≤ max h.natAbs k.natAbs * 2 := by omega
  apply Nat.le_trans (Nat.mul_le_mul_right _ hmax)
  rw [Nat.mul_assoc, ← Nat.mul_assoc 2 2]

  exact Nat.le_refl _

/-! ## Spacing for primitive pairs

Use the slope a/(a+b) to work in the unit interval. Multiplying it by
Y²/D and taking the floor assigns a different integer to every pair
as soon as D divides all the determinants. No ordering of the list is
required.
-/

/-- Membership in the positive primitive triangle of height Y. -/
structure Primitive (Y : Nat) (w : Nat × Nat) : Prop where
  left_pos : 0 < w.1
  right_pos : 0 < w.2
  height : w.1 + w.2 ≤ Y
  coprime : w.1.Coprime w.2

/-- The three conditions for a positive pair before any square tests. -/
structure Prescribed (A B C : Nat) (w : Nat × Nat) : Prop where
  left : A ∣ w.1
  right : B ∣ w.2
  sum : C ∣ w.1 + w.2

private theorem as_signed {A B C : Nat} {w : Nat × Nat} (h : Prescribed A B C w) :
    Conditions A B C w.1 w.2 := by
  refine ⟨Int.ofNat_dvd.mpr h.left, Int.ofNat_dvd.mpr h.right, ?_⟩
  rw [← Int.natCast_add]
  exact Int.ofNat_dvd.mpr h.sum

private theorem same_slope {Y : Nat} {w z : Nat × Nat}
    (hw : Primitive Y w) (hz : Primitive Y z) (he : w.1*z.2 = z.1*w.2) : w = z := by
  have h₁ : w.1 ∣ z.1 := hw.coprime.dvd_of_dvd_mul_right (by
    rw [← he]
    exact Nat.dvd_mul_right _ _)
  have h₂ : z.1 ∣ w.1 := hz.coprime.dvd_of_dvd_mul_right (by
    rw [he]
    exact Nat.dvd_mul_right _ _)
  have h := Nat.dvd_antisymm h₁ h₂
  rw [← h] at he
  exact Prod.ext h (Nat.eq_of_mul_eq_mul_left hw.left_pos he.symm)

private def label (Y D : Nat) (w : Nat × Nat) : Nat :=
  w.1 * Y^2 / ((w.1+w.2)*D)

private theorem label_lt {Y D : Nat} (hd : 0 < D) {w z : Nat × Nat}
    (hw : Primitive Y w) (hz : Primitive Y z)
    (hm : D ∣ ((w.1 : Int)*z.2 - (z.1 : Int)*w.2).natAbs)
    (hlt : w.1*z.2 < z.1*w.2) : label Y D w < label Y D z := by
  let c := w.1+w.2
  let f := z.1+z.2
  have hc : 0 < c := Nat.add_pos_left hw.left_pos _
  have hf : 0 < f := Nat.add_pos_left hz.left_pos _
  rw [← Int.natCast_mul, ← Int.natCast_mul] at hm
  have hdif := Nat.le_of_dvd (by omega) hm
  have hd' : w.1*z.2 + D ≤ z.1*w.2 := by omega
  have gap : w.1*f + D ≤ z.1*c := by
    unfold c f
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm z.1 w.1]
    omega
  have hcf : c*f ≤ Y^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul hw.height hz.height
  have hl : label Y D w * (c*D) ≤ w.1 * Y^2 := Nat.div_mul_le_self _ _
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos hf hd)).mpr
  apply Nat.le_of_mul_le_mul_left _ hc
  calc
    c * ((label Y D w + 1) * (f*D))
        = label Y D w * (c*D) * f + c*f*D := by grind only
    _ ≤ w.1 * Y^2 * f + Y^2 * D :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hl) (Nat.mul_le_mul_right _ hcf)
    _ = (w.1*f+D) * Y^2 := by grind only
    _ ≤ z.1*c * Y^2 := Nat.mul_le_mul_right _ gap
    _ = c * (z.1 * Y^2) := by grind only

private theorem label_range {Y D : Nat} (hd : 0 < D) {w : Nat × Nat}
    (hw : Primitive Y w) : label Y D w < (Y^2-1)/D + 1 := by
  have hc := hw.height
  have hb := hw.right_pos
  have hy : 0 < Y^2 := Nat.pow_pos (by omega)
  have hl : label Y D w * ((w.1+w.2)*D) ≤ w.1 * Y^2 := Nat.div_mul_le_self _ _
  have h : label Y D w * D < Y^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := w.1+w.2)
    rw [← Nat.mul_assoc, Nat.mul_comm (w.1+w.2), Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt hl (Nat.mul_lt_mul_of_pos_right (by omega) hy)
  exact Nat.succ_le_succ ((Nat.le_div_iff_mul_le hd).mpr (by omega))

/-- A finite packing bound for any list without repetitions. The determinant
    modulus D is arbitrary and may include an extra square factor. -/
theorem spacing_count {Y D : Nat} (hd : 0 < D) {ps : List (Nat × Nat)}
    (hs : ps.Nodup) (hp : ∀ w ∈ ps, Primitive Y w)
    (hm : ∀ w ∈ ps, ∀ z ∈ ps, D ∣ ((w.1 : Int)*z.2 - (z.1 : Int)*w.2).natAbs) :
    ps.length ≤ (Y^2-1)/D + 1 := by
  have hl : (ps.map (label Y D)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ hs
    intro w z hw hz hne he
    rcases Nat.lt_trichotomy (w.1*z.2) (z.1*w.2) with lt | eq | gt
    · exact (Nat.ne_of_lt (label_lt hd (hp w hw) (hp z hz) (hm w hw z hz) lt)) he
    · exact hne (same_slope (hp w hw) (hp z hz) eq)
    · exact (Nat.ne_of_lt (label_lt hd (hp z hz) (hp w hw) (hm z hz w hw) gt)) he.symm
  have hsub : ps.map (label Y D) ⊆ List.range ((Y^2-1)/D + 1) := by
    intro n hn
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hn
    exact List.mem_range.mpr (label_range hd (hp w hw))
  simpa only [List.length_map, List.length_range] using hl.length_le_of_subset hsub

/-- The pair count in §3 with all three congruences. The rectangle may
    be replaced by the full triangle a+b ≤ Y. -/
theorem primitive_pair_count {A B C Y : Nat} (hQ : 0 < A*B*C)
    (hab : A.Coprime B) (hac : A.Coprime C) (hbc : B.Coprime C)
    {ps : List (Nat × Nat)} (hs : ps.Nodup) (hp : ∀ w ∈ ps, Primitive Y w)
    (hm : ∀ w ∈ ps, Prescribed A B C w) :
    ps.length ≤ (Y^2-1)/(A*B*C) + 1 :=
  spacing_count hQ hs hp fun w hw z hz =>
    determinant_multiple hab hac hbc (as_signed (hm w hw)) (as_signed (hm z hz))


/-! ## Removing square divisors after the primitivity test -/

/-- The three positions of a positive sum. -/
inductive Place where
  | left
  | right
  | sum

/-- The form at a chosen position. -/
def Place.value (i : Place) (w : Nat × Nat) : Nat :=
  match i with
  | .left => w.1
  | .right => w.2
  | .sum => w.1+w.2

/-- Select a coordinate of a triple of moduli or target numerators. -/
def Place.entry (i : Place) (A B C : Nat) : Nat :=
  match i with
  | .left => A
  | .right => B
  | .sum => C

/-- Integer quotient of the form by its prescribed divisor. -/
def Place.cofactor (i : Place) (A B C : Nat) (w : Nat × Nat) : Nat :=
  i.value w / i.entry A B C

private theorem form_dvd {A B C : Nat} {w : Nat × Nat}
    (h : Prescribed A B C w) (i : Place) : i.entry A B C ∣ i.value w := by
  cases i with
  | left => exact h.left
  | right => exact h.right
  | sum => exact h.sum

private theorem extra_factor {A B C d : Nat} {w : Nat × Nat}
    (h : Prescribed A B C w) {i : Place} (hd : d ∣ i.cofactor A B C w) :
    d ∣ i.value w := by
  have he : i.entry A B C * i.cofactor A B C w = i.value w :=
    Nat.mul_div_cancel' (form_dvd h i)
  rw [← he]
  exact Nat.dvd_mul_left_of_dvd hd _

private theorem common_form_multiple {d : Nat} {i : Place} {w z : Nat × Nat}
    (hw : d ∣ i.value w) (hz : d ∣ i.value z) :
    d ∣ ((w.1 : Int)*z.2 - (z.1 : Int)*w.2).natAbs := by
  cases i with
  | left =>
    exact Int.natAbs_dvd_natAbs.mpr (Int.dvd_sub
      (Int.dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hw))
      (Int.dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hz)))
  | right =>
    exact Int.natAbs_dvd_natAbs.mpr (Int.dvd_sub
      (Int.dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hz))
      (Int.dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hw)))
  | sum =>
    have ew := Int.ofNat_dvd.mpr hw
    have ez := Int.ofNat_dvd.mpr hz
    simp only [Place.value, Int.natCast_add] at ew ez
    rw [show (w.1 : Int)*z.2 - (z.1 : Int)*w.2 =
        (w.1 : Int)*(z.1+(z.2 : Int)) - (z.1 : Int)*(w.1+(w.2 : Int)) by grind only]
    exact Int.natAbs_dvd_natAbs.mpr (Int.dvd_sub
      (Int.dvd_mul_of_dvd_right ez) (Int.dvd_mul_of_dvd_right ew))

/-- For one cofactor and one d coprime to Q, the determinant modulus
    increases from Q to Q d² on the pairs lost to that square. -/
theorem square_count {A B C Y d : Nat} (hQ : 0 < A*B*C)
    (hab : A.Coprime B) (hac : A.Coprime C) (hbc : B.Coprime C)
    {ps : List (Nat × Nat)} (hs : ps.Nodup) (hp : ∀ w ∈ ps, Primitive Y w)
    (hm : ∀ w ∈ ps, Prescribed A B C w) (i : Place)
    (hd : 0 < d) (hc : d.Coprime (A*B*C)) :
    (ps.filter fun w => decide (d^2 ∣ i.cofactor A B C w)).length ≤
      (Y^2-1)/(A*B*C*d^2) + 1 := by
  apply spacing_count (Nat.mul_pos hQ (Nat.pow_pos hd)) (List.filter_sublist.nodup hs)
  · intro w hw
    exact hp w (List.mem_filter.mp hw).1
  intro w hw z hz
  obtain ⟨hw, ew⟩ := List.mem_filter.mp hw
  obtain ⟨hz, ez⟩ := List.mem_filter.mp hz
  exact (hc.pow_left 2).symm.mul_dvd_of_dvd_of_dvd
    (determinant_multiple hab hac hbc (as_signed (hm w hw)) (as_signed (hm z hz)))
    (common_form_multiple (i := i) (extra_factor (hm w hw) (of_decide_eq_true ew))
      (extra_factor (hm z hz) (of_decide_eq_true ez)))

private theorem telescope {P d : Nat} (T : Nat) (hp : 0 < P) (hd : P < d) :
    T/d^2 + T/d ≤ T/P := by
  apply (Nat.le_div_iff_mul_le hp).mpr
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < d)
  calc
    (T/d^2 + T/d) * P * d = T/d^2 * (P*d) + T/d * d * P := by grind only
    _ ≤ T + T*P := by
      apply Nat.add_le_add _ (Nat.mul_le_mul_right _ (Nat.div_mul_le_self T d))
      apply Nat.le_trans _ (Nat.div_mul_le_self T (d^2))
      rw [Nat.pow_two]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_of_lt hd))
    _ = T * (1+P) := by grind only
    _ ≤ T * d := Nat.mul_le_mul_left _ (by omega)

private theorem partition_length {α : Type} (f : α → Bool) (xs : List α) :
    (xs.filter f).length + (xs.filter fun x => !(f x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp only [List.filter_cons, h, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ite_false, ite_true, List.length_cons] <;> omega

/-- Remove the indicated squares from one cofactor. -/
def sift (i : Place) (A B C : Nat) (ds : List Nat) (ps : List (Nat × Nat)) :=
  ps.filter fun w => ds.all fun d => !(decide (d^2 ∣ i.cofactor A B C w))

/-- Total square loss for an increasing list above P. The term ds.length
    is retained, as required at the endpoint 2t = m. No primality of the
    test integers is needed. -/
theorem square_tail {A B C Y : Nat} (hQ : 0 < A*B*C)
    (hab : A.Coprime B) (hac : A.Coprime C) (hbc : B.Coprime C)
    {ps : List (Nat × Nat)} (hs : ps.Nodup) (hp : ∀ w ∈ ps, Primitive Y w)
    (hm : ∀ w ∈ ps, Prescribed A B C w) (i : Place)
    {P : Nat} (hP : 0 < P) {ds : List Nat} (ho : ds.Pairwise (· < ·))
    (ht : ∀ d ∈ ds, P < d ∧ d.Coprime (A*B*C)) :
    ps.length ≤ (sift i A B C ds ps).length + ds.length + (Y^2-1)/(A*B*C*P) := by
  induction ds generalizing P with
  | nil =>
    have he : sift i A B C [] ps = ps := List.filter_eq_self.mpr (fun _ _ => rfl)
    rw [he]
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  | cons d ds ih =>
    obtain ⟨hd,hc⟩ := ht d (by simp)
    have hd' := Nat.lt_trans hP hd
    obtain ⟨hmin,htail⟩ := List.pairwise_cons.mp ho
    have hrest := ih hd' htail (fun e he =>
      ⟨hmin e he, (ht e (List.mem_cons_of_mem _ he)).2⟩)
    let f := fun w => decide (d^2 ∣ i.cofactor A B C w)
    have hbad : ((sift i A B C ds ps).filter f).length ≤ (Y^2-1)/(A*B*C*d^2)+1 := by
      apply Nat.le_trans _ (square_count hQ hab hac hbc hs hp hm i hd' hc)
      exact (List.filter_sublist.filter f).length_le
    have he : ((sift i A B C ds ps).filter fun w => !(f w)) =
        sift i A B C (d::ds) ps := by
      simp only [sift, List.filter_filter, List.all_cons, f]
    have hsum := partition_length f (sift i A B C ds ps)
    rw [he] at hsum
    have ht' := telescope ((Y^2-1)/(A*B*C)) hP hd
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul] at ht'
    rw [List.length_cons]
    omega


/-! ## Rounding and the parameter range in §4

Write the three targets as a/n, b/n and c/n. The excess over one is
t/n, so a+b+c = n+t. All powers and inequalities below are integral.
-/

/-- The even degree p selected at base U for target a/n. -/
structure Rounded (X n a U p : Nat) : Prop where
  even : p % 2 = 0
  lower : (U^p)^n ≤ X^(n-a)
  upper : X^(n-a) < (U^p * U^2)^n

private theorem bracket {m z : Nat} (hm : 1 < m) (hz : 0 < z) :
    ∃ k : Nat, m^k ≤ z ∧ z < m^(k+1) := by
  induction z with
  | zero => omega
  | succ z ih =>
    by_cases h : z = 0
    · subst z
      exact ⟨0, Nat.le_refl _, by simpa only [Nat.zero_add, Nat.pow_one] using hm⟩
    obtain ⟨k, hlo, hhi⟩ := ih (by omega)
    by_cases he : z+1 < m^(k+1)
    · exact ⟨k, by omega, he⟩
    exact ⟨k+1, by omega, Nat.lt_of_le_of_lt hhi
      (Nat.pow_lt_pow_right hm (Nat.lt_succ_self _))⟩

private theorem swap_power (x m n : Nat) : (x^m)^n = (x^n)^m := by
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm m n]

/-- Existence of the even rounding, including the target a = n. -/
theorem rounded_exists {X n U : Nat} (hx : 0 < X) (hn : 0 < n)
    (hu : 1 < U) (a : Nat) : ∃ p, Rounded X n a U p := by
  have hm : 1 < (U^2)^n := Nat.one_lt_pow (by omega) (Nat.one_lt_pow (by decide) hu)
  obtain ⟨k,hlo,hhi⟩ := bracket hm (Nat.pow_pos (n := n-a) hx)
  refine ⟨2*k, by omega, ?_, ?_⟩
  · rw [Nat.pow_mul, swap_power (U^2) k n]
    exact hlo
  · rw [Nat.pow_mul, Nat.mul_pow, swap_power (U^2) k n]
    rw [Nat.pow_succ] at hhi
    exact hhi

/-- Rational targets in the unit cube with their excess numerator t. -/
structure Targets (n a b c t : Nat) : Prop where
  denominator : 0 < n
  first : a ≤ n
  second : b ≤ n
  third : c ≤ n
  total : a+b+c = n+t

/-- Product of the three fixed-base powers. -/
def product (L p q r : Nat) := L^p * (L+1)^q * (2*L+1)^r

/-- The choices of even degrees, made independently. -/
structure Rounding (X L n a b c p q r : Nat) : Prop where
  first : Rounded X n a L p
  second : Rounded X n b (L+1) q
  third : Rounded X n c (2*L+1) r

/-- The data required in the positive-coordinate construction can be
    obtained for every positive integer X. -/
theorem rounding_exists {X L n : Nat} (hx : 0 < X) (hl : 1 < L) (hn : 0 < n)
    (a b c : Nat) : ∃ p q r, Rounding X L n a b c p q r := by
  obtain ⟨p,hp⟩ := rounded_exists hx hn hl a
  obtain ⟨q,hq⟩ := rounded_exists hx hn (by omega : 1 < L+1) b
  obtain ⟨r,hr⟩ := rounded_exists hx hn (by omega : 1 < 2*L+1) c
  exact ⟨p,q,r,hp,hq,hr⟩

private theorem sum_exponents {n a b c t : Nat} (s : Targets n a b c t) :
    n-a+(n-b)+(n-c)+t = 2*n := by
  obtain ⟨_,_,_,_,_⟩ := s
  omega

/-- Two finite inequalities for E = X²/Q. They give the exponent t/n
    with a multiplicative loss of at most the square of the base product. -/
theorem volume_bounds {X L n a b c t p q r : Nat}
    (hx : 0 < X) (s : Targets n a b c t) (h : Rounding X L n a b c p q r) :
    (product L p q r)^n * X^t ≤ (X^2)^n ∧
    (X^2)^n < (product L p q r * (L*(L+1)*(2*L+1))^2)^n * X^t := by
  have he : (X^2)^n = X^(n-a)*X^(n-b)*X^(n-c)*X^t := by
    rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, sum_exponents s]
  rw [he]
  constructor
  · unfold product
    rw [Nat.mul_pow, Nat.mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.mul_le_mul h.first.lower h.second.lower) h.third.lower)
  · have hg : product L p q r * (L*(L+1)*(2*L+1))^2 =
        (L^p*L^2) * ((L+1)^q*(L+1)^2) * ((2*L+1)^r*(2*L+1)^2) := by
      unfold product
      rw [Nat.mul_pow, Nat.mul_pow]
      ac_rfl
    rw [hg, Nat.mul_pow _ _ n, Nat.mul_pow (L^p*L^2) _ n]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt
      (Nat.mul_lt_mul_of_lt_of_lt h.first.upper h.second.upper) h.third.upper)
      (Nat.pow_pos hx)

private theorem max_degree {L N T i j : Nat}
    (hi : (L^i)^N ≤ T) (hj : (L^j)^N ≤ T) : (L^max i j)^N ≤ T := by
  rw [Nat.max_def]
  split
  · exact hj
  · exact hi

private theorem single_degree {X L U n a p : Nat}
    (hx : 0 < X) (hn : 0 < n) (ha : 0 < a) (hl : L ≤ U) (h : Rounded X n a U p) :
    (L^p)^(2*n) ≤ X^(2*n-1) := by
  rw [Nat.mul_comm 2 n, Nat.pow_mul]
  have hle := Nat.le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left hl p) n) h.lower
  apply Nat.le_trans (Nat.pow_le_pow_left hle 2)
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right hx (by omega)

/-- The entire degree budget, including the half sum. Positivity of the
    coordinates and of t gives a uniform saving of 1/(2n) in base L. -/
theorem degree_budget {X L n a b c t p q r : Nat}
    (hx : 0 < X) (hl : 0 < L) (s : Targets n a b c t)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : 0 < t)
    (h : Rounding X L n a b c p q r) :
    (L^degree p q r)^(2*n) ≤ X^(2*n-1) := by
  apply max_degree
  · have hprod : L^(p+q+r) ≤ product L p q r := by
      rw [Nat.pow_add, Nat.pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) q))
        (Nat.pow_le_pow_left (by omega) r)
    have hhalf : (L^((p+q+r)/2))^2 ≤ product L p q r := by
      rw [← Nat.pow_mul]
      exact Nat.le_trans (Nat.pow_le_pow_right hl (by omega)) hprod
    have hv := (volume_bounds hx s h).1
    rw [← Nat.pow_mul] at hv
    rw [Nat.pow_mul]
    apply Nat.le_trans (Nat.pow_le_pow_left hhalf n)
    apply Nat.le_of_mul_le_mul_right _ hx
    have hn := s.denominator
    rw [← Nat.pow_succ, show (2*n-1).succ = 2*n by omega]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right hx ht)) hv
  · exact max_degree (single_degree hx s.denominator ha (Nat.le_refl _) h.first)
      (max_degree (single_degree hx s.denominator hb (by omega) h.second)
        (single_degree hx s.denominator hc (by omega) h.third))


private theorem absorb_constant {X L M K : Nat}
    (hx : 0 < X) (hk : 0 < K) (hl : 6^(2*K) ≤ L)
    (hm : (L^M)^K ≤ X^(K-1)) :
    ((2*(2*L+1))^M)^(2*K) ≤ X^(2*K-1) := by
  have hp : 0 < L := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hl
  have hb : (2*(2*L+1))^(2*K) ≤ L^(2*K+1) := by
    apply Nat.le_trans (Nat.pow_le_pow_left (by omega : 2*(2*L+1) ≤ L*6) _)
    rw [Nat.mul_pow, Nat.pow_succ]
    exact Nat.mul_le_mul_left _ hl
  have he : (K-1)*(2*K+1) ≤ (2*K-1)*K := by
    cases K with
    | zero => omega
    | succ k =>
      rw [Nat.add_sub_cancel, show 2*(k+1)-1 = 2*k+1 by omega]
      grind only
  apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hk)).mp
  rw [swap_power _ M (2*K)]
  apply Nat.le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left hb M) K)
  rw [swap_power L (2*K+1) M, swap_power (L^M) (2*K+1) K]
  apply Nat.le_trans (Nat.pow_le_pow_left hm (2*K+1))
  rw [← Nat.pow_mul, ← Nat.pow_mul]
  exact Nat.pow_le_pow_right hx he

/-- Explicit power saving for every nonzero signed solution at the
    rounded moduli. In real notation, H ≥ Q X^(1/(4n)) / (4X).
    No condition on 2t versus the largest coordinate is used here. -/
theorem rounded_separation {X L n a b c t p q r : Nat}
    (hx : 0 < X) (hl : 6^(4*n) ≤ L) (s : Targets n a b c t)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : 0 < t)
    (h : Rounding X L n a b c p q r) {j k : Int} (hn : j ≠ 0 ∨ k ≠ 0)
    (hs : Conditions (L^p) ((L+1)^q) ((2*L+1)^r) j k) :
    (product L p q r)^(4*n) * X ≤ (4 * max j.natAbs k.natAbs * X)^(4*n) := by
  have hn' := s.denominator
  have hp : 0 < L := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hl
  have he : (p+q+r)%2 = 0 := by
    have := h.first.even
    have := h.second.even
    have := h.third.even
    omega
  have hm := degree_budget hx hp s ha hb hc ht h
  have hz := absorb_constant hx (by omega : 0 < 2*n)
    (by rwa [show 2*(2*n) = 4*n by omega] : 6^(2*(2*n)) ≤ L) hm
  rw [show 2*(2*n) = 4*n by omega] at hz
  have hs' := consecutive_separation hp he hn hs
  rw [← Nat.mul_assoc, Nat.mul_comm _ 4] at hs'
  apply Nat.le_trans (Nat.mul_le_mul_right X (Nat.pow_le_pow_left hs' (4*n)))
  rw [Nat.mul_pow, Nat.mul_assoc, Nat.mul_pow (4 * max _ _) X]
  apply Nat.mul_le_mul_left
  apply Nat.le_trans (Nat.mul_le_mul_right _ hz)
  rw [← Nat.pow_succ, show (4*n-1).succ = 4*n by omega]
  exact Nat.le_refl _

/-! ## The square cutoff in (9) -/

/-- A denominator-free form of Q² < X³ q U² for one rounded modulus
    q = U^e. The exponent comparison is weak, so equality a = 2t works. -/
theorem endpoint_budget {X Q n a t U e : Nat} (hx : 0 < X) (hn : 0 < n)
    (ha : a ≤ n) (he : a ≤ 2*t) (hv : Q^n * X^t ≤ (X^2)^n)
    (h : Rounded X n a U e) : Q^2 < X^3 * (U^e * U^2) := by
  apply (Nat.pow_lt_pow_iff_left (Nat.ne_of_gt hn)).mp
  apply Nat.lt_of_mul_lt_mul_right (a := X^(2*t))
  calc
    (Q^2)^n * X^(2*t) = (Q^n * X^t)^2 := by
      rw [Nat.mul_pow, swap_power Q, Nat.mul_comm 2 t, Nat.pow_mul]
    _ ≤ ((X^2)^n)^2 := Nat.pow_le_pow_left hv _
    _ ≤ (X^3)^n * X^(n-a) * X^(2*t) := by
      rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
      exact Nat.pow_le_pow_right hx (by omega)
    _ < (X^3 * (U^e * U^2))^n * X^(2*t) := by
      rw [Nat.mul_pow (X^3)]
      exact Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_left h.upper (Nat.pow_pos (Nat.pow_pos hx))) (Nat.pow_pos hx)

private theorem cutoff_aux {X Q q U d : Nat}
    (h : Q^2 < X^3 * (q * U^2)) (hd : q*d^2 ≤ 2*X) :
    d * Q < 2 * U * X^2 := by
  apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply Nat.lt_of_mul_lt_mul_left (a := q)
  have hx : 0 < X := by
    cases X with
    | zero => simp at h
    | succ => omega
  calc
    q * (d * Q)^2 = q*d^2 * Q^2 := by grind only
    _ < (2*X) * (X^3 * (q * U^2)) :=
      Nat.mul_lt_mul_of_le_of_lt hd h (by omega)
    _ ≤ q * (2 * U * X^2)^2 := by
      have hh : 2 * (2*X * (X^3 * (q * U^2))) = q * (2 * U * X^2)^2 := by grind only
      rw [← hh]
      omega

/-- A square dividing the selected cofactor of a primitive pair in the
    dyadic box must have root d < 2 U E. Applicable also to d composite. -/
theorem square_cutoff {X A B C n a t U e d : Nat}
    (hx : 0 < X) (hn : 0 < n) (ha : a ≤ n) (he : a ≤ 2*t)
    (hv : (A*B*C)^n * X^t ≤ (X^2)^n) (h : Rounded X n a U e)
    {w : Nat × Nat} (hw : Primitive (2*X) w) (hs : Prescribed A B C w)
    (i : Place) (hi : i.entry A B C = U^e)
    (hd : d^2 ∣ i.cofactor A B C w) : d * (A*B*C) < 2 * U * X^2 := by
  have hpos : 0 < i.value w := by
    cases i with
    | left => exact hw.left_pos
    | right => exact hw.right_pos
    | sum => exact Nat.add_pos_left hw.left_pos _
  have hmax : i.value w ≤ 2*X := by
    have := hw.height
    cases i <;> simp only [Place.value] <;> omega
  have hmul : i.entry A B C * i.cofactor A B C w = i.value w :=
    Nat.mul_div_cancel' (form_dvd hs i)
  have hc : 0 < i.cofactor A B C w := by
    by_cases hz : i.cofactor A B C w = 0
    · rw [hz, Nat.mul_zero] at hmul
      omega
    omega
  apply cutoff_aux (endpoint_budget hx hn ha he hv h)
  · rw [← hi]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd hc hd))
    rw [hmul]
    exact hmax


/-! ## From cofactors to radicals

Use the universal property of the largest squarefree divisor. Its
existence is proved here so that no radical function need be supplied.
-/

/-- No square of an integer greater than one divides a positive
    squarefree number. This definition also excludes zero. -/
def Squarefree (N : Nat) : Prop := ∀ d : Nat, d^2 ∣ N → d = 1

/-- R is the largest squarefree divisor of N in the divisibility order. -/
structure IsRadical (N R : Nat) : Prop where
  divides : R ∣ N
  free : Squarefree R
  greatest : ∀ d, Squarefree d → d ∣ N → d ∣ R

private theorem free_divisor {r x : Nat} (hr : Squarefree r) (hx : x ∣ r) :
    Squarefree x := fun d hd => hr d (Nat.dvd_trans hd hx)

private theorem free_pos {r : Nat} (hr : Squarefree r) : 0 < r := by
  cases r with
  | zero =>
    have := hr 2 (Nat.dvd_zero _)
    omega
  | succ => omega

-- Split off the part supported on U without any restriction on e.
private theorem split_free {r U e u : Nat} (hr : Squarefree r) (hd : r ∣ U^e * u) :
    ∃ g s, r = g*s ∧ g ∣ U ∧ s ∣ u := by
  let g := r.gcd U
  let s := r/g
  have hg : g ∣ r := Nat.gcd_dvd_left _ _
  have he : g*s = r := Nat.mul_div_cancel' hg
  have hs : s ∣ r := he ▸ Nat.dvd_mul_left s g
  have hc : s.Coprime U := by
    let k := s.gcd U
    have hk : k ∣ s := Nat.gcd_dvd_left _ _
    have hkg : k ∣ g := Nat.dvd_gcd (Nat.dvd_trans hk hs) (Nat.gcd_dvd_right _ _)
    have hsq : k^2 ∣ r := by
      rw [Nat.pow_two, ← he]
      exact Nat.mul_dvd_mul hkg hk
    exact hr k hsq
  exact ⟨g,s,he.symm,Nat.gcd_dvd_right _ _,
    (hc.pow_right e).dvd_of_dvd_mul_left (Nat.dvd_trans hs hd)⟩

private theorem remove_square {d u R : Nat} (h : IsRadical (d*u) R) :
    IsRadical (d^2*u) R := by
  refine ⟨Nat.dvd_trans h.divides (Nat.mul_dvd_mul (by
    rw [Nat.pow_two]
    exact Nat.dvd_mul_right _ _) (Nat.dvd_refl _)), h.free, ?_⟩
  intro r hr hd
  obtain ⟨g,s,he,hg,hs⟩ := split_free hr hd
  apply h.greatest r hr
  rw [he]
  exact Nat.mul_dvd_mul hg hs

/-- Every positive integer has a radical. The induction shortens a
    repeated power while preserving all squarefree divisors. -/
theorem radical_exists {N : Nat} (hn : 0 < N) : ∃ R, IsRadical N R := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases hf : Squarefree N
    · exact ⟨N, Nat.dvd_refl _, hf, fun _ _ h => h⟩
    simp only [Squarefree, Classical.not_forall] at hf
    obtain ⟨d,⟨u,he⟩,hne⟩ := hf
    subst N
    have hd : 1 < d := by
      have := Nat.pos_of_dvd_of_pos (Nat.dvd_mul_right (d^2) u) hn
      have := Nat.pos_of_dvd_of_pos (Nat.pow_dvd_pow d (by decide : 1 ≤ 2)) this
      rw [Nat.pow_one] at this
      omega
    have hu := Nat.pos_of_dvd_of_pos (Nat.dvd_mul_left u (d^2)) hn
    have hdu := Nat.mul_pos (by omega : 0 < d) hu
    have hlt : d*u < d^2*u := by
      rw [Nat.pow_two, Nat.mul_assoc]
      simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right hd hdu
    obtain ⟨R,hR⟩ := ih _ hlt hdu
    exact ⟨R,remove_square hR⟩

/-- The exact identity rad(q u) = rad(q) u whenever the cofactor
    is squarefree and coprime to the modulus. -/
theorem radical_cofactor {q u R : Nat} (hp : 0 < q) (hq : IsRadical q R)
    (hu : Squarefree u) (hc : q.Coprime u) : IsRadical (q*u) (R*u) := by
  obtain ⟨S,hS⟩ := radical_exists (Nat.mul_pos hp (free_pos hu))
  have h₁ : R*u ∣ S := (hc.coprime_dvd_left hq.divides).mul_dvd_of_dvd_of_dvd
    (hS.greatest R hq.free (Nat.dvd_mul_right_of_dvd hq.divides _))
    (hS.greatest u hu (Nat.dvd_mul_left _ _))
  have h₂ : S ∣ R*u := by
    have hd : S ∣ q^1*u := by simpa only [Nat.pow_one] using hS.divides
    obtain ⟨g,s,he,hg,hs⟩ := split_free hS.free hd
    have hg' := hq.greatest g (free_divisor hS.free (he ▸ Nat.dvd_mul_right g s)) hg
    rw [he]
    exact Nat.mul_dvd_mul hg' hs
  rw [Nat.dvd_antisymm h₁ h₂]
  exact hS


private theorem window_aux {X n a U e B u R : Nat}
    (hx : 0 < X) (hu : 0 < U) (ha : a ≤ n) (h : Rounded X n a U e)
    (lo : X ≤ B*(U^e*u)) (hi : U^e*u ≤ 2*X) (hr : u ≤ R) (hs : R ≤ U*u) :
    X^a ≤ (B*R)^n ∧ R^n ≤ (2*U^3)^n * X^a := by
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (Nat.pow_pos hu) : 0 < (U^e)^n)
    calc
      X^a * (U^e)^n ≤ X^a * X^(n-a) := Nat.mul_le_mul_left _ h.lower
      _ = X^n := by rw [← Nat.pow_add, Nat.add_sub_of_le ha]
      _ ≤ (B*(U^e*u))^n := Nat.pow_le_pow_left lo _
      _ = (B*u)^n * (U^e)^n := by rw [← Nat.mul_pow, Nat.mul_comm (U^e) u, Nat.mul_assoc]
      _ ≤ (B*R)^n * (U^e)^n :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hr) n)
  · apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hx : 0 < X^(n-a))
    calc
      R^n * X^(n-a) ≤ (U*u)^n * (U^e * U^2)^n :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hs n) (Nat.le_of_lt h.upper)
      _ = (U^3 * (U^e*u))^n := by
        rw [← Nat.mul_pow, Nat.pow_succ U 2]
        ac_rfl
      _ ≤ (U^3 * (2*X))^n := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hi) _
      _ = (2*U^3)^n * X^a * X^(n-a) := by
        rw [Nat.mul_assoc ((2*U^3)^n), ← Nat.pow_add, Nat.add_sub_of_le ha,
            ← Nat.mul_pow]
        ac_rfl

/-- Two-sided radical bounds for one term in the scaled rectangle.
    The constants use X/B ≤ N ≤ 2X. Squarefreeness of the quotient
    suffices here even without the coprimality used for the exact formula. -/
theorem radical_window {X n a U e B N : Nat} (hx : 0 < X) (hu : 0 < U)
    (ha : a ≤ n) (h : Rounded X n a U e) (lo : X ≤ B*N) (hi : N ≤ 2*X)
    (hd : U^e ∣ N) (hf : Squarefree (N / U^e)) :
    ∃ R, IsRadical N R ∧ X^a ≤ (B*R)^n ∧ R^n ≤ (2*U^3)^n * X^a := by
  have hn : 0 < N := by
    by_cases hz : N = 0
    · rw [hz, Nat.mul_zero] at lo
      omega
    omega
  obtain ⟨R,hR⟩ := radical_exists hn
  let u := N / U^e
  have he : U^e*u = N := Nat.mul_div_cancel' hd
  have hr : u ≤ R := Nat.le_of_dvd (free_pos hR.free)
    (hR.greatest u hf (he ▸ Nat.dvd_mul_left u (U^e)))
  have hs : R ≤ U*u := by
    apply Nat.le_of_dvd (Nat.mul_pos hu (free_pos hf))
    have hd' : R ∣ U^e*u := by
      rw [he]
      exact hR.divides
    obtain ⟨g,s,he',hg,hs⟩ := split_free hR.free hd'
    rw [he']
    exact Nat.mul_dvd_mul hg hs
  exact ⟨R,hR,window_aux hx hu ha h (by rwa [he]) (by rwa [he]) hr hs⟩


/-! ## Simultaneous finite conclusion -/

/-- Prime indices for the square tests. -/
def Prime (p : Nat) : Prop := 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

private theorem prime_test {N : Nat} (hn : 0 < N)
    (h : ∀ p, Prime p → ¬ p^2 ∣ N) : Squarefree N := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd
    have hp : 0 < d := Nat.pos_of_dvd_of_pos
      (Nat.dvd_trans (by
        rw [Nat.pow_two]
        exact Nat.dvd_mul_right _ _) hd) hn
    by_cases he : d = 1
    · exact he
    exfalso
    apply h d _ hd
    refine ⟨by omega, ?_⟩
    intro k hk
    have hle := Nat.le_of_dvd hp hk
    by_cases he' : k = d
    · exact Or.inr he'
    left
    apply ih k (by omega)
    rw [Nat.pow_two] at hd ⊢
    exact Nat.dvd_trans (Nat.mul_dvd_mul hk hk) hd

private theorem sift_pass {A B C : Nat} {ds : List Nat} {ps : List (Nat × Nat)}
    {w : Nat × Nat} {i : Place} (hw : w ∈ sift i A B C ds ps) :
    ∀ d ∈ ds, ¬ d^2 ∣ i.cofactor A B C w := by
  have h := List.all_eq_true.mp (List.mem_filter.mp hw).2
  intro d hd
  simpa using h d hd

private theorem three_tails {A B C Y : Nat} (hQ : 0 < A*B*C)
    (hab : A.Coprime B) (hac : A.Coprime C) (hbc : B.Coprime C)
    {ps : List (Nat × Nat)} (hs : ps.Nodup) (hp : ∀ w ∈ ps, Primitive Y w)
    (hm : ∀ w ∈ ps, Prescribed A B C w)
    {P : Nat} (hP : 0 < P) {ds : List Nat} (ho : ds.Pairwise (· < ·))
    (ht : ∀ d ∈ ds, P < d ∧ d.Coprime (A*B*C)) :
    ∃ good : List (Nat × Nat), good.Sublist ps ∧
      ps.length ≤ good.length + 3*(ds.length + (Y^2-1)/(A*B*C*P)) ∧
      ∀ w ∈ good, ∀ i : Place, ∀ d ∈ ds, ¬ d^2 ∣ i.cofactor A B C w := by
  let xs := sift .left A B C ds ps
  let ys := sift .right A B C ds xs
  let zs := sift .sum A B C ds ys
  have hx : xs.Sublist ps := List.filter_sublist
  have hy : ys.Sublist xs := List.filter_sublist
  have hz : zs.Sublist ys := List.filter_sublist
  have hxy := hy.trans hx
  refine ⟨zs, hz.trans hxy, ?_, ?_⟩
  · have h₁ := square_tail hQ hab hac hbc hs hp hm .left hP ho ht
    have h₂ := square_tail hQ hab hac hbc (hx.nodup hs)
      (fun w hw => hp w (hx.subset hw)) (fun w hw => hm w (hx.subset hw)) .right hP ho ht
    have h₃ := square_tail hQ hab hac hbc (hxy.nodup hs)
      (fun w hw => hp w (hxy.subset hw)) (fun w hw => hm w (hxy.subset hw)) .sum hP ho ht
    change ps.length ≤ xs.length + _ + _ at h₁
    change xs.length ≤ ys.length + _ + _ at h₂
    change ys.length ≤ zs.length + _ + _ at h₃
    omega
  · intro w hw i
    cases i with
    | left => exact sift_pass (hy.subset (hz.subset hw))
    | right => exact sift_pass (hz.subset hw)
    | sum => exact sift_pass hw

private theorem checked_window {X A B C n a t U e K : Nat}
    (hx : 0 < X) (hu : 0 < U) (hn : 0 < n) (ha : a ≤ n) (he : a ≤ 2*t)
    (hv : (A*B*C)^n * X^t ≤ (X^2)^n) (h : Rounded X n a U e)
    {w : Nat × Nat} (hw : Primitive (2*X) w) (hs : Prescribed A B C w)
    (i : Place) (hi : i.entry A B C = U^e) (hlo : X ≤ K * i.value w)
    (ht : ∀ d, Prime d → d*(A*B*C) < 2*U*X^2 → ¬ d^2 ∣ i.cofactor A B C w) :
    ∃ R, IsRadical (i.value w) R ∧ X^a ≤ (K*R)^n ∧ R^n ≤ (2*U^3)^n * X^a := by
  have hmax : i.value w ≤ 2*X := by
    have := hw.height
    cases i <;> simp only [Place.value] <;> omega
  have hd := form_dvd hs i
  rw [hi] at hd
  apply radical_window hx hu ha h hlo hmax hd
  rw [← hi]
  apply prime_test
  · have hmul : i.entry A B C * (i.value w / i.entry A B C) = i.value w :=
      Nat.mul_div_cancel' (form_dvd hs i)
    by_cases hz : i.value w / i.entry A B C = 0
    · rw [hz, Nat.mul_zero] at hmul
      rw [← hmul, Nat.mul_zero] at hlo
      omega
    exact Nat.pos_of_ne_zero hz
  · intro d hp hsquare
    exact ht d hp (square_cutoff hx hn ha he hv h hw hs i hi hsquare) hsquare

/-- Finite version of the last sieve and the three simultaneous windows
    of Theorem 1. The input list already consists of primitive solutions
    in the box passing the small and exceptional prime tests. The list ds
    covers the remaining primes up to a common explicit cutoff.

    The conclusion is a sublist with a numerical loss bound. The size of
    the input list and the prime count are separate analytic questions. -/
theorem simultaneous_windows {X L n a b c t p q r K P : Nat}
    (hx : 0 < X) (hl : 1 < L) (s : Targets n a b c t)
    (he : max a (max b c) ≤ 2*t) (h : Rounding X L n a b c p q r)
    {ps : List (Nat × Nat)} (hs : ps.Nodup) (hp : ∀ w ∈ ps, Primitive (2*X) w)
    (hm : ∀ w ∈ ps, Prescribed (L^p) ((L+1)^q) ((2*L+1)^r) w)
    (hbox : ∀ w ∈ ps, ∀ i : Place, X ≤ K * i.value w)
    (hP : 0 < P)
    (hlocal : ∀ w ∈ ps, ∀ i : Place, ∀ d, Prime d →
      (d ≤ P ∨ ¬ d.Coprime (product L p q r)) →
      ¬ d^2 ∣ i.cofactor (L^p) ((L+1)^q) ((2*L+1)^r) w)
    {ds : List Nat} (ho : ds.Pairwise (· < ·))
    (ht : ∀ d ∈ ds, P < d ∧ d.Coprime (product L p q r))
    (hcover : ∀ d, Prime d → P < d → d.Coprime (product L p q r) →
      d * product L p q r < 2*(2*L+1)*X^2 → d ∈ ds) :
    ∃ good : List (Nat × Nat), good.Sublist ps ∧
      ps.length ≤ good.length + 3*(ds.length + ((2*X)^2-1)/(product L p q r*P)) ∧
      ∀ w ∈ good, ∀ i : Place, ∃ R, IsRadical (i.value w) R ∧
        X^(i.entry a b c) ≤ (K*R)^n ∧ R^n ≤ (2*(2*L+1)^3)^n * X^(i.entry a b c) := by
  have hQ : 0 < L^p * (L+1)^q * (2*L+1)^r :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
      (Nat.pow_pos (by omega))
  have hab : L.Coprime (L+1) := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_self_add_right, Nat.gcd_one_right]
  have hac : L.Coprime (2*L+1) := by
    rw [show 2*L+1 = L+(L+1) by omega, Nat.coprime_iff_gcd_eq_one, Nat.gcd_self_add_right]
    exact hab
  have hbc : (L+1).Coprime (2*L+1) := by
    rw [show 2*L+1 = L+(L+1) by omega, Nat.coprime_iff_gcd_eq_one, Nat.gcd_add_self_right]
    exact hab.symm
  obtain ⟨good,hsub,hcount,hpass⟩ := three_tails hQ (hab.pow p q) (hac.pow p r)
    (hbc.pow q r) hs hp hm hP ho ht
  refine ⟨good,hsub,hcount,?_⟩
  intro w hw i
  have hw' := hsub.subset hw
  have hv := (volume_bounds hx s h).1
  unfold product at hv
  have one (a' U e : Nat) (hu : 0 < U) (hU : U ≤ 2*L+1)
      (ha : a' ≤ n) (he' : a' ≤ 2*t) (hr : Rounded X n a' U e)
      (hi : i.entry (L^p) ((L+1)^q) ((2*L+1)^r) = U^e) :
      ∃ R, IsRadical (i.value w) R ∧ X^a' ≤ (K*R)^n ∧
        R^n ≤ (2*(2*L+1)^3)^n * X^a' := by
    have tested : ∀ d, Prime d → d * product L p q r < 2*U*X^2 →
        ¬ d^2 ∣ i.cofactor (L^p) ((L+1)^q) ((2*L+1)^r) w := by
      intro d prime hd
      by_cases hsmall : d ≤ P
      · exact hlocal w hw' i d prime (Or.inl hsmall)
      by_cases hc : d.Coprime (product L p q r)
      · have hd' := Nat.lt_of_lt_of_le hd
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hU))
        exact hpass w hw i d (hcover d prime (by omega) hc hd')
      exact hlocal w hw' i d prime (Or.inr hc)
    obtain ⟨R,hR,hr₁,hr₂⟩ := checked_window hx hu s.denominator ha he' hv hr
      (hp w hw') (hm w hw') i hi (hbox w hw' i) tested
    exact ⟨R,hR,hr₁,Nat.le_trans hr₂ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hU 3)) n))⟩
  cases i with
  | left => exact one a L p (by omega) (by omega) s.first (by omega) h.first rfl
  | right => exact one b (L+1) q (by omega) (by omega) s.second (by omega) h.second rfl
  | sum => exact one c (2*L+1) r (by omega) (by omega) s.third (by omega) h.third rfl

end RadicalCounts
