import Init

/-!
# Finite comparisons for the generalized Sun inequality

Companion to SunPoint.md. At a fixed
dyadic phase, indices start at zero. All sums are finite, including the
last atom in Z. Scalars can be specialized to the reals. Arithmetic input
to the comparison and bounds on the initial data are kept explicit.
-/

namespace SunPoint

open Std Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R]

/-! ## The terminal atom -/

/-- Sum over 0 ≤ i < n. -/
def pref (f : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => pref f n + f n

theorem pref_congr {f g : Nat → R} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : pref f n = pref g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pref, pref, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem pref_add (f : Nat → R) (m n : Nat) :
    pref f (m+n) = pref f m + pref (fun i => f (m+i)) n := by
  induction n with
  | zero => simp only [pref, Semiring.add_zero]
  | succ n ih =>
    rw [Nat.add_succ, pref, ih, pref, Semiring.add_assoc]

theorem pref_mul (c : R) (f : Nat → R) (n : Nat) :
    pref (fun i => c * f i) n = c * pref f n := by
  induction n with
  | zero => rw [pref, pref, Semiring.mul_zero]
  | succ n ih => rw [pref, pref, ih, Semiring.left_distrib]

/-- Interior weights λr^i, with the whole remaining weight r^n at n. -/
def Z (r : R) (u : Nat → R) (n : Nat) : R :=
  pref (fun i => (1-r)*r^i*u i) n + r^n*u n

theorem Z_zero (r : R) (u : Nat → R) : Z r u 0 = u 0 := by
  unfold Z
  rw [pref, Semiring.pow_zero]
  grind

theorem Z_step (r : R) (u : Nat → R) (n : Nat) :
    Z r u (n+1) = Z r u n + r^(n+1)*(u (n+1) - u n) := by
  unfold Z
  rw [pref, Semiring.pow_succ]
  grind

/-- The first difference has a left boundary value u 0. -/
def diff (u : Nat → R) : Nat → R
  | 0 => u 0
  | n+1 => u (n+1) - u n

theorem terminal (r : R) (u : Nat → R) (n : Nat) :
    pref (fun i => r^i * diff u i) (n+1) = Z r u n := by
  induction n with
  | zero =>
    rw [pref, pref, diff, Semiring.pow_zero, Z_zero]
    grind
  | succ n ih => rw [pref, ih, diff, Z_step]

/-- At fixed z in [1,2), W i stands for W₂(2^i z). The odd part is
W i + 2 W (i-1), with the value below the first block set to zero. -/
def oddPart (W : Nat → R) : Nat → R
  | 0 => W 0
  | i+1 => W (i+1) + 2 * W i

/-- b = -1/2, rb = -1/a and c = 1/z give the finite normalized
comparison for one shifted term. No restriction r < 1 is needed. -/
theorem odd_terminal (r b c : R) (hb : 2*b = -1) (W : Nat → R) (n : Nat) :
    pref (fun i => c*(r*b)^i*oddPart W i) (n+1) =
      Z r (fun i => c*b^i*W i) n := by
  rw [← terminal]
  apply pref_congr
  intro i _
  cases i with
  | zero =>
    simp only [oddPart, diff, Semiring.pow_zero]
    grind
  | succ i =>
    rw [oddPart, diff, CommSemiring.mul_pow, Semiring.pow_succ b]
    grind

/-- Keep the tail as a normalized finite average, even if n = 0. -/
theorem Z_split (r : R) (u : Nat → R) (J n : Nat) :
    Z r u (J+n) = pref (fun i => (1-r)*r^i*u i) J +
      r^J * Z r (fun i => u (J+i)) n := by
  unfold Z
  rw [pref_add, Semiring.pow_add, Semiring.left_distrib, ← pref_mul]
  have h : pref (fun i => (1-r)*r^(J+i)*u (J+i)) n =
      pref (fun i => r^J*((1-r)*r^i*u (J+i))) n := by
    apply pref_congr
    intro i _
    rw [Semiring.pow_add]
    grind
  rw [h]
  grind

theorem Z_head (r : R) (u : Nat → R) (n : Nat) :
    Z r u (n+1) = (1-r)*u 0 + r * Z r (fun i => u (i+1)) n := by
  rw [Nat.add_comm n 1, Z_split]
  simp only [pref, Semiring.pow_zero, Semiring.pow_one, Nat.add_comm 1]
  grind

theorem Z_const (r c : R) (n : Nat) : Z r (fun _ => c) n = c := by
  induction n with
  | zero => exact Z_zero _ _
  | succ n ih => rw [Z_head, ih]; grind

/-! ## Restoring the odd convolution and the powers of two -/

variable {X : Type}

/-- Sum with multiplicities, e.g. over a list of odd divisors. -/
def total (f : X → R) : List X → R
  | [] => 0
  | x :: xs => f x + total f xs

theorem total_add (f g : X → R) (xs : List X) :
    total (fun x => f x + g x) xs = total f xs + total g xs := by
  induction xs with
  | nil => simp only [total, Semiring.add_zero]
  | cons x xs ih => rw [total, ih, total, total]; grind

theorem total_mul (c : R) (f : X → R) (xs : List X) :
    total (fun x => c * f x) xs = c * total f xs := by
  induction xs with
  | nil => rw [total, total, Semiring.mul_zero]
  | cons x xs ih => rw [total, ih, total, Semiring.left_distrib]

theorem total_congr {f g : X → R} {xs : List X}
    (h : ∀ x ∈ xs, f x = g x) : total f xs = total g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [total, total, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

/-- The local correction at an odd prime. -/
def localG (a : R) : Nat → R
  | 0 => 1
  | k+1 => (2-a)*(-a)^k

/-- Exact coefficient multiplication at every exponent. -/
theorem odd_coefficient (a : R) (k : Nat) :
    pref (fun i => localG a i * (-2)^(k-i)) (k+1) = (-a)^k := by
  induction k with
  | zero => simp only [pref, localG, Semiring.pow_zero]; grind
  | succ k ih =>
    have h : pref (fun i => localG a i * (-2)^(k+1-i)) (k+1) =
        pref (fun i => (-2) * (localG a i * (-2)^(k-i))) (k+1) := by
      apply pref_congr
      intro i hi
      rw [show k+1-i = (k-i)+1 by omega, Semiring.pow_succ]
      grind
    rw [pref, h, pref_mul, ih, Nat.sub_self, Semiring.pow_zero, localG, Semiring.pow_succ]
    grind

/-- On the full sum T the odd restriction has coefficient a instead of 2. -/
def restrictOdd (a : R) (T : Nat → R) : Nat → R
  | 0 => T 0
  | n+1 => T (n+1) + a*T n

theorem recover (a p : R) (hp : a*p = -1) (T : Nat → R) (n : Nat) :
    pref (fun i => p^i * restrictOdd a T i) (n+1) = p^n*T n := by
  induction n with
  | zero => rw [pref, pref, restrictOdd, AddCommMonoid.zero_add]
  | succ n ih =>
    rw [pref, ih, restrictOdd, Semiring.pow_succ]
    grind

/-- An offset beyond the horizon contributes zero. Equality h = n
retains exactly the first term. -/
def delay (h : Nat) (f : Nat → R) (i : Nat) : R :=
  if h ≤ i then f (i-h) else 0

theorem delayed_sum (p c : R) (h n : Nat) (f : Nat → R) :
    pref (fun i => p^i * (c * delay h f i)) (n+1) =
      delay h (fun j => c*p^h * pref (fun i => p^i * f i) (j+1)) n := by
  unfold delay
  by_cases hn : h ≤ n
  · rw [ite_eq_left hn, show n+1 = h+(n-h+1) by omega, pref_add]
    have e : pref (fun i => p^i * (c * (if h ≤ i then f (i-h) else 0))) h = 0 := by
      have z : ∀ m, pref (fun _ => (0:R)) m = 0 := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => rw [pref, ih, Semiring.add_zero]
      refine Eq.trans ?_ (z h)
      apply pref_congr
      intro i hi
      rw [ite_eq_right (by omega)]
      grind
    simp only [e, AddCommMonoid.zero_add, ← pref_mul]
    apply pref_congr
    intro i _
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left, Semiring.pow_add]
    grind
  · rw [ite_eq_right hn]
    induction n with
    | zero => rw [pref, pref, ite_eq_right hn]; grind
    | succ n ih => rw [pref, ih (by omega), ite_eq_right hn]; grind

/-- The normalized finite sum given its odd convolution. Here T i is
W_a(2^i y), W d i is W₂(2^i z_d), h d is the dyadic shift and g d
is the odd correction coefficient. For normalization by x^q multiply
both sides by a^(-t). No limiting profile or infinite sum enters. -/
theorem finite_comparison (a r b : R) (hb : 2*b = -1) (hr : a*r = 2)
    (T : Nat → R) (ds : List X) (g : X → R) (h : X → Nat)
    (W : X → Nat → R) (n : Nat)
    (conv : ∀ i, i ≤ n → restrictOdd a T i =
      total (fun d => g d * delay (h d) (oddPart (W d)) i) ds) :
    (r*b)^n * T n = total (fun d => delay (h d) (fun j =>
      g d * (r*b)^(h d) * Z r (fun i => b^i * W d i) j) n) ds := by
  let p := r*b
  have e : a*p = -1 := by unfold p; grind
  rw [← recover a _ e]
  have sw : ∀ m, pref (fun i => p^i * total
      (fun d => g d * delay (h d) (oddPart (W d)) i) ds) m =
      total (fun d => pref (fun i => p^i *
        (g d * delay (h d) (oddPart (W d)) i)) m) ds := by
    intro m
    induction m with
    | zero =>
      simp only [pref]
      clear conv
      induction ds with
      | nil => rfl
      | cons d ds ih => rw [total, ← ih, Semiring.add_zero]
    | succ m ih =>
      simp only [pref, ih, total_add, total_mul]
  refine Eq.trans (pref_congr (fun i hi => congrArg (p^i * ·) (conv i (by omega)))) ?_
  rw [sw]
  apply total_congr
  intro d _
  rw [delayed_sum]
  unfold delay
  split
  · have hc := odd_terminal r b 1 hb (W d) (n-h d)
    simp only [Semiring.one_mul] at hc
    simp only [p, hc]
  · rfl

/-! ## Geometry of the finite weights -/

theorem Z_sub (r : R) (u v : Nat → R) (n : Nat) :
    Z r u n - Z r v n = Z r (fun i => u i - v i) n := by
  induction n with
  | zero => simp only [Z_zero]
  | succ n ih => rw [Z_step, Z_step r v, Z_step r (fun i => u i - v i)]; grind

theorem Z_mul (r c : R) (u : Nat → R) (n : Nat) :
    c * Z r u n = Z r (fun i => c * u i) n := by
  induction n with
  | zero => simp only [Z_zero]
  | succ n ih => rw [Z_step, Semiring.left_distrib, ih, Z_step r (fun i => c * u i)]; grind

theorem geometric (r : R) (n : Nat) :
    pref (fun i => (1-r)*r^i) n = 1 - r^n := by
  have h := Z_const r 1 n
  unfold Z at h
  simp only [Semiring.mul_one] at h
  grind

section Order

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem power_nonneg {r : R} (hr : 0 ≤ r) (n : Nat) : 0 ≤ r^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact OrderedRing.zero_le_one
  | succ n ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih hr

omit [LawfulOrderLT R] in
theorem pref_le {f g : Nat → R} {n : Nat} (h : ∀ i, i < n → f i ≤ g i) :
    pref f n ≤ pref g n := by
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    rw [pref, pref]
    exact OrderedAdd.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

omit [LawfulOrderLT R] in
theorem pref_nonneg {f : Nat → R} {n : Nat} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ pref f n := by
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    have e := OrderedAdd.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))
    rw [Semiring.add_zero] at e
    exact e

/-- A two-sided estimate, without choosing an absolute value operation. -/
def Within (M x : R) : Prop := -M ≤ x ∧ x ≤ M

theorem Within.widen {M N x : R} (h : Within M x) (e : M ≤ N) : Within N x := by
  unfold Within at *
  grind

theorem Within.add {M N x y : R} (hx : Within M x) (hy : Within N y) :
    Within (M+N) (x+y) := by
  unfold Within at *
  grind

theorem Within.neg {M x : R} (hx : Within M x) : Within M (-x) := by
  unfold Within at *
  grind

theorem Within.scale {M x c : R} (hx : Within M x) (hc : 0 ≤ c) :
    Within (c*M) (c*x) := by
  have h := OrderedRing.mul_le_mul_of_nonneg_left hx.1 hc
  exact ⟨by grind, OrderedRing.mul_le_mul_of_nonneg_left hx.2 hc⟩

theorem pref_bound {f B : Nat → R} {n : Nat}
    (h : ∀ i, i < n → Within (B i) (f i)) : Within (pref B n) (pref f n) := by
  induction n with
  | zero => unfold Within; rw [pref, pref]; grind
  | succ n ih => exact (ih (fun i hi => h i (by omega))).add (h n (by omega))

variable {r : R} {u v : Nat → R}

theorem Z_le (hr : 0 ≤ r) (h₁ : r ≤ 1) {n : Nat}
    (h : ∀ i, i ≤ n → u i ≤ v i) : Z r u n ≤ Z r v n := by
  apply OrderedAdd.add_le_add
  · apply pref_le
    intro i hi
    exact OrderedRing.mul_le_mul_of_nonneg_left (h i (by omega))
      (OrderedRing.mul_nonneg (OrderedAdd.sub_nonneg_iff.mpr h₁) (power_nonneg hr i))
  · exact OrderedRing.mul_le_mul_of_nonneg_left (h n (by omega)) (power_nonneg hr n)

theorem Z_between (hr : 0 ≤ r) (h₁ : r ≤ 1) {n : Nat} {L H : R}
    (h : ∀ i, i ≤ n → L ≤ u i ∧ u i ≤ H) : L ≤ Z r u n ∧ Z r u n ≤ H := by
  constructor
  · exact (Z_const r L n) ▸ Z_le hr h₁ (u := fun _ => L) (v := u)
      (n := n) (fun i hi => (h i hi).1)
  · exact (Z_const r H n) ▸ Z_le hr h₁ (u := u) (v := fun _ => H)
      (n := n) (fun i hi => (h i hi).2)

/-- If the first J entries agree, a uniform tail error costs only r^J
times the cap. The endpoint contributes also when n = 0. -/
theorem Z_error (hr : 0 ≤ r) (h₁ : r ≤ 1) {J n : Nat} {E : R}
    (same : ∀ i, i < J → u i = v i)
    (err : ∀ i, i ≤ n → Within E (u (J+i) - v (J+i))) :
    Within (r^J*E) (Z r u (J+n) - Z r v (J+n)) := by
  have e : pref (fun i => (1-r)*r^i*u i) J = pref (fun i => (1-r)*r^i*v i) J :=
    pref_congr (fun i hi => by rw [same i hi])
  have h : Within E (Z r (fun i => u (J+i)) n - Z r (fun i => v (J+i)) n) := by
    rw [Z_sub]
    exact Z_between hr h₁ err
  rw [Z_split, Z_split, e]
  have h' := h.scale (power_nonneg hr J)
  unfold Within at *
  grind

/-- Form of the unshifted bound (16). v supplies individual majorants
before K. For the sign s, use u i = s * uᵢ(t). Take tail length n = 0
to bound just the last entry at cutoff K by H. -/
theorem Z_cap (hr : 0 ≤ r) (h₁ : r ≤ 1) {K n : Nat} {H : R}
    (early : ∀ i, i < K → u i ≤ v i)
    (late : ∀ i, i ≤ n → u (K+i) ≤ H) :
    Z r u (K+n) ≤ H + pref (fun i => (1-r)*r^i*(v i-H)) K := by
  have h := Z_le hr h₁ (n := n) (u := fun i => u (K+i)) (v := fun _ => H) late
  rw [Z_const] at h
  have t := OrderedRing.mul_le_mul_of_nonneg_left h (power_nonneg hr K)
  have a : pref (fun i => (1-r)*r^i*u i) K ≤ pref (fun i => (1-r)*r^i*v i) K :=
    pref_le fun i hi => OrderedRing.mul_le_mul_of_nonneg_left (early i hi)
      (OrderedRing.mul_nonneg (OrderedAdd.sub_nonneg_iff.mpr h₁) (power_nonneg hr i))
  have e := Z_sub r v (fun _ => H) K
  rw [Z_const] at e
  unfold Z at e
  rw [Z_split]
  grind

end Order

/-! ## The critical recurrence

Use local indices 0, 1, 2 for the three seeds before J. The forcing
v i enters at local index i+3, i.e. global index J+i. -/

def Forced (u v : Nat → R) : Prop :=
  ∀ i, 4*u (i+3) = 3*u (i+1) + u i + 4*v i

def Hom (u : Nat → R) : Prop := ∀ i, 4*u (i+3) = 3*u (i+1) + u i

/-- Chen (6) after applying the signed normalization at the critical point. -/
theorem critical (W : Nat → R) (b c : R) (hb : 2*b = -1) :
    Forced (fun i => c*b^i*W i)
      (fun i => c*b^(i+3)*(W (i+3) - 3*W (i+1) + 2*W i)) := by
  intro i
  simp only [Semiring.pow_succ]
  grind

theorem triple {P : Nat → Prop} (p₀ : P 0) (p₁ : P 1) (p₂ : P 2)
    (step : ∀ i, P i → P (i+1) → P (i+2) → P (i+3)) (n : Nat) : P n := by
  suffices P n ∧ P (n+1) ∧ P (n+2) from this.1
  induction n with
  | zero => exact ⟨p₀, p₁, p₂⟩
  | succ n ih => exact ⟨ih.2.1, ih.2.2, step n ih.1 ih.2.1 ih.2.2⟩

/-- q represents 1/4. -/
def extend (q x y z : R) : Nat → R
  | 0 => x
  | 1 => y
  | 2 => z
  | i+3 => q*(3*extend q x y z (i+1) + extend q x y z i)

theorem extend_hom {q : R} (hq : 4*q = 1) (x y z : R) : Hom (extend q x y z) := by
  intro i
  rw [extend]
  grind

/-- The continuation is linear in the three inputs with coefficients
independent of the phase. -/
theorem coordinates (q x y z : R) (n : Nat) :
    extend q x y z n = extend q 1 0 0 n * x + extend q 0 1 0 n * y +
      extend q 0 0 1 n * z := by
  induction n using triple with
  | p₀ | p₁ | p₂ => simp only [extend]; grind
  | step i a b _ =>
    simp only [extend, a, b]
    grind

theorem coordinates_sum {q : R} (hq : 4*q = 1) (n : Nat) :
    extend q 1 0 0 n + extend q 0 1 0 n + extend q 0 0 1 n = 1 := by
  have h : extend q 1 1 1 n = 1 := by
    induction n using triple with
    | p₀ | p₁ | p₂ => rfl
    | step i a b _ => rw [extend, a, b]; grind
  rw [coordinates] at h
  simpa only [Semiring.mul_one] using h

section Hull

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem hull {u : Nat → R} {L H : R} (hu : Hom u)
    (seed : ∀ i, i < 3 → L ≤ u i ∧ u i ≤ H) (n : Nat) :
    L ≤ u n ∧ u n ≤ H := by
  induction n using triple with
  | p₀ | p₁ | p₂ => exact seed _ (by omega)
  | step i a b _ => have := hu i; grind

/-- The finite counterpart of the convex hull following (15). The existential
tail value is an average, even when more than one continuation value occurs. -/
theorem terminal_hull {r L H : R} (hr : 0 ≤ r) (h₁ : r ≤ 1)
    (u : Nat → R) (m n : Nat) (hu : Hom (fun i => u (m+i)))
    (seed : ∀ i, i < 3 → L ≤ u (m+i) ∧ u (m+i) ≤ H) :
    ∃ w, L ≤ w ∧ w ≤ H ∧
      Z r u (m+3+n) = pref (fun i => (1-r)*r^i*u i) (m+3) + r^(m+3)*w := by
  refine ⟨_, ?_, ?_, Z_split r u (m+3) n⟩
  · apply (Z_between hr h₁ (H := H) ?_).1
    intro i _
    rw [Nat.add_assoc]
    exact hull hu seed (3+i)
  · apply (Z_between hr h₁ (L := L) ?_).2
    intro i _
    rw [Nat.add_assoc]
    exact hull hu seed (3+i)

end Hull

/-! ## Impulse and superposition -/

/-- Unit impulse of Chen, Lemma 2.1, with I 0 = 1, I 1 = 0, I 2 = 3/4. -/
def impulse (q : R) := extend q 1 0 (3*q)

/-- The response to n inputs, newest coefficient I 0. -/
def response (I v : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => I n * v 0 + response I (fun i => v (i+1)) n

theorem response_sum (I v : Nat → R) (n : Nat) :
    response I v n = pref (fun j => I j * v (n-1-j)) n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [response, ih, pref, Nat.add_sub_cancel, Nat.sub_self]
    rw [Semiring.add_comm]
    congr 1
    apply pref_congr
    intro i hi
    rw [show n-1-i+1 = n-i by omega]

/-- The response has zero prehistory. Index n+1 counts the input at n. -/
theorem response_step {q : R} (hq : 4*q = 1) (v : Nat → R) (n : Nat) :
    4*response (impulse q) v (n+3) = 3*response (impulse q) v (n+1) +
      response (impulse q) v n + 4*v (n+2) := by
  induction n generalizing v with
  | zero => simp only [response, impulse, extend]; grind
  | succ n ih =>
    have h : Hom (impulse q) := extend_hom hq _ _ _
    have a := h n
    have b := ih (fun i => v (i+1))
    rw [response, response.eq_2 (v := v), response.eq_2 (v := v)]
    grind

private theorem cancel_four {q x y : R} (hq : 4*q = 1) (h : 4*x = 4*y) :
    x = y := by
  calc
    x = q*(4*x) := by grind
    _ = q*(4*y) := by rw [h]
    _ = y := by grind

/-- Exact discrepancy from the homogeneous continuation, at global
index J+n when the seeds are the three positions before J. -/
theorem superposition {q : R} (hq : 4*q = 1) {u v w : Nat → R}
    (hu : Forced u v) (hw : Hom w) (seed : ∀ i, i < 3 → u i = w i) (n : Nat) :
    u (n+3) - w (n+3) = response (impulse q) v (n+1) := by
  have a := seed 0 (by omega)
  have b := seed 1 (by omega)
  have c := seed 2 (by omega)
  induction n using triple with
  | p₀ =>
    have d := hu 0
    have e := hw 0
    apply cancel_four hq
    simp only [response, impulse, extend]
    grind
  | p₁ =>
    have d := hu 1
    have e := hw 1
    apply cancel_four hq
    simp only [response, impulse, extend]
    grind
  | p₂ =>
    have d := hu 0
    have e := hw 0
    have f := hu 2
    have g := hw 2
    have h : u 3 - w 3 = v 0 := cancel_four hq (by grind)
    apply cancel_four hq
    simp only [response, impulse, extend]
    grind
  | step n x y _ =>
    have d := hu (n+3)
    have e := hw (n+3)
    have f := response_step hq v (n+1)
    apply cancel_four hq
    grind

/-- Repeated root -1/2, with the factor 9 cleared. -/
theorem impulse_formula {q p : R} (hq : 4*q = 1) (hp : 2*p = 1) (n : Nat) :
    9 * impulse q n = 4 + (5+3*(n:R)) * (-p)^n := by
  have h : Hom (impulse q) := extend_hom hq _ _ _
  have eq : q = p*p := cancel_four hq (by grind)
  induction n using triple with
  | p₀ | p₁ | p₂ =>
    simp only [impulse, extend, Semiring.natCast_succ, Semiring.natCast_zero,
      Semiring.pow_succ, Semiring.pow_zero]
    grind
  | step i a b _ =>
    have d := h i
    apply cancel_four hq
    have e : 4*(9*impulse q (i+3)) =
        3*(9*impulse q (i+1)) + 9*impulse q i := by
      rw [← Semiring.mul_assoc, CommSemiring.mul_comm (4:R), Semiring.mul_assoc, d]
      grind
    rw [e, b, a]
    simp only [Semiring.natCast_succ, Semiring.pow_succ]
    grind

/-- Sum of the absolute transient majorant, including the finite remainder. -/
theorem transient_sum {p : R} (hp : 2*p = 1) (n : Nat) :
    pref (fun i => (5+3*(i:R))*p^i) n + (16+6*(n:R))*p^n = 16 := by
  induction n with
  | zero => rw [pref, Semiring.natCast_zero, Semiring.pow_zero]; grind
  | succ n ih => rw [pref, Semiring.natCast_succ, Semiring.pow_succ]; grind

theorem pref_head (f : Nat → R) (n : Nat) :
    pref f (n+1) = f 0 + pref (fun i => f (i+1)) n := by
  rw [Nat.add_comm n 1, pref_add]
  simp only [pref, AddCommMonoid.zero_add, Nat.add_comm 1]

theorem response_add (I v w : Nat → R) (n : Nat) :
    response I (fun i => v i + w i) n = response I v n + response I w n := by
  induction n generalizing v w with
  | zero => simp only [response, Semiring.add_zero]
  | succ n ih =>
    rw [response, ih, response, response]
    grind

section Envelopes

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem impulse_bounds {q : R} (hq : 4*q = 1) (n : Nat) :
    0 ≤ impulse q n ∧ impulse q n ≤ 1 := by
  apply hull (extend_hom hq _ _ _)
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp only [extend] <;> grind

theorem signed_pow {p : R} (hp : 0 ≤ p) (n : Nat) : Within (p^n) ((-p)^n) := by
  induction n with
  | zero => simp only [Semiring.pow_zero, Within]; grind
  | succ n ih =>
    have h := (ih.scale hp).neg
    rw [Semiring.pow_succ, Semiring.pow_succ]
    unfold Within at *
    grind

theorem impulse_transient {q p : R} (hq : 4*q = 1) (hp : 2*p = 1) (n : Nat) :
    Within ((5+3*(n:R))*p^n) (9*impulse q n - 4) := by
  have hn := OrderedRing.natCast_nonneg (R := R) (a := n)
  have t := (signed_pow (p := p) (by grind) n).scale (c := 5+3*(n:R)) (by grind)
  rw [impulse_formula hq hp]
  unfold Within at *
  grind

theorem response_bound {q : R} (hq : 4*q = 1) {v D : Nat → R} {n : Nat}
    (h : ∀ i, i < n → Within (D i) (v i)) :
    Within (response (impulse q) D n) (response (impulse q) v n) := by
  rw [response_sum, response_sum]
  apply pref_bound
  intro i hi
  exact (h _ (by omega)).scale (impulse_bounds hq i).1

/-- Flat forcing estimate on any finite initial segment. The main term
uses the sum, while the transient only uses the largest entry. -/
theorem flat_response {q p : R} (hq : 4*q = 1) (hp : 2*p = 1)
    {v : Nat → R} {B : R} (hB : 0 ≤ B) {n : Nat}
    (h : ∀ i, i < n → 0 ≤ v i ∧ v i ≤ B) :
    9 * response (impulse q) v n ≤ 4 * pref v n + 16*B := by
  let T := fun i : Nat => (5+3*(i:R))*p^i
  have aux : 9 * response (impulse q) v n ≤ 4 * pref v n + pref T n * B := by
    induction n generalizing v with
    | zero => simp only [response, pref]; grind
    | succ n ih =>
      have sub := ih (v := fun i => v (i+1)) (fun i hi => h _ (by omega))
      have h₀ := h 0 (by omega)
      have e : 9*impulse q n - 4 ≤ T n := (impulse_transient hq hp n).2
      have t := OrderedRing.mul_le_mul_of_nonneg_right e h₀.1
      have a := OrderedRing.natCast_nonneg (R := R) (a := n)
      have pos : 0 ≤ T n := OrderedRing.mul_nonneg (by grind) (power_nonneg (by grind) n)
      have s := OrderedRing.mul_le_mul_of_nonneg_left h₀.2 pos
      rw [response, pref_head v, pref.eq_2 T n]
      grind
  have a := OrderedRing.natCast_nonneg (R := R) (a := n)
  have b : 0 ≤ (16+6*(n:R))*p^n :=
    OrderedRing.mul_nonneg (by grind) (power_nonneg (by grind) n)
  have ht : pref T n ≤ 16 := by
    have t := transient_sum hp n
    unfold T
    grind
  exact le_trans aux (OrderedAdd.add_le_add (le_refl _)
    (OrderedRing.mul_le_mul_of_nonneg_right ht hB))

end Envelopes

section Propagation

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Beyond a verified prefix of K forcing terms, the running maximum
increases by at most the sum of the remaining nonnegative inputs. -/
theorem response_tail {q : R} (hq : 4*q = 1) {D : Nat → R} {K : Nat} (hk : 2 ≤ K)
    {C : R} (base : ∀ i, i ≤ K → response (impulse q) D i ≤ C)
    (pos : ∀ i, 0 ≤ D (K+i)) (n : Nat) :
    ∀ i, i ≤ K+n → response (impulse q) D i ≤ C + pref (fun j => D (K+j)) n := by
  induction n with
  | zero =>
    rw [pref, Semiring.add_zero C]
    exact base
  | succ n ih =>
    intro i hi
    have h := pos n
    rw [pref]
    by_cases s : i ≤ K+n
    · have := ih i s
      grind
    · let m := K+n-2
      have e : m+2 = K+n := by unfold m; omega
      have a := ih m (by omega)
      have b := ih (m+1) (by omega)
      have c := response_step hq D m
      rw [e] at c
      rw [show i = m+3 by omega]
      grind

/-- Combine a short table of propagated errors D, a summable tail, and
a second, flat envelope f. A and B bound its partial sums and entries.
K counts inputs, including the forcing at J. -/
theorem critical_error {q p : R} (hq : 4*q = 1) (hp : 2*p = 1)
    {u w v D f : Nat → R} (hu : Forced u v) (hw : Hom w)
    (seed : ∀ i, i < 3 → u i = w i) {K : Nat} (hk : 2 ≤ K)
    {C T A B E : R} (base : ∀ i, i ≤ K → response (impulse q) D i ≤ C)
    (pos : ∀ i, 0 ≤ D (K+i)) (tail : ∀ n, pref (fun j => D (K+j)) n ≤ T)
    (flat : ∀ i, 0 ≤ f i ∧ f i ≤ B) (mass : ∀ n, pref f n ≤ A)
    (budget : 9*(C+T) + 4*A + 16*B ≤ 9*E)
    (env : ∀ i, Within (D i + f i) (v i)) (n : Nat) :
    Within E (u (n+3) - w (n+3)) := by
  rw [superposition hq hu hw seed]
  have h := response_bound hq (D := fun i => D i + f i) (n := n+1)
    (v := v) (fun i _ => env i)
  apply h.widen
  rw [response_add]
  have d := response_tail hq hk base pos (n+1) (n+1) (by omega)
  have t := tail (n+1)
  have b := le_trans (flat 0).1 (flat 0).2
  have g := flat_response hq hp b (v := f) (n := n+1) (fun i _ => flat i)
  have m := mass (n+1)
  grind

/-- The finite continuation comparison includes every stopping point,
including J itself. Error is measured in the normalized sequence. -/
theorem continuation {r E : R} (hr : 0 ≤ r) (h₁ : r ≤ 1)
    {u w : Nat → R} {m : Nat} (same : ∀ i, i < m+3 → u i = w i)
    (err : ∀ i, Within E (u (m+(i+3)) - w (m+(i+3)))) (n : Nat) :
    Within (r^(m+3)*E) (Z r u (m+3+n) - Z r w (m+3+n)) := by
  apply Z_error hr h₁ same
  intro i _
  rw [show m+3+i = m+(i+3) by omega]
  exact err i

end Propagation

/-! ## Alternating intervals and decreasing weights -/

/-- Alternating sum of the first n entries with positive initial sign. -/
def alt (f : Nat → R) (n : Nat) := pref (fun i => (-1)^i * f i) n

theorem alt_head (f : Nat → R) (n : Nat) :
    alt f (n+1) = f 0 - alt (fun i => f (i+1)) n := by
  unfold alt
  rw [pref_head, Semiring.pow_zero]
  have h : pref (fun i => (-1)^(i+1)*f (i+1)) n =
      pref (fun i => (-1)*((-1)^i*f (i+1))) n := by
    apply pref_congr
    intro i _
    rw [Semiring.pow_succ]
    grind
  rw [h, pref_mul]
  grind

theorem alt_last (f : Nat → R) (n : Nat) :
    alt f (n+1) = alt f n + (-1)^n * f n := rfl

theorem alt_add (f g : Nat → R) (n : Nat) :
    alt (fun i => f i + g i) n = alt f n + alt g n := by
  induction n generalizing f g with
  | zero => simp only [alt, pref, Semiring.add_zero]
  | succ n ih => rw [alt_head, ih, alt_head, alt_head g]; grind

theorem alt_mul (c : R) (f : Nat → R) (n : Nat) :
    alt (fun i => c*f i) n = c*alt f n := by
  induction n generalizing f with
  | zero => simp only [alt, pref, Semiring.mul_zero]
  | succ n ih => rw [alt_head, ih, alt_head f]; grind

theorem alt_split (f : Nat → R) (m n : Nat) :
    alt f (m+n) = alt f m + (-1)^m * alt (fun i => f (m+i)) n := by
  unfold alt
  rw [pref_add, ← pref_mul]
  congr 1
  apply pref_congr
  intro i _
  rw [Semiring.pow_add, Semiring.mul_assoc]

/-- Reverse an entire interval. No sign convention is needed for
a negative index, as every argument actually read lies in [a,a+n]. -/
theorem alt_reverse (u : Nat → R) (a n : Nat) :
    alt (fun i => u (a+n-i)) (n+1) =
      (-1)^n * alt (fun i => u (a+i)) (n+1) := by
  induction n with
  | zero =>
    simp only [alt, pref, Semiring.pow_zero, Semiring.one_mul, Nat.sub_zero]
  | succ n ih =>
    have sign : (-1:R)^n * (-1)^n = 1 := by
      clear ih
      induction n with
      | zero => rw [Semiring.pow_zero, Semiring.one_mul]
      | succ n h => rw [Semiring.pow_succ]; grind
    rw [alt_head, alt_last (fun i => u (a+i)), Semiring.pow_succ]
    simp only [Nat.add_succ, Nat.succ_sub_succ_eq_sub, Nat.sub_zero, ih]
    grind

section Cancellation

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem Within.sign {M x : R} (hx : Within M x) (n : Nat) :
    Within M ((-1)^n * x) := by
  induction n with
  | zero => rwa [Semiring.pow_zero, Semiring.one_mul]
  | succ n ih =>
    rw [Semiring.pow_succ]
    unfold Within at *
    grind

/-- Finite partial summation. Only the weights through n are needed.
The last boundary term is retained. -/
theorem dirichlet {f w : Nat → R} {M : R} {n : Nat}
    (h : ∀ m, m ≤ n → Within M (pref f (m+1)))
    (pos : 0 ≤ w n) (dec : ∀ i, i < n → w (i+1) ≤ w i) :
    Within (w 0 * M) (pref (fun i => w i * f i) (n+1)) := by
  let S := fun j => pref (fun i => w i * f i) (j+1) - w j * pref f (j+1)
  have aux : ∀ j, j ≤ n → Within ((w 0 - w j)*M) (S j) := by
    intro j
    induction j with
    | zero => intro; simp only [S, pref, Within]; grind
    | succ j ih =>
      intro hj
      have x := ih (by omega)
      have y := (h j (by omega)).scale (OrderedAdd.sub_nonneg_iff.mpr (dec j (by omega)))
      have z := x.add y
      unfold S at z ⊢
      rw [pref, pref.eq_2 f (j+1)]
      unfold Within at z ⊢
      grind
  have z := (aux n (by omega)).add ((h n (by omega)).scale pos)
  unfold S at z
  unfold Within at z ⊢
  grind

/-- B i is a budget for the variation from i onwards and the final
absolute value. It bounds every alternating prefix starting at i. -/
theorem alternating_budget {f B : Nat → R} {n : Nat}
    (last : Within (B n) (f n))
    (step : ∀ i, i < n → Within (B i - B (i+1)) (f i - f (i+1))) :
    ∀ m, m ≤ n →
      Within (B 0) (alt f (m+1)) ∧ Within (B 0) (f 0 - alt f (m+1)) := by
  induction n generalizing f B with
  | zero =>
    intro m hm
    have : m = 0 := by omega
    subst m
    simp only [alt, pref, Semiring.pow_zero, Semiring.one_mul, Within] at *
    grind
  | succ n ih =>
    have h := step 0 (by omega)
    have t := ih (f := fun i => f (i+1)) (B := fun i => B (i+1))
      last (fun i hi => step (i+1) (by omega))
    intro m hm
    cases m with
    | zero =>
      have x := (t 0 (by omega)).1
      simp only [alt, pref, Semiring.pow_zero, Semiring.one_mul, Within] at x h ⊢
      grind
    | succ m =>
      obtain ⟨x,y⟩ := t m (by omega)
      rw [alt_head]
      unfold Within at x y h ⊢
      grind

end Cancellation

/-! ## Pairing the finite signed dyadic sum

At fixed v and fixed shift indicator, k = K+i runs up to K+N.
The stopping index of Z then runs from N down to zero. -/

/-- All nonempty alternating intervals ending by N. -/
def Intervals [LE R] (u : Nat → R) (N : Nat) (M : R) : Prop :=
  ∀ a m, a+m ≤ N → Within M (alt (fun i => u (a+i)) (m+1))

/-- Remove the terminal atom from each signed-integral coefficient
before applying the alternating estimate. -/
def interior (r : R) (u : Nat → R) (N i : Nat) : R :=
  r^i * Z r u (N-i) - r^N * u (N-i)

theorem interior_step (r : R) (u : Nat → R) {N i : Nat} (hi : i < N) :
    interior r u N i - interior r u N (i+1) =
      (r^i-r^(i+1)) * Z r u (N-(i+1)) := by
  let m := N-(i+1)
  have a : N-i = m+1 := by unfold m; omega
  have b : r^N = r^i*r^(m+1) := by rw [← Semiring.pow_add, show i+(m+1) = N by omega]
  unfold interior
  rw [a, Z_step, b]
  unfold m
  grind

section Pairing

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Partial alternating sums before multiplication by the decreasing
logarithmic factor. The head and terminal estimates share unit mass. -/
theorem pairing_prefix {r U M : R} (hr : 0 ≤ r) (h₁ : r ≤ 1)
    {u : Nat → R} {N : Nat} (cap : ∀ i, i ≤ N → Within U (u i))
    (ints : Intervals u N M) {m : Nat} (hm : m ≤ N) :
    Within ((1-r^N)*U + r^N*M)
      (alt (fun i => r^i * Z r u (N-i)) (m+1)) := by
  let B := fun i : Nat => (r^i - r^N)*U
  have last : Within (B N) (interior r u N N) := by
    simp only [B, interior, Nat.sub_self, Z_zero, Within]
    grind
  have step : ∀ i, i < N → Within (B i - B (i+1))
      (interior r u N i - interior r u N (i+1)) := by
    intro i hi
    have p := OrderedRing.mul_le_mul_of_nonneg_left h₁ (power_nonneg hr i)
    have pos : 0 ≤ r^i - r^(i+1) := by rw [Semiring.pow_succ]; grind
    have h : Within U (Z r u (N-(i+1))) :=
      Z_between hr h₁ fun j hj => cap j (by omega)
    have t := h.scale pos
    rw [interior_step r u hi]
    unfold B
    unfold Within at t ⊢
    grind
  have x := (alternating_budget last step m hm).1
  have y : Within M (alt (fun i => u (N-i)) (m+1)) := by
    have e : N-m+m = N := by omega
    have t := alt_reverse u (N-m) m
    rw [e] at t
    rw [t]
    exact (ints _ _ (by omega)).sign m
  have z := x.add (y.scale (power_nonneg hr N))
  rw [← alt_mul, ← alt_add] at z
  have eq : (fun i => interior r u N i + r^N*u (N-i)) =
      (fun i => r^i * Z r u (N-i)) := by
    funext i
    unfold interior
    grind
  simpa only [B, eq, Semiring.pow_zero] using z

/-- Finite signed sum against arbitrary nonnegative decreasing weights.
For the application take w i = 1/(K+i+v), K = 29. The constant sign
shift is d. A further common factor of magnitude ≤ 1, independent of i,
can be omitted when proving the absolute bound. -/
theorem finite_pairing {r U M : R} (hr : 0 ≤ r) (h₁ : r ≤ 1)
    {u w : Nat → R} {N : Nat} (cap : ∀ i, i ≤ N → Within U (u i))
    (ints : Intervals u N M) (pos : 0 ≤ w N)
    (dec : ∀ i, i < N → w (i+1) ≤ w i) (K d : Nat) :
    Within (r^K * (w 0 * ((1-r^N)*U + r^N*M)))
      (pref (fun i => (-1)^(K+i+d) * r^(K+i) * w i * Z r u (N-i)) (N+1)) := by
  let f := fun i : Nat => (-1)^i * (r^i * Z r u (N-i))
  have t := dirichlet (f := f) (fun _ hm => pairing_prefix hr h₁ cap ints hm) pos dec
  have x := (t.scale (power_nonneg hr K)).sign (K+d)
  rw [← pref_mul, ← pref_mul] at x
  have e : pref (fun i => (-1)^(K+i+d) * r^(K+i) * w i * Z r u (N-i)) (N+1) =
      pref (fun i => (-1)^(K+d)*(r^K * (w i * f i))) (N+1) := by
    apply pref_congr
    intro i _
    unfold f
    rw [show K+i+d = K+d+i by omega, Semiring.pow_add, Semiring.pow_add r]
    grind
  rw [e]
  exact x

end Pairing

/-! ## Alternation after homogeneous continuation

For dᵢ = u(i+1) - u(i), the combination eᵢ = dᵢ + 2dᵢ₊₁
obeys 2eᵢ₊₁ = -eᵢ. Use both coordinates to pay for the variation. -/

def slope (u : Nat → R) (i : Nat) := u (i+1) - u i

def bend (u : Nat → R) (i : Nat) := slope u i + 2*slope u (i+1)

theorem bend_step {u : Nat → R} (hu : Hom u) (i : Nat) :
    2*bend u (i+1) = -bend u i := by
  have := hu i
  unfold bend slope
  grind

/-- If D bounds both seed differences, this is a majorant for |dᵢ|. -/
def delta (p D : R) (i : Nat) := (D + (i:R)*(3*D))*p^i

/-- Remaining variation, before taking out the difference at i. -/
def cost (p D : R) (i : Nat) := 2*delta p D i + 6*D*p^i

theorem cost_step {p : R} (hp : 2*p = 1) (D : R) (i : Nat) :
    cost p D i - cost p D (i+1) = delta p D i := by
  unfold cost delta
  rw [Semiring.pow_succ, Semiring.natCast_succ]
  grind

section Differences

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {p D U : R} {u : Nat → R}

theorem difference_decay (hp : 2*p = 1) (hu : Hom u)
    (d₀ : Within D (slope u 0)) (d₁ : Within D (slope u 1)) (i : Nat) :
    Within (delta p D i) (slope u i) ∧ Within (3*D*p^i) (bend u i) := by
  induction i with
  | zero =>
    simp only [Within, delta, Semiring.pow_zero, Semiring.natCast_zero, bend] at *
    grind
  | succ i ih =>
    have a := bend_step hu i
    have b : 2 * slope u (i+1) = bend u i - slope u i := by unfold bend; grind
    have x : 2 * delta p D (i+1) = delta p D i + 3*D*p^i := by
      unfold delta
      rw [Semiring.natCast_succ, Semiring.pow_succ]
      grind
    have y : 2 * (3*D*p^(i+1)) = 3*D*p^i := by rw [Semiring.pow_succ]; grind
    unfold Within at ih ⊢
    grind

theorem cost_decreases (hp : 2*p = 1) (hD : 0 ≤ D) {a b : Nat} (h : a ≤ b) :
    cost p D b ≤ cost p D a := by
  induction h with
  | refl => exact le_refl _
  | @step i _ ih =>
    have e := cost_step hp D i
    have h₀ : 0 ≤ (i:R)*(3*D) :=
      OrderedRing.mul_nonneg OrderedRing.natCast_nonneg (by grind)
    have d : 0 ≤ delta p D i :=
      OrderedRing.mul_nonneg (by grind) (power_nonneg (by grind) i)
    grind

theorem homogeneous_alt (hp : 2*p = 1) (hu : Hom u)
    (seed : ∀ i, i < 3 → Within U (u i))
    (d₀ : Within D (slope u 0)) (d₁ : Within D (slope u 1)) (a m : Nat) :
    Within (U + cost p D a) (alt (fun i => u (a+i)) (m+1)) := by
  let B := fun i => U + cost p D (a+i)
  have last : Within (B m) (u (a+m)) := by
    have d := difference_decay hp hu d₀ d₁ (a+m)
    have h : Within U (u (a+m)) := hull hu seed _
    apply h.widen
    unfold B cost
    unfold Within at d
    grind
  have step : ∀ i, i < m → Within (B i - B (i+1)) (u (a+i) - u (a+(i+1))) := by
    intro i _
    have d := (difference_decay hp hu d₀ d₁ (a+i)).1.neg
    have e := cost_step hp D (a+i)
    unfold B
    unfold Within slope at d
    unfold Within
    grind
  exact (alternating_budget (f := fun i => u (a+i)) last step m (by omega)).1

/-- Joining the finite table to the continued sequence. Starting at
J = j+3 saves the first three variation costs, leaving 13D/4. -/
theorem continued_intervals {j : Nat} {M A : R}
    (hp : 2*p = 1) (early : Intervals u (j+2) A)
    (hu : Hom (fun i => u (j+i))) (seed : ∀ i, i < 3 → Within U (u (j+i)))
    (d₀ : Within D (u (j+1)-u j)) (d₁ : Within D (u (j+2)-u (j+1)))
    (budget : 4*(A+U) + 13*D ≤ 4*M) (N : Nat) : Intervals u N M := by
  have hA := early 0 0 (by omega)
  have hU := seed 0 (by omega)
  have hD : 0 ≤ D := by unfold Within at d₀; grind
  have e : 4*cost p D 3 = 13*D := by
    simp only [cost, delta, Semiring.pow_succ, Semiring.pow_zero,
      Semiring.natCast_succ, Semiring.natCast_zero]
    grind
  have t : ∀ a m, j+3 ≤ a →
      Within (U + cost p D 3) (alt (fun i => u (a+i)) (m+1)) := by
    intro a m ha
    have b := homogeneous_alt hp hu seed d₀ d₁ (a-j) m
    have c := cost_decreases hp hD (a := 3) (b := a-j) (by omega)
    simp only [← Nat.add_assoc, Nat.add_sub_cancel' (show j ≤ a by omega)] at b
    exact b.widen (OrderedAdd.add_le_add (le_refl _) c)
  intro a m _
  by_cases small : a+m ≤ j+2
  · apply (early a m small).widen
    unfold Within at hU
    grind
  by_cases late : j+3 ≤ a
  · apply (t a m late).widen
    unfold Within at hA
    grind
  let l := j+2-a
  let k := a+m-(j+3)
  have al : a+l = j+2 := by unfold l; omega
  have split : m+1 = (l+1)+(k+1) := by unfold k; omega
  have b := early a l (by omega)
  have c := t (a+(l+1)) k (by omega)
  rw [split, alt_split]
  simp only [← Nat.add_assoc]
  apply (b.add (c.sign (l+1))).widen
  grind

end Differences

/-! ## The finite boundary term in the generating function -/

/-- Finite version of the factor (1+r/2)^2, multiplied by four.
For zero seeds, the deviation from the infinite-series algebra depends
only on the last two first differences. -/
theorem finite_resolvent {y v : Nat → R} (hy : Forced y v)
    (zero : ∀ i, i < 3 → y i = 0) (r : R) (n : Nat) :
    (4+4*r+r^2) * Z r (fun i => y (i+3)) n =
      4*pref (fun i => r^i*v i) (n+1) +
      r^(n+1) * ((4+r)*(y (n+3)-y (n+2)) + (y (n+2)-y (n+1))) := by
  induction n with
  | zero =>
    have a := hy 0
    have b := zero 0 (by omega)
    have c := zero 1 (by omega)
    have d := zero 2 (by omega)
    rw [Z_zero, pref, pref, Semiring.pow_zero, Semiring.pow_one]
    grind
  | succ n ih =>
    have a := congrArg (fun x => r^(n+1)*x) (hy (n+1))
    rw [Z_step, pref, Semiring.pow_succ r (n+1)]
    grind

/-- A continuation on the original index set with cutoff J = m+3. -/
def splice (q : R) (m : Nat) (u : Nat → R) (i : Nat) : R :=
  if i < m then u i else extend q (u m) (u (m+1)) (u (m+2)) (i-m)

theorem splice_tail (q : R) (m : Nat) (u : Nat → R) (i : Nat) :
    splice q m u (m+i) = extend q (u m) (u (m+1)) (u (m+2)) i := by
  rw [splice, ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem splice_same (q : R) (m : Nat) (u : Nat → R) {i : Nat} (hi : i < m+3) :
    splice q m u i = u i := by
  by_cases h : i < m
  · rw [splice, ite_eq_left h]
  have e : i = m+0 ∨ i = m+1 ∨ i = m+2 := by omega
  rcases e with a | a | a <;> rw [a, splice_tail] <;> rfl

theorem splice_hom {q : R} (hq : 4*q = 1) (m : Nat) (u : Nat → R) :
    Hom (fun i => splice q m u (m+i)) := by
  intro i
  simp only [splice_tail]
  exact extend_hom hq _ _ _ i

theorem Z_add (r : R) (u v : Nat → R) (n : Nat) :
    Z r (fun i => u i + v i) n = Z r u n + Z r v n := by
  induction n generalizing u v with
  | zero => simp only [Z_zero]
  | succ n ih => rw [Z_head, ih, Z_head r u, Z_head r v]; grind

/-- The same three weights work for every choice of the initial values. -/
def weight (r q : R) (n : Nat) (x y z : R) :=
  Z r (fun i => extend q x y z (3+i)) n

theorem weight_linear (r q : R) (n : Nat) (x y z : R) :
    weight r q n x y z = x * weight r q n 1 0 0 +
      y * weight r q n 0 1 0 + z * weight r q n 0 0 1 := by
  unfold weight
  rw [Z_mul, Z_mul, Z_mul, ← Z_add, ← Z_add]
  congr 1
  funext i
  rw [coordinates q x y z]
  grind

theorem weight_sum {q : R} (hq : 4*q = 1) (r : R) (n : Nat) :
    weight r q n 1 0 0 + weight r q n 0 1 0 + weight r q n 0 0 1 = 1 := by
  unfold weight
  rw [← Z_add, ← Z_add]
  simp only [coordinates_sum hq, Z_const]

section Continuation

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem weight_nonneg {q r : R} (hq : 4*q = 1) (hr : 0 ≤ r) (h₁ : r ≤ 1) (n : Nat) :
    0 ≤ weight r q n 1 0 0 ∧ 0 ≤ weight r q n 0 1 0 ∧ 0 ≤ weight r q n 0 0 1 := by
  have aux : ∀ x y z : R, (0 ≤ x ∧ x ≤ 1) → (0 ≤ y ∧ y ≤ 1) → (0 ≤ z ∧ z ≤ 1) →
      0 ≤ weight r q n x y z := by
    intro x y z a b c
    have e : ∀ i, i < 3 → 0 ≤ extend q x y z i ∧ extend q x y z i ≤ 1 := by
      intro i hi
      have f : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases f with rfl | rfl | rfl <;> simp only [extend] <;> assumption
    exact (Z_between hr h₁ (u := fun i => extend q x y z (3+i)) (n := n)
      (fun i _ => hull (extend_hom hq x y z) e (3+i))).1
  exact ⟨aux _ _ _ (by grind) (by grind) (by grind),
    aux _ _ _ (by grind) (by grind) (by grind),
    aux _ _ _ (by grind) (by grind) (by grind)⟩

/-- A full replacement rule at finite horizon. The error hypothesis
on the right is the propagated envelope at each stopping point, with
no hypothesis about the true continuation error. -/
theorem replace_tail {q r E : R} (hq : 4*q = 1) (hr : 0 ≤ r) (h₁ : r ≤ 1)
    {u v D : Nat → R} {m n : Nat} (hu : Forced (fun i => u (m+i)) v)
    (env : ∀ i, i ≤ n → Within (D i) (v i))
    (bound : ∀ i, i ≤ n → response (impulse q) D (i+1) ≤ E) :
    Within (r^(m+3)*E)
      (Z r u (m+3+n) - (pref (fun i => (1-r)*r^i*u i) (m+3) +
        r^(m+3) * weight r q n (u m) (u (m+1)) (u (m+2)))) := by
  let w := splice q m u
  have seed : ∀ i, i < 3 → u (m+i) = w (m+i) :=
    fun _ hi => (splice_same q m u (by omega)).symm
  have e : Z r w (m+3+n) = pref (fun i => (1-r)*r^i*u i) (m+3) +
        r^(m+3) * weight r q n (u m) (u (m+1)) (u (m+2)) := by
    rw [Z_split]
    have eq : pref (fun i => (1-r)*r^i*w i) (m+3) = pref (fun i => (1-r)*r^i*u i) (m+3) :=
      pref_congr (fun i hi => by unfold w; rw [splice_same q m u hi])
    rw [eq]
    simp only [w, Nat.add_assoc, splice_tail, weight]
  rw [← e]
  apply Z_error hr h₁ (fun i hi => (splice_same q m u hi).symm)
  intro i hi
  rw [show m+3+i = m+(i+3) by omega]
  have t := superposition hq hu (splice_hom hq m u) seed i
  rw [t]
  exact (response_bound hq (D := D) (v := v) (n := i+1)
    (fun j hj => env j (by omega))).widen (bound i hi)

end Continuation

/-! ## Variation on an arbitrary finite sample

A sample has n edges and n+1 values. A witness gives an upper bound on
each absolute difference. This formulation works with interval bounds,
without requiring exact values or continuity at jumps. -/

theorem pref_plus (f g : Nat → R) (n : Nat) :
    pref (fun i => f i + g i) n = pref f n + pref g n := by
  induction n with
  | zero => simp only [pref, Semiring.add_zero]
  | succ n ih => rw [pref, ih, pref, pref]; grind

theorem telescope (f : Nat → R) (n : Nat) :
    pref (fun i => f i - f (i+1)) n = f 0 - f n := by
  induction n with
  | zero => rw [pref]; grind
  | succ n ih => rw [pref, ih]; grind

section Variation

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def Variation (f : Nat → R) (n : Nat) (V : R) : Prop :=
  ∃ e : Nat → R, (∀ i, i < n → Within (e i) (slope f i)) ∧ pref e n ≤ V

def Sample (f : Nat → R) (n : Nat) (U V : R) : Prop :=
  (∀ i, i ≤ n → Within U (f i)) ∧ Variation f n V

variable {f g : Nat → R} {U V : R} {n : Nat}

theorem Sample.mix {a b : R} (hf : Sample f n U V) (hg : Sample g n U V)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a+b = 1) :
    Sample (fun i => a*f i + b*g i) n U V := by
  obtain ⟨x,d,hd,td⟩ := hf
  obtain ⟨y,e,he,te⟩ := hg
  constructor
  · intro i hi
    have t := ((x i hi).scale ha).add ((y i hi).scale hb)
    have h : a*U + b*U = U := by grind
    rw [h] at t
    exact t
  · refine ⟨fun i => a*d i + b*e i, ?_, ?_⟩
    · intro i hi
      have t := ((hd i hi).scale ha).add ((he i hi).scale hb)
      unfold slope Within at t ⊢
      grind
    · have h := OrderedAdd.add_le_add (OrderedRing.mul_le_mul_of_nonneg_left td ha)
        (OrderedRing.mul_le_mul_of_nonneg_left te hb)
      rw [pref_plus, pref_mul, pref_mul]
      rwa [show a*V + b*V = V by grind] at h

theorem sample_hom {q : R} (hq : 4*q = 1) (F : Nat → Nat → R)
    (hom : ∀ i, Hom (fun j => F j i))
    (seed : ∀ j, j < 3 → Sample (F j) n U V) (j : Nat) : Sample (F j) n U V := by
  induction j using triple with
  | p₀ | p₁ | p₂ => exact seed _ (by omega)
  | step j x y _ =>
    have h := y.mix x (a := 3*q) (b := q) (by grind) (by grind) (by grind)
    have e : F (j+3) = fun i => 3*q*F (j+1) i + q*F j i := by
      funext i
      have t := hom i j
      apply cancel_four hq
      grind
    rwa [e]

theorem sample_Z {r : R} (hr : 0 ≤ r) (h₁ : r ≤ 1)
    (F : Nat → Nat → R) (N : Nat) (h : ∀ j, j ≤ N → Sample (F j) n U V) :
    Sample (fun i => Z r (fun j => F j i) N) n U V := by
  induction N generalizing F with
  | zero => simp only [Z_zero]; exact h 0 (by omega)
  | succ N ih =>
    have t := ih (fun j => F (j+1)) (fun j hj => h _ (by omega))
    simp only [Z_head]
    exact (h 0 (by omega)).mix t (by grind) hr (by grind)

/-- On a piece with common stopping index N, the input functions can
already include a phase factor. The recurrence acts pointwise. -/
theorem piece {r q : R} (hq : 4*q = 1) (hr : 0 ≤ r) (h₁ : r ≤ 1)
    (F : Nat → Nat → R) (m N : Nat)
    (hom : ∀ i, Hom (fun j => F (m+j) i))
    (early : ∀ j, j < m+3 → Sample (F j) n U V) :
    Sample (fun i => Z r (fun j => F j i) N) n U V := by
  apply sample_Z hr h₁
  intro j _
  by_cases hj : j < m+3
  · exact early j hj
  · have t := sample_hom hq (fun k => F (m+k)) hom (fun k hk => early _ (by omega)) (j-m)
    rwa [Nat.add_sub_cancel' (by omega : m ≤ j)] at t

/-- One junction between two sampled pieces. The crossing edge costs
2U regardless of the one-sided convention. -/
theorem sample_join {m : Nat} (left : Sample f m U V)
    (right : Sample (fun i => f (m+1+i)) n U V) :
    Sample f (m+1+n) U (2*V+2*U) := by
  obtain ⟨x,d,hd,td⟩ := left
  obtain ⟨y,e,he,te⟩ := right
  constructor
  · intro i hi
    by_cases a : i ≤ m
    · exact x i a
    · have b := y (i-(m+1)) (by omega)
      simpa only [Nat.add_sub_cancel' (by omega : m+1 ≤ i)] using b
  · let c := fun i => if i < m then d i else if i = m then 2*U else e (i-(m+1))
    refine ⟨c, ?_, ?_⟩
    · intro i hi
      unfold c
      split
      · exact hd i (by omega)
      · split
        · subst i
          have a := x m (by omega)
          have b := y 0 (by omega)
          unfold slope
          unfold Within at *
          grind
        · have t := he (i-(m+1)) (by omega)
          unfold slope at t
          simpa only [← Nat.add_assoc, Nat.add_sub_cancel' (by omega : m+1 ≤ i), slope] using t
    · have a : pref c m = pref d m :=
        pref_congr fun i hi => by simp only [c, ite_eq_left hi]
      have b : pref (fun i => c (m+1+i)) n = pref e n := by
        apply pref_congr
        intro i _
        unfold c
        rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
      rw [pref_add, b, pref, a, show c m = 2*U by simp [c]]
      grind

/-- Variation of the weighted test plus twice its supremum bound.
A joined sample pays W*(2V+5U), with W the first weight. -/
theorem sample_weighted {w : Nat → R} (h : Sample f n U V)
    (hU : 0 ≤ U) (pos : ∀ i, i ≤ n → 0 ≤ w i)
    (dec : ∀ i, i < n → w (i+1) ≤ w i) :
    Sample (fun i => w i * f i) n (w 0 * U) (w 0 * (V + U)) := by
  obtain ⟨x,e,he,te⟩ := h
  have hw : ∀ i, i ≤ n → w i ≤ w 0 := by
    intro i hi
    induction i with
    | zero => exact le_refl _
    | succ i ih => exact le_trans (dec i (by omega)) (ih (by omega))
  constructor
  · intro i hi
    exact ((x i hi).scale (pos i hi)).widen
      (OrderedRing.mul_le_mul_of_nonneg_right (hw i hi) hU)
  · refine ⟨fun i => w 0 * e i + U * (w i - w (i+1)), ?_, ?_⟩
    · intro i hi
      have a := he i hi
      have b : 0 ≤ e i := by unfold Within at a; grind
      have t := ((a.scale (pos i (by omega))).widen
        (OrderedRing.mul_le_mul_of_nonneg_right (hw i (by omega)) b)).add
        (((x (i+1) hi).neg).scale (OrderedAdd.sub_nonneg_iff.mpr (dec i hi)))
      unfold slope Within at t ⊢
      grind
    · rw [pref_plus, pref_mul, pref_mul, telescope]
      have a := OrderedRing.mul_nonneg hU (pos n (by omega))
      have b := OrderedRing.mul_le_mul_of_nonneg_left te (pos 0 (by omega))
      grind

end Variation

/-! ## Discrete discrepancy comparison -/

/-- Finite partial summation for arbitrary (signed) masses b. For
Stieltjes sums the primitive can be a difference of distribution
functions. The endpoint contributions are both explicit. -/
theorem summation_parts (f G : Nat → R) (n : Nat) :
    pref (fun i => f i * slope G i) (n+1) =
      f n * G (n+1) - f 0 * G 0 - pref (fun i => slope f i * G (i+1)) n := by
  induction n with
  | zero => simp only [pref, slope]; grind
  | succ n ih =>
    rw [pref, ih, pref]
    unfold slope
    grind

section Discrepancy

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem Within.product {U V x y : R} (hx : Within U x) (hy : Within V y) :
    Within (U*V) (x*y) := by
  have v : 0 ≤ V := by unfold Within at hy; grind
  by_cases hp : 0 ≤ x
  · exact (hy.scale hp).widen (OrderedRing.mul_le_mul_of_nonneg_right hx.2 v)
  · have hn : 0 ≤ -x := by grind
    have t := ((hy.neg).scale hn).widen
      (OrderedRing.mul_le_mul_of_nonneg_right hx.neg.2 v)
    rwa [show -x * -y = x*y by grind] at t

theorem discrepancy {n : Nat} {f G : Nat → R} {U V E : R} (h : Sample f n U V)
    (prim : ∀ i, i ≤ n+1 → Within E (G i)) :
    Within ((V+2*U)*E) (pref (fun i => f i * slope G i) (n+1)) := by
  obtain ⟨x,e,he,te⟩ := h
  have t := (x 0 (by omega)).product (prim 0 (by omega))
  have s := (x n (by omega)).product (prim (n+1) (by omega))
  have z : Within (pref (fun i => E * e i) n)
      (pref (fun i => slope f i * G (i+1)) n) := by
    apply pref_bound
    intro i hi
    rw [CommSemiring.mul_comm E]
    exact (he i hi).product (prim (i+1) (by omega))
  rw [pref_mul] at z
  have pos := prim 0 (by omega)
  have a := OrderedRing.mul_le_mul_of_nonneg_left te (c := E)
    (by unfold Within at pos; grind)
  rw [summation_parts]
  unfold Within at s t z ⊢
  grind

/-- Joining two pieces and applying a decreasing test factor incurs
2V+5U before multiplication by the primitive and weight bounds. -/
theorem two_piece_discrepancy {m n : Nat} {f G w : Nat → R} {U V E : R}
    (left : Sample f m U V) (right : Sample (fun i => f (m+1+i)) n U V)
    (pos : ∀ i, i ≤ m+1+n → 0 ≤ w i)
    (dec : ∀ i, i < m+1+n → w (i+1) ≤ w i)
    (prim : ∀ i, i ≤ m+1+n+1 → Within E (G i)) :
    Within (w 0 * (2*V+5*U) * E)
      (pref (fun i => w i * f i * slope G i) (m+1+n+1)) := by
  have h := left.1 0 (by omega)
  have p : 0 ≤ U := by unfold Within at h; grind
  have t := discrepancy (sample_weighted (sample_join left right) p pos dec) prim
  rw [show w 0 * (2*V+5*U) * E =
      (w 0*(2*V+2*U+U) + 2*(w 0*U))*E by grind]
  exact t

end Discrepancy

/-! ## From a table at fixed phase to the signed dyadic test -/

section Test

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- All the data needed for the signed sum come from the first m+3
indices. In particular no interval tests on the continuation are inputs. -/
structure Table (u : Nat → R) (m : Nat) (U A D : R) : Prop where
  cap : ∀ i, i ≤ m+2 → Within U (u i)
  intervals : Intervals u (m+2) A
  first : Within D (u (m+1) - u m)
  second : Within D (u (m+2) - u (m+1))

theorem Table.transport {u : Nat → R} {m : Nat} {U A D q M p : R}
    (t : Table u m U A D) (hq : 4*q = 1) (hp : 2*p = 1)
    (budget : 4*(A+U) + 13*D ≤ 4*M) (N : Nat) :
    (∀ i, Within U (splice q m u i)) ∧ Intervals (splice q m u) N M := by
  let w := splice q m u
  have e : ∀ i, i ≤ m+2 → w i = u i := fun i hi => splice_same q m u (by omega)
  have h : Hom (fun i => w (m+i)) := splice_hom hq m u
  have s : ∀ i, i < 3 → Within U (w (m+i)) := by
    intro i hi
    rw [e _ (by omega)]
    exact t.cap _ (by omega)
  have a : Intervals w (m+2) A := by
    intro l n hn
    have eq : alt (fun i => w (l+i)) (n+1) = alt (fun i => u (l+i)) (n+1) := by
      apply pref_congr
      intro i hi
      simp only [e (l+i) (by omega)]
    rw [eq]
    exact t.intervals _ _ hn
  constructor
  · intro i
    by_cases hi : i ≤ m+2
    · rw [splice_same q m u (by omega)]
      exact t.cap _ hi
    · have b := hull h s (i-m)
      simpa only [w, Within, Nat.add_sub_cancel' (by omega : m ≤ i)] using b
  · apply continued_intervals hp a h s _ _ budget N
    · rw [e _ (by omega), e _ (by omega)]
      exact t.first
    · rw [e _ (by omega), e _ (by omega)]
      exact t.second

/-- The first weight suffices, without any geometric-series denominator
or dependence on N. -/
theorem table_pairing {u w : Nat → R} {m : Nat} {U A D q M p r : R}
    (t : Table u m U A D) (hq : 4*q = 1) (hp : 2*p = 1)
    (hr : 0 ≤ r) (h₁ : r ≤ 1) (budget : 4*(A+U) + 13*D ≤ 4*M)
    (N K d : Nat) (pos : ∀ i, i ≤ N → 0 ≤ w i)
    (dec : ∀ i, i < N → w (i+1) ≤ w i) :
    Within (r^K * (w 0 * M)) (pref (fun i => (-1)^(K+i+d) * r^(K+i) *
      w i * Z r (splice q m u) (N-i)) (N+1)) := by
  obtain ⟨cap,ints⟩ := t.transport hq hp budget N
  have a := t.intervals 0 0 (by omega)
  have b := t.first
  have h : U ≤ M := by unfold Within at a b; grind
  have k : r^N ≤ 1 := by
    induction N with
    | zero => rw [Semiring.pow_zero]; exact le_refl _
    | succ N ih =>
      rw [Semiring.pow_succ]
      have e := OrderedRing.mul_le_mul_of_nonneg_left h₁ (power_nonneg hr N)
      have f := ih (fun i hi => pos i (by omega)) (fun i hi => dec i (by omega))
        (fun a m am => ints a m (by omega))
      grind
  have c := OrderedRing.mul_le_mul_of_nonneg_left h (OrderedAdd.sub_nonneg_iff.mpr k)
  apply (finite_pairing hr h₁ (fun i _ => cap i) ints (pos N (by omega)) dec K d).widen
  apply OrderedRing.mul_le_mul_of_nonneg_left _ (power_nonneg hr K)
  exact OrderedRing.mul_le_mul_of_nonneg_left (by grind) (pos 0 (by omega))

/-- The weights are reciprocals in a form that works over a ring.
d accounts for the piecewise shift. With the proposed table bounds,
the unsigned coefficient on the right is 2.831/29. -/
theorem signed_test {u w : Nat → R} {U A D q p r v : R}
    (t : Table u 26 U A D) (hq : 4*q = 1) (hp : 2*p = 1)
    (hr : 0 ≤ r) (h₁ : r ≤ 1)
    (cap : 100*U ≤ 116) (ints : 100*A ≤ 158) (spread : 1000*D ≤ 28)
    (N d : Nat) (hv : 0 ≤ v)
    (inv : ∀ i, i ≤ N → (29+(i:R)+v) * w i = 1) :
    Within (2831 * r^29) (29000 * pref (fun i => (-1)^(29+i+d) * r^(29+i) *
      w i * Z r (splice q 26 u) (N-i)) (N+1)) := by
  have pos : ∀ i, i ≤ N → 0 ≤ w i := by
    intro i hi
    have x := OrderedRing.natCast_nonneg (R := R) (a := i)
    have h := inv i hi
    by_cases b : w i ≤ 0
    · have c := OrderedRing.mul_le_mul_of_nonneg_left b (c := 29+(i:R)+v) (by grind)
      grind
    · grind
  have dec : ∀ i, i < N → w (i+1) ≤ w i := by
    intro i hi
    have a := inv i (by omega)
    have b := inv (i+1) hi
    rw [Semiring.natCast_succ] at b
    have x := OrderedRing.natCast_nonneg (R := R) (a := i)
    have h := pos (i+1) hi
    by_cases bad : w i < w (i+1)
    · have c := OrderedRing.mul_lt_mul_of_pos_left bad (c := 29+(i:R)+v) (by grind)
      grind
    · grind
  let M := A + U + 13*D*q
  have e : 4*M = 4*(A+U)+13*D := by unfold M; grind
  have h := (table_pairing t hq hp hr h₁ (le_of_eq e.symm) N 29 d pos dec).scale
    (c := 29000) (by grind)
  apply h.widen
  have h₀ := pos 0 (by omega)
  have x₀ := inv 0 (by omega)
  rw [Semiring.natCast_zero] at x₀
  have y := OrderedRing.mul_nonneg hv h₀
  have a := OrderedRing.mul_le_mul_of_nonneg_left
    (show 1000*M ≤ 2831 by grind) h₀
  have b : 29000*(w 0*M) ≤ 2831 := by grind
  have c := OrderedRing.mul_le_mul_of_nonneg_left b (power_nonneg hr 29)
  grind

end Test

/-! ## Linear-size certificates for the alternating interval input

At the left edge of a bin use any positive scale S such that the
supplied lower and upper endpoints contain S*u i. Track two running
nonnegative maxima for the signed sequence and its negative. -/

theorem sign_cases (i : Nat) : (-1:R)^i = 1 ∨ (-1:R)^i = -1 := by
  induction i with
  | zero => exact .inl (Semiring.pow_zero _)
  | succ i ih => rw [Semiring.pow_succ]; grind

section Certificate

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem unscale {M x s : R} (h : Within (s*M) (s*x)) (hs : 0 < s) :
    Within M x := by
  unfold Within at *
  constructor
  · by_cases a : x < -M
    · have := OrderedRing.mul_lt_mul_of_pos_left a hs
      grind
    · grind
  · by_cases a : M < x
    · have := OrderedRing.mul_lt_mul_of_pos_left a hs
      grind
    · grind

/-- Summing an upper bound on the increment of the potential needs
only its nonnegativity at the start and its cap at the end. -/
theorem potential {f P : Nat → R} {N : Nat} {B : R}
    (range : ∀ i, i ≤ N → 0 ≤ P i ∧ P i ≤ B)
    (inc : ∀ i, i < N → f i ≤ slope P i)
    (a m : Nat) (h : a+m ≤ N) : pref (fun i => f (a+i)) m ≤ B := by
  have t : pref (fun i => f (a+i)) m ≤ P (a+m) - P a := by
    induction m with
    | zero => rw [pref]; grind
    | succ m ih =>
      have b := ih (by omega)
      have e := inc (a+m) (by omega)
      rw [pref]
      unfold slope at e
      grind
  have x := range a (by omega)
  have y := range _ h
  grind

/-- Endpoints l and h are checked after scaling, without dividing by
the unknown phase. Increase P by the larger signed endpoint and Q by
the larger negated signed endpoint, flooring each running sum at zero. -/
theorem table_certificate {u l h P Q : Nat → R} {m : Nat} {s U A D : R}
    (hs : 0 < s) (box : ∀ i, i ≤ m+2 → l i ≤ s*u i ∧ s*u i ≤ h i)
    (caps : ∀ i, i ≤ m+2 → -(s*U) ≤ l i ∧ h i ≤ s*U)
    (ends : ∀ i, m ≤ i → i < m+2 →
      h (i+1)-l i ≤ s*D ∧ h i-l (i+1) ≤ s*D)
    (pr : ∀ i, i ≤ m+3 → 0 ≤ P i ∧ P i ≤ s*A)
    (qr : ∀ i, i ≤ m+3 → 0 ≤ Q i ∧ Q i ≤ s*A)
    (test : ∀ i, i ≤ m+2 → ∀ x, x = l i ∨ x = h i →
      (-1)^i*x ≤ slope P i ∧ -((-1)^i*x) ≤ slope Q i) :
    Table u m U A D := by
  have spread : ∀ i, m ≤ i → i < m+2 → Within D (u (i+1) - u i) := by
    intro i hi hj
    have a := box i (by omega)
    have b := box (i+1) hj
    have c := ends i hi hj
    apply unscale _ hs
    unfold Within
    grind
  refine ⟨?_, ?_, spread m (by omega) (by omega), spread (m+1) (by omega) (by omega)⟩
  · intro i hi
    have a := box i hi
    have b := caps i hi
    apply unscale _ hs
    unfold Within
    grind
  · let f := fun i => (-1)^i * (s * u i)
    have step : ∀ i, i < m+3 → f i ≤ slope P i ∧ -f i ≤ slope Q i := by
      intro i hi
      have a := box i (by omega)
      have b := test i (by omega) (l i) (.inl rfl)
      have c := test i (by omega) (h i) (.inr rfl)
      unfold f
      rcases sign_cases (R := R) i with t | t <;> rw [t] at b c ⊢ <;> grind
    intro a k hk
    have x := potential pr (f := f) (fun i hi => (step i hi).1) a (k+1) (by omega)
    have y := potential qr (f := fun i => -f i) (fun i hi => (step i hi).2) a (k+1) (by omega)
    have z : pref (fun i => -f (a+i)) (k+1) = -pref (fun i => f (a+i)) (k+1) := by
      have e := pref_mul (-1:R) (fun i => f (a+i)) (k+1)
      simpa only [Ring.neg_mul, Semiring.one_mul] using e
    have t : pref (fun i => f (a+i)) (k+1) =
        (-1)^a * (s * alt (fun i => u (a+i)) (k+1)) := by
      unfold alt
      rw [← pref_mul, ← pref_mul]
      apply pref_congr
      intro i _
      unfold f
      rw [Semiring.pow_add]
      grind
    rw [z, t] at y
    rw [t] at x
    apply unscale _ hs
    unfold Within
    rcases sign_cases (R := R) a with b | b <;> rw [b] at x y <;> grind

end Certificate

/-! ## Summing each odd part at a finite cutoff

In the large-parameter argument, a row represents an odd m with
Ω(m) = j and the allowed exponents of two are 0 through k. -/

def row (a : R) (j k : Nat) : R := pref (fun i => (-a)^(j+i)) (k+1)

theorem row_sum (a : R) (j k : Nat) :
    (a+1) * row a j k = a*(-a)^(j+k) + (-a)^j := by
  unfold row
  induction k with
  | zero =>
    rw [pref, pref]
    grind
  | succ k ih =>
    rw [pref, ← Nat.add_assoc j k 1, Semiring.pow_succ]
    grind

theorem inverse_pow {a p : R} (hp : a*p = -1) (n : Nat) : p^n * (-a)^n = 1 := by
  induction n with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero, Semiring.one_mul]
  | succ n ih =>
    rw [Semiring.pow_succ, Semiring.pow_succ]
    grind

/-- The finite defect polynomial and the remaining odd sum.
p = -1/a. Multiply the identity by a^(-t)/a for the normalization in
SunPoint.md (5). No condition on the size of a is used in this identity. -/
theorem defect (a p : R) (hp : a*p = -1) (xs : List X) (j k : X → Nat)
    (n : Nat) (valid : ∀ x ∈ xs, j x + k x ≤ n) :
    (a+1) * (p^n * total (fun x => row a (j x) (k x)) xs) =
      a * total (fun x => p^(n-(j x+k x))) xs +
        p^n * total (fun x => (-a)^(j x)) xs := by
  have term : ∀ x ∈ xs, (a+1) * (p^n * row a (j x) (k x)) =
      a * p^(n-(j x+k x)) + p^n * (-a)^(j x) := by
    intro x hx
    have f : p^n * (-a)^(j x+k x) = p^(n-(j x+k x)) := by
      let b := j x+k x
      have e : p^n = p^(n-b) * p^b := by
        rw [← Semiring.pow_add, Nat.sub_add_cancel (valid x hx)]
      rw [e, Semiring.mul_assoc, inverse_pow hp, Semiring.mul_one]
    have b := congrArg (p^n * ·) (row_sum a (j x) (k x))
    grind
  rw [← total_mul, ← total_mul, ← total_mul, ← total_mul, ← total_add]
  exact total_congr term

section Large

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem total_bound {f B : X → R} {xs : List X}
    (h : ∀ x ∈ xs, Within (B x) (f x)) : Within (total B xs) (total f xs) := by
  induction xs with
  | nil => simp only [total, Within]; grind
  | cons x xs ih =>
    exact (h x (by simp)).add (ih fun y hy => h y (by simp [hy]))

/-- Transfer to the finite normalized sum. c represents a^(-t),
G the reference-tail allowance and b the reciprocal of a. Bounds
on the truncated polynomial, tail and normalized odd mass are inputs.
The conclusion has margin 9/(400(a+1)), with denominators cleared. -/
theorem large_transfer {a p b c G : R} (ha : 3 ≤ a) (hp : a*p = -1)
    (hb : a*b = 1) (hc : 0 ≤ c) (front rest : List X) (j k : X → Nat)
    (n : Nat) (valid : ∀ x ∈ front ++ rest, j x + k x ≤ n)
    (main : Within (8*a+7-G)
      (8*a * (c * total (fun x => p^(n-(j x+k x))) front)))
    (tail : Within G (8*a * (c * total (fun x => p^(n-(j x+k x))) rest)))
    (mass : 800 * (c * (b^n * total (fun x => a^(j x)) (front ++ rest))) < 82) :
    let Y := c * (p^n * total (fun x => row a (j x) (k x)) (front ++ rest));
    -(400*(a+1)-9) < 400*(a+1)*Y ∧ 400*(a+1)*Y < 400*(a+1)-9 := by
  have sum : ∀ f : X → R, total f (front ++ rest) = total f front + total f rest := by
    intro f
    clear main valid mass
    induction front with
    | nil => simp only [List.nil_append, total, AddCommMonoid.zero_add]
    | cons x xs ih => rw [List.cons_append, total, ih, total, Semiring.add_assoc]
  have ap : 0 ≤ a := by grind
  have bp : 0 ≤ b := by
    by_cases h : b < 0
    · have f := OrderedRing.mul_lt_mul_of_pos_left h (c := a) (by grind)
      grind
    · grind
  have ep : p = -b := by
    calc
      p = p*(a*b) := by rw [hb, Semiring.mul_one]
      _ = -b := by grind
  have odd : Within (total (fun x => a^(j x)) (front ++ rest))
      (total (fun x => (-a)^(j x)) (front ++ rest)) :=
    total_bound fun x _ => signed_pow ap (j x)
  have err := ((signed_pow bp n).product odd).scale hc
  rw [← ep] at err
  have id := defect a p hp (front ++ rest) j k n valid
  rw [sum (fun x => p^(n-(j x+k x)))] at id
  have e := congrArg (c * ·) id
  dsimp only
  unfold Within at main tail err
  grind

end Large

/-! ## Certificates for the bounded exponents in the short range

The normalized summand for an exponent j ≤ n is (-1/a)^(n-j).
Use one common degree n and the positive common scale n! for all
Bernstein coefficients. No quotient operation is needed. -/

def fall (x : R) : Nat → R
  | 0 => 1
  | d+1 => x * fall (x-1) d

theorem fall_step (x : R) (d : Nat) :
    fall (x+1) (d+1) = fall x (d+1) + ((d:R)+1)*fall x d := by
  induction d generalizing x with
  | zero => simp only [fall, Semiring.natCast_zero]; grind
  | succ d ih =>
    have t := ih (x-1)
    rw [show x-1+1 = x by grind] at t
    rw [fall.eq_2 x d] at t
    rw [fall, show x+1-1 = x by grind, fall.eq_2 x (d+1),
      Semiring.natCast_succ, fall.eq_2 x d]
    grind

theorem fall_zero (d : Nat) : fall (0:R) (d+1) = 0 := by rw [fall, Semiring.zero_mul]

theorem fall_split (x : R) (a b : Nat) :
    fall x (a+b) = fall x a * fall (x-(a:R)) b := by
  induction a generalizing x with
  | zero =>
    simp only [Nat.zero_add, fall, Semiring.natCast_zero, Semiring.one_mul]
    rw [show x-0 = x by grind]
  | succ a ih =>
    rw [Nat.succ_add, fall, ih, fall.eq_2 x a, Semiring.natCast_succ,
      show x-1-(a:R) = x-((a:R)+1) by grind, Semiring.mul_assoc]

def factorial (R : Type) [CommRing R] (n : Nat) : R := fall (n:R) n

/-- de Casteljau evaluation. -/
def bez (t : R) (c : Nat → R) : Nat → R
  | 0 => c 0
  | n+1 => (1-t)*bez t c n + t*bez t (fun i => c (i+1)) n

theorem bez_congr (t : R) {c d : Nat → R} {n : Nat}
    (h : ∀ i, i ≤ n → c i = d i) : bez t c n = bez t d n := by
  induction n generalizing c d with
  | zero => exact h 0 (by omega)
  | succ n ih =>
    rw [bez, bez, ih (c := c) (d := d) (fun i hi => h i (by omega)),
      ih (c := fun i => c (i+1)) (d := fun i => d (i+1)) (fun i hi => h _ (by omega))]

theorem bez_add (t : R) (c d : Nat → R) (n : Nat) :
    bez t (fun i => c i + d i) n = bez t c n + bez t d n := by
  induction n generalizing c d with
  | zero => rfl
  | succ n ih =>
    rw [bez, ih, ih (fun i => c (i+1)) (fun i => d (i+1)), bez, bez.eq_2 t d n]
    grind

theorem bez_mul (t s : R) (c : Nat → R) (n : Nat) :
    bez t (fun i => s*c i) n = s*bez t c n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => rw [bez, ih, ih, bez.eq_2 t c n]; grind

/-- The factorial moment identity for a finite Bernstein polynomial. -/
theorem bez_fall (t : R) (n d : Nat) :
    bez t (fun i => fall (i:R) d) n = fall (n:R) d * t^d := by
  induction n generalizing d with
  | zero =>
    cases d with
    | zero => simp only [bez, fall, Semiring.pow_zero, Semiring.mul_one]
    | succ d => simp only [bez, Semiring.natCast_zero, fall_zero, Semiring.zero_mul]
  | succ n ih =>
    cases d with
    | zero =>
      have e := ih 0
      simp only [fall, Semiring.pow_zero, Semiring.mul_one] at e
      rw [bez]
      simp only [fall, e, Semiring.pow_zero]
      grind
    | succ d =>
      rw [bez, ih]
      simp only [Semiring.natCast_succ, fall_step]
      rw [bez_add, bez_mul, ih, ih, Semiring.pow_succ]
      grind

/-- Scaled degree-n control value at i for exponent j. -/
def control (c : R) (n j i : Nat) : R :=
  (factorial R j * c^(n-j)) * fall (i:R) (n-j)

theorem bez_control (t c : R) (n j : Nat) (hj : j ≤ n) :
    bez t (control c n j) n = factorial R n * (t*c)^(n-j) := by
  have e : factorial R n = fall (n:R) (n-j) * factorial R j := by
    have h : ((n-j:Nat):R)+(j:R) = (n:R) := by
      rw [← Semiring.natCast_add, Nat.sub_add_cancel hj]
    have b := fall_split (n:R) (n-j) j
    rw [Nat.sub_add_cancel hj, show (n:R)-((n-j:Nat):R) = (j:R) by grind] at b
    exact b
  unfold control
  rw [bez_mul, bez_fall, e, CommSemiring.mul_pow]
  grind

/-- Sum the control points over any finite list of exponent data.
The list may also be collected by common exponent. -/
theorem bez_normalized (a t c : R) (hp : a*(t*c) = -1) (xs : List X)
    (j : X → Nat) (n : Nat) (valid : ∀ x ∈ xs, j x ≤ n) :
    bez t (fun i => total (fun x => control c n (j x) i) xs) n =
      factorial R n * ((t*c)^n * total (fun x => (-a)^(j x)) xs) := by
  induction xs with
  | nil =>
    have z := bez_mul t (0:R) (fun _ => (0:R)) n
    simp only [Semiring.zero_mul] at z
    simp only [total, z, Semiring.mul_zero]
  | cons x xs ih =>
    have h := valid x (by simp)
    have e : (t*c)^n * (-a)^(j x) = (t*c)^(n-j x) := by
      have b : (t*c)^n = (t*c)^(n-j x)*(t*c)^j x := by
        rw [← Semiring.pow_add, Nat.sub_add_cancel h]
      rw [b, Semiring.mul_assoc, inverse_pow hp, Semiring.mul_one]
    simp only [total]
    rw [bez_add, bez_control _ _ _ _ h, ih (fun y hy => valid y (by simp [hy]))]
    grind

/-- Left control polygon after subdivision at s. -/
theorem bez_left (t s : R) (c : Nat → R) (n : Nat) :
    bez t (fun i => bez s c i) n = bez (t*s) c n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have e : (fun i => bez s c (i+1)) =
        fun i => (1-s)*bez s c i + s*bez s (fun j => c (j+1)) i := by
      funext i; rfl
    rw [bez, ih, e, bez_add, bez_mul, bez_mul, ih, ih, bez.eq_2 (t*s) c n]
    grind

def rightControl (s : R) (c : Nat → R) (n i : Nat) :=
  bez s (fun j => c (i+j)) (n-i)

/-- Right control polygon after subdivision at s. -/
theorem bez_right (t s : R) (c : Nat → R) (n : Nat) :
    bez t (rightControl s c n) n = bez (s+(1-s)*t) c n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    let d := fun i => c (i+1)
    have e : (fun i => rightControl s c (n+1) (i+1)) = rightControl s d n := by
      funext i
      simp only [rightControl, d, Nat.succ_sub_succ_eq_sub, Nat.succ_add]
    have h : bez t (rightControl s c (n+1)) n =
        bez t (fun i => (1-s)*rightControl s c n i + s*rightControl s d n i) n := by
      apply bez_congr
      intro i hi
      unfold rightControl d
      rw [show n+1-i = n-i+1 by omega, bez]
      simp only [Nat.add_succ]
    rw [bez, e, h, bez_add, bez_mul, bez_mul, ih, ih, bez.eq_2 (s+(1-s)*t) c n]
    unfold d
    grind

section Bernstein

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem bez_bound {c : Nat → R} {t H : R} (ht : 0 ≤ t) (h₁ : t ≤ 1) (n : Nat)
    (h : ∀ i, i ≤ n → Within H (c i)) : Within H (bez t c n) := by
  induction n generalizing c with
  | zero => exact h 0 (by omega)
  | succ n ih =>
    have e := ((ih (c := c) (fun i hi => h i (by omega))).scale
      (OrderedAdd.sub_nonneg_iff.mpr h₁)).add
      ((ih (c := fun i => c (i+1)) (fun i hi => h _ (by omega))).scale ht)
    rw [show (1-t)*H+t*H = H by grind] at e
    exact e

/-- Each valid subdivision supplies bounds for both children. Factors
a and b are reciprocals of s and 1-s. Leaves can have different depths. -/
inductive Certificate (H : R) (n : Nat) : (Nat → R) → Prop where
  | leaf (c) (ok : ∀ i, i ≤ n → Within H (c i)) : Certificate H n c
  | split (c) (s a b : R) (ha : 0 ≤ a) (hb : 0 ≤ b) (leftInv : a*s = 1)
      (rightInv : b*(1-s) = 1)
      (left : Certificate H n (fun i => bez s c i))
      (right : Certificate H n (rightControl s c n)) : Certificate H n c

theorem Certificate.sound {c : Nat → R} {t H : R} {n : Nat}
    (cert : Certificate H n c) (ht : 0 ≤ t) (h₁ : t ≤ 1) : Within H (bez t c n) := by
  induction cert generalizing t with
  | leaf c ok => exact bez_bound ht h₁ n ok
  | split c s a b ha hb la rb _ _ l r =>
    by_cases h : t ≤ s
    · have x := OrderedRing.mul_le_mul_of_nonneg_left h ha
      have e := l (OrderedRing.mul_nonneg ha ht) (by grind)
      rwa [bez_left, show a*t*s = t by grind] at e
    · have x := OrderedRing.mul_le_mul_of_nonneg_left
        (show t-s ≤ 1-s by grind) hb
      have p := OrderedRing.mul_nonneg hb (show 0 ≤ t-s by grind)
      have e := r p (by grind)
      rwa [bez_right, show s+(1-s)*(b*(t-s)) = t by grind] at e

theorem factorial_pos (n : Nat) : 0 < factorial R n := by
  unfold factorial
  induction n with
  | zero => rw [fall]; grind
  | succ n ih =>
    have h := OrderedRing.natCast_nonneg (R := R) (a := n)
    rw [Semiring.natCast_succ, fall, show (n:R)+1-1 = (n:R) by grind]
    exact OrderedRing.mul_pos (by grind) ih

/-- For a ≥ 2 take t = 2/a and c = -1/2. If Y is a lower bound for
a^t_phase, the scaled certificate yields the strict short-range
inequality. Only the exponent list and this phase comparison are needed. -/
theorem short_range {a t c H Y : R} (hp : a*(t*c) = -1) (ht : 0 ≤ t) (h₁ : t ≤ 1)
    (xs : List X) (j : X → Nat) (n : Nat) (valid : ∀ x ∈ xs, j x ≤ n)
    (cert : Certificate H n (fun i => total (fun x => control c n (j x) i) xs))
    (margin : H < factorial R n * Y) :
    let T := (t*c)^n * total (fun x => (-a)^(j x)) xs;
    -Y < T ∧ T < Y := by
  have h := cert.sound ht h₁
  rw [bez_normalized a t c hp xs j n valid] at h
  have p := factorial_pos (R := R) n
  dsimp only
  let T := (t*c)^n * total (fun x => (-a)^(j x)) xs
  change -Y < T ∧ T < Y
  change Within H (factorial R n * T) at h
  unfold Within at h
  constructor
  · by_cases b : T ≤ -Y
    · have x := OrderedRing.mul_le_mul_of_nonneg_left b (le_of_lt p)
      grind
    · grind
  · by_cases b : Y ≤ T
    · have x := OrderedRing.mul_le_mul_of_nonneg_left b (le_of_lt p)
      grind
    · grind

end Bernstein

/-! ## Integer cutoffs for the actual summatory form -/

/-- Indices 1 through N inclusive. The exponent function is supplied
as data. -/
def W (a : R) (Ω : Nat → Nat) (N : Nat) :=
  pref (fun i => (-a)^Ω (i+1)) N

def oddSum (a : R) (Ω : Nat → Nat) (N : Nat) :=
  pref (fun i => if (i+1)%2 = 1 then (-a)^Ω (i+1) else 0) N

theorem odd_identity (a : R) (Ω : Nat → Nat)
    (dbl : ∀ n, 0 < n → Ω (2*n) = Ω n + 1) (N : Nat) :
    oddSum a Ω N = W a Ω N + a*W a Ω (N/2) := by
  unfold W oddSum
  induction N with
  | zero => simp only [Nat.zero_div, pref]; grind
  | succ N ih =>
    rw [pref, ih, pref.eq_2 (fun i => (-a)^Ω (i+1)) N]
    split
    · rw [show (N+1)/2 = N/2 by omega]
      grind
    · have e : Ω (N+1) = Ω (N/2+1) + 1 := by
        have e := dbl (N/2+1) (by omega)
        rwa [show 2*(N/2+1) = N+1 by omega] at e
      rw [e, Semiring.pow_succ, show (N+1)/2 = N/2+1 by omega,
        pref.eq_2 (fun i => (-a)^Ω (i+1)) (N/2)]
      grind

/-- The integer cutoffs of a phase, e.g. ⌊2^i z⌋ for 1 ≤ z < 2. -/
def Blocks (x : Nat → Nat) : Prop := x 0 = 1 ∧ ∀ i, x (i+1)/2 = x i

theorem odd_blocks (a : R) (Ω : Nat → Nat) (dbl : ∀ n, 0 < n → Ω (2*n) = Ω n + 1)
    {x : Nat → Nat} (hx : Blocks x) :
    restrictOdd a (fun i => W a Ω (x i)) = fun i => oddSum a Ω (x i) := by
  funext i
  rw [odd_identity a Ω dbl]
  cases i with
  | zero =>
    rw [restrictOdd, hx.1]
    have t : W a Ω (1/2) = 0 := rfl
    rw [t]
    grind
  | succ i => rw [restrictOdd, hx.2]

/-- When the odd convolution is supplied at the integer arguments
x i, the shift h d is simply the first occupied dyadic block of d.
This is the finite comparison for W, with the normalized sign built
into (-1/a)^n. -/
theorem sum_comparison (a r b : R) (hb : 2*b = -1) (hr : a*r = 2)
    (Ω : Nat → Nat) (dbl : ∀ n, 0 < n → Ω (2*n) = Ω n + 1)
    {x : Nat → Nat} (hx : Blocks x)
    (ds : List Nat) (g : Nat → R) (h : Nat → Nat) (n : Nat)
    (positive : ∀ d ∈ ds, 0 < d) (first : ∀ d ∈ ds, ∀ i, d ≤ x i ↔ h d ≤ i)
    (conv : ∀ i, i ≤ n → oddSum a Ω (x i) =
      total (fun d => g d * oddSum 2 Ω (x i / d)) ds) :
    (r*b)^n * W a Ω (x n) = total (fun d => delay (h d) (fun j =>
      g d * (r*b)^(h d) * Z r
        (fun i => b^i * W 2 Ω (x (h d+i) / d)) j) n) ds := by
  have shifted : ∀ d ∈ ds, Blocks (fun i => x (h d+i) / d) := by
    intro d hd
    have e := (first d hd (h d)).mpr (le_refl _)
    have p := positive d hd
    constructor
    · change x (h d) / d = 1
      have upper : x (h d) < 2*d := by
        cases a' : h d with
        | zero => rw [hx.1]; omega
        | succ i =>
          have b' := (first d hd i).mp
          have c' := hx.2 i
          omega
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    · intro i
      simp only [← Nat.add_assoc, Nat.div_div_eq_div_mul, Nat.mul_comm d, ← hx.2 (h d+i)]
  apply finite_comparison a r b hb hr (fun i => W a Ω (x i)) ds g h
    (fun d i => W 2 Ω (x (h d+i)/d))
  intro i hi
  simp only [odd_blocks a Ω dbl hx, conv i hi]
  apply total_congr
  intro d hd
  have t := odd_blocks (2:R) Ω dbl (shifted d hd)
  have eq : oddPart (fun i => W (2:R) Ω (x (h d+i)/d)) =
      fun i => oddSum (2:R) Ω (x (h d+i)/d) := by
    rw [← t]
    funext j
    cases j <;> rfl
  rw [eq, delay]
  split
  · simp only [Nat.add_sub_cancel' (by assumption : h d ≤ i)]
  · have e : x i < d := by have := first d hd i; omega
    rw [Nat.div_eq_of_lt e]
    rfl

/-- Indicator of oddness is built into the coefficient, including
at an even quotient. -/
def oddTerm (a : R) (Ω : Nat → Nat) (j : Nat) :=
  if j%2 = 1 then (-a)^Ω j else 0

theorem multiple_sum {d : Nat} (hd : 0 < d) (f : Nat → R) (n : Nat) :
    pref (fun i => if d ∣ i+1 then f ((i+1)/d) else 0) n =
      pref (fun i => f (i+1)) (n/d) := by
  induction n with
  | zero => rw [Nat.zero_div]; rfl
  | succ n ih =>
    rw [pref, ih]
    split
    next h =>
      obtain ⟨m, e⟩ := h
      have b : (n+1)/d = m := by rw [e, Nat.mul_div_cancel_left _ hd]
      cases m with
      | zero => simp at e
      | succ m =>
        have t : n/d = m := by
          rw [Nat.mul_succ, Nat.mul_comm d m] at e
          exact Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
        rw [b, t, pref.eq_2 _ m]
    next h =>
      have e : (n+1)/d = n/d := by
        have a := Nat.mul_div_le (n+1) d
        have b := Nat.lt_mul_div_succ n hd
        have c : d*((n+1)/d) ≠ n+1 := fun he => h ⟨_, he.symm⟩
        exact Nat.le_antisymm ((Nat.le_div_iff_mul_le hd).mpr (by
          rw [Nat.mul_comm]; omega)) (Nat.div_le_div_right (by omega))
      rw [e, Semiring.add_zero]

theorem pref_total (F : X → Nat → R) (xs : List X) (n : Nat) :
    pref (fun i => total (fun x => F x i) xs) n =
      total (fun x => pref (F x) n) xs := by
  induction xs with
  | nil =>
    have e := pref_mul (0:R) (fun _ => (0:R)) n
    simp only [Semiring.zero_mul] at e
    simp only [total, e]
  | cons x xs ih => simp only [total, pref_plus, ih]

/-- Arbitrary local data at positive indices suffice for the partial
sum convolution. No assertion about values beyond N is used. -/
theorem partial_convolution (a : R) (Ω : Nat → Nat) (ds : List Nat)
    (g : Nat → R) (positive : ∀ d ∈ ds, 0 < d) (N : Nat)
    (coeff : ∀ t, 0 < t → t ≤ N → oddTerm a Ω t =
      total (fun d => if d ∣ t then g d * oddTerm 2 Ω (t/d) else 0) ds) :
    oddSum a Ω N = total (fun d => g d * oddSum 2 Ω (N/d)) ds := by
  let F := fun d i => if d ∣ i+1 then g d * oddTerm 2 Ω ((i+1)/d) else 0
  have e : oddSum a Ω N = pref (fun i => total (fun d => F d i) ds) N :=
    pref_congr (fun i hi => coeff (i+1) (by omega) hi)
  rw [e, pref_total F]
  apply total_congr
  intro d hd
  have h := multiple_sum (positive d hd) (fun j => g d * oddTerm 2 Ω j) N
  rw [pref_mul] at h
  exact h

/-- Extract the first occupied block without a formula for a logarithm. -/
theorem first_exists {x : Nat → Nat} (hx : Blocks x) (d n : Nat) (h : d ≤ x n) :
    ∃ m, m ≤ n ∧ ∀ i, d ≤ x i ↔ m ≤ i := by
  have mono : ∀ i j, i ≤ j → x i ≤ x j := by
    intro i j hij
    induction hij with
    | refl => exact Nat.le_refl _
    | @step j _ ih =>
      change x i ≤ x (j+1)
      have := hx.2 j
      omega
  induction n with
  | zero => exact ⟨0, Nat.le_refl _, fun i => iff_of_true
      (Nat.le_trans h (mono 0 i (by omega))) (by omega)⟩
  | succ n ih =>
    by_cases a : d ≤ x n
    · obtain ⟨m,b,c⟩ := ih a
      exact ⟨m, by omega, c⟩
    · refine ⟨n+1, by omega, fun i => ⟨fun t => ?_, fun t => Nat.le_trans h (mono _ _ t)⟩⟩
      by_cases k : i ≤ n
      · have := mono _ _ k
        omega
      · omega

/-! ## Lifting the local identity to complete divisor data

An exponent list describes a single odd index. The arithmetic input
will identify its divisors with all simultaneous choices of exponents.
This is a statement about the given enumeration, independent of a. -/

theorem total_append (f : X → R) (xs ys : List X) :
    total f (xs ++ ys) = total f xs + total f ys := by
  induction xs with
  | nil => simp only [List.nil_append, total, AddCommMonoid.zero_add]
  | cons x xs ih => rw [List.cons_append, total, ih, total, Semiring.add_assoc]

theorem total_range (f : Nat → R) (n : Nat) :
    total f (List.range n) = pref f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, total_append, ih, pref]
    simp only [total, Semiring.add_zero]

theorem total_map {Y : Type} (f : Y → R) (g : X → Y) (xs : List X) :
    total f (xs.map g) = total (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, total, ih, total]

theorem total_flat {Y : Type} (f : Y → R) (g : X → List Y) (xs : List X) :
    total f (xs.flatMap g) = total (fun x => total f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, total_append, ih, total]

theorem total_perm (f : X → R) {xs ys : List X} (h : xs.Perm ys) :
    total f xs = total f ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [total, ih, total]
  | swap => simp only [total]; grind
  | trans _ _ a b => exact a.trans b

/-- All pairs (divisor exponent list, quotient degree), with
multiplicities. Zeros are allowed in the divisor list. -/
def pairs : List Nat → List (List Nat × Nat)
  | [] => [([],0)]
  | k :: ks => (List.range (k+1)).flatMap fun i =>
      (pairs ks).map (fun z => (i :: z.1, k-i+z.2))

def correction (a : R) : List Nat → R
  | [] => 1
  | i :: is => localG a i * correction a is

theorem coefficient_product (a : R) (ks : List Nat) :
    total (fun z => correction a z.1 * (-2)^z.2) (pairs ks) = (-a)^ks.sum := by
  induction ks with
  | nil => simp only [pairs, total, correction, List.sum_nil, Semiring.pow_zero]; grind
  | cons k ks ih =>
    rw [pairs, total_flat, total_range, List.sum_cons, Semiring.pow_add,
      ← odd_coefficient, CommSemiring.mul_comm _ ((-a)^ks.sum), ← pref_mul]
    apply pref_congr
    intro i _
    rw [total_map]
    have e : ∀ z : List Nat × Nat, correction a (i :: z.1)*(-2)^(k-i+z.2) =
        (localG a i * (-2)^(k-i)) * (correction a z.1 * (-2)^z.2) := by
      intro z
      rw [correction, Semiring.pow_add]
      grind
    simp only [e, total_mul, ih]
    grind

/-- For a given odd t the list of d ∣ t among ds is exhaustive,
and its recorded exponent vectors describe both d and t/d. -/
def DivisorData (Ω : Nat → Nat) (exps : Nat → List Nat) (ds : List Nat) (t : Nat) : Prop :=
  Ω t = (exps t).sum ∧
    (((ds.filter (fun d => decide (d ∣ t))).map
      (fun d => (exps d, Ω (t/d)))).Perm (pairs (exps t)))

theorem divisor_coefficient (a : R) (Ω : Nat → Nat) (exps : Nat → List Nat)
    (ds : List Nat) (odd : ∀ d ∈ ds, d%2 = 1) (t : Nat)
    (data : t%2 = 1 → DivisorData Ω exps ds t) :
    oddTerm a Ω t =
      total (fun d => if d ∣ t then correction a (exps d) * oddTerm 2 Ω (t/d) else 0) ds := by
  have parity : ∀ d ∈ ds, d ∣ t → t%2 = (t/d)%2 := by
    intro d hd h
    have e := Nat.mul_mod d (t/d) 2
    rw [Nat.mul_div_cancel' h, odd d hd, Nat.one_mul, Nat.mod_mod] at e
    exact e
  have e : total (fun d => if d ∣ t then correction a (exps d) * oddTerm 2 Ω (t/d) else 0) ds =
      total (fun d => correction a (exps d) * (if t%2 = 1 then (-2:R)^Ω (t/d) else 0))
        (ds.filter (fun d => decide (d ∣ t))) := by
    clear data odd
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      rw [total, ih (fun x hx => parity x (by simp [hx])), List.filter_cons]
      by_cases h : d ∣ t
      · have v := parity d (by simp) h
        simp only [h, decide_true, ite_true, total, oddTerm, v]
      · simp [h, AddCommMonoid.zero_add]
  rw [e]
  unfold oddTerm
  by_cases h : t%2 = 1
  · obtain ⟨deg, perm⟩ := data h
    have eq := total_perm (fun z : List Nat × Nat => correction a z.1 * (-2)^z.2) perm
    rw [total_map, coefficient_product] at eq
    simpa only [h, ite_true, deg] using eq.symm
  · simp only [h, ite_false, Semiring.mul_zero]
    generalize ds.filter _ = xs
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [total, ← ih, Semiring.add_zero]

/-- The signed comparison from finite arithmetic data. Use a common
ordered coordinate list, padding exponents by zeros. For every odd
index up to x n it is enough to supply the divisor enumeration and
the degree, with no convolution or weighted-sum identity assumed. -/
theorem arithmetic_comparison (a r b : R) (hb : 2*b = -1) (hr : a*r = 2)
    (Ω : Nat → Nat) (dbl : ∀ t, 0 < t → Ω (2*t) = Ω t + 1)
    {x : Nat → Nat} (hx : Blocks x) (n : Nat)
    (ds : List Nat) (odd : ∀ d ∈ ds, d%2 = 1) (exps : Nat → List Nat)
    (data : ∀ t, 0 < t → t ≤ x n → t%2 = 1 → DivisorData Ω exps ds t)
    (h : Nat → Nat) (first : ∀ d ∈ ds, ∀ i, d ≤ x i ↔ h d ≤ i) :
    (r*b)^n * W a Ω (x n) = total (fun d => delay (h d) (fun j =>
      correction a (exps d) * (r*b)^(h d) * Z r
        (fun i => b^i * W 2 Ω (x (h d+i) / d)) j) n) ds := by
  have pos : ∀ d ∈ ds, 0 < d := by
    intro d hd
    have := odd d hd
    omega
  apply sum_comparison a r b hb hr Ω dbl hx ds (fun d => correction a (exps d)) h n pos first
  intro i hi
  have mono : x i ≤ x n := by
    clear data
    induction hi with
    | refl => exact Nat.le_refl _
    | @step j _ ih =>
      change x i ≤ x (j+1)
      have := hx.2 j
      omega
  apply partial_convolution a Ω ds _ pos
  intro t ht le
  exact divisor_coefficient a Ω exps ds odd t (data t ht (Nat.le_trans le mono))

end SunPoint

/-! ## Best constants in the shifted reciprocal bounds

For a ≥ 2, Q a is 1565 a² times D(1/a) in §1.
The two strict comparisons below work in a linearly ordered commutative
ring and are stated after clearing the positive denominators.
-/
namespace SunPoint.Shift
open Std Lean.Grind
variable {R : Type} [CommRing R]

def Q (a : R) : R := 3130*a^2-10955*a+9458

theorem firstIdentity (a b : R) :
    6260*(2*(a+b)*Q a-17*(2+b)*a^3) =
      2*((6226-17*b)*((a-2)*Q a)+(b+2)*((a-2)*(19301145*(a-2)+9159536))) := by
  unfold Q
  grind

theorem secondIdentity (a b : R) :
    17*((a+b)*Q a-3130*a^3) =
      (17*b-6226)*Q a+(a-2)*(19301145*(a-2)+9159536) := by
  unfold Q
  grind

theorem endpoint (b : R) : 2*(2+b)*Q 2 = 17*(2+b)*2^3 := by
  unfold Q
  grind

variable [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem lower {a : R} (ha : 2 ≤ a) : 68 ≤ Q a := by
  have hp : 0 ≤ a-2 := by grind
  have := OrderedRing.mul_nonneg hp hp
  unfold Q
  grind

theorem first {a b : R} (ha : 2 < a) (hb : -2 < b) (hb' : 17*b ≤ 6226) :
    17*(2+b)*a^3 < 2*(a+b)*Q a := by
  have hp : 0 < a-2 := by grind
  have hq := lower (a := a) (by grind)
  have ht : 0 < 19301145*(a-2)+9159536 := by grind
  have hu := OrderedRing.mul_nonneg (show 0 ≤ 6226-17*b by grind)
    (OrderedRing.mul_nonneg (show 0 ≤ a-2 by grind) (show 0 ≤ Q a by grind))
  have hv := OrderedRing.mul_pos (show 0 < b+2 by grind) (OrderedRing.mul_pos hp ht)
  have hw := firstIdentity a b
  grind

theorem second {a b : R} (ha : 2 ≤ a) (hb : 6226 < 17*b) :
    3130*a^3 < (a+b)*Q a := by
  have hp : 0 ≤ a-2 := by grind
  have hq := lower ha
  have ht : 0 ≤ 19301145*(a-2)+9159536 := by grind
  have hu := OrderedRing.mul_pos (show 0 < 17*b-6226 by grind) (show 0 < Q a by grind)
  have hv := OrderedRing.mul_nonneg hp ht
  have hw := secondIdentity a b
  grind

end SunPoint.Shift

/-! ## Polynomial bounds for the end ranges -/

namespace SunPoint.Edges
open Std Lean.Grind

section Ring
variable {R : Type} [CommRing R]

def geom (x : R) : Nat → R
  | 0 => 1
  | n+1 => 1 + x * geom x n

theorem geometric (a : R) (n : Nat) :
    (1+a)*geom (-a) n = 1+a*(-a)^n := by
  induction n with
  | zero => simp [geom, Semiring.pow_zero, Semiring.mul_one]
  | succ n ih =>
    rw [geom, Semiring.pow_succ]
    calc
      _ = (1+a) - a*((1+a)*geom (-a) n) := by grind
      _ = _ := by rw [ih]; grind

theorem jump (z : R) (d : Nat) :
    (-z)^d - (-z)^(d+1) = (-z)^d*(1+z) := by
  rw [Semiring.pow_succ]
  grind

theorem phaseMultiplier (s t : R) :
    16*(4*(1+t)) - s*(4*(1+t) - 2*(1+2*t)) = (64-2*s)+64*t := by grind

-- Both identities are cleared of all denominators.
theorem finiteCorrection (z : R) :
    1565*(1-2*z+7*z^2-7*z^3) + 1497*(6*z-2)*z^3 =
       1565 -3130*z+10955*z^2-13949*z^3+8982*z^4 := by grind

theorem commonDifference (z : R) :
    (1565*(1-2*z+7*z^2)-9458*z^3) -
      (1565 -3130*z+10955*z^2-13949*z^3+8982*z^4) =
      4491*z^3*(1-2*z) := by grind

theorem sharpIdentity (a : R) :
    (3130*(2*a^2-7*a)+18916)*(a+1)-51*a^3 =
       (a-2)*(6209*(a-2)^2+21604*(a-2)+8914) := by grind

theorem largeIdentity (a : R) :
    27*(2*a^2-7*a+7)*(a+1)-16*a^3 =
       (a-3)*(38*(a-3)^2+207*(a-3)+216) := by grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem sharpMargin (a : R) (ha : 2 ≤ a) :
    51*a^3 ≤ (3130*(2*a^2-7*a)+18916)*(a+1) := by
  have h : 0 ≤ a-2 := by grind
  have h2 := OrderedRing.mul_nonneg h h
  have h3 : 0 ≤ 6209*(a-2)^2+21604*(a-2)+8914 := by grind
  have := OrderedRing.mul_nonneg h h3
  have eq := sharpIdentity a
  grind

theorem largeMargin (a : R) (ha : 3 ≤ a) :
    16*a^3 ≤ 27*(2*a^2-7*a+7)*(a+1) := by
  have h : 0 ≤ a-3 := by grind
  have h2 := OrderedRing.mul_nonneg h h
  have h3 : 0 ≤ 38*(a-3)^2+207*(a-3)+216 := by grind
  have := OrderedRing.mul_nonneg h h3
  have eq := largeIdentity a
  grind

def evalFrom (t v : R) (cs : List R) : R :=
  cs.foldl (fun b c => b*t+c) v

theorem nonnegative (t : R) (ht : 0 ≤ t) (cs : List R) (hc : ∀ c ∈ cs, 0 ≤ c)
    (v : R) (hv : 0 ≤ v) : 0 ≤ evalFrom t v cs := by
  induction cs generalizing v with
  | nil => exact hv
  | cons a as ih =>
    have h := OrderedRing.mul_nonneg hv ht
    have ha := hc a List.mem_cons_self
    exact ih (fun c hm => hc c (List.mem_cons_of_mem a hm)) (v*t+a) (by clear ih hc; grind)

theorem strictTop (t : R) (ht : 0 < t) (cs : List R) (hc : ∀ c ∈ cs, 0 ≤ c)
    (v : R) (hv : 0 < v) : 0 < evalFrom t v cs := by
  induction cs generalizing v with
  | nil => exact hv
  | cons a as ih =>
    have h := OrderedRing.mul_pos hv ht
    have ha := hc a List.mem_cons_self
    exact ih (fun c hm => hc c (List.mem_cons_of_mem a hm)) (v*t+a) (by clear ih hc; grind)

theorem strictConstant (t : R) (ht : 0 ≤ t) (cs : List R) (hc : ∀ c ∈ cs, 0 ≤ c)
    (v : R) (hv : 0 ≤ v) (k : R) (hk : 0 < k) :
    0 < evalFrom t v (cs ++ [k]) := by
  have h := OrderedRing.mul_nonneg (nonnegative t ht cs hc v hv) ht
  clear hc
  simp only [evalFrom, List.foldl_append, List.foldl_cons, List.foldl_nil] at *
  grind

end Ring

def atTwo (h : List Int) : Int := h.foldr (fun c b => c - 2*b) 0

theorem witnesses :
    atTwo [1,439,862,780,501,263,127,62,25,11,4,2] = -3109 ∧
    atTwo [1,439,862,780,501,263,128,62,25,11,4,2] = -3045 ∧
    atTwo [1,445,878,791,509,270,131,63,25,11,4,2] = -3113 ∧
    3109 > 3078 ∧ 3*(3130-3113) = 51 ∧
    (1565*16 - 3130*8 + 10955*4 - 13949*2 + 8982 : Int)*3130 =
      3113*1565*16 := by decide

theorem numericBounds :
    3^12 > 2^19 ∧ 3^13 > 2^20 ∧
    18000^12 < 7^12*(2^20-1)^7 ∧
    458611405174725*1000 ≤ 459070475650376*999 ∧
    (459070475650376-455124559934107)*25 < 10^14 ∧
    44885110*10^6 < 3^29 ∧ 2^29-3078 = 536867834 ∧
    2^96*1565*16*8^4 + 2^90*8^4*(1565+3130+10955+13949+8982) < 2^127 := by
  decide

end SunPoint.Edges

/-! ## Numerical inequalities used in the argument -/

namespace SunPoint.Numbers

theorem cutoff (n h : Int) (hn : 29 ≤ n) (hh : 0 ≤ h) (hh' : h ≤ 29) :
    0 ≤ n-h ∧ min (n-h) 29 = min (min n 58-h) 29 ∧
    (h ≥ 13 → n ≤ 41 → n-h < 29) := by omega

theorem primeConstants :
    29 * 693 > 20000 ∧ (29 * 694)^2 * 10 < 1791 * 2^29 ∧
    2305538 * (8*10^6 + 8*20126*1000 + 20126^2) < 166 * 8 * 10^12 ∧
    38*352*10^6*31*10000 < 256*693^3*2*29^3 ∧
    38*3*10^6*31*10000 < 3*693^3*2*29^3 ∧
    23170^2 ≤ 2^29 ∧ 2^29 < 23171^2 ∧ 116*3*10000 < 2*23170*100 ∧
    30000 + (256+2)*29 < 1400*29 := by decide +kernel

theorem recurrence :
    2*840896416^4 ≥ 10^36 ∧ 2*707106782^2 ≥ 10^18 ∧
    8*812252397^10 ≥ 10^90 ∧ 2*99^50 > 100^50 ∧ 100*3^56*10^18 < 8^56 ∧
    2305538*290 ≤ 670*10^6 ∧ 2305538*200 ≤ 154*3*10^6 ∧
    670000+154*2804 < 1110000 ∧ 12000000*10^8 < 111*45000^3 := by
  decide +kernel

theorem initialCaps :
    6195*3130 < 6261*3113 ∧ 3113*1000 < 995*3130 ∧
    51364764131*100000 < 97821*52513285735 ∧
    102737766207*100000 < 97821*105026571390 ∧
    15*10^9 < 2^34 ∧ 2^47 < 25*10^13 ∧
    978210000+12156000 < 990400000 := by decide +kernel

-- Cubic in lambda, scaled by 12520 * D^3.  The coefficient match is
-- independent of the domain restrictions.
theorem cubicExpansion (D x : Int) :
    1565*(8*D^3-8*(D-x)*D^2+14*(D-x)^2*D)-9458*(D-x)^3 =
    12452*D^3-2926*x*D^2-6464*x^2*D+9458*x^3 := by grind

theorem cubicCoefficients :
    3*12928 > 28374 ∧ 3*6464 > 9458 ∧
    12452*3130 = 12520*3113 ∧ 4*3130 = 12520 ∧
    2926*100000 + 6464 < 3130*100000 := by decide +kernel

theorem bridge :
    200000*1000 < 2001*99999 ∧ 8^12 > 100001*3^12 ∧
    2001*12+2000 < 26100 ∧ 261*1000000 < 262*(1000000-261) ∧
    9904*10^5 + 1696*29 + 116*262*10 = 990753104 ∧
    990753104*12520 + 3130*10000 < 12452*10^9 := by decide +kernel

theorem lastMargin : 2998931498 + 1000000 < 3000000000 := by decide +kernel

end SunPoint.Numbers
