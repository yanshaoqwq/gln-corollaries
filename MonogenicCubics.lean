import Init

/-!
# Two power bases in a cubic order

Section 7 of *Monogenic cubic fields ordered by discriminant*.
All coordinates refer to the same basis 1, α, α² with
α³ + aα² + bα + c = 0. We work over the integers, clearing the
denominators of the shift by m/n. Counts use lists without repetitions.

The theorem count_core_polynomials bounds the number of polynomials with a
second basis in the small-denominator range. Theorem count_core_power
uses prime power product data to make the loss in the count explicit.
No number field or asymptotic estimate is assumed.
-/

namespace MonogenicCubics

/-! ## From a change of basis to the signed equation (21) -/

/-- The monic polynomial of the first generator. -/
def cubic (a b c z : Int) : Int := z^3 + a*z^2 + b*z + c

/-- The value of n³ f(m/n), defined also at n = 0. -/
def normForm (a b c m n : Int) : Int :=
  m^3 + a*m^2*n + b*m*n^2 + c*n^3

/-- The linear coordinate of (r + sα + nα²)². -/
def squareLinear (a b c r s n : Int) : Int :=
  2*r*s - 2*b*s*n + (a*b - c)*n^2

/-- The quadratic coordinate of the same square. -/
def squareQuadratic (a b r s n : Int) : Int :=
  s^2 + 2*r*n - 2*a*s*n + (a^2 - b)*n^2

/-- Polynomial division gives all three coordinates, including the constant. -/
theorem square_reduction (a b c r s n z : Int) :
    (r + s*z + n*z^2)^2 =
      (r^2 - 2*c*s*n + a*c*n^2) + squareLinear a b c r s n * z +
      squareQuadratic a b r s n * z^2 + (2*s*n + n^2*(z-a))*cubic a b c z := by
  unfold squareLinear squareQuadratic cubic
  grind only

/-- Spanning by 1, β, β² in integral coordinates. The constant is free
because 1 is the first column. -/
def spans (a b c r s n : Int) : Prop :=
  ∀ x y : Int, ∃ u v : Int,
    s*u + squareLinear a b c r s n * v = x ∧
    n*u + squareQuadratic a b r s n * v = y

/-- The determinant drops the translation r and has m = s - na. -/
theorem determinant_norm (a b c r s n : Int) :
    s * squareQuadratic a b r s n - n * squareLinear a b c r s n =
      normForm a b c (s-n*a) n := by
  unfold squareLinear squareQuadratic normForm
  grind only

private theorem unit_of_product {d t : Int} (h : d*t = 1) : d = 1 ∨ d = -1 := by
  have hd : d.natAbs = 1 := by
    apply Nat.eq_one_of_dvd_one
    exact ⟨t.natAbs, by rw [← Int.natAbs_mul, h]; rfl⟩
  omega

private theorem spanning_criterion (s n l q : Int) :
    (∀ x y : Int, ∃ u v : Int, s*u + l*v = x ∧ n*u + q*v = y) ↔
    s*q - n*l = 1 ∨ s*q - n*l = -1 := by
  constructor
  · intro h
    obtain ⟨u, v, hu, hv⟩ := h 1 0
    obtain ⟨w, z, hw, hz⟩ := h 0 1
    apply unit_of_product (t := u*z - v*w)
    calc
      _ = (s*u+l*v)*(n*w+q*z) - (s*w+l*z)*(n*u+q*v) := by grind only
      _ = 1 := by rw [hu, hz, hw, hv]; decide
  · intro h x y
    have hs : (s*q - n*l)^2 = 1 := by
      rcases h with h | h <;> rw [h] <;> decide
    refine ⟨(s*q-n*l)*(q*x-l*y), (s*q-n*l)*(s*y-n*x), ?_, ?_⟩
    · calc
        _ = (s*q-n*l)^2*x := by grind only
        _ = x := by rw [hs, Int.one_mul]
    · calc
        _ = (s*q-n*l)^2*y := by grind only
        _ = y := by rw [hs, Int.one_mul]

/-- Equation (21) is both necessary and sufficient in the given order. -/
theorem spans_iff_signed_norm (a b c r s n : Int) :
    spans a b c r s n ↔
      normForm a b c (s-n*a) n = 1 ∨ normForm a b c (s-n*a) n = -1 := by
  unfold spans
  rw [spanning_criterion, determinant_norm]

/-- A spanning linear change is just translation and a possible sign. -/
theorem linear_generator (a b c r s : Int) :
    spans a b c r s 0 ↔ s = 1 ∨ s = -1 := by
  rw [spans_iff_signed_norm]
  have he : normForm a b c (s-0*a) 0 = s*s^2 := by unfold normForm; grind only
  rw [he]
  constructor
  · rintro (h | h)
    · exact unit_of_product h
    · exact unit_of_product (t := -(s^2)) (by rw [Int.mul_neg, h]; decide)
  · rintro (h | h) <;> rw [h] <;> decide

/-- Negating a generator to make n positive reverses the sign in (21). -/
theorem norm_neg (a b c m n : Int) :
    normForm a b c (-m) (-n) = -normForm a b c m n := by
  unfold normForm
  grind only

/-! ## The two congruence steps -/

/-- Equation (22), with the sign kept fixed. -/
def admissible (a e m n : Int) : Prop := n^2 ∣ m^3 + a*m^2*n - e

variable {a b c m n e : Int}

private theorem sign_square (he : e = 1 ∨ e = -1) : e*e = 1 := by
  rcases he with h | h <;> rw [h] <;> decide

/-- Reduction modulo n² loses the last two terms of the norm. -/
theorem norm_admissible (h : normForm a b c m n = e) : admissible a e m n := by
  refine ⟨-(b*m+c*n), ?_⟩
  rw [← h]
  unfold normForm
  grind only

/-- The inverse e m² modulo n follows from (22), even for n = 1. -/
theorem inverse_from_admissible (he : e = 1 ∨ e = -1) (h : admissible a e m n) :
    ∃ t : Int, m*(e*m^2) = 1 + n*t := by
  obtain ⟨q, hq⟩ := h
  refine ⟨e*(n*q-a*m^2), ?_⟩
  calc
    _ = e*e + e*(m^3+a*m^2*n-e) - e*a*m^2*n := by grind only
    _ = _ := by rw [sign_square he, hq]; grind only

/-- Every admissible m extends to at least one pair b,c. -/
theorem admissible_iff_completion (he : e = 1 ∨ e = -1) :
    admissible a e m n ↔ ∃ b c, normForm a b c m n = e := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := inverse_from_admissible he h
    obtain ⟨q, hq⟩ := h
    refine ⟨-q*(e*m^2), q*t, ?_⟩
    unfold normForm
    calc
      _ = e + (m^3+a*m^2*n-e) - n^2*q*(m*(e*m^2)) + q*t*n^3 := by grind only
      _ = e := by rw [ht, hq]; grind only
  · rintro ⟨b, c, h⟩
    exact norm_admissible h

/-- For the actual m, all completions occupy a single progression.
The step in b is n and c changes by -m at each step. -/
theorem completion_line (hn : n ≠ 0) (he : e = 1 ∨ e = -1)
    (h : normForm a b c m n = e) (b' c' : Int) :
    normForm a b' c' m n = e ↔ ∃ k : Int, b' = b+n*k ∧ c' = c-m*k := by
  constructor
  · intro h'
    obtain ⟨t, ht⟩ := inverse_from_admissible he (norm_admissible h)
    have hz : m*(b'-b) = n*(c-c') := by
      apply Int.eq_of_mul_eq_mul_left (Int.pow_ne_zero (m := 2) hn)
      calc
        _ = normForm a b' c' m n - normForm a b c m n + n^2*(n*(c-c')) := by
          unfold normForm
          grind only
        _ = _ := by rw [h, h']; grind only
    let k := (e*m^2)*(c-c') - t*(b'-b)
    have hk : b'-b = n*k := by
      calc
        _ = (m*(e*m^2)-n*t)*(b'-b) := by rw [ht]; grind only
        _ = (e*m^2)*(m*(b'-b)) - n*t*(b'-b) := by grind only
        _ = _ := by rw [hz]; unfold k; grind only
    refine ⟨k, by omega, ?_⟩
    apply Int.eq_of_mul_eq_mul_left hn
    rw [hk] at hz
    grind only
  · rintro ⟨k, rfl, rfl⟩
    rw [← h]
    unfold normForm
    grind only

/-- The linear congruence for a lift m + kn, where q records the
integer quotient (m³ + am²n - e)/n. -/
theorem lift_iff (hn : n ≠ 0) {q : Int} (hq : m^3+a*m^2*n-e = n*q) (k : Int) :
    admissible a e (m+n*k) n ↔ n ∣ q + 3*m^2*k := by
  let t := 3*m*k^2 + n*k^3 + 2*a*m*k + a*n*k^2
  have hexp : (m+n*k)^3 + a*(m+n*k)^2*n - e = n*(q+3*m^2*k) + n^2*t := by
    calc
      _ = (m^3+a*m^2*n-e) + n*(3*m^2*k) + n^2*t := by unfold t; grind only
      _ = _ := by rw [hq]; grind only
  unfold admissible
  rw [hexp]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u-t, Int.eq_of_mul_eq_mul_left hn ?_⟩
    grind only
  · rintro ⟨u, hu⟩
    exact ⟨u+t, by rw [hu]; grind only⟩

/-- Two admissible lifts of one residue modulo n agree after tripling
modulo n². This argument allows 3 to divide n. -/
theorem triple_lift (hn : n ≠ 0) (he : e = 1 ∨ e = -1)
    {m' : Int} (h : admissible a e m n) (h' : admissible a e m' n)
    (hm : n ∣ m'-m) : n^2 ∣ 3*(m'-m) := by
  obtain ⟨k, hk⟩ := hm
  rw [show m' = m+n*k by omega] at h'
  obtain ⟨u, hu⟩ := inverse_from_admissible he h
  obtain ⟨q, hq⟩ := h
  have hbase : m^3+a*m^2*n-e = n*(n*q) := by rw [hq]; grind only
  obtain ⟨v, hv⟩ := (lift_iff hn hbase k).mp h'
  have hv' : 3*m^2*k = n*(v-q) := by rw [Int.mul_sub]; omega
  have hi : m^2*(m*e) = 1+n*u := by rw [← hu]; grind only
  refine ⟨(v-q)*(m*e)-3*k*u, ?_⟩
  calc
    _ = n*(3*m^2*k)*(m*e) - n*(3*k)*(m^2*(m*e)-1) := by rw [hk]; grind only
    _ = _ := by rw [hi, hv']; grind only

/-! ## Counting separated integer values -/

variable {α : Type}

private theorem nodup_image {β : Type} {xs : List α} (h : xs.Nodup) (f : α → β)
    (hi : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro hx
      obtain ⟨y, hy, he⟩ := List.mem_map.mp hx
      have := hi y (by simp [hy]) x (by simp) he
      exact h.1 (this ▸ hy)
    · exact ih h.2 (fun u hu v hv => hi u (by simp [hu]) v (by simp [hv]))

/-- Count by disjoint bins of width d, retaining both endpoints. -/
private theorem packing [DecidableEq α] {xs : List α} (h : xs.Nodup) (f : α → Int)
    (lo : Int) (width d : Nat) (hd : 0 < d)
    (hr : ∀ x ∈ xs, lo ≤ f x ∧ f x ≤ lo + width)
    (hs : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → d ≤ (f x - f y).natAbs) :
    xs.length * d ≤ d + width := by
  let g := fun x => (f x - lo).toNat
  let bin := fun x => g x / d
  have hi : (xs.map bin).Nodup := by
    apply nodup_image h
    intro x hx y hy he
    apply Decidable.byContradiction
    intro hne
    have hxy := hs x hx y hy hne
    have hxr := hr x hx
    have hyr := hr y hy
    have hxe := Nat.mod_add_div (g x) d
    have hye := Nat.mod_add_div (g y) d
    have hxm := Nat.mod_lt (g x) hd
    have hym := Nat.mod_lt (g y) hd
    unfold bin at he
    rw [he] at hxe
    unfold g at *
    omega
  have hsub : xs.map bin ⊆ List.range (width / d + 1) := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hj
    apply List.mem_range.mpr
    apply Nat.lt_succ_of_le
    have := hr x hx
    exact Nat.div_le_div_right (show g x ≤ width by unfold g; omega)
  have hl := hi.length_le_of_subset hsub
  rw [List.length_map, List.length_range] at hl
  calc
    _ ≤ (width / d + 1) * d := Nat.mul_le_mul_right d hl
    _ = d + d * (width / d) := by grind only
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_div_le width d) _

private theorem gap_of_dvd {d x : Int} (hd : d ∣ x) (hx : x ≠ 0) :
    d.natAbs ≤ x.natAbs := by
  obtain ⟨k, rfl⟩ := hd
  apply Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hx))
  exact ⟨k.natAbs, Int.natAbs_mul d k⟩

/-- At most three representatives in [0,n²) above one fixed class mod n.
No condition on the prime divisors of n is needed. -/
theorem at_most_three_lifts {N : Nat} (hN : 0 < N) (he : e = 1 ∨ e = -1)
    (r : Int) (xs : List Int) (hd : xs.Nodup)
    (h : ∀ x ∈ xs, 0 ≤ x ∧ x < (N : Int)^2 ∧ (N : Int) ∣ x-r ∧ admissible a e x N) :
    xs.length ≤ 3 := by
  have hp := Nat.pow_pos (n := 2) hN
  have hp' : ((N^2 : Nat) : Int) = (N : Int)^2 := Int.natCast_pow N 2
  have hcnt : xs.length * N^2 ≤ N^2 + (3*N^2-1) := by
    apply packing hd (fun x => 3*x) 0 _ _ hp
    · intro x hx
      have := h x hx
      omega
    · intro x hx y hy hne
      obtain ⟨_, _, hdx, hx'⟩ := h x hx
      obtain ⟨_, _, hdy, hy'⟩ := h y hy
      have hdiv : (N : Int) ∣ x-y := by
        rw [show x-y = (x-r)-(y-r) by omega]
        exact Int.dvd_sub hdx hdy
      have hl := triple_lift (by omega) he hy' hx' hdiv
      rw [Int.mul_sub] at hl
      have hg := gap_of_dvd hl (by omega)
      rw [Int.natAbs_pow, Int.natAbs_natCast] at hg
      exact hg
  apply Decidable.byContradiction
  intro hn
  have := Nat.mul_le_mul_right (N^2) (show 4 ≤ xs.length by omega)
  omega

/-! ## The discriminant after translation -/

/-- Discriminant in the three nonleading coefficients. -/
def disc (a b c : Int) : Int :=
  a^2*b^2 - 4*b^3 - 4*a^3*c - 27*c^2 + 18*a*b*c

/-- W = nw in the notation of §7. -/
def shiftW (a m n : Int) : Int := 3*m + a*n

/-- V = n²v in the notation of §7. -/
def shiftV (a b m n : Int) : Int := 3*m^2 + 2*a*m*n + b*n^2

/-- Expand n³ f((z+m)/n) using the homogeneous form. -/
theorem shift_norm (a b c m n z : Int) :
    normForm a b c (z+m) n =
      cubic (shiftW a m n) (shiftV a b m n) (normForm a b c m n) z := by
  unfold normForm cubic shiftW shiftV
  grind only

/-- The identity used to isolate the two possible intervals in (23). -/
theorem shift_discriminant (a b c m n : Int) :
    let W := shiftW a m n
    let V := shiftV a b m n
    let E := normForm a b c m n
    V^2*(W^2-4*V) - 4*W^3*E - 27*E^2 + 18*W*V*E = n^6*disc a b c := by
  unfold shiftW shiftV normForm disc
  grind only

private theorem main_term_bound (W V E D : Int) (T : Nat)
    (h : V^2*(W^2-4*V) - 4*W^3*E - 27*E^2 + 18*W*V*E = D) (he : E.natAbs = 1)
    (hd : D.natAbs ≤ T) (hw : W.natAbs^3 ≤ T) (hv : W.natAbs*V.natAbs ≤ T)
    (ht : 1 ≤ T) :
    V.natAbs^2 * (W^2-4*V).natAbs ≤ 50*T := by
  have hx : V^2*(W^2-4*V) = D + 4*W^3*E + 27*E^2 - 18*W*V*E := by omega
  have ha := Int.natAbs_sub_le (D + 4*W^3*E + 27*E^2) (18*W*V*E)
  have hb := Int.natAbs_add_le (D + 4*W^3*E) (27*E^2)
  have hc := Int.natAbs_add_le D (4*W^3*E)
  have h1 : (4*W^3*E).natAbs = 4*W.natAbs^3 := by
    simp [Int.natAbs_mul, Int.natAbs_pow, he]
  have h2 : (27*E^2).natAbs = 27 := by simp [Int.natAbs_mul, Int.natAbs_pow, he]
  have h3 : (18*W*V*E).natAbs = 18*(W.natAbs*V.natAbs) := by
    simp [Int.natAbs_mul, he, Nat.mul_assoc]
  rw [← Int.natAbs_pow, ← Int.natAbs_mul, hx]
  omega

/-- Put H = nR with R² the height scale U. The error terms in the
shifted discriminant cost at most 49 H⁶ for a signed norm. -/
theorem discriminant_product {N R : Nat} (hN : 0 < N) (hR : 0 < R)
    (he : e = 1 ∨ e = -1) (h : normForm a b c m N = e)
    (hd : (disc a b c).natAbs ≤ R^6)
    (hw : (shiftW a m N).natAbs ≤ N*R^2)
    (hv : (shiftV a b m N).natAbs ≤ N^2*R^4) :
    (shiftV a b m N).natAbs^2 * ((shiftW a m N)^2-4*shiftV a b m N).natAbs ≤
      50*(N*R)^6 := by
  apply main_term_bound _ _ _ _ _ (shift_discriminant a b c m N)
  · rw [h]
    omega
  · rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Nat.mul_pow]
    exact Nat.mul_le_mul_left _ hd
  · calc
      _ ≤ (N*R^2)^3 := Nat.pow_le_pow_left hw 3
      _ = N^3*R^6 := by grind only
      _ ≤ N^6*R^6 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hN (by decide))
      _ = _ := by grind only
  · calc
      _ ≤ N*R^2*(N^2*R^4) := Nat.mul_le_mul hw hv
      _ = N^3*R^6 := by grind only
      _ ≤ N^6*R^6 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hN (by decide))
      _ = _ := by grind only
  · exact Nat.pow_pos (Nat.mul_pos hN hR)

private theorem short_side {B D H w : Nat} (h : B^2*D ≤ 50*H^6)
    (hw : w^2 ≤ D + 4*B) :
    min B D ≤ 4*H^2 ∧ min B D * w ≤ 16*H^3 := by
  let t := min B D
  have hb : t ≤ B := Nat.min_le_left _ _
  have hd : t ≤ D := Nat.min_le_right _ _
  have htd : t^2*D ≤ B^2*D := Nat.mul_le_mul_right D (Nat.pow_le_pow_left hb _)
  have htb : t^2*B ≤ B^2*D := by
    calc
      _ = t*B*t := by grind only
      _ ≤ B*B*D := Nat.mul_le_mul (Nat.mul_le_mul_right B hb) hd
      _ = _ := by grind only
  constructor
  · have hc : t^3 ≤ (4*H^2)^3 := by
      calc
        _ = t^2*t := by grind only
        _ ≤ t^2*D := Nat.mul_le_mul_left _ hd
        _ ≤ 64*H^6 := by omega
        _ = _ := by grind only
    exact Nat.le_of_not_lt (fun hlt =>
      Nat.not_le_of_gt (Nat.pow_lt_pow_left hlt (by decide : 3 ≠ 0)) hc)
  · have hs : (t*w)^2 ≤ (16*H^3)^2 := by
      calc
        _ = t^2*w^2 := by grind only
        _ ≤ t^2*(D+4*B) := Nat.mul_le_mul_left _ hw
        _ = t^2*D+4*(t^2*B) := by grind only
        _ ≤ 256*H^6 := by omega
        _ = _ := by grind only
    rw [Nat.pow_two, Nat.pow_two (16*H^3)] at hs
    exact Nat.mul_self_le_mul_self_iff.mp hs

/-- A denominator-free version of (23). At least one of the distances
to the two centers, with the second multiplied by four, is small.
The same estimate covers both sides of |W| = H. -/
theorem two_windows {W V : Int} {H : Nat}
    (hp : V.natAbs^2*(W^2-4*V).natAbs ≤ 50*H^6) :
    min V.natAbs (W^2-4*V).natAbs * max H W.natAbs ≤ 16*H^3 := by
  have hw : W.natAbs^2 ≤ (W^2-4*V).natAbs + 4*V.natAbs := by
    have hu := Int.natAbs_add_le (W^2-4*V) (4*V)
    rw [Int.sub_add_cancel, Int.natAbs_pow, Int.natAbs_mul] at hu
    exact hu
  obtain ⟨hb, hd⟩ := short_side hp hw
  cases Nat.le_total H W.natAbs with
  | inl h => rwa [Nat.max_eq_right h]
  | inr h =>
    rw [Nat.max_eq_left h]
    calc
      _ ≤ 4*H^2*H := Nat.mul_le_mul_right _ hb
      _ = 4*H^3 := by grind only
      _ ≤ _ := by omega

/-! ## A finite count for fixed m -/

/-- A potential witness for one choice of a, n and sign. -/
structure Witness where
  m : Int
  b : Int
  c : Int
  deriving DecidableEq

/-- A common scale R² absorbs the absolute constants in §7. -/
def InBox (a e : Int) (N R : Nat) (x : Witness) : Prop :=
  normForm a x.b x.c x.m N = e ∧
  (disc a x.b x.c).natAbs ≤ R^6 ∧
  (shiftW a x.m N).natAbs ≤ N*R^2 ∧
  (shiftV a x.b x.m N).natAbs ≤ N^2*R^4

variable {N R s : Nat}

private theorem v_gap (hN : 0 < N) (he : e = 1 ∨ e = -1)
    {x y : Witness} (hx : normForm a x.b x.c m N = e)
    (hy : normForm a y.b y.c m N = e) (hm : x.m = y.m) (hne : x ≠ y) :
    N^3 ≤ (shiftV a x.b m N - shiftV a y.b m N).natAbs := by
  have hn : (N : Int) ≠ 0 := by omega
  obtain ⟨k, hb, hc⟩ := (completion_line hn he hy x.b x.c).mp hx
  have hk : k ≠ 0 := by
    intro hz
    rw [hz, Int.mul_zero, Int.add_zero] at hb
    rw [hz, Int.mul_zero, Int.sub_zero] at hc
    cases x
    cases y
    simp_all
  have hdiff : shiftV a x.b m N - shiftV a y.b m N = (N : Int)^3*k := by
    unfold shiftV
    rw [hb]
    grind only
  rw [hdiff]
  have hg := gap_of_dvd (d := (N : Int)^3) (x := (N : Int)^3*k)
    ⟨k, rfl⟩ (Int.mul_ne_zero (Int.pow_ne_zero hn) hk)
  rwa [Int.natAbs_pow, Int.natAbs_natCast] at hg

private theorem partition_length (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  simpa only [List.length_append] using (List.filter_append_perm p xs).length_eq

private theorem count_window [DecidableEq α] {xs : List α} (hd : xs.Nodup)
    (f : α → Int) {d B : Nat} (hdp : 0 < d) (hs : 0 < s)
    (hb : ∀ x ∈ xs, (f x).natAbs * s ≤ B)
    (hg : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → d ≤ (f x - f y).natAbs) :
    xs.length * d * s ≤ d*s + 2*B := by
  have hw : xs.length * d ≤ d + 2*(B/s) := by
    apply packing hd f (-(↑(B/s) : Int)) _ _ hdp _ hg
    intro x hx
    have := (Nat.le_div_iff_mul_le hs).mpr (hb x hx)
    omega
  have hr := Nat.mul_div_le B s
  calc
    _ ≤ (d + 2*(B/s))*s := Nat.mul_le_mul_right _ hw
    _ = d*s + 2*(s*(B/s)) := by grind only
    _ ≤ _ := by omega

/-- At fixed m, let s be a positive integer with s n R ≤ max(n R, |W|).
Count both windows, including a possible singleton in each. -/
theorem count_fixed_m (hN : 0 < N) (hR : 0 < R) (he : e = 1 ∨ e = -1)
    (hs : 0 < s) (hw : s*(N*R) ≤ max (N*R) (shiftW a m N).natAbs)
    (xs : List Witness) (hd : xs.Nodup) (hx : ∀ x ∈ xs, x.m = m ∧ InBox a e N R x) :
    xs.length * (N*s) ≤ 2*(N*s) + 64*R^2 := by
  let W := shiftW a m N
  let V := fun x : Witness => shiftV a x.b m N
  let Q := fun x => W^2-4*V x
  let p := fun x => decide ((V x).natAbs ≤ (Q x).natAbs)
  have hf : ∀ x ∈ xs, normForm a x.b x.c m N = e := by
    intro x hx'
    obtain ⟨hm, hh⟩ := hx x hx'
    rw [← hm]
    exact hh.1
  have hm : ∀ x ∈ xs, min (V x).natAbs (Q x).natAbs * s ≤ 16*(N*R)^2 := by
    intro x hx'
    obtain ⟨hm, h, hD, hW, hV⟩ := hx x hx'
    rw [hm] at h hW hV
    have ht := two_windows (discriminant_product hN hR he h hD hW hV)
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hN hR)
    calc
      _ = min (V x).natAbs (Q x).natAbs * (s*(N*R)) := by grind only
      _ ≤ min (V x).natAbs (Q x).natAbs * max (N*R) W.natAbs := Nat.mul_le_mul_left _ hw
      _ ≤ 16*(N*R)^3 := ht
      _ = _ := by grind only
  have hg : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → N^3 ≤ (V x-V y).natAbs := by
    intro x h1 y h2 hne
    exact v_gap hN he (hf x h1) (hf y h2) ((hx x h1).1.trans (hx y h2).1.symm) hne
  have hc₁ : (xs.filter p).length * N^3 * s ≤ N^3*s + 2*(16*(N*R)^2) := by
    apply count_window (hd.sublist List.filter_sublist) V (Nat.pow_pos hN) hs
    · intro x hx'
      obtain ⟨hx', hp⟩ := List.mem_filter.mp hx'
      have h := hm x hx'
      rw [Nat.min_eq_left (of_decide_eq_true hp)] at h
      exact h
    · intro x hx' y hy'
      exact hg x (List.mem_filter.mp hx').1 y (List.mem_filter.mp hy').1
  have hc₂ : (xs.filter (fun x => !p x)).length * N^3 * s ≤ N^3*s + 2*(16*(N*R)^2) := by
    apply count_window (hd.sublist List.filter_sublist) Q (Nat.pow_pos hN) hs
    · intro x hx'
      obtain ⟨hx', hp⟩ := List.mem_filter.mp hx'
      have h := hm x hx'
      have hlt : (Q x).natAbs < (V x).natAbs := by simpa [p] using hp
      rw [Nat.min_eq_right (Nat.le_of_lt hlt)] at h
      exact h
    · intro x hx' y hy' hne
      have h := hg x (List.mem_filter.mp hx').1 y (List.mem_filter.mp hy').1 hne
      have heq : Q x-Q y = -(4*(V x-V y)) := by unfold Q; grind only
      rw [heq, Int.natAbs_neg, Int.natAbs_mul]
      change N^3 ≤ 4*(V x-V y).natAbs
      omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := 2) hN)
  calc
    _ = xs.length * N^3 * s := by grind only
    _ ≤ 2*(N^3*s) + 64*(N*R)^2 := by
      rw [← partition_length p xs, Nat.add_mul, Nat.add_mul]
      omega
    _ = _ := by grind only

/-! ## Summation over one residue class modulo n

The factor 3 in W absorbs the possible three lifts of (22).
It suffices to use spacing n² in W throughout a single class modulo n.
-/

private def Row (a e r : Int) (N : Nat) (m : Int) : Prop :=
  (N : Int) ∣ m-r ∧ admissible a e m N

private theorem count_rows (hN : 0 < N) (he : e = 1 ∨ e = -1)
    {r : Int} {B : Nat} {ms : List Int} (hd : ms.Nodup)
    (hr : ∀ m ∈ ms, Row a e r N m ∧ (shiftW a m N).natAbs ≤ N*B) :
    ms.length*N ≤ N + 2*B := by
  have hw : ms.length * N^2 ≤ N^2 + 2*(N*B) := by
    apply packing hd (fun m => shiftW a m N) (-(↑(N*B) : Int)) _ _ (Nat.pow_pos hN)
    · intro m hm
      have := (hr m hm).2
      omega
    · intro x hx y hy hne
      obtain ⟨⟨hdx, hx'⟩, _⟩ := hr x hx
      obtain ⟨⟨hdy, hy'⟩, _⟩ := hr y hy
      have hdiv : (N : Int) ∣ x-y := by
        rw [show x-y = (x-r)-(y-r) by omega]
        exact Int.dvd_sub hdx hdy
      have hl := triple_lift (by omega) he hy' hx' hdiv
      rw [show 3*(x-y) = shiftW a x N - shiftW a y N by unfold shiftW; omega] at hl
      have hg := gap_of_dvd hl (by unfold shiftW; omega)
      rw [Int.natAbs_pow, Int.natAbs_natCast] at hg
      exact hg
  apply Nat.le_of_mul_le_mul_left _ hN
  calc
    _ = ms.length * N^2 := by grind only
    _ ≤ N^2 + 2*(N*B) := hw
    _ = _ := by grind only

private theorem rows_times_width (hN : 0 < N) (hR : 0 < R)
    (he : e = 1 ∨ e = -1) (hs : 0 < s)
    (ms : List Int) (hw : ∀ m ∈ ms, s*(N*R) ≤ max (N*R) (shiftW a m N).natAbs)
    (xs : List Witness) (hd : xs.Nodup)
    (hx : ∀ x ∈ xs, x.m ∈ ms ∧ InBox a e N R x) :
    xs.length * (N*s) ≤ ms.length * (2*(N*s) + 64*R^2) := by
  induction ms generalizing xs with
  | nil =>
    cases xs with
    | nil => simp
    | cons x xs => exact False.elim (List.not_mem_nil (hx x (by simp)).1)
  | cons m ms ih =>
    let p := fun x : Witness => decide (x.m = m)
    have hu := count_fixed_m hN hR he hs (hw m (by simp)) (xs.filter p)
      (hd.sublist List.filter_sublist) (by
        intro x h
        obtain ⟨h, hp⟩ := List.mem_filter.mp h
        exact ⟨of_decide_eq_true hp, (hx x h).2⟩)
    have hv := ih (fun y hy => hw y (by simp [hy])) (xs.filter fun x => !p x)
      (hd.sublist List.filter_sublist) (by
        intro x h
        obtain ⟨h, hp⟩ := List.mem_filter.mp h
        obtain ⟨hm, hh⟩ := hx x h
        have hn : x.m ≠ m := by simpa [p] using hp
        exact ⟨(List.mem_cons.mp hm).resolve_left hn, hh⟩)
    rw [← partition_length p xs, Nat.add_mul, List.length_cons, Nat.succ_mul]
    omega

/-- One band has an endpoint cost per occupied row and an additional
geometric term coming from the first row of the progression. -/
private theorem band (hN : 0 < N) (hR : 0 < R)
    (he : e = 1 ∨ e = -1) (hs : 0 < s) {r : Int}
    {ms : List Int} (hm : ms.Nodup)
    (hr : ∀ m ∈ ms, Row a e r N m ∧ (shiftW a m N).natAbs ≤ N*(2*R*s))
    (hw : ∀ m ∈ ms, s*(N*R) ≤ max (N*R) (shiftW a m N).natAbs)
    {xs : List Witness} (hd : xs.Nodup)
    (hx : ∀ x ∈ xs, x.m ∈ ms ∧ InBox a e N R x) :
    N^2*xs.length*s ≤ 2*N^2*ms.length*s + 64*N*R^2 + 256*s*R^3 := by
  have hf := rows_times_width hN hR he hs ms hw xs hd hx
  have hl := count_rows hN he hm hr
  calc
    _ = xs.length * (N*s) * N := by grind only
    _ ≤ ms.length * (2*(N*s) + 64*R^2) * N := Nat.mul_le_mul_right _ hf
    _ = 2*N^2*ms.length*s + ms.length*N*(64*R^2) := by grind only
    _ ≤ 2*N^2*ms.length*s + (N + 2*(2*R*s))*(64*R^2) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _
    _ = _ := by grind only

-- Carry the remaining geometric tail on the left. Splitting the row
-- list at the same threshold as the witnesses pays for each row once.
private theorem dyadic_count (hN : 0 < N) (hR : 0 < R) (he : e = 1 ∨ e = -1)
    {r : Int} (k : Nat) {ms : List Int} (hm : ms.Nodup)
    (hr : ∀ m ∈ ms, Row a e r N m ∧ (shiftW a m N).natAbs ≤ N*(R*2^k))
    {xs : List Witness} (hd : xs.Nodup)
    (hx : ∀ x ∈ xs, x.m ∈ ms ∧ InBox a e N R x) :
    N^2*xs.length*2^k + 128*N*R^2 ≤
      (2*N^2*ms.length + 192*N*R^2 + 256*(k+1)*R^3)*2^k := by
  induction k generalizing ms xs with
  | zero =>
    have hh := band hN hR he (s := 1) (by decide) (r := r) hm (by
      intro m h
      obtain ⟨hu, hv⟩ := hr m h
      refine ⟨hu, Nat.le_trans hv ?_⟩
      apply Nat.mul_le_mul_left
      simp
      omega) (by
      intro m _
      rw [Nat.one_mul]
      exact Nat.le_max_left _ _) hd hx
    simp only [Nat.pow_zero, Nat.mul_one] at hh ⊢
    calc
      _ ≤ 2*N^2*ms.length + 64*N*R^2 + 256*R^3 + 128*N*R^2 :=
        Nat.add_le_add_right hh _
      _ = _ := by grind only
  | succ k ih =>
    let p := fun m => decide ((shiftW a m N).natAbs ≤ N*(R*2^k))
    let q := fun x : Witness => p x.m
    have inner := ih (ms := ms.filter p) (hm.sublist List.filter_sublist) (by
      intro m h
      obtain ⟨h, hp⟩ := List.mem_filter.mp h
      exact ⟨(hr m h).1, of_decide_eq_true hp⟩)
      (xs := xs.filter q) (hd.sublist List.filter_sublist) (by
        intro x h
        obtain ⟨h, hp⟩ := List.mem_filter.mp h
        exact ⟨List.mem_filter.mpr ⟨(hx x h).1, hp⟩, (hx x h).2⟩)
    have outer := band hN hR he (s := 2^k) (Nat.pow_pos (by decide)) (r := r)
      (ms := ms.filter (fun m => !p m)) (hm.sublist List.filter_sublist) (by
        intro m h
        have hu := hr m (List.mem_filter.mp h).1
        rw [show 2*R*2^k = R*2^(k+1) by rw [Nat.pow_succ]; grind only]
        exact hu) (by
        intro m h
        have hp : N*(R*2^k) < (shiftW a m N).natAbs := by
          simpa [p] using (List.mem_filter.mp h).2
        rw [show 2^k*(N*R) = N*(R*2^k) by grind only]
        exact Nat.le_trans (Nat.le_of_lt hp) (Nat.le_max_right _ _))
      (xs := xs.filter (fun x => !q x)) (hd.sublist List.filter_sublist) (by
        intro x h
        obtain ⟨h, hp⟩ := List.mem_filter.mp h
        exact ⟨List.mem_filter.mpr ⟨(hx x h).1, hp⟩, (hx x h).2⟩)
    rw [← partition_length p ms, ← partition_length q xs, Nat.pow_succ 2 k]
    apply Nat.le_of_add_le_add_right (b := 128*N*R^2)
    calc
      _ = 2*((N^2*(xs.filter q).length*2^k + 128*N*R^2) +
          N^2*(xs.filter (fun x => !q x)).length*2^k) := by grind only
      _ ≤ 2*((2*N^2*(ms.filter p).length + 192*N*R^2 + 256*(k+1)*R^3)*2^k +
          (2*N^2*(ms.filter (fun m => !p m)).length*2^k + 64*N*R^2 + 256*2^k*R^3)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add inner outer)
      _ = _ := by grind only

private theorem distinct_rows (xs : List Witness) :
    ∃ ms : List Int, ms.Nodup ∧ (∀ m, m ∈ ms ↔ ∃ x ∈ xs, x.m = m) := by
  induction xs with
  | nil => exact ⟨[], List.nodup_nil, by simp⟩
  | cons x xs ih =>
    obtain ⟨ms, hd, hm⟩ := ih
    by_cases hx : x.m ∈ ms
    · refine ⟨ms, hd, ?_⟩
      intro m
      constructor
      · intro h
        obtain ⟨y, hy, rfl⟩ := (hm m).mp h
        exact ⟨y, by simp [hy], rfl⟩
      · rintro ⟨y, hy, rfl⟩
        rcases List.mem_cons.mp hy with rfl | h
        · exact hx
        · exact (hm _).mpr ⟨y, h, rfl⟩
    · refine ⟨x.m :: ms, List.nodup_cons.mpr ⟨hx, hd⟩, ?_⟩
      intro m
      rw [List.mem_cons, hm]
      constructor
      · rintro (rfl | ⟨y, hy, rfl⟩)
        · exact ⟨x, by simp, rfl⟩
        · exact ⟨y, by simp [hy], rfl⟩
      · rintro ⟨y, hy, rfl⟩
        rcases List.mem_cons.mp hy with rfl | h
        · exact Or.inl rfl
        · exact Or.inr ⟨y, h, rfl⟩

/-- Numerator of the bound per class, with denominator n². -/
def classBudget (N R : Nat) : Nat :=
  2*N^2 + 196*N*R^2 + 256*(R.log2+2)*R^3

/-- The estimate following (23), for an entire residue class modulo n.
Here U is on the scale of R². No condition on the relative sizes
of n and R is required. -/
theorem count_one_class (hN : 0 < N) (hR : 0 < R) (he : e = 1 ∨ e = -1)
    (r : Int) (xs : List Witness) (hd : xs.Nodup)
    (hx : ∀ x ∈ xs, (N : Int) ∣ x.m-r ∧ InBox a e N R x) :
    N^2 * xs.length ≤ classBudget N R := by
  obtain ⟨ms, hm, hms⟩ := distinct_rows xs
  have hr : ∀ m ∈ ms, Row a e r N m ∧ (shiftW a m N).natAbs ≤ N*R^2 := by
    intro m h
    obtain ⟨x, hx₀, rfl⟩ := (hms m).mp h
    obtain ⟨hdiv, hf, _, hw, _⟩ := hx x hx₀
    exact ⟨⟨hdiv, norm_admissible hf⟩, hw⟩
  have hm' := count_rows hN he hm hr
  let k := R.log2+1
  have hk : R ≤ 2^k := Nat.le_of_lt Nat.lt_log2_self
  have hb := dyadic_count hN hR he (r := r) k hm (by
    intro m h
    obtain ⟨hu, hv⟩ := hr m h
    rw [Nat.pow_two] at hv
    exact ⟨hu, Nat.le_trans hv (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hk))⟩)
    hd (fun x h => ⟨(hms _).mpr ⟨x, h, rfl⟩, (hx x h).2⟩)
  have hc : 2*N^2*ms.length ≤ 2*N^2 + 4*N*R^2 := by
    calc
      _ = 2*N*(ms.length*N) := by grind only
      _ ≤ 2*N*(N+2*R^2) := Nat.mul_le_mul_left _ hm'
      _ = _ := by grind only
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := k) (by decide : 0 < 2))
  calc
    _ ≤ N^2*xs.length*2^k + 128*N*R^2 := by rw [Nat.mul_comm (2^k)]; exact Nat.le_add_right _ _
    _ ≤ _ := hb
    _ ≤ (2*N^2 + 4*N*R^2 + 192*N*R^2 + 256*(k+1)*R^3)*2^k :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.add_le_add_right hc _) _)
    _ = _ := by unfold classBudget k; grind only

/-- Canonical representatives of the possible residues m modulo N
before lifting. -/
def cubeRoots (e : Int) (N : Nat) : List Nat :=
  (List.range N).filter fun r => decide ((N : Int) ∣ (r : Int)^3-e)

private theorem residue_root (hN : 0 < N) (hdiv : (N : Int) ∣ m^3-e) :
    (m % (N : Int)).toNat ∈ cubeRoots e N := by
  let r := m % (N : Int)
  have hr : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr' : r < (N : Int) := Int.emod_lt_of_pos _ (by omega)
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (show r.toNat < N by omega), decide_eq_true ?_⟩
  change (N : Int) ∣ (r.toNat : Int)^3-e
  rw [Int.toNat_of_nonneg hr]
  have hmr : m-r = (N : Int)*(m/N) := by
    have := Int.emod_add_mul_ediv m N
    unfold r
    omega
  have hdiff : (N : Int) ∣ m^3-r^3 := by
    rw [show m^3-r^3 = (m-r)*(m^2+m*r+r^2) by grind only]
    exact Int.dvd_mul_of_dvd_left ⟨_, hmr⟩
  rw [show r^3-e = (m^3-e)-(m^3-r^3) by omega]
  exact Int.dvd_sub hdiv hdiff

private theorem root_mem (hN : 0 < N) (h : admissible a e m N) :
    (m % (N : Int)).toNat ∈ cubeRoots e N := by
  have hdiv : (N : Int) ∣ m^3-e := by
    obtain ⟨q, hq⟩ := h
    refine ⟨N*q-a*m^2, ?_⟩
    rw [Int.mul_sub, ← Int.mul_assoc, ← show (N : Int)^2 = N*(N : Int) by grind only,
      ← hq, show (N : Int)*(a*m^2) = a*m^2*N by grind only]
    omega
  exact residue_root hN hdiv

/-- Sum over the residue classes at a fixed positive denominator and sign.
The residue count refers to the original modulus N, before (22). -/
theorem count_denominator (hN : 0 < N) (hR : 0 < R) (he : e = 1 ∨ e = -1)
    (xs : List Witness) (hd : xs.Nodup) (hx : ∀ x ∈ xs, InBox a e N R x) :
    N^2 * xs.length ≤ (cubeRoots e N).length * classBudget N R := by
  let res := fun x : Witness => (x.m % (N : Int)).toNat
  have hu : ∀ x ∈ xs, res x ∈ cubeRoots e N :=
    fun x h => root_mem hN (norm_admissible (hx x h).1)
  generalize cubeRoots e N = roots at hu ⊢
  induction roots generalizing xs with
  | nil =>
    cases xs with
    | nil => simp
    | cons x xs => exact False.elim (List.not_mem_nil (hu x (by simp)))
  | cons r roots ih =>
    let p := fun x => decide (res x = r)
    have h1 := count_one_class hN hR he (a := a) r (xs.filter p)
      (hd.sublist List.filter_sublist) (by
        intro x h
        obtain ⟨h, hp⟩ := List.mem_filter.mp h
        refine ⟨?_, hx x h⟩
        have hres : res x = r := of_decide_eq_true hp
        rw [← hres]
        unfold res
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
        exact ⟨x.m / N, by have := Int.emod_add_mul_ediv x.m N; omega⟩)
    have h2 := ih (xs.filter (fun x => !p x)) (hd.sublist List.filter_sublist)
      (fun x h => hx x (List.mem_filter.mp h).1) (by
        intro x h
        obtain ⟨h, hp⟩ := List.mem_filter.mp h
        exact (List.mem_cons.mp (hu x h)).resolve_left (by simpa [p] using hp))
    rw [← partition_length p xs, Nat.mul_add, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add h2 h1

/-! ## The initial cube congruence at prime powers -/

/-- Primality in the divisibility formulation over the integers. -/
def PrimeModulus (p : Nat) : Prop :=
  1 < p ∧ ∀ x y : Int, (p : Int) ∣ x*y → (p : Int) ∣ x ∨ (p : Int) ∣ y

variable {p k : Nat}

private theorem root_data {x : Nat} (h : x ∈ cubeRoots e N) :
    x < N ∧ (N : Int) ∣ (x : Int)^3-e := by
  obtain ⟨h, hd⟩ := List.mem_filter.mp h
  exact ⟨List.mem_range.mp h, of_decide_eq_true hd⟩

private theorem cancel_power (hp : PrimeModulus p) {x y : Int}
    (hy : ¬ (p : Int) ∣ y) (h : (p : Int)^k ∣ x*y) : (p : Int)^k ∣ x := by
  induction k generalizing x with
  | zero => rw [Int.pow_zero]; exact Int.one_dvd _
  | succ k ih =>
    rw [Int.pow_succ, Int.mul_comm] at h
    have hx := (hp.2 _ _ (Int.dvd_trans (Int.dvd_mul_right _ _) h)).resolve_right hy
    obtain ⟨t, rfl⟩ := hx
    rw [Int.mul_assoc] at h
    have hp0 : (p : Int) ≠ 0 := by have := hp.1; omega
    have ht := ih (Int.dvd_of_mul_dvd_mul_left hp0 h)
    rw [Int.pow_succ, Int.mul_comm]
    obtain ⟨u, rfl⟩ := ht
    exact ⟨u, Int.mul_assoc _ _ _ |>.symm⟩

private theorem reduce_power {x : Int} (h : (p : Int)^(k+1) ∣ x) : (p : Int) ∣ x := by
  rw [Int.pow_succ] at h
  exact Int.dvd_trans (Int.dvd_mul_left _ _) h

private theorem nonzero_root (hp : PrimeModulus p) (he : e = 1 ∨ e = -1)
    {x : Int} (hx : (p : Int) ∣ x^3-e) : ¬ (p : Int) ∣ x := by
  intro hd
  have hu : (p : Int) ∣ e := by
    have h3 : (p : Int) ∣ x^3 := by
      rw [Int.pow_succ]
      exact Int.dvd_mul_of_dvd_right hd
    have hh := Int.dvd_sub h3 hx
    rwa [show x^3-(x^3-e) = e by omega] at hh
  have := gap_of_dvd hu (by omega)
  rw [Int.natAbs_natCast] at this
  have := hp.1
  omega

private theorem cube_difference {d x y : Int} (hx : d ∣ x^3-e) (hy : d ∣ y^3-e) :
    d ∣ (x-y)*(x^2+x*y+y^2) := by
  rw [show (x-y)*(x^2+x*y+y^2) = (x^3-e)-(y^3-e) by grind only]
  exact Int.dvd_sub hx hy

private theorem simple_root (hp : PrimeModulus p) (he : e = 1 ∨ e = -1)
    (h3 : ¬ (p : Int) ∣ 3) {x y : Int}
    (hx : (p : Int)^(k+1) ∣ x^3-e) (hy : (p : Int)^(k+1) ∣ y^3-e)
    (hd : (p : Int) ∣ x-y) : (p : Int)^(k+1) ∣ x-y := by
  apply cancel_power hp _ (cube_difference hx hy)
  intro hq
  have hc : (p : Int) ∣ 3*(x*y) := by
    rw [show 3*(x*y) = (x^2+x*y+y^2)-(x-y)*(x-y) by grind only]
    exact Int.dvd_sub hq (Int.dvd_mul_of_dvd_left hd)
  have hxy := (hp.2 _ _ hc).resolve_left h3
  exact nonzero_root hp he (reduce_power hy)
    ((hp.2 _ _ hxy).resolve_left (nonzero_root hp he (reduce_power hx)))

/-- At 3 two roots modulo 3^(k+1) agree modulo 3^k. The divided
difference has exactly one power of 3 because the roots are units. -/
private theorem ramified_root (hp : PrimeModulus 3) (he : e = 1 ∨ e = -1)
    {x y : Int} (hx : (3 : Int)^(k+1) ∣ x^3-e) (hy : (3 : Int)^(k+1) ∣ y^3-e) :
    (3 : Int)^k ∣ x-y := by
  have hf := cube_difference hx hy
  have hc : (3 : Int) ∣ (x-y)*((x-y)*(x-y)) := by
    rw [show (x-y)*((x-y)*(x-y)) =
      (x-y)*(x^2+x*y+y^2)-3*((x-y)*x*y) by grind only]
    exact Int.dvd_sub (reduce_power (p := 3) hf) (Int.dvd_mul_right _ _)
  have hd : (3 : Int) ∣ x-y := by
    rcases hp.2 _ _ hc with h | h
    · exact h
    · exact (hp.2 _ _ h).elim id id
  obtain ⟨t, ht⟩ := hd
  have hq : x^2+x*y+y^2 = 3*(3*t^2+x*y) := by
    calc
      _ = (x-y)^2+3*x*y := by grind only
      _ = _ := by rw [ht]; grind only
  rw [hq, Int.pow_succ, Int.mul_comm ((3 : Int)^k),
    show (x-y)*(3*(3*t^2+x*y)) = 3*((x-y)*(3*t^2+x*y)) by grind only] at hf
  apply cancel_power (p := 3) hp _ (Int.dvd_of_mul_dvd_mul_left (by decide : (3 : Int) ≠ 0) hf)
  intro hu
  have hxy : (3 : Int) ∣ x*y := by
    have := Int.dvd_sub hu (Int.dvd_mul_right 3 (t^2))
    rwa [show 3*t^2+x*y-3*t^2 = x*y by omega] at this
  exact nonzero_root hp he (reduce_power (p := 3) hy)
    ((hp.2 _ _ hxy).resolve_left (nonzero_root hp he (reduce_power (p := 3) hx)))

private theorem distinct_reps {x y : Nat} (hx : x < N) (hy : y < N)
    (h : (N : Int) ∣ (x : Int)-y) : x = y := by
  apply Decidable.byContradiction
  intro hn
  have hg := gap_of_dvd h (by omega)
  rw [Int.natAbs_natCast] at hg
  omega

private theorem three_from_separation {xs : List Nat} (hd : xs.Nodup)
    (hp : PrimeModulus p)
    (hf : ∀ x ∈ xs, (p : Int) ∣ (x : Int)^3-e)
    (hs : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ¬ (p : Int) ∣ (x : Int)-y) :
    xs.length ≤ 3 := by
  have hq : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y →
      (p : Int) ∣ (x : Int)^2+x*(y : Int)+(y : Int)^2 := by
    intro x hx y hy hxy
    exact (hp.2 _ _ (cube_difference (hf x hx) (hf y hy))).resolve_left (hs x hx y hy hxy)
  have ht : ∀ x ∈ xs, ∀ y ∈ xs, ∀ z ∈ xs, x ≠ y → x ≠ z → y ≠ z →
      (p : Int) ∣ (x : Int)+y+z := by
    intro x hx y hy z hz hxy hxz hyz
    have h := Int.dvd_sub (hq x hx y hy hxy) (hq x hx z hz hxz)
    rw [show (x : Int)^2+x*(y : Int)+(y : Int)^2 -
       ((x : Int)^2+x*(z : Int)+(z : Int)^2) =
       ((y : Int)-z)*((x : Int)+y+z) by grind only] at h
    exact (hp.2 _ _ h).resolve_left (hs y hy z hz hyz)
  match xs with
  | [] | [_] | [_, _] | [_, _, _] => simp
  | x :: y :: z :: w :: rest =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at hd
    have h1 := ht x (by simp) y (by simp) z (by simp) hd.1.1 hd.1.2.1 hd.2.1.1
    have h2 := ht x (by simp) y (by simp) w (by simp) hd.1.1 hd.1.2.2.1 hd.2.1.2.1
    have h := Int.dvd_sub h1 h2
    rw [show (x : Int)+y+z-((x : Int)+y+w) = (z : Int)-w by omega] at h
    exact False.elim (hs z (by simp) w (by simp) hd.2.2.1.1 h)

/-- At most three roots of either signed cube congruence at every
positive prime power, including powers of 2 and 3. -/
theorem prime_power_roots (hp : PrimeModulus p) (he : e = 1 ∨ e = -1) (k : Nat) :
    (cubeRoots e (p^(k+1))).length ≤ 3 := by
  have hd : (cubeRoots e (p^(k+1))).Nodup := List.nodup_range.sublist List.filter_sublist
  have hf : ∀ x ∈ cubeRoots e (p^(k+1)), (p : Int)^(k+1) ∣ (x : Int)^3-e := by
    intro x h
    rw [← Int.natCast_pow]
    exact (root_data h).2
  by_cases h3 : (p : Int) ∣ 3
  · have hle := gap_of_dvd h3 (by decide)
    rw [Int.natAbs_natCast] at hle
    have hp3 : p = 3 := by
      have := hp.1
      have hne : p ≠ 2 := by
        intro h
        rw [h] at h3
        exact absurd h3 (by decide)
      omega
    subst p
    have hpos : 0 < 3^k := Nat.pow_pos (by decide)
    have hc : (cubeRoots e (3^(k+1))).length * 3^k ≤ 3^k + (3^(k+1)-1) := by
      apply packing hd (fun x => (x : Int)) 0 _ _ hpos
      · intro x h
        have := (root_data h).1
        omega
      · intro x hx y hy hne
        have h := ramified_root hp he (hf x hx) (hf y hy)
        have hg := gap_of_dvd h (by omega)
        rw [Int.natAbs_pow] at hg
        exact hg
    rw [Nat.pow_succ 3 k] at hc
    apply Nat.le_of_not_lt
    intro hlt
    have := Nat.mul_le_mul_right (3^k) (show 4 ≤ (cubeRoots e (3^(k+1))).length from hlt)
    rw [Nat.pow_succ 3 k] at this
    omega
  · apply three_from_separation hd hp (fun x h => reduce_power (hf x h))
    intro x hx y hy hne hdxy
    have h := simple_root hp he h3 (hf x hx) (hf y hy) hdxy
    rw [← Int.natCast_pow] at h
    exact hne (distinct_reps (root_data hx).1 (root_data hy).1 h)

private theorem pair_length (xs ys : List Nat) :
    (xs.flatMap fun x => ys.map fun y => (x,y)).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
      Nat.succ_mul, Nat.add_comm]

private theorem residue_dvd {x y : Nat} (hN : 0 < N)
    (h : ((x : Int) % N).toNat = ((y : Int) % N).toNat) : (N : Int) ∣ (x : Int)-y := by
  apply Int.dvd_of_emod_eq_zero
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
  have hx := Int.emod_nonneg (x : Int) (by omega : (N : Int) ≠ 0)
  have hy := Int.emod_nonneg (y : Int) (by omega : (N : Int) ≠ 0)
  omega

/-- An upper bound needs only injectivity into pairs of residues.
Coprimality is expressed by an integral Bézout identity. -/
theorem coprime_root_bound (e : Int) {M N : Nat} (hM : 0 < M) (hN : 0 < N)
    {u v : Int} (hcop : u*M+v*N = 1) :
    (cubeRoots e (M*N)).length ≤ (cubeRoots e M).length * (cubeRoots e N).length := by
  let f := fun x : Nat => (((x : Int) % M).toNat, ((x : Int) % N).toNat)
  have hd : (cubeRoots e (M*N)).Nodup := List.nodup_range.sublist List.filter_sublist
  have hf : ((cubeRoots e (M*N)).map f).Nodup := by
    apply nodup_image hd
    intro x hx y hy hxy
    have hm := residue_dvd hM (congrArg Prod.fst hxy)
    have hn := residue_dvd hN (congrArg Prod.snd hxy)
    obtain ⟨i, hi⟩ := hm
    obtain ⟨j, hj⟩ := hn
    apply distinct_reps (root_data hx).1 (root_data hy).1
    refine ⟨u*j+v*i, ?_⟩
    rw [Int.natCast_mul]
    calc
      _ = (u*M+v*N)*((x : Int)-y) := by rw [hcop, Int.one_mul]
      _ = u*M*((x : Int)-y) + v*N*((x : Int)-y) := Int.add_mul _ _ _
      _ = u*M*(N*j) + v*N*(M*i) := by rw [← hi, ← hj]
      _ = _ := by grind only
  rw [← List.length_map (f := f), ← pair_length]
  apply hf.length_le_of_subset
  intro z hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
  have h := (root_data hx).2
  rw [Int.natCast_mul] at h
  apply List.mem_flatMap.mpr
  refine ⟨_, residue_root hM (Int.dvd_trans (Int.dvd_mul_right _ _) h), ?_⟩
  exact List.mem_map.mpr ⟨_, residue_root hN (Int.dvd_trans (Int.dvd_mul_left _ _) h), rfl⟩

/-- A product of t pairwise coprime prime powers. Each new power
is coprime to the product of the preceding ones. -/
inductive PrimePowerProduct : Nat → Nat → Prop where
  | one : PrimePowerProduct 1 0
  | step {M t p k : Nat} {u v : Int} :
      PrimePowerProduct M t → PrimeModulus p → u*M + v*(↑(p^(k+1) : Nat) : Int) = 1 →
      PrimePowerProduct (M*p^(k+1)) (t+1)

/-- The 3^t bound uses only a supplied product decomposition. -/
theorem product_root_bound {t : Nat} (h : PrimePowerProduct N t) (he : e = 1 ∨ e = -1) :
    (cubeRoots e N).length ≤ 3^t := by
  suffices 0 < N ∧ (cubeRoots e N).length ≤ 3^t from this.2
  induction h with
  | one =>
    refine ⟨by decide, ?_⟩
    unfold cubeRoots
    exact List.length_filter_le _ _
  | @step M t p k u v _ hp hcop ih =>
    have hpos : 0 < p^(k+1) := Nat.pow_pos (Nat.lt_trans (by decide) hp.1)
    refine ⟨Nat.mul_pos ih.1 hpos, ?_⟩
    rw [Nat.pow_succ 3 t]
    exact Nat.le_trans (coprime_root_bound e ih.1 hpos hcop)
      (Nat.mul_le_mul ih.2 (prime_power_roots hp he k))

/-! ## Summing the small denominators -/

/-- Largest number of signed cube roots among the moduli 1 through T. -/
def rootMaximum (e : Int) : Nat → Nat
  | 0 => 0
  | T+1 => max (rootMaximum e T) (cubeRoots e (T+1)).length

private theorem le_rootMaximum (e : Int) {T : Nat} (hN : 0 < N) (ht : N ≤ T) :
    (cubeRoots e N).length ≤ rootMaximum e T := by
  induction T with
  | zero => omega
  | succ T ih =>
    rw [rootMaximum]
    cases Nat.eq_or_lt_of_le ht with
    | inl h => rw [h]; exact Nat.le_max_right _ _
    | inr h => exact Nat.le_trans (ih (Nat.le_of_lt_succ h)) (Nat.le_max_left _ _)

private def subtotal (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => subtotal f n + f (n+1)

private theorem subtotal_mono (f : Nat → Nat) {u v : Nat} (huv : u ≤ v) :
    subtotal f u ≤ subtotal f v := by
  induction huv with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [subtotal]; exact Nat.le_trans ih (Nat.le_add_right _ _)

private theorem subtotal_cover (f : Nat → Nat) (key : α → Nat)
    (T : Nat) (xs : List α) (ht : ∀ x ∈ xs, 0 < key x ∧ key x ≤ T)
    (hf : ∀ i, (xs.filter fun x => decide (key x = i)).length ≤ f i) :
    xs.length ≤ subtotal f T := by
  induction T generalizing xs with
  | zero =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons x xs => have := ht x (by simp); omega
  | succ T ih =>
    let p := fun x => decide (key x = T+1)
    have h := ih (xs.filter fun x => !p x) (by
      intro x h
      obtain ⟨hm, hp⟩ := List.mem_filter.mp h
      have := ht x hm
      have hn : key x ≠ T+1 := by simpa [p] using hp
      omega) (by
      intro i
      exact Nat.le_trans ((List.filter_sublist.filter _).length_le) (hf i))
    rw [subtotal, ← partition_length p xs, Nat.add_comm]
    exact Nat.add_le_add h (hf _)

variable {f : Nat → Nat} {A B C : Nat}

-- Each cost is bounded by A + B/n + C/n². Keep a common denominator
-- s² on the block from s+1 to s+t.
private theorem block_cost (hf : ∀ n, 0 < n → n^2*f n ≤ A*n^2+B*n+C)
    (hs : 0 < s) (t : Nat) :
    s^2*subtotal f (s+t) ≤ s^2*subtotal f s + t*(A*s^2+B*s+C) := by
  induction t with
  | zero => simp
  | succ t ih =>
    let n := s+t+1
    have hsn : s ≤ n := by unfold n; omega
    have hn := Nat.lt_of_lt_of_le hs hsn
    have hc : s^2*f n ≤ A*s^2+B*s+C := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := 2) hn)
      calc
        _ = s^2*(n^2*f n) := by grind only
        _ ≤ s^2*(A*n^2+B*n+C) := Nat.mul_le_mul_left _ (hf n hn)
        _ = A*n^2*s^2 + B*s*n*s + C*s^2 := by grind only
        _ ≤ A*n^2*s^2 + B*s*n*n + C*n^2 := Nat.add_le_add
          (Nat.add_le_add_left (Nat.mul_le_mul_left _ hsn) _)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsn _))
        _ = _ := by grind only
    rw [← Nat.add_assoc s t 1, subtotal, Nat.mul_add, Nat.succ_mul, ← Nat.add_assoc]
    exact Nat.add_le_add ih hc

private theorem dyadic_total (hf : ∀ n, 0 < n → n^2*f n ≤ A*n^2+B*n+C) (k : Nat) :
    2^k * subtotal f (2^k) + 2*C ≤ (A*2^k + B*(k+1) + 3*C)*2^k := by
  induction k with
  | zero =>
    have h := hf 1 (by decide)
    simp [subtotal] at h ⊢
    omega
  | succ k ih =>
    let d := 2^k
    have hd : 0 < d := Nat.pow_pos (by decide)
    have hb : d*subtotal f (d+d) ≤ d*subtotal f d + (A*d^2+B*d+C) := by
      apply Nat.le_of_mul_le_mul_left _ hd
      calc
        _ = d^2*subtotal f (d+d) := by grind only
        _ ≤ d^2*subtotal f d + d*(A*d^2+B*d+C) := block_cost hf hd d
        _ = _ := by grind only
    rw [Nat.pow_succ 2 k, Nat.mul_two]
    change (d+d)*subtotal f (d+d) + 2*C ≤ (A*(d+d)+B*(k+1+1)+3*C)*(d+d)
    calc
      _ ≤ (d*subtotal f d + A*d^2 + B*d + C)*2 + 2*C := by
        rw [Nat.add_mul]
        omega
      _ = (d*subtotal f d + 2*C)*2 + 2*(A*d^2+B*d) := by grind only
      _ ≤ (A*d + B*(k+1)+3*C)*d*2 + 2*(A*d^2+B*d) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ ih) _
      _ = _ := by grind only

private theorem cubic_total (hf : ∀ n, 0 < n → n^2*f n ≤ A*n^2+B*n+C) (hR : 0 < R) :
    subtotal f (R^3) ≤ A*(8*R^3) + B*((R.log2+1)*3+1) + 3*C := by
  let k := (R.log2+1)*3
  have hl : R^3 ≤ 2^k := by
    unfold k
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_log2_self) _
  have hu : 2^k ≤ 8*R^3 := by
    unfold k
    rw [Nat.pow_mul, Nat.pow_succ 2 R.log2]
    calc
      _ ≤ (R*2)^3 := Nat.pow_le_pow_left
        (Nat.mul_le_mul_right _ (Nat.log2_self_le (by omega))) _
      _ = _ := by grind only
  apply Nat.le_trans (subtotal_mono f hl)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := k) (by decide : 0 < 2))
  calc
    _ ≤ 2^k*subtotal f (2^k) + 2*C := Nat.le_add_right _ _
    _ ≤ _ := dyadic_total hf k
    _ ≤ (A*(8*R^3) + B*(k+1) + 3*C)*2^k := Nat.mul_le_mul_right _
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hu) _) _)
    _ = _ := Nat.mul_comm _ _

/-- Sum of the per-class estimates for denominators up to R³. -/
def sumBudget (R : Nat) : Nat :=
  16*R^3 + 196*R^2*(3*(R.log2+1)+1) + 768*(R.log2+2)*R^3

/-- A finite small-denominator estimate for §7. Count all distinct
(n,m,b,c) for fixed a and sign, including multiple witnesses of one
polynomial. No input about the growth of the number of roots is used. -/
theorem count_small_denominators (hR : 0 < R) {T : Nat} (ht : T ≤ R^3)
    (he : e = 1 ∨ e = -1) (xs : List (Nat × Witness)) (hd : xs.Nodup)
    (hx : ∀ z ∈ xs, 0 < z.1 ∧ z.1 ≤ T ∧ InBox a e z.1 R z.2) :
    xs.length ≤ rootMaximum e T * sumBudget R := by
  let L := rootMaximum e T
  let row := fun n => xs.filter fun z => decide (z.1 = n)
  let f := fun n => (row n).length
  have hf : ∀ n, 0 < n →
      n^2*f n ≤ (2*L)*n^2+(196*R^2*L)*n+256*(R.log2+2)*R^3*L := by
    intro n hn
    by_cases hu : n ≤ T
    · have hm : ∀ z ∈ row n, z.1 = n ∧ InBox a e n R z.2 := by
        intro z h
        obtain ⟨h, hp⟩ := List.mem_filter.mp h
        have hh : z.1 = n := of_decide_eq_true hp
        exact ⟨hh, hh ▸ (hx z h).2.2⟩
      have hv : ((row n).map Prod.snd).Nodup := by
        apply nodup_image (hd.sublist List.filter_sublist)
        intro x hx' y hy' hxy
        exact Prod.ext ((hm x hx').1.trans (hm y hy').1.symm) hxy
      have hc := count_denominator hn hR he (a := a) _ hv (by
        intro x h
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
        exact (hm z hz).2)
      rw [List.length_map] at hc
      calc
        _ ≤ (cubeRoots e n).length * classBudget n R := hc
        _ ≤ L * classBudget n R := Nat.mul_le_mul_right _ (le_rootMaximum e hn hu)
        _ = _ := by unfold classBudget; grind only
    · have hnil : row n = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro z h hp
        have := (hx z h).2.1
        have hz : z.1 = n := of_decide_eq_true hp
        omega
      simp [f, hnil]
  calc
    _ ≤ subtotal f (R^3) :=
      subtotal_cover f Prod.fst _ xs
        (fun z h => ⟨(hx z h).1, Nat.le_trans (hx z h).2.1 ht⟩) (fun _ => Nat.le_refl _)
    _ ≤ _ := cubic_total hf hR
    _ = _ := by unfold L sumBudget; grind only

-- The primes below B are charged once each, while every other prime
-- pays for a factor B from its own size.
private theorem small_labels {t : Nat} (h : PrimePowerProduct N t) (B : Nat) :
    ∃ ps : List Nat, ps.Nodup ∧ (∀ p ∈ ps, p < B ∧ (p : Int) ∣ (N : Int)) ∧
      B^t ≤ B^ps.length * N := by
  induction h with
  | one => exact ⟨[], List.nodup_nil, by simp, by simp⟩
  | @step M t p k u v _ hp hcop ih =>
    obtain ⟨ps, hd, hu, hb⟩ := ih
    have hdiv : (p : Int) ∣ (↑(p^(k+1) : Nat) : Int) := by
      rw [Int.natCast_pow, Int.pow_succ]
      exact Int.dvd_mul_left _ _
    have hnew : p ∉ ps := by
      intro hn
      have hone : (p : Int) ∣ 1 := by
        rw [← hcop]
        exact Int.dvd_add (Int.dvd_mul_of_dvd_right (hu p hn).2)
          (Int.dvd_mul_of_dvd_right hdiv)
      have hle := gap_of_dvd hone (by decide)
      rw [Int.natAbs_natCast] at hle
      have := hp.1
      omega
    have hold : ∀ q ∈ ps, q < B ∧ (q : Int) ∣ (↑(M*p^(k+1) : Nat) : Int) := by
      intro q hq
      rw [Int.natCast_mul]
      exact ⟨(hu q hq).1, Int.dvd_mul_of_dvd_left (hu q hq).2⟩
    have hp' : 0 < p := Nat.lt_trans (by decide) hp.1
    by_cases hs : p < B
    · refine ⟨p :: ps, List.nodup_cons.mpr ⟨hnew, hd⟩, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · rw [Int.natCast_mul]
          exact ⟨hs, Int.dvd_mul_of_dvd_right hdiv⟩
        · exact hold q hq
      · rw [List.length_cons, Nat.pow_succ B t, Nat.pow_succ B ps.length]
        calc
          _ ≤ B^ps.length * M * B := Nat.mul_le_mul_right _ hb
          _ = B^ps.length * B * M := by rw [Nat.mul_right_comm]
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp'))
    · refine ⟨ps, hd, hold, ?_⟩
      have hl : B ≤ p^(k+1) := by
        apply Nat.le_trans (Nat.le_of_not_lt hs)
        rw [Nat.pow_succ]
        exact Nat.le_mul_of_pos_left _ (Nat.pow_pos hp')
      rw [Nat.pow_succ B t, ← Nat.mul_assoc]
      exact Nat.mul_le_mul hb hl

/-- Finite subpower estimate. For any positive integer d the d-th
power of the root count is at most (3^d)^(3^d) times the modulus.
The product data need not be chosen uniformly in n. -/
theorem rootMaximum_power {T : Nat} (he : e = 1 ∨ e = -1)
    {d : Nat} (hd : 0 < d)
    (h : ∀ n, 0 < n → n ≤ T → ∃ t, PrimePowerProduct n t) :
    (rootMaximum e T)^d ≤ (3^d)^(3^d) * T := by
  induction T with
  | zero =>
    rw [rootMaximum, Nat.zero_pow hd, Nat.mul_zero]
    exact Nat.le_refl _
  | succ T ih =>
    have hprev := ih (fun n hn ht => h n hn (Nat.le_succ_of_le ht))
    obtain ⟨t, ht⟩ := h (T+1) (Nat.succ_pos T) (Nat.le_refl _)
    rw [rootMaximum]
    cases Nat.le_total (rootMaximum e T) (cubeRoots e (T+1)).length with
    | inr hle =>
      rw [Nat.max_eq_left hle]
      exact Nat.le_trans hprev (Nat.mul_le_mul_left _ (Nat.le_succ _))
    | inl hle =>
      rw [Nat.max_eq_right hle]
      obtain ⟨ps, hps, hu, hb⟩ := small_labels ht (3^d)
      have hlen : ps.length ≤ 3^d := by
        have hs : ps ⊆ List.range (3^d) := fun p hp => List.mem_range.mpr (hu p hp).1
        simpa using hps.length_le_of_subset hs
      calc
        _ ≤ (3^t)^d := Nat.pow_le_pow_left (product_root_bound ht he) _
        _ = (3^d)^t := by rw [← Nat.pow_mul, Nat.mul_comm t d, Nat.pow_mul]
        _ ≤ _ := hb
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hlen)

/-! ## Returning to the core in the original coordinates -/

/-- The coordinate x in (3). Only an upper bound on x is needed. -/
def coreX (a b : Int) : Int := 4*(a^2-3*b)

/-- The first depressed coefficient is unchanged by translation,
up to the chosen power of the denominator. -/
theorem shift_coreX (a b m n : Int) :
    4*((shiftW a m n)^2-3*shiftV a b m n) = coreX a b * n^2 := by
  unfold coreX shiftW shiftV
  grind only

-- If |V| were very large then the main term would exceed the
-- discriminant and all the other terms combined.
private theorem shifted_bounds {W V E D : Int} {L : Nat} (hL : 0 < L)
    (h : V^2*(W^2-4*V) - 4*W^3*E - 27*E^2 + 18*W*V*E = D)
    (he : E.natAbs = 1) (hd : D.natAbs ≤ L^3) (hx : W^2-3*V ≤ (L : Int)) :
    W.natAbs^2 ≤ 256*L ∧ V.natAbs ≤ 64*L := by
  have hw : W.natAbs^2 ≤ 3*V.natAbs+L := by
    rw [← Int.natAbs_pow]
    have := Int.sq_nonneg W
    omega
  have hv : V.natAbs ≤ (W^2-4*V).natAbs + L := by
    have := Int.sq_nonneg W
    omega
  suffices V.natAbs < 64*L by omega
  apply Nat.lt_of_not_le
  intro hb
  have hl : L ≤ V.natAbs := by omega
  have hs : W.natAbs^2 ≤ 4*V.natAbs := by omega
  have hu : 4*W.natAbs ≤ V.natAbs := by
    apply Nat.mul_self_le_mul_self_iff.mp
    calc
      _ = 16*W.natAbs^2 := by grind only
      _ ≤ 16*(4*V.natAbs) := Nat.mul_le_mul_left _ hs
      _ = 64*V.natAbs := by grind only
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hT := Nat.le_mul_of_pos_right (V.natAbs^2) hL
  have hc : W.natAbs^3 ≤ V.natAbs^2 := by
    calc
      _ = W.natAbs^2*W.natAbs := by grind only
      _ ≤ 4*V.natAbs*W.natAbs := Nat.mul_le_mul_right _ hs
      _ = V.natAbs*(4*W.natAbs) := by grind only
      _ ≤ V.natAbs*V.natAbs := Nat.mul_le_mul_left _ hu
      _ = _ := by grind only
  have hp : 0 < V.natAbs^2 := Nat.pow_pos (by omega)
  have hmain := main_term_bound W V E D (V.natAbs^2*L) h he
    (Nat.le_trans hd (by
      rw [Nat.pow_succ L 2]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hl _)))
    (Nat.le_trans hc hT)
    (Nat.le_trans (by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul_right _ (by omega)) hT)
    (Nat.mul_pos hp hL)
  rw [show 50*(V.natAbs^2*L) = V.natAbs^2*(50*L) by grind only] at hmain
  have := Nat.le_of_mul_le_mul_left hmain hp
  omega

/-- The core bounds and the unit equation alone put the witness in a
box with scale 4R. There are no root or coefficient size hypotheses. -/
theorem core_in_box (hN : 0 < N) (hR : 0 < R) (he : e = 1 ∨ e = -1)
    {x : Witness} (h : normForm a x.b x.c x.m N = e)
    (hd : (disc a x.b x.c).natAbs ≤ R^6) (hx : coreX a x.b ≤ (R : Int)^4) :
    InBox a e N (4*R) x := by
  let L := N^2*R^4
  have hL : 0 < L := Nat.mul_pos (Nat.pow_pos hN) (Nat.pow_pos hR)
  have hu : (shiftW a x.m N)^2-3*shiftV a x.b x.m N ≤ (L : Int) := by
    have ht := Int.mul_le_mul_of_nonneg_right hx (Int.sq_nonneg (N : Int))
    rw [← shift_coreX a x.b x.m, show (R : Int)^4*(N : Int)^2 = (L : Int) by
      unfold L
      rw [Int.natCast_mul, Int.natCast_pow, Int.natCast_pow, Int.mul_comm]] at ht
    omega
  have hv : ((N : Int)^6*disc a x.b x.c).natAbs ≤ L^3 := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    calc
      _ ≤ N^6*R^6 := Nat.mul_le_mul_left _ hd
      _ ≤ N^6*R^12 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hR (by decide))
      _ = _ := by unfold L; grind only
  obtain ⟨hW, hV⟩ := shifted_bounds hL (shift_discriminant a x.b x.c x.m N)
    (by rw [h]; omega) hv hu
  refine ⟨h, Nat.le_trans hd (Nat.pow_le_pow_left (by omega) _), ?_, ?_⟩
  · apply Nat.mul_self_le_mul_self_iff.mp
    rw [← Nat.pow_two]
    exact Nat.le_trans hW (by unfold L; exact Nat.le_of_eq (by grind only))
  · calc
      _ ≤ 64*L := hV
      _ ≤ 256*L := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by unfold L; grind only

/-- A polynomial in the core with a second power basis whose nonzero
quadratic coefficient has magnitude at most R³. -/
def HasSmallChange (a : Int) (R : Nat) (bc : Int × Int) : Prop :=
  coreX a bc.1 ≤ (R : Int)^4 ∧ (disc a bc.1 bc.2).natAbs ≤ R^6 ∧
  ∃ r s n : Int, n ≠ 0 ∧ n.natAbs ≤ R^3 ∧ spans a bc.1 bc.2 r s n

private theorem orient_change {r s n : Int} (hn : n ≠ 0) (ht : n.natAbs ≤ R^3)
    (h : spans a b c r s n) :
    ∃ (N : Nat) (m : Int), 0 < N ∧ N ≤ R^3 ∧
      (normForm a b c m N = 1 ∨ normForm a b c m N = -1) := by
  have hu := (spans_iff_signed_norm a b c r s n).mp h
  rcases Int.natAbs_eq n with hpos | hneg
  · refine ⟨n.natAbs, s-n*a, by omega, ht, ?_⟩
    rw [← hpos]
    exact hu
  · refine ⟨n.natAbs, -(s-n*a), by omega, ht, ?_⟩
    rw [show (n.natAbs : Int) = -n by omega, norm_neg]
    omega

private def coefficients (z : Nat × Witness) : Int × Int := (z.2.b, z.2.c)

private theorem select_witnesses (hR : 0 < R)
    {xs : List (Int × Int)} (hx : ∀ x ∈ xs, HasSmallChange a R x) :
    ∃ ys : List (Nat × Witness), ys.map coefficients = xs ∧
      ∀ z ∈ ys, 0 < z.1 ∧ z.1 ≤ R^3 ∧
        (InBox a 1 z.1 (4*R) z.2 ∨ InBox a (-1) z.1 (4*R) z.2) := by
  induction xs with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons x xs ih =>
    obtain ⟨ys, heq, hy⟩ := ih (fun y h => hx y (by simp [h]))
    obtain ⟨hu, hd, r, s, n, hn, ht, hs⟩ := hx x (by simp)
    obtain ⟨N, m, hN, hT, hf⟩ := orient_change hn ht hs
    refine ⟨(N, ⟨m, x.1, x.2⟩) :: ys, ?_, ?_⟩
    · rw [List.map_cons, heq]
      rfl
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | h
      · refine ⟨hN, hT, ?_⟩
        rcases hf with hp | hm
        · exact Or.inl (core_in_box hN hR (Or.inl rfl) hp hd hu)
        · exact Or.inr (core_in_box hN hR (Or.inr rfl) hm hd hu)
      · exact hy z h

/-- Polynomial count for the small-n part of §7, with both signs and
one witness per polynomial. Irreducibility and maximality are unnecessary
for this upper bound. The coefficient a is fixed but arbitrary. -/
theorem count_core_polynomials (a : Int) (hR : 0 < R)
    (xs : List (Int × Int)) (hd : xs.Nodup) (hx : ∀ x ∈ xs, HasSmallChange a R x) :
    xs.length ≤ (rootMaximum 1 (R^3) + rootMaximum (-1) (R^3)) * sumBudget (4*R) := by
  obtain ⟨ys, heq, hy⟩ := select_witnesses hR hx
  rw [← heq] at hd ⊢
  have hdy : ys.Nodup :=
    (List.pairwise_map.mp hd).imp (fun hne he => hne (congrArg coefficients he))
  let pos := fun z : Nat × Witness => decide (normForm a z.2.b z.2.c z.2.m z.1 = 1)
  have ht : R^3 ≤ (4*R)^3 := Nat.pow_le_pow_left (by omega) _
  have hu : 0 < 4*R := by omega
  have hp := count_small_denominators (a := a) hu ht (Or.inl rfl) (ys.filter pos)
    (hdy.sublist List.filter_sublist) (by
      intro z h
      obtain ⟨h, hh⟩ := List.mem_filter.mp h
      obtain ⟨hN, hT, hf⟩ := hy z h
      refine ⟨hN, hT, hf.resolve_right ?_⟩
      intro hn
      have he : normForm a z.2.b z.2.c z.2.m z.1 = 1 := of_decide_eq_true hh
      have := hn.1
      omega)
  have hm := count_small_denominators (a := a) hu ht (Or.inr rfl) (ys.filter fun z => !pos z)
    (hdy.sublist List.filter_sublist) (by
      intro z h
      obtain ⟨h, hh⟩ := List.mem_filter.mp h
      obtain ⟨hN, hT, hf⟩ := hy z h
      have he : normForm a z.2.b z.2.c z.2.m z.1 ≠ 1 := by simpa [pos] using hh
      exact ⟨hN, hT, hf.resolve_left (fun hv => he hv.1)⟩)
  rw [List.length_map, ← partition_length pos ys, Nat.add_mul]
  exact Nat.add_le_add hp hm

/-- An explicit finite version of the small-denominator bound with
an arbitrarily small power loss. For the arithmetic input it suffices
to exhibit coprime prime power products for the moduli up to R³. -/
theorem count_core_power (a : Int) (hR : 0 < R) {d : Nat} (hd : 0 < d)
    (hprod : ∀ n, 0 < n → n ≤ R^3 → ∃ t, PrimePowerProduct n t)
    (xs : List (Int × Int)) (hxs : xs.Nodup) (hx : ∀ x ∈ xs, HasSmallChange a R x) :
    xs.length^d ≤ (2*sumBudget (4*R))^d * ((3^d)^(3^d) * R^3) := by
  let L := max (rootMaximum 1 (R^3)) (rootMaximum (-1) (R^3))
  have hL : L^d ≤ (3^d)^(3^d) * R^3 := by
    unfold L
    cases Nat.le_total (rootMaximum 1 (R^3)) (rootMaximum (-1) (R^3)) with
    | inl h =>
      rw [Nat.max_eq_right h]
      exact rootMaximum_power (Or.inr rfl) hd hprod
    | inr h =>
      rw [Nat.max_eq_left h]
      exact rootMaximum_power (Or.inl rfl) hd hprod
  have hb : xs.length ≤ 2*sumBudget (4*R)*L := by
    calc
      _ ≤ _ := count_core_polynomials a hR xs hxs hx
      _ ≤ (L+L)*sumBudget (4*R) := Nat.mul_le_mul_right _
        (Nat.add_le_add (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      _ = _ := by grind only
  calc
    _ ≤ (2*sumBudget (4*R)*L)^d := Nat.pow_le_pow_left hb d
    _ = (2*sumBudget (4*R))^d * L^d := Nat.mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hL

end MonogenicCubics
