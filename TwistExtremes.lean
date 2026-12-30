import Init

/-!
# Simultaneous twist extremes — the finite obstruction

All sums are unnormalised. A point of rank 2m is a pair of m-bit strings.
The scalar domain is Int, so inequalities use positive cross multiplication.
The analytic estimates, real integration and prime distribution are separate
from these statements. The main results are named in TwistExtremes.md.
-/

set_option autoImplicit false

namespace TwistExtremes

/-! ## Integer sums and signs -/

variable {α β : Type}

/-- A finite sum. Lists of observations may have repetitions. -/
def total (xs : List α) (f : α → Int) : Int := (xs.map f).sum

@[simp] theorem total_nil (f : α → Int) : total [] f = 0 := rfl

@[simp] theorem total_cons (x : α) (xs : List α) (f : α → Int) :
    total (x :: xs) f = f x + total xs f := by
  simp only [total, List.map_cons, List.sum_cons]

theorem total_congr {xs : List α} {f g : α → Int} (h : ∀ x, f x = g x) :
    total xs f = total xs g := congrArg (total xs) (funext h)

theorem total_le (xs : List α) {f g : α → Int} (h : ∀ x ∈ xs, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [total_cons]
    exact Int.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem total_append (xs ys : List α) (f : α → Int) :
    total (xs ++ ys) f = total xs f + total ys f := by
  simp only [total, List.map_append, List.sum_append]

theorem total_map (xs : List α) (p : α → β) (f : β → Int) :
    total (xs.map p) f = total xs (fun x => f (p x)) := by
  simp only [total, List.map_map, Function.comp_def]

theorem total_flatMap (xs : List α) (p : α → List β) (f : β → Int) :
    total (xs.flatMap p) f = total xs (fun x => total (p x) f) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => rw [List.flatMap_cons, total_append, total_cons, ih]

theorem total_const (xs : List α) (a : Int) :
    total xs (fun _ => a) = (xs.length : Int) * a := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp only [total_cons, ih, List.length_cons, Int.natCast_add,
      Int.natCast_one, Int.add_mul, Int.one_mul, Int.add_comm]

@[simp] theorem total_zero (xs : List α) : total xs (fun _ => 0) = 0 := by
  simp [total_const]

theorem total_add (xs : List α) (f g : α → Int) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp only [total_cons, ih]; omega

theorem total_sub (xs : List α) (f g : α → Int) :
    total xs (fun x => f x - g x) = total xs f - total xs g := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp only [total_cons, ih]; omega

theorem total_mul (xs : List α) (f : α → Int) (a : Int) :
    total xs (fun x => f x * a) = total xs f * a := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp only [total_cons, ih, Int.add_mul]

theorem mul_total (xs : List α) (a : Int) (f : α → Int) :
    total xs (fun x => a * f x) = a * total xs f := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp only [total_cons, ih, Int.mul_add]

theorem total_swap (xs : List α) (ys : List β) (f : α → β → Int) :
    total xs (fun x => total ys (f x)) =
      total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp only [total_cons, total_add, ih]

def mag (x : Int) : Int := x.natAbs

theorem mag_nonneg (x : Int) : 0 ≤ mag x := by unfold mag; omega
theorem le_mag (x : Int) : x ≤ mag x := by unfold mag; omega
theorem mag_cases (x : Int) : x = mag x ∨ x = -mag x := Int.natAbs_eq x
theorem mag_le {x a : Int} : mag x ≤ a ↔ -a ≤ x ∧ x ≤ a := by unfold mag; omega

@[simp] theorem mag_mul (x y : Int) : mag (x*y) = mag x * mag y := by
  simp [mag, Int.natAbs_mul]

theorem mag_total_le (xs : List α) (f : α → Int) :
    mag (total xs f) ≤ total xs (fun x => mag (f x)) := by
  induction xs with
  | nil => simp [mag]
  | cons x xs ih =>
    simp only [total_cons]
    have h := Int.natAbs_add_le (f x) (total xs f)
    unfold mag at *
    omega

def IsSign (s : Int) : Prop := s = 1 ∨ s = -1

theorem IsSign.mul {s t : Int} (hs : IsSign s) (ht : IsSign t) : IsSign (s*t) := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp [IsSign]

theorem IsSign.sq {s : Int} (h : IsSign s) : s*s = 1 := by
  rcases h with rfl | rfl <;> decide

theorem IsSign.abs {s : Int} (h : IsSign s) : mag s = 1 := by
  rcases h with rfl | rfl <;> decide

def sign (x : Int) : Int := if x < 0 then -1 else 1

theorem sign_isSign (x : Int) : IsSign (sign x) := by
  unfold sign IsSign
  split <;> simp

theorem sign_mul (x : Int) : sign x * x = mag x := by
  unfold sign mag
  split <;> simp only [Int.neg_mul, Int.one_mul] <;> omega

theorem mag_sign (x : Int) : mag x * sign x = x := by
  rw [← sign_mul, Int.mul_comm (sign x), Int.mul_assoc, (sign_isSign x).sq, Int.mul_one]

/-! ## The binary cube and the two halves of a character -/

inductive Bits : Nat → Type
  | nil : Bits 0
  | cons {m : Nat} : Bool → Bits m → Bits (m+1)
  deriving DecidableEq

def zeros : (m : Nat) → Bits m
  | 0 => .nil
  | m+1 => .cons false (zeros m)

def words : (m : Nat) → List (Bits m)
  | 0 => [.nil]
  | m+1 => (words m).map (.cons false) ++ (words m).map (.cons true)

def K (m : Nat) : Int := 2 ^ m
def N (m : Nat) : Int := K m * K m

theorem K_pos (m : Nat) : 0 < K m := Int.pow_pos (by decide : (0 : Int) < 2)
theorem N_pos (m : Nat) : 0 < N m := Int.mul_pos (K_pos m) (K_pos m)
theorem N_card (m : Nat) : N m = 2 ^ (2*m) := by
  rw [Nat.two_mul, Int.pow_add]
  rfl

theorem K_step (m : Nat) : K (m+1) = K m * 2 := Int.pow_succ 2 m

variable {m : Nat}

theorem words_card (m : Nat) : ((words m).length : Int) = K m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [words, List.length_append, List.length_map, Int.natCast_add, ih, K_step]
    omega

/-- The real sign of the binary dot product, in integral form. -/
def dot : {m : Nat} → Bits m → Bits m → Int
  | _, .nil, .nil => 1
  | _, .cons b u, .cons c v => if b && c then -dot u v else dot u v

theorem dot_symm (a b : Bits m) : dot a b = dot b a := by
  induction a with
  | nil => cases b; rfl
  | cons i a ih =>
    cases b with
    | cons j b => simp only [dot, Bool.and_comm i j, ih b]

theorem dot_zero (a : Bits m) : dot (zeros m) a = 1 := by
  induction a with
  | nil => rfl
  | cons _ _ ih => simpa only [zeros, dot, Bool.false_and, Bool.false_eq_true, ite_false] using ih

theorem dot_sign (a b : Bits m) : IsSign (dot a b) := by
  induction a with
  | nil => cases b; exact Or.inl rfl
  | cons i a ih =>
    cases b with
    | cons j b =>
      have t := ih b
      unfold IsSign at *
      rw [dot]
      split <;> omega

theorem dot_orthogonal (a b : Bits m) :
    total (words m) (fun x => dot a x * dot b x) = if a = b then K m else 0 := by
  induction a with
  | nil => cases b; rfl
  | @cons m i a ih =>
    cases b with
    | cons j b =>
      cases i <;> cases j <;>
        simp [words, total_append, total_map, dot, Int.neg_mul, Int.mul_neg,
          show ∀ f : Bits m → Int, total (words m) (fun x => -f x) = -total (words m) f from by
            intro f
            simpa using (total_sub (words m) (fun _ => 0) f),
          ih b, K_step]
      all_goals split <;> omega

theorem words_delta (a : Bits m) (f : Bits m → Int) :
    total (words m) (fun x => if a = x then f x else 0) = f a := by
  induction a with
  | nil => simp [words]
  | cons i a ih =>
    cases i <;> simp [words, total_append, total_map, ih]

abbrev Point (m : Nat) := Bits m × Bits m
def origin (m : Nat) : Point m := (zeros m, zeros m)
def grid (m : Nat) : List (Point m) :=
  (words m).flatMap fun a => (words m).map fun b => (a,b)

def punctured (m : Nat) : List (Point m) :=
  (grid m).filter fun b => decide (b ≠ origin m)

def chi (b g : Point m) : Int := dot b.1 g.1 * dot b.2 g.2
def bent (g : Point m) : Int := dot g.1 g.2

theorem grid_sum (f : Point m → Int) :
    total (grid m) f = total (words m) (fun a => total (words m) (fun b => f (a,b))) := by
  simp only [grid, total_flatMap, total_map]

theorem grid_card (m : Nat) : ((grid m).length : Int) = N m := by
  have h := grid_sum (m := m) (fun _ => 1)
  simpa only [total_const, Int.mul_one, words_card, N] using h

theorem grid_delta (a : Point m) (f : Point m → Int) :
    total (grid m) (fun x => if a = x then f x else 0) = f a := by
  rw [grid_sum]
  apply Eq.trans _ (words_delta a.1 (fun x => f (x,a.2)))
  apply total_congr
  intro x
  by_cases hx : a.1 = x
  · subst x
    simpa [Prod.ext_iff] using words_delta a.2 (fun y => f (a.1,y))
  · simp [Prod.ext_iff, hx]

theorem punctured_ne {b : Point m} (hb : b ∈ punctured m) : b ≠ origin m := by
  simpa [punctured] using (List.mem_filter.mp hb).2

theorem total_filter_ne [DecidableEq α] (xs : List α) (o : α) (f : α → Int) :
    total (xs.filter fun b => decide (b ≠ o)) f =
      total xs f - total xs (fun b => if o = b then f b else 0) := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    simp only [List.filter_cons, decide_eq_true_eq]
    split
    · next hb => simp only [total_cons, ih, Ne.symm hb, ite_false]; omega
    · next hb =>
        have he : b = o := by simpa using hb
        subst b
        simp only [total_cons, ih, ite_true]
        omega

theorem punctured_sum (f : Point m → Int) :
    total (punctured m) f = total (grid m) f - f (origin m) := by
  rw [punctured, total_filter_ne, grid_delta]

theorem punctured_card (m : Nat) : ((punctured m).length : Int) = N m - 1 := by
  simpa only [total_const, Int.mul_one, grid_card] using punctured_sum (m := m) (fun _ => 1)

theorem chi_symm (b g : Point m) : chi b g = chi g b := by
  rw [chi, chi, dot_symm b.1, dot_symm b.2]

@[simp] theorem chi_zero (g : Point m) : chi (origin m) g = 1 := by
  simp [chi, origin, dot_zero]

@[simp] theorem chi_at_zero (b : Point m) : chi b (origin m) = 1 := by
  rw [chi_symm, chi_zero]

theorem chi_sign (b g : Point m) : IsSign (chi b g) :=
  (dot_sign _ _).mul (dot_sign _ _)

theorem bent_sign (b : Point m) : IsSign (bent b) := dot_sign _ _
@[simp] theorem bent_zero (m : Nat) : bent (origin m) = 1 := dot_zero _

theorem orthogonal (a b : Point m) :
    total (grid m) (fun x => chi a x * chi b x) = if a = b then N m else 0 := by
  rw [grid_sum]
  have rearrange (x y : Bits m) :
      chi a (x,y) * chi b (x,y) =
        (dot a.1 x * dot b.1 x) * (dot a.2 y * dot b.2 y) := by
    simp only [chi]
    grind only
  simp only [rearrange, mul_total, dot_orthogonal, total_mul]
  by_cases h : a.1 = b.1 <;> by_cases k : a.2 = b.2 <;> simp [Prod.ext_iff, h, k, N]

/-- Integral Walsh transform. Its square is N times the identity. -/
def walsh (f : Point m → Int) (g : Point m) : Int :=
  total (grid m) fun b => f b * chi b g

theorem walsh_zero (f : Point m → Int) : walsh f (origin m) = total (grid m) f := by
  simp [walsh]

theorem walsh_sub (f h : Point m → Int) (g : Point m) :
    walsh (fun x => f x - h x) g = walsh f g - walsh h g := by
  simp only [walsh, Int.sub_mul, total_sub]

theorem walsh_mul (c : Int) (f : Point m → Int) (g : Point m) :
    walsh (fun x => c * f x) g = c * walsh f g := by
  simp only [walsh, Int.mul_assoc, mul_total]

theorem walsh_pair (f h : Point m → Int) :
    total (grid m) (fun g => walsh f g * h g) =
      total (grid m) (fun b => f b * walsh h b) := by
  unfold walsh
  simp only [← total_mul, ← mul_total]
  rw [total_swap]
  apply total_congr
  intro b
  apply total_congr
  intro g
  rw [chi_symm b g]
  grind only

theorem inversion (f : Point m → Int) (g : Point m) :
    walsh (walsh f) g = N m * f g := by
  have pair := walsh_pair f (fun b => chi g b)
  have eq (b : Point m) :
      walsh (fun x => chi g x) b = if g = b then N m else 0 := by
    unfold walsh
    rw [← orthogonal]
    exact total_congr fun x => by rw [chi_symm x b]
  calc
    walsh (walsh f) g = total (grid m) (fun b => walsh f b * chi g b) :=
      total_congr fun b => by rw [chi_symm b g]
    _ = _ := pair
    _ = total (grid m) (fun b => if g = b then N m * f b else 0) := by
      apply total_congr
      intro b
      rw [eq]
      split <;> simp [Int.mul_comm]
    _ = _ := grid_delta g (fun b => N m * f b)

theorem parseval (f h : Point m → Int) :
    total (grid m) (fun g => walsh f g * walsh h g) =
      N m * total (grid m) (fun b => f b * h b) := by
  rw [walsh_pair, ← mul_total]
  exact total_congr fun b => by rw [inversion]; grind only

/-- The bent signs are an eigenvector, including frequency zero. -/
theorem bent_transform (g : Point m) : walsh bent g = K m * bent g := by
  rw [walsh, grid_sum]
  have step (x : Bits m) :
      total (words m) (fun y => bent (x,y) * chi (x,y) g) =
        if g.2 = x then K m * dot g.1 x else 0 := by
    calc
      _ = total (words m) (fun y => (dot g.2 y * dot x y) * dot g.1 x) := by
        apply total_congr
        intro y
        simp only [bent, chi, dot_symm x g.1, dot_symm y g.2]
        grind only
      _ = _ := by
        rw [total_mul, dot_orthogonal]
        split <;> simp
  simp only [step]
  exact words_delta g.2 (fun x => K m * dot g.1 x)

/-! ## Punctured sums and the integer parity gap -/

/-- Set the constant coefficient to zero. -/
def eraseZero (u : Point m → Int) (b : Point m) : Int :=
  if origin m = b then 0 else u b

theorem erase_sum (u : Point m → Int) :
    total (grid m) (eraseZero u) = total (punctured m) u := by
  rw [punctured_sum, ← grid_delta (origin m) u, ← total_sub]
  apply total_congr
  intro b
  unfold eraseZero
  split <;> omega

def wave (u : Point m → Int) (g : Point m) : Int :=
  total (punctured m) fun b => u b * chi b g

theorem wave_eq (u : Point m → Int) (g : Point m) :
    wave u g = walsh u g - u (origin m) := by
  simp only [wave, punctured_sum, chi_zero, Int.mul_one, walsh]

theorem wave_transform (u : Point m → Int) : wave u = walsh (eraseZero u) := by
  funext g
  unfold wave walsh
  rw [← erase_sum]
  apply total_congr
  intro b
  unfold eraseZero
  split <;> simp

theorem wave_mean (u : Point m → Int) : total (grid m) (wave u) = 0 := by
  rw [wave_transform, ← walsh_zero, inversion]
  simp [eraseZero]

theorem wave_pair (u s : Point m → Int) :
    total (grid m) (fun g => wave u g * wave s g) =
      N m * total (punctured m) (fun b => u b * s b) := by
  rw [wave_transform, wave_transform, parseval, ← erase_sum]
  apply congrArg (fun a => N m * a)
  apply total_congr
  intro b
  unfold eraseZero
  split <;> simp

theorem bent_wave (g : Point m) : wave bent g = K m * bent g - 1 := by
  rw [wave_eq, bent_transform, bent_zero]

def Signs (s : Point m → Int) : Prop := ∀ b, b ≠ origin m → IsSign (s b)

theorem wave_energy {s : Point m → Int} (hs : Signs s) :
    total (grid m) (fun g => wave s g * wave s g) = N m * (N m - 1) := by
  rw [wave_pair]
  have eq : total (punctured m) (fun b => s b * s b) =
      total (punctured m) (fun _ => 1) := by
    apply Int.le_antisymm
    · exact total_le _ fun b hb => Int.le_of_eq (hs b (punctured_ne hb)).sq
    · exact total_le _ fun b hb => Int.le_of_eq (hs b (punctured_ne hb)).sq.symm
  rw [eq, total_const, punctured_card, Int.mul_one]

theorem sign_parity (xs : List α) (f : α → Int) (hf : ∀ x ∈ xs, IsSign (f x)) :
    total xs f % 2 = (xs.length : Int) % 2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have t := ih fun y hy => hf y (by simp [hy])
    have hx := hf x (by simp)
    rw [total_cons, List.length_cons]
    rcases hx with hx | hx <;> omega

theorem wave_odd (hm : 0 < m) {s : Point m → Int} (hs : Signs s) (g : Point m) :
    wave s g % 2 = 1 := by
  unfold wave
  rw [sign_parity _ _ (fun b hb => (hs b (punctured_ne hb)).mul (chi_sign b g)),
      punctured_card]
  cases m with
  | zero => omega
  | succ m =>
    have eq : N (m+1) = (K m * K m * 2) * 2 := by
      rw [N, K_step]
      grind only
    rw [eq]
    omega

theorem square_nonneg (x : Int) : 0 ≤ x*x := by
  rw [← Int.natAbs_mul_self]
  omega

theorem square_ge_one {x : Int} (hx : x ≠ 0) : 1 ≤ x*x := by
  have h := Int.natAbs_pos.mpr hx
  rw [← Int.natAbs_mul_self]
  exact Int.ofNat_le.mpr (Nat.mul_pos h h)

theorem mag_square (x : Int) : mag x * mag x = x*x := by
  rcases mag_cases x with h | h <;> grind only

theorem gap_bound (k x : Int) (he : k % 2 = 0) (ho : x % 2 = 1) :
    2*k*mag x ≤ x*x + (k*k-1) := by
  have h : mag x - k ≠ 0 := by
    rcases mag_cases x with ht | ht <;> omega
  have hsq := square_ge_one h
  have eq : (mag x-k)*(mag x-k) = x*x + k*k - 2*k*mag x := by
    have t := mag_square x
    grind only
  omega

/-- Uniform sharp Walsh bound. The sign at the origin is unrestricted. -/
theorem uniform_bound (hm : 0 < m) {s : Point m → Int} (hs : Signs s) :
    K m * total (grid m) (fun g => mag (wave s g)) ≤ N m * (N m - 1) := by
  have ke : K m % 2 = 0 := by
    cases m with
    | zero => omega
    | succ m => rw [K_step]; omega
  have h : total (grid m) (fun g => 2*K m*mag (wave s g)) ≤
      total (grid m) (fun g => wave s g * wave s g + (N m - 1)) :=
    total_le _ fun g _ => gap_bound _ _ ke (wave_odd hm hs g)
  rw [mul_total, total_add, wave_energy hs, total_const, grid_card, Int.mul_assoc] at h
  omega

/-- The punctured bent sum attains equality, even for the empty punctured cube at m = 0. -/
theorem bent_sharp (m : Nat) :
    K m * total (grid m) (fun g => mag (wave bent g)) = N m * (N m - 1) := by
  have eq (g : Point m) : mag (wave bent g) = K m - bent g := by
    rw [bent_wave]
    have pos := K_pos m
    unfold mag
    rcases bent_sign g with h | h <;> rw [h] <;> simp <;> omega
  have mass : total (grid m) bent = K m := by
    rw [← walsh_zero, bent_transform, bent_zero, Int.mul_one]
  simp only [eq, total_sub, total_const, grid_card, mass, N]
  grind only

/-! ## The half-range inequality -/

theorem box_product {x lo hi : Int} (hlo : lo ≤ x) (hhi : x ≤ hi) (y : Int) :
    (2*x - (hi+lo))*y ≤ (hi-lo)*mag y := by
  by_cases hy : 0 ≤ y
  · have he : mag y = y := by unfold mag; omega
    rw [he]
    exact Int.mul_le_mul_of_nonneg_right (by omega) hy
  · have he : mag y = -y := by unfold mag; omega
    rw [he, ← Int.neg_mul_neg (2*x - (hi+lo)) y]
    exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega)

/-- If every nonconstant Walsh sum lies in [lo, hi], twice K times the
    coefficient mass is at most (N-1) times the width. No extrema or
    orthogonality facts are required as input. -/
theorem oscillation (hm : 0 < m) (u : Point m → Int) (lo hi : Int)
    (bounds : ∀ g, lo ≤ wave u g ∧ wave u g ≤ hi) :
    2 * K m * total (punctured m) (fun b => mag (u b)) ≤ (N m - 1) * (hi-lo) := by
  let s : Point m → Int := fun b => sign (u b)
  have hs : Signs s := fun b _ => sign_isSign (u b)
  have hwidth : 0 ≤ hi-lo := by
    have t := bounds (origin m)
    omega
  have htest : total (grid m) (fun g => (2*wave u g - (hi+lo))*wave s g) ≤
      total (grid m) (fun g => (hi-lo)*mag (wave s g)) :=
    total_le _ fun g _ => box_product (bounds g).1 (bounds g).2 _
  have hprod (b : Point m) : u b * s b = mag (u b) :=
    (Int.mul_comm _ _).trans (sign_mul _)
  simp only [Int.sub_mul (2 * _) (hi+lo), Int.mul_assoc 2, total_sub, mul_total,
    wave_pair, wave_mean, Int.mul_zero, Int.sub_zero, hprod] at htest
  have hub := uniform_bound hm hs
  apply Int.le_of_mul_le_mul_left _ (N_pos m)
  calc
    _ = K m * (2 * (N m * total (punctured m) (fun b => mag (u b)))) := by grind only
    _ ≤ K m * ((hi-lo)*total (grid m) (fun g => mag (wave s g))) :=
      Int.mul_le_mul_of_nonneg_left htest (Int.le_of_lt (K_pos m))
    _ = (hi-lo) * (K m * total (grid m) (fun g => mag (wave s g))) := by grind only
    _ ≤ (hi-lo) * (N m * (N m - 1)) := Int.mul_le_mul_of_nonneg_left hub hwidth
    _ = _ := by grind only

theorem bent_interval (g : Point m) :
    -K m - 1 ≤ wave bent g ∧ wave bent g ≤ K m - 1 := by
  rw [bent_wave]
  have h := K_pos m
  rcases bent_sign g with he | he <;> rw [he] <;> simp <;> omega

theorem oscillation_sharp (m : Nat) :
    2 * K m * total (punctured m) (fun b => mag (bent b)) =
      (N m - 1) * ((K m - 1) - (-K m - 1)) := by
  simp only [(bent_sign _).abs, total_const, punctured_card]
  grind only

/-! ## Erasing occupied classes

A Boolean function is the indicator of the deleted set. Its size counts
distinct points, regardless of repeated observations of the same class.
The frequency weights below are K times the weights in (27) of the paper.
-/

def size (E : Point m → Bool) : Int :=
  total (grid m) fun g => if E g then 1 else 0

def trimmed (E : Point m → Bool) (g : Point m) : Int := if E g then 0 else bent g
def weight (E : Point m → Bool) : Point m → Int := walsh (trimmed E)
def mass (E : Point m → Bool) : Int := K m * (N m - size E) - weight E (origin m)

/-- Exact response without the frequency-zero column. Both the local
    contribution and its deterministic subtraction vanish on E when 0 ∈ E. -/
theorem response (E : Point m → Bool) (h0 : E (origin m) = true) (g : Point m) :
    total (punctured m) (fun b => weight E b * (chi b g - 1)) =
      if E g then 0 else N m * bent g := by
  rw [punctured_sum]
  simp only [chi_zero, Int.sub_self, Int.mul_zero, Int.sub_zero]
  simp only [Int.mul_sub, Int.mul_one, total_sub]
  change walsh (weight E) g - total (grid m) (weight E) = _
  rw [← walsh_zero, weight, inversion, inversion]
  simp only [trimmed, h0, ite_true, Int.mul_zero, Int.sub_zero]
  split <;> simp

theorem weight_sum (E : Point m → Bool) (h0 : E (origin m) = true) :
    total (punctured m) (weight E) = -weight E (origin m) := by
  rw [punctured_sum, ← walsh_zero, weight, inversion]
  simp [trimmed, h0]

theorem weight_deviation (E : Point m → Bool) (b : Point m) :
    mag (K m * bent b - weight E b) ≤ size E := by
  rw [← bent_transform, weight, ← walsh_sub]
  unfold walsh size
  apply Int.le_trans (mag_total_le _ _)
  apply total_le
  intro g _
  rw [mag_mul, (chi_sign g b).abs, Int.mul_one]
  by_cases h : E g = true
  · simp [trimmed, h, (bent_sign g).abs]
  · simp [trimmed, h, mag]

theorem weight_margin (E : Point m → Bool) (b : Point m) :
    K m - size E ≤ bent b * weight E b := by
  have h := (mag_le.mp (weight_deviation E b))
  rcases bent_sign b with he | he <;> simp only [he, Int.mul_one, Int.one_mul, Int.neg_mul, Int.mul_neg] at h ⊢ <;> omega

theorem aligned {E : Point m → Bool} (small : size E < K m) (b : Point m) :
    0 < bent b * weight E b := by
  have h := weight_margin E b
  omega

theorem abs_weight {E : Point m → Bool} (small : size E < K m) (b : Point m) :
    mag (weight E b) = bent b * weight E b := by
  have h := aligned small b
  rcases bent_sign b with he | he <;> simp only [he, mag, Int.one_mul, Int.neg_mul] at h ⊢ <;> omega

theorem trimmed_dot (E : Point m → Bool) :
    total (grid m) (fun g => trimmed E g * bent g) = N m - size E := by
  have id (g : Point m) : trimmed E g * bent g = 1 - (if E g then 1 else 0) := by
    unfold trimmed
    split <;> simp [(bent_sign g).sq]
  simp only [id, total_sub, total_const, grid_card, Int.mul_one, size]

/-- Signed mass against the demand fixed by the quadratic form.
    This identity still holds after the weights cease to align. -/
theorem signed_mass (E : Point m → Bool) :
    total (punctured m) (fun b => weight E b * bent b) = mass E := by
  rw [punctured_sum, weight, walsh_pair]
  have h (g : Point m) : trimmed E g * walsh bent g = K m * (trimmed E g * bent g) := by
    rw [bent_transform]
    grind only
  simp only [h, mul_total, trimmed_dot, bent_zero, Int.mul_one, mass, weight]

theorem absolute_mass {E : Point m → Bool} (small : size E < K m) :
    total (punctured m) (fun b => mag (weight E b)) = mass E := by
  rw [← signed_mass]
  exact total_congr fun b => (abs_weight small b).trans (Int.mul_comm _ _)

theorem mass_lower {E : Point m → Bool} (small : size E < K m) :
    (N m - 1) * (K m - size E) ≤ mass E := by
  rw [← absolute_mass small, ← punctured_card, ← total_const]
  exact total_le _ fun b _ => by rw [abs_weight small]; exact weight_margin E b

theorem weight_energy (E : Point m → Bool) :
    total (grid m) (fun b => weight E b * weight E b) = N m * (N m - size E) := by
  rw [weight, parseval, ← trimmed_dot]
  apply congrArg (fun a => N m * a)
  apply total_congr
  intro g
  unfold trimmed
  split <;> simp

/-- An absolute bound independent of sign alignment, for two-sided targets. -/
theorem weight_budget (E : Point m → Bool) :
    total (punctured m) (fun b => mag (weight E b)) ≤ K m * N m := by
  have hE : 0 ≤ size E := by
    apply Int.le_trans (Int.le_of_eq (total_zero (grid m)).symm)
    exact total_le _ fun g _ => by split <;> decide
  have hpt (x : Int) : 2 * K m * mag x ≤ x*x + N m := by
    have h := square_nonneg (mag x - K m)
    have eq : (mag x - K m)*(mag x - K m) = x*x + N m - 2*K m*mag x := by
      have hx := mag_square x
      unfold N
      grind only
    omega
  have h : total (grid m) (fun b => 2 * K m * mag (weight E b)) ≤
      total (grid m) (fun b => weight E b * weight E b + N m) :=
    total_le _ fun b _ => hpt _
  rw [mul_total, total_add, weight_energy, total_const, grid_card, Int.mul_sub] at h
  have he := Int.mul_nonneg (Int.le_of_lt (N_pos m)) hE
  have ht : total (grid m) (fun b => mag (weight E b)) ≤ K m * N m := by
    apply Int.le_of_mul_le_mul_left _ (Int.mul_pos (by decide : (0 : Int) < 2) (K_pos m))
    rw [show 2 * K m * (K m * N m) = 2 * (N m * N m) by unfold N; grind only]
    omega
  rw [punctured_sum]
  have h0 := mag_nonneg (weight E (origin m))
  omega

/-! ## A fixed demand tested against arbitrary local data -/

/-- Use l = 0 for ratios. For raw values l is the fixed translation. -/
def model (xs : List α) (loc : α → Point m) (a : α → Int) (l : Int) (b : Point m) : Int :=
  l + total xs (fun i => a i * (chi b (loc i) - 1))

/-- Total absolute contribution of observations outside the deleted set. -/
def tail (E : Point m → Bool) (xs : List α) (loc : α → Point m) (a : α → Int) : Int :=
  total xs fun i => if E (loc i) then 0 else mag (a i)

def test (E : Point m → Bool) (z : Point m → Int) : Int :=
  total (punctured m) fun b => weight E b * z b

theorem model_test (E : Point m → Bool) (h0 : E (origin m) = true)
    (xs : List α) (loc : α → Point m) (a : α → Int) (l : Int) :
    test E (model xs loc a l) =
      -weight E (origin m) * l +
        total xs (fun i => a i * (if E (loc i) then 0 else N m * bent (loc i))) := by
  unfold test model
  simp only [Int.mul_add (weight E _), total_add, total_mul, weight_sum E h0]
  apply congrArg (fun t => -weight E (origin m) * l + t)
  simp only [← mul_total]
  rw [total_swap]
  apply total_congr
  intro i
  rw [← response E h0, ← mul_total]
  apply total_congr
  intro b
  grind only

theorem model_upper (E : Point m → Bool) (h0 : E (origin m) = true)
    (xs : List α) (loc : α → Point m) (a : α → Int) (l : Int) :
    test E (model xs loc a l) ≤ N m * tail E xs loc a - weight E (origin m) * l := by
  rw [model_test E h0, Int.neg_mul, Int.add_comm, ← Int.sub_eq_add_neg]
  apply Int.sub_le_sub_right
  rw [tail, ← mul_total]
  apply total_le
  intro i _
  by_cases h : E (loc i) = true
  · simp [h]
  · simp only [h]
    have hmag : mag (a i * (N m * bent (loc i))) = N m * mag (a i) := by
      rw [mag_mul, mag_mul, (bent_sign _).abs, Int.mul_one,
        show mag (N m) = N m from Int.natAbs_of_nonneg (Int.le_of_lt (N_pos m)), Int.mul_comm]
    exact Int.le_trans (le_mag _) (Int.le_of_eq hmag)

theorem one_sided_test {E : Point m → Bool} (small : size E < K m)
    (z f : Point m → Int) (t δ : Int)
    (demand : ∀ b, b ≠ origin m → t ≤ bent b * z b)
    (error : ∀ b, b ≠ origin m → mag (z b - f b) ≤ δ) :
    (t-δ) * mass E ≤ test E f := by
  rw [← absolute_mass small, ← mul_total]
  apply total_le
  intro b hb
  have he := error b (punctured_ne hb)
  have hd := demand b (punctured_ne hb)
  have hδ : mag (bent b * (z b - f b)) ≤ δ := by
    rw [mag_mul, (bent_sign b).abs, Int.one_mul]
    exact he
  have h := (mag_le.mp hδ).2
  rw [Int.mul_sub] at h
  calc
    _ ≤ (bent b * f b) * mag (weight E b) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (mag_nonneg _)
    _ = weight E b * f b := by
      rw [abs_weight small]
      have hsq := (bent_sign b).sq
      grind only

/-- The one-sided upper certificate with an arbitrary common translation.
    Neither the data nor the size of the pointwise error is fixed in advance. -/
theorem obstruction {E : Point m → Bool} (h0 : E (origin m) = true)
    (small : size E < K m) (xs : List α) (loc : α → Point m) (a : α → Int)
    (l : Int) (z : Point m → Int) (t δ : Int)
    (demand : ∀ b, b ≠ origin m → t ≤ bent b * z b)
    (error : ∀ b, b ≠ origin m → mag (z b - model xs loc a l b) ≤ δ) :
    (t-δ) * (K m * (N m - size E) - weight E (origin m)) ≤
      N m * tail E xs loc a - weight E (origin m) * l :=
  Int.le_trans (one_sided_test small z _ t δ demand error) (model_upper E h0 xs loc a l)

/-- For a two-sided target the signed mass suffices for *any* deletion.
    Bound the error with the full energy estimate, without sign alignment. -/
theorem approximation {E : Point m → Bool} (h0 : E (origin m) = true)
    (xs : List α) (loc : α → Point m) (a : α → Int)
    (l : Int) (z : Point m → Int) (t η δ : Int) (hn : 0 ≤ η+δ)
    (target : ∀ b, b ≠ origin m → mag (t*bent b - z b) ≤ η)
    (error : ∀ b, b ≠ origin m → mag (z b - model xs loc a l b) ≤ δ) :
    t * mass E - (η+δ) * (K m * N m) ≤
      N m * tail E xs loc a - weight E (origin m) * l := by
  apply Int.le_trans _ (model_upper E h0 xs loc a l)
  have hbudget := Int.mul_le_mul_of_nonneg_left (weight_budget E) hn
  apply Int.le_trans (Int.sub_le_sub_left hbudget (t * mass E))
  rw [← signed_mass, ← mul_total, ← mul_total, ← total_sub]
  apply total_le
  intro b hb
  have ht := mag_le.mp (target b (punctured_ne hb))
  have he := mag_le.mp (error b (punctured_ne hb))
  let d := t*bent b - model xs loc a l b
  have h : mag d ≤ η+δ := mag_le.mpr (by unfold d; omega)
  have hw : weight E b * d ≤ (η+δ) * mag (weight E b) := by
    apply Int.le_trans (le_mag _)
    rw [mag_mul, Int.mul_comm]
    exact Int.mul_le_mul_of_nonneg_right h (mag_nonneg _)
  have heq : weight E b * d = t * (weight E b * bent b) -
      weight E b * model xs loc a l b := by unfold d; grind only
  omega

/-! ## Contracting several simultaneous demands -/

/-- Projection in a prescribed direction. The direction need not be normalised. -/
def project (js : List β) (v : β → Int) (u : β → Int) : Int :=
  total js fun j => v j * u j

def norm (js : List β) (v : β → Int) : Int := total js fun j => mag (v j)

theorem norm_nonneg (js : List β) (v : β → Int) : 0 ≤ norm js v := by
  apply Int.le_trans (Int.le_of_eq (total_zero js).symm)
  exact total_le _ fun _ _ => mag_nonneg _

theorem project_error (js : List β) (v z f : β → Int) (δ : Int)
    (herr : ∀ j ∈ js, mag (z j - f j) ≤ δ) :
    mag (project js v z - project js v f) ≤ δ * norm js v := by
  unfold project norm
  rw [← total_sub, ← mul_total]
  apply Int.le_trans (mag_total_le _ _)
  apply total_le
  intro j hj
  rw [← Int.mul_sub, mag_mul, Int.mul_comm]
  exact Int.mul_le_mul_of_nonneg_right (herr j hj) (mag_nonneg _)

theorem project_demand (js : List β) (v z : β → Int) (s t : Int)
    (hd : ∀ j ∈ js, t ≤ sign (v j) * s * z j) :
    t * norm js v ≤ s * project js v z := by
  unfold norm project
  rw [← mul_total, ← mul_total]
  apply total_le
  intro j hj
  calc
    _ ≤ sign (v j) * s * z j * mag (v j) :=
      Int.mul_le_mul_of_nonneg_right (hd j hj) (mag_nonneg _)
    _ = s * ((mag (v j) * sign (v j)) * z j) := by grind only
    _ = _ := by rw [mag_sign]

theorem project_model (js : List β) (v : β → Int) (xs : List α)
    (loc : α → Point m) (a : β → α → Int) (l : β → Int) (b : Point m) :
    project js v (fun j => model xs loc (a j) (l j) b) =
      model xs loc (fun i => project js v (fun j => a j i)) (project js v l) b := by
  unfold project model
  simp only [Int.mul_add (v _), total_add]
  apply congrArg (fun t => total js (fun j => v j * l j) + t)
  simp only [← mul_total, ← total_mul]
  rw [total_swap]
  simp only [Int.mul_assoc]

/-- A common tuple of locations for the whole list of lifts. The tail is
    charged *after* contraction, retaining cancellation among the lifts. -/
theorem mixed_obstruction {E : Point m → Bool} (h0 : E (origin m) = true)
    (small : size E < K m) (js : List β) (v : β → Int) (xs : List α)
    (loc : α → Point m) (a : β → α → Int) (l : β → Int)
    (z : β → Point m → Int) (t δ : Int)
    (demand : ∀ j ∈ js, ∀ b, b ≠ origin m → t ≤ sign (v j) * bent b * z j b)
    (error : ∀ j ∈ js, ∀ b, b ≠ origin m → mag (z j b - model xs loc (a j) (l j) b) ≤ δ) :
    (t-δ) * norm js v * mass E ≤
      N m * tail E xs loc (fun i => project js v (fun j => a j i)) -
        weight E (origin m) * project js v l := by
  rw [Int.sub_mul t δ]
  apply obstruction h0 small xs loc _ _ (fun b => project js v (fun j => z j b))
  · intro b hb
    exact project_demand js v (fun j => z j b) _ _ (fun j hj => demand j hj b hb)
  · intro b hb
    rw [← project_model]
    exact project_error js v _ _ δ (fun j hj => error j hj b hb)

theorem mixed_approximation {E : Point m → Bool} (h0 : E (origin m) = true)
    (js : List β) (v : β → Int) (xs : List α)
    (loc : α → Point m) (a : β → α → Int) (l : β → Int)
    (z : β → Point m → Int) (t η δ : Int) (hn : 0 ≤ η+δ)
    (target : ∀ j ∈ js, ∀ b, b ≠ origin m →
      mag (t * (sign (v j) * bent b) - z j b) ≤ η)
    (error : ∀ j ∈ js, ∀ b, b ≠ origin m → mag (z j b - model xs loc (a j) (l j) b) ≤ δ) :
    t * norm js v * mass E - ((η+δ) * norm js v) * (K m * N m) ≤
      N m * tail E xs loc (fun i => project js v (fun j => a j i)) -
        weight E (origin m) * project js v l := by
  rw [Int.add_mul η δ]
  apply approximation h0 xs loc _ _ (fun b => project js v (fun j => z j b))
  · rw [← Int.add_mul]
    exact Int.mul_nonneg hn (norm_nonneg _ _)
  · intro b hb
    have heq : t * norm js v * bent b =
        project js v (fun j => t * (sign (v j) * bent b)) := by
      unfold norm project
      rw [← mul_total, ← total_mul]
      apply total_congr
      intro j
      rw [← sign_mul]
      grind only
    rw [heq]
    exact project_error js v _ _ η (fun j hj => target j hj b hb)
  · intro b hb
    rw [← project_model]
    exact project_error js v _ _ δ (fun j hj => error j hj b hb)

/-! ## Deletion directly from the list of small observations -/

def occupied (early : List α) (loc : α → Point m) (g : Point m) : Bool :=
  decide (g = origin m ∨ g ∈ early.map loc)

@[simp] theorem occupied_zero (early : List α) (loc : α → Point m) :
    occupied early loc (origin m) = true := by simp [occupied]

theorem occupied_mem (early : List α) (loc : α → Point m) {i : α} (hi : i ∈ early) :
    occupied early loc (loc i) = true := by
  exact decide_eq_true (Or.inr (List.mem_map.mpr ⟨i, hi, rfl⟩))

theorem occupied_size (early : List α) (loc : α → Point m) :
    size (occupied early loc) ≤ (early.length : Int) + 1 := by
  induction early with
  | nil =>
    have heq : size (occupied [] loc) = 1 := by
      simpa [size, occupied, eq_comm] using grid_delta (origin m) (fun _ => 1)
    simp [heq]
  | cons i early ih =>
    have h : size (occupied (i :: early) loc) ≤ size (occupied early loc) + 1 := by
      have delta := grid_delta (loc i) (fun _ => 1)
      apply Int.le_trans _ (Int.le_of_eq (congrArg (fun n => size (occupied early loc) + n) delta))
      unfold size
      rw [← total_add]
      apply total_le
      intro g _
      simp only [occupied, decide_eq_true_eq, List.map_cons, List.mem_cons]
      by_cases he : loc i = g
      · subst g
        simp
        split <;> decide
      · simp [he, Ne.symm he]
    rw [List.length_cons]
    omega

theorem occupied_tail (early late : List α) (loc : α → Point m) (a : α → Int) :
    tail (occupied early loc) (early ++ late) loc a ≤ total late (fun i => mag (a i)) := by
  have he : total early (fun i => if occupied early loc (loc i) then 0 else mag (a i)) ≤ 0 := by
    apply Int.le_trans _ (Int.le_of_eq (total_zero early))
    exact total_le _ fun i hi => by simp [occupied_mem early loc hi]
  unfold tail
  rw [total_append]
  apply Int.le_trans (Int.add_le_add_right he _)
  rw [Int.zero_add]
  apply total_le
  intro i _
  split
  · exact mag_nonneg _
  · exact Int.le_refl _

/-- The early and late lists can have repeated locations. Only the late list
    contributes on the right. The easy sufficient count condition avoids
    any need to supply a set of occupied classes or Walsh weights. -/
theorem small_prime_deletion (early late : List α) (loc : α → Point m)
    (few : (early.length : Int) + 1 < K m)
    (js : List β) (v : β → Int) (a : β → α → Int) (l : β → Int)
    (z : β → Point m → Int) (t δ : Int)
    (demand : ∀ j ∈ js, ∀ b, b ≠ origin m → t ≤ sign (v j) * bent b * z j b)
    (error : ∀ j ∈ js, ∀ b, b ≠ origin m →
      mag (z j b - model (early ++ late) loc (a j) (l j) b) ≤ δ) :
    (t-δ) * norm js v * mass (occupied early loc) ≤
      N m * total late (fun i => mag (project js v (fun j => a j i))) -
        weight (occupied early loc) (origin m) * project js v l := by
  have small := Int.lt_of_le_of_lt (occupied_size early loc) few
  apply Int.le_trans (mixed_obstruction (occupied_zero early loc) small js v
    (early ++ late) loc a l z t δ demand error)
  apply Int.sub_le_sub_right
  exact Int.mul_le_mul_of_nonneg_left (occupied_tail early late loc _) (Int.le_of_lt (N_pos m))

/-! ## Symmetric finite trace distributions

The sample list describes pairs A and -A. Its support sum is the sum
of the widths, i.e. twice the sample size times the mean support.
Both support inequalities are derived from a scalar absolute moment.
-/

theorem words_mem (a : Bits m) : a ∈ words m := by
  induction a with
  | nil => simp [words]
  | cons i a ih =>
    cases i <;> simp [words, ih]

theorem grid_mem (x : Point m) : x ∈ grid m :=
  List.mem_flatMap.mpr ⟨x.1, words_mem _, List.mem_map.mpr ⟨x.2, words_mem _, rfl⟩⟩

/-- The initial value is a member of the grid, including at dimension zero. -/
def peak (f : Point m → Int) : Int :=
  (grid m).foldr (fun g n => max (f g) n) (f (origin m))

theorem le_peak (f : Point m → Int) (x : Point m) : f x ≤ peak f := by
  have aux (xs : List (Point m)) (hx : x ∈ xs) :
      f x ≤ xs.foldr (fun g n => max (f g) n) (f (origin m)) := by
    induction xs with
    | nil => simp at hx
    | cons g xs ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp hx with h | h
      · subst g; exact Int.le_max_left _ _
      · exact Int.le_trans (ih h) (Int.le_max_right _ _)
  exact aux _ (grid_mem x)

theorem peak_le (f : Point m → Int) {a : Int} (h : ∀ g, f g ≤ a) : peak f ≤ a := by
  have aux (xs : List (Point m)) :
      xs.foldr (fun g n => max (f g) n) (f (origin m)) ≤ a := by
    induction xs with
    | nil => exact h _
    | cons g xs ih =>
      rw [List.foldr_cons]
      exact Int.max_le.mpr ⟨h g, ih⟩
  exact aux _

theorem peak_nonneg (f : Point m → Int) (hz : total (grid m) f = 0) : 0 ≤ peak f := by
  have h : total (grid m) f ≤ total (grid m) (fun _ => peak f) :=
    total_le _ fun g _ => le_peak _ g
  rw [hz, total_const, grid_card] at h
  apply Int.le_of_mul_le_mul_left _ (N_pos m)
  rw [Int.mul_zero]
  exact h

def width (u : Point m → Int) : Int :=
  peak (wave u) + peak (fun g => -wave u g)

theorem width_oscillation (hm : 0 < m) (u : Point m → Int) :
    2 * K m * total (punctured m) (fun b => mag (u b)) ≤ (N m-1) * width u := by
  have h := oscillation hm u (-peak (fun g => -wave u g)) (peak (wave u)) (by
    intro g
    have hn := le_peak (fun x => -wave u x) g
    exact ⟨by omega, le_peak _ g⟩)
  simpa [width] using h

theorem width_dominates (u : Point m → Int) (g : Point m) :
    mag (wave u g) ≤ width u := by
  have hp := peak_nonneg _ (wave_mean u)
  have hn := peak_nonneg (fun x => -wave u x) (by
    simpa [wave_mean] using total_sub (grid m) (fun _ => 0) (wave u))
  have ht := le_peak (wave u) g
  have hb := le_peak (fun x => -wave u x) g
  unfold width
  exact mag_le.mpr (by omega)

/-- For a sample of length L the scalar lower bound on its mean absolute
    projection is scale / (cost * L) when both denominators are positive. -/
def Moment (js : List β) (samples : List (β → Int)) (scale cost : Int) : Prop :=
  ∀ v, scale * norm js v ≤ cost * total samples (fun a => mag (project js v a))

def synthesis (u : Point m → β → Int) (g : Point m) (j : β) : Int :=
  wave (fun b => u b j) g

def support (js : List β) (samples : List (β → Int)) (u : Point m → β → Int) : Int :=
  total samples (fun a => width (fun b => project js (u b) a))

theorem projection_wave (js : List β) (u : Point m → β → Int) (a : β → Int) (g : Point m) :
    project js (synthesis u g) a = wave (fun b => project js (u b) a) g := by
  unfold project synthesis wave
  simp only [← total_mul]
  rw [total_swap]
  apply total_congr
  intro b
  apply total_congr
  intro j
  grind only

/-- The relative error estimate uses this support inequality at a maximiser
    of the synthesis norm. It has no loss depending on the number of columns. -/
theorem support_synthesis (js : List β) (samples : List (β → Int))
    {scale cost : Int} (hc : 0 ≤ cost) (moment : Moment js samples scale cost)
    (u : Point m → β → Int) (g : Point m) :
    scale * norm js (synthesis u g) ≤ cost * support js samples u := by
  apply Int.le_trans (moment _)
  apply Int.mul_le_mul_of_nonneg_left _ hc
  apply total_le
  intro a _
  rw [projection_wave]
  exact width_dominates _ g

/-- Sharp geometric coefficient in the finite version of (19), after
    clearing all denominators. -/
theorem support_cube (hm : 0 < m) (js : List β) (samples : List (β → Int))
    {scale cost : Int} (hc : 0 ≤ cost) (moment : Moment js samples scale cost)
    (u : Point m → β → Int) :
    2 * K m * (scale * total (punctured m) (fun b => norm js (u b))) ≤
      cost * ((N m - 1) * support js samples u) := by
  have h₁ : total (punctured m) (fun b => scale * norm js (u b)) ≤
      total (punctured m) (fun b => cost * total samples (fun a => mag (project js (u b) a))) :=
    total_le _ fun b _ => moment (u b)
  rw [mul_total, mul_total, total_swap] at h₁
  have h₂ : total samples (fun a =>
      2 * K m * total (punctured m) (fun b => mag (project js (u b) a))) ≤
      total samples (fun a => (N m - 1) * width (fun b => project js (u b) a)) :=
    total_le _ fun a _ => width_oscillation hm _
  rw [mul_total, mul_total] at h₂
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_left h₁
    (Int.le_of_lt (Int.mul_pos (by decide : (0 : Int) < 2) (K_pos m))))
  rw [← Int.mul_assoc (2 * K m), Int.mul_comm (2 * K m) cost, Int.mul_assoc]
  exact Int.mul_le_mul_of_nonneg_left h₂ hc

/-! ## Obtaining the scalar moment directly from orthogonality -/

theorem total_single [DecidableEq β] (js : List β) (nd : js.Nodup) (j : β) (hj : j ∈ js)
    (v : β → Int) :
    total js (fun i => if i = j then v i else 0) = v j := by
  induction js with
  | nil => simp at hj
  | cons i js ih =>
    obtain ⟨hnot, hnd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hj with he | he
    · subst i
      have hz : total js (fun i => if i = j then v i else 0) = 0 := by
        have aux (ys : List β) (hn : j ∉ ys) :
            total ys (fun i => if i = j then v i else 0) = 0 := by
          induction ys with
          | nil => rfl
          | cons y ys ih' =>
            simp only [List.mem_cons, not_or] at hn
            simp [Ne.symm hn.1, ih' hn.2]
        exact aux js hnot
      simp [hz]
    · have hne : i ≠ j := fun h => hnot (h.symm ▸ he)
      simp [hne, ih hnd he]

/-- A checkable diagonal Gram matrix and an entrywise trace bound give a
    scalar moment for *every* direction. Rows can repeat. -/
theorem moment_of_orthogonal [DecidableEq β] (js : List β) (nd : js.Nodup)
    (samples : List (β → Int)) {scale bound : Int} (hs : 0 ≤ scale)
    (bounded : ∀ a ∈ samples, ∀ j ∈ js, mag (a j) ≤ bound)
    (gram : ∀ i ∈ js, ∀ j ∈ js,
      total samples (fun a => a i * a j) = if i = j then scale else 0) :
    Moment js samples scale ((js.length : Int) * bound) := by
  intro v
  have extract (j : β) (hj : j ∈ js) :
      total samples (fun a => project js v a * a j) = scale * v j := by
    have exchange : total samples (fun a => project js v a * a j) =
        total js (fun i => v i * total samples (fun a => a i * a j)) := by
      unfold project
      simp only [← total_mul, ← mul_total]
      rw [total_swap]
      simp only [Int.mul_assoc]
    rw [exchange]
    have point (i : β) (hi : i ∈ js) : v i * total samples (fun a => a i * a j) =
        if i = j then scale*v i else 0 := by
      rw [gram i hi j hj]
      split <;> simp [Int.mul_comm]
    apply Eq.trans _ (total_single js nd j hj (fun i => scale*v i))
    exact Int.le_antisymm (total_le _ fun i hi => Int.le_of_eq (point i hi))
      (total_le _ fun i hi => Int.le_of_eq (point i hi).symm)
  have each (j : β) (hj : j ∈ js) :
      scale * mag (v j) ≤ bound * total samples (fun a => mag (project js v a)) := by
    have eq : mag (scale * v j) = scale * mag (v j) := by
      rw [mag_mul, show mag scale = scale from Int.natAbs_of_nonneg hs]
    rw [← eq, ← extract j hj]
    apply Int.le_trans (mag_total_le _ _)
    rw [← mul_total]
    apply total_le
    intro a ha
    rw [mag_mul, Int.mul_comm]
    exact Int.mul_le_mul_of_nonneg_right (bounded a ha j hj) (mag_nonneg _)
  unfold norm
  rw [← mul_total, Int.mul_assoc (js.length : Int), ← total_const]
  exact total_le _ each

theorem width_bent (hm : 0 < m) (v : Int) :
    width (m := m) (fun b => bent b * v) = 2 * K m * mag v := by
  let u : Point m → Int := fun b => bent b * v
  have hw (g : Point m) : wave u g = (K m * bent g - 1) * v := by
    rw [← bent_wave, wave, wave, ← total_mul]
    exact total_congr fun b => by unfold u; grind only
  have hi (g : Point m) : mag (wave u g + v) = K m * mag v := by
    rw [hw, show (K m * bent g - 1) * v + v = K m * bent g * v by grind only]
    rw [mag_mul, mag_mul, (bent_sign g).abs, Int.mul_one,
      show mag (K m) = K m from Int.natAbs_of_nonneg (Int.le_of_lt (K_pos m))]
  have upper : peak (wave u) ≤ K m * mag v - v :=
    peak_le _ fun g => by have h := hi g; have h' := le_mag (wave u g + v); omega
  have lower : peak (fun g => -wave u g) ≤ K m * mag v + v := by
    apply peak_le
    intro g
    have h := (mag_le.mp (Int.le_of_eq (hi g))).1
    omega
  change width u = _
  apply Int.le_antisymm
  · unfold width
    rw [Int.mul_assoc]
    omega
  · have hp : 0 < N m - 1 := by
      have hk : 2 ≤ K m := by
        cases m with
        | zero => omega
        | succ n => have t := K_pos n; rw [K_step]; omega
      have h := Int.mul_le_mul hk hk (by decide) (Int.le_trans (by decide) hk)
      unfold N
      omega
    have hu := width_oscillation hm u
    have eq (b : Point m) : mag (u b) = mag v := by
      rw [show u b = bent b * v from rfl, mag_mul, (bent_sign b).abs, Int.one_mul]
    simp only [eq, total_const, punctured_card] at hu
    apply Int.le_of_mul_le_mul_left _ hp
    rw [← Int.mul_assoc (N m - 1), Int.mul_comm (N m - 1) (2 * K m), Int.mul_assoc]
    exact hu

/-- Choosing the same scalar direction along all the bent signs reduces
    the support calculation exactly to the absolute moment in that direction. -/
theorem bent_support (hm : 0 < m) (js : List β) (samples : List (β → Int)) (v : β → Int) :
    support (m := m) js samples (fun b j => bent b * v j) =
      2 * K m * total samples (fun a => mag (project js v a)) := by
  unfold support
  have eq (a : β → Int) (b : Point m) :
      project js (fun j => bent b * v j) a = bent b * project js v a := by
    simp only [project, Int.mul_assoc, mul_total]
  simp only [eq, width_bent hm, mul_total]

/-! ## The short tensor factor for odd rank

The ambient rank here is a + 2m. No maximising property of the short
sign function is needed for the finite estimates. In the application
a is odd and f maximises the full absolute Fourier mass on the short cube.
-/

namespace Tensor

variable {a : Nat}

abbrev Space (a m : Nat) := Bits a × Point m

def zero (a m : Nat) : Space a m := (zeros a, origin m)
def order (a m : Nat) : Int := K a * N m
def box (a m : Nat) : List (Space a m) :=
  (words a).flatMap fun x => (grid m).map fun y => (x,y)

def character (b g : Space a m) : Int := dot b.1 g.1 * chi b.2 g.2
def transform (f : Space a m → Int) (b : Space a m) : Int :=
  total (box a m) fun g => f g * character g b

theorem box_sum (f : Space a m → Int) :
    total (box a m) f = total (words a) (fun x => total (grid m) (fun y => f (x,y))) := by
  simp only [box, total_flatMap, total_map]

theorem box_card (a m : Nat) : ((box a m).length : Int) = order a m := by
  simpa only [total_const, Int.mul_one, grid_card, words_card, order] using
    box_sum (a := a) (m := m) (fun _ => 1)

theorem order_pos (a m : Nat) : 0 < order a m := Int.mul_pos (K_pos a) (N_pos m)

theorem box_delta (b : Space a m) (f : Space a m → Int) :
    total (box a m) (fun g => if b = g then f g else 0) = f b := by
  rw [box_sum]
  apply Eq.trans _ (words_delta b.1 (fun x => f (x,b.2)))
  apply total_congr
  intro x
  by_cases h : b.1 = x
  · subst x
    simpa [Prod.ext_iff] using grid_delta b.2 (fun y => f (b.1,y))
  · simp [Prod.ext_iff, h]

theorem character_sign (b g : Space a m) : IsSign (character b g) :=
  (dot_sign _ _).mul (chi_sign _ _)

theorem character_symm (b g : Space a m) : character b g = character g b := by
  rw [character, character, dot_symm b.1, chi_symm b.2]

@[simp] theorem character_zero (g : Space a m) : character (zero a m) g = 1 := by
  simp [character, zero, dot_zero]

theorem orthogonality (b c : Space a m) :
    total (box a m) (fun g => character b g * character c g) =
      if b = c then order a m else 0 := by
  rw [box_sum]
  have rearrange (x : Bits a) (y : Point m) :
      character b (x,y) * character c (x,y) =
        (dot b.1 x * dot c.1 x) * (chi b.2 y * chi c.2 y) := by
    simp only [character]
    grind only
  simp only [rearrange, mul_total, orthogonal, total_mul, dot_orthogonal]
  by_cases h : b.1 = c.1 <;> by_cases k : b.2 = c.2 <;> simp [Prod.ext_iff, h, k, order]

theorem inverse (f : Space a m → Int) (g : Space a m) :
    transform (transform f) g = order a m * f g := by
  unfold transform
  simp only [← total_mul]
  rw [total_swap]
  apply Eq.trans _ (box_delta g (fun b => order a m * f b))
  apply total_congr
  intro b
  have eq (x : Space a m) :
      f b * character b x * character x g = f b * (character g x * character b x) := by
    rw [character_symm x g]
    grind only
  simp only [eq, mul_total, orthogonality]
  split <;> simp [Int.mul_comm]

def short (f : Bits a → Int) (b : Bits a) : Int :=
  total (words a) fun x => f x * dot x b

def zeroed (f : Bits a → Int) (x : Bits a) : Int :=
  if zeros a = x then 0 else f x

def product (m : Nat) (f : Bits a → Int) (g : Space a m) : Int := f g.1 * bent g.2

theorem factor (f : Bits a → Int) (b : Space a m) :
    transform (product m f) b = short f b.1 * (K m * bent b.2) := by
  rw [transform, box_sum]
  have eq (x : Bits a) (y : Point m) :
      product m f (x,y) * character (x,y) b =
        (f x * dot x b.1) * (bent y * chi y b.2) := by
    simp only [product, character]
    grind only
  simp only [eq, mul_total, total_mul]
  exact congrArg (fun n => short f b.1 * n) (bent_transform b.2)

def spectral (f : Bits a → Int) : Int := total (words a) fun b => mag (short f b)

theorem product_mass (m : Nat) (f : Bits a → Int) :
    total (box a m) (fun b => mag (transform (product m f) b)) =
      spectral f * (N m * K m) := by
  rw [box_sum]
  simp only [factor, mag_mul, (bent_sign _).abs, Int.mul_one, total_const, grid_card,
    show mag (K m) = K m from Int.natAbs_of_nonneg (Int.le_of_lt (K_pos m)), spectral]
  have eq (x : Bits a) : N m * (mag (short f x) * K m) =
      mag (short f x) * (N m * K m) := by grind only
  simp only [eq, total_mul]

theorem zeroed_short (f : Bits a → Int) (b : Bits a) :
    short (zeroed f) b = short f b - f (zeros a) := by
  unfold short
  conv => rhs; rhs; rw [← words_delta (zeros a) f]
  rw [← total_sub]
  apply total_congr
  intro x
  unfold zeroed
  split
  · next h => subst x; simp [dot_zero]
  · simp

theorem zeroed_cost (f : Bits a → Int) (hf : ∀ x, IsSign (f x)) :
    spectral f - K a ≤ spectral (zeroed f) := by
  have h : total (words a) (fun b => mag (short f b) - 1) ≤ spectral (zeroed f) := by
    apply total_le
    intro b _
    rw [zeroed_short]
    have t := hf (zeros a)
    unfold mag
    rcases t with t | t <;> omega
  simpa only [total_sub, total_const, words_card, Int.mul_one, spectral] using h

theorem zeroed_odd (ha : 0 < a) (f : Bits a → Int) (hf : ∀ x, IsSign (f x)) (b : Bits a) :
    short (zeroed f) b % 2 = 1 := by
  have hp : short f b % 2 = K a % 2 := by
    unfold short
    rw [sign_parity _ _ (fun x _ => (hf x).mul (dot_sign x b)), words_card]
  have he : K a % 2 = 0 := by
    cases a with
    | zero => omega
    | succ n => rw [K_step]; omega
  rw [zeroed_short]
  rcases hf (zeros a) with h | h <;> omega

theorem protected_coefficients (ha : 0 < a) (f : Bits a → Int) (hf : ∀ x, IsSign (f x))
    (b : Space a m) : K m ≤ mag (transform (product m (zeroed f)) b) := by
  rw [factor, mag_mul, mag_mul, (bent_sign _).abs, Int.mul_one,
    show mag (K m) = K m from Int.natAbs_of_nonneg (Int.le_of_lt (K_pos m))]
  have h : 1 ≤ mag (short (zeroed f) b.1) := by
    have hp := zeroed_odd ha f hf b.1
    unfold mag
    omega
  simpa only [Int.one_mul] using Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (K_pos m))

def frequencies (a m : Nat) : List (Space a m) :=
  (box a m).filter fun b => decide (b ≠ zero a m)

theorem off_sum (f : Space a m → Int) :
    total (frequencies a m) f = total (box a m) f - f (zero a m) := by
  rw [frequencies, total_filter_ne, box_delta]

theorem off_ne {b : Space a m} (hb : b ∈ frequencies a m) : b ≠ zero a m := by
  simpa using (List.mem_filter.mp hb).2

def erased (E : Space a m → Bool) : Int :=
  total (box a m) fun g => if E g then 1 else 0

def masked (E : Space a m → Bool) (f : Bits a → Int) (g : Space a m) : Int :=
  if E g then 0 else product m (zeroed f) g

def coeff (E : Space a m → Bool) (f : Bits a → Int) : Space a m → Int :=
  transform (masked E f)

/-- Crucially, demand takes no argument for the deleted set. -/
def demand (f : Bits a → Int) (b : Space a m) : Int :=
  sign (transform (product m (zeroed f)) b)

theorem bounded_product (f : Bits a → Int) (hf : ∀ x, IsSign (f x)) (g : Space a m) :
    mag (product m (zeroed f) g) ≤ 1 := by
  rw [product, mag_mul, (bent_sign _).abs, Int.mul_one]
  unfold zeroed
  split
  · decide
  · exact Int.le_of_eq (hf _).abs

theorem bounded_mask (E : Space a m → Bool) (f : Bits a → Int) (hf : ∀ x, IsSign (f x))
    (g : Space a m) : mag (masked E f g) ≤ 1 := by
  unfold masked
  split
  · decide
  · exact bounded_product f hf g

theorem coeff_bound (E : Space a m → Bool) (f : Bits a → Int) (hf : ∀ x, IsSign (f x))
    (b : Space a m) : mag (coeff E f b) ≤ order a m := by
  apply Int.le_trans (mag_total_le _ _)
  have h : total (box a m) (fun _ => 1) = order a m := by
    rw [total_const, box_card, Int.mul_one]
  rw [← h]
  apply total_le
  intro g _
  rw [mag_mul, (character_sign _ _).abs, Int.mul_one]
  exact bounded_mask E f hf g

theorem perturbation (E : Space a m → Bool) (f : Bits a → Int) (hf : ∀ x, IsSign (f x))
    (b : Space a m) :
    mag (transform (product m (zeroed f)) b - coeff E f b) ≤ erased E := by
  unfold coeff transform
  rw [← total_sub]
  apply Int.le_trans (mag_total_le _ _)
  apply total_le
  intro g _
  rw [← Int.sub_mul, mag_mul, (character_sign _ _).abs, Int.mul_one]
  by_cases h : E g = true
  · simpa [masked, h] using bounded_product f hf g
  · simp [masked, h, mag]

theorem signs_survive (ha : 0 < a) (f : Bits a → Int) (hf : ∀ x, IsSign (f x))
    {E : Space a m → Bool} (small : erased E < K m) (b : Space a m) :
    0 < demand f b * coeff E f b ∧ demand f b * coeff E f b = mag (coeff E f b) := by
  have hd := perturbation E f hf b
  have hp := protected_coefficients ha f hf b
  unfold demand sign mag at *
  split <;> simp only [Int.neg_mul, Int.one_mul] <;> omega

def remaining (E : Space a m → Bool) (f : Bits a → Int) : Int :=
  total (frequencies a m) fun b => mag (coeff E f b)

/-- The full spectral mass loses at most one short value, the removed
    spatial classes and the constant frequency. No asymptotics enter. -/
theorem remaining_lower (E : Space a m → Bool) (f : Bits a → Int)
    (hf : ∀ x, IsSign (f x)) :
    (spectral f - K a) * (N m * K m) - order a m * (erased E + 1) ≤ remaining E f := by
  have h : total (box a m) (fun b => mag (transform (product m (zeroed f)) b) - erased E) ≤
      total (box a m) (fun b => mag (coeff E f b)) := by
    apply total_le
    intro b _
    have hp := perturbation E f hf b
    unfold mag at *
    omega
  rw [total_sub, product_mass, total_const, box_card] at h
  have hcost := Int.mul_le_mul_of_nonneg_right (zeroed_cost f hf)
    (Int.le_of_lt (Int.mul_pos (N_pos m) (K_pos m)))
  have h0 := coeff_bound E f hf (zero a m)
  rw [remaining, off_sum, Int.mul_add (order a m), Int.mul_one]
  omega

theorem sum_coeff (E : Space a m → Bool) (f : Bits a → Int) :
    total (box a m) (coeff E f) = 0 := by
  have h : masked E f (zero a m) = 0 := by simp [masked, product, zero, zeroed]
  have inv := inverse (masked E f) (zero a m)
  rw [h, Int.mul_zero] at inv
  have ch (b : Space a m) : character b (zero a m) = 1 := by
    rw [character_symm, character_zero]
  rw [transform] at inv
  simpa only [ch, Int.mul_one, coeff] using inv

/-- Zeroing the short origin already kills the common subtraction. -/
theorem response (E : Space a m → Bool) (f : Bits a → Int) (g : Space a m) :
    total (frequencies a m) (fun b => coeff E f b * (character b g - 1)) =
      order a m * masked E f g := by
  rw [off_sum]
  simp only [character_zero, Int.sub_self, Int.mul_zero, Int.sub_zero,
    Int.mul_sub, Int.mul_one, total_sub, sum_coeff]
  exact inverse (masked E f) g

def observation (xs : List α) (loc : α → Space a m) (c : α → Int) (l : Int)
    (b : Space a m) : Int := l + total xs (fun i => c i * (character b (loc i) - 1))

def outside (E : Space a m → Bool) (xs : List α) (loc : α → Space a m) (c : α → Int) :
    Int := total xs fun i => if E (loc i) then 0 else mag (c i)

theorem tested_model (E : Space a m → Bool) (f : Bits a → Int) (hf : ∀ x, IsSign (f x))
    (xs : List α) (loc : α → Space a m) (c : α → Int) (l : Int) :
    total (frequencies a m) (fun b => coeff E f b * observation xs loc c l b) ≤
      order a m * outside E xs loc c - coeff E f (zero a m) * l := by
  unfold observation
  simp only [Int.mul_add (coeff E f _), total_add, total_mul]
  rw [off_sum (coeff E f), sum_coeff, Int.zero_sub, Int.neg_mul, Int.add_comm,
    ← Int.sub_eq_add_neg]
  apply Int.sub_le_sub_right
  simp only [← mul_total]
  rw [total_swap, outside, ← mul_total]
  apply total_le
  intro i _
  have h :
      total (frequencies a m) (fun b => coeff E f b * (c i * (character b (loc i) - 1))) =
        order a m * (c i * masked E f (loc i)) := by
    rw [Int.mul_left_comm, ← response, ← mul_total]
    exact total_congr fun b => by grind only
  rw [h]
  apply Int.mul_le_mul_of_nonneg_left _ (Int.le_of_lt (order_pos a m))
  by_cases he : E (loc i) = true
  · simp [masked, he]
  · simp only [he, Bool.false_eq_true, ite_false]
    apply Int.le_trans (le_mag _)
    rw [mag_mul]
    simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left
      (bounded_mask E f hf (loc i)) (mag_nonneg (c i))

/-- The odd-rank scalar test, with nonconstant signed lower bounds,
    arbitrary repeated locations, residual error and raw translation. -/
theorem obstruction (ha : 0 < a) (f : Bits a → Int) (hf : ∀ x, IsSign (f x))
    {E : Space a m → Bool} (small : erased E < K m)
    (xs : List α) (loc : α → Space a m) (c : α → Int) (l : Int)
    (z : Space a m → Int) (t δ : Int)
    (hd : ∀ b, b ≠ zero a m → t ≤ demand f b * z b)
    (he : ∀ b, b ≠ zero a m → mag (z b - observation xs loc c l b) ≤ δ) :
    (t-δ) * remaining E f ≤ order a m * outside E xs loc c - coeff E f (zero a m) * l := by
  apply Int.le_trans _ (tested_model E f hf xs loc c l)
  rw [remaining, ← mul_total]
  apply total_le
  intro b hb
  have hand := hd b (off_ne hb)
  have herr := he b (off_ne hb)
  have hal := (signs_survive ha f hf small b).2
  have hs : IsSign (demand f b) := sign_isSign _
  have hp : mag (demand f b * (z b - observation xs loc c l b)) ≤ δ := by
    rw [mag_mul, hs.abs, Int.one_mul]
    exact herr
  have ht := (mag_le.mp hp).2
  rw [Int.mul_sub] at ht
  calc
    _ ≤ demand f b * observation xs loc c l b * mag (coeff E f b) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (mag_nonneg _)
    _ = _ := by
      rw [← hal]
      have hsq := hs.sq
      grind only

theorem mixed_obstruction (ha : 0 < a) (f : Bits a → Int) (hf : ∀ x, IsSign (f x))
    {E : Space a m → Bool} (small : erased E < K m)
    (js : List β) (v : β → Int) (xs : List α) (loc : α → Space a m)
    (c : β → α → Int) (l : β → Int) (z : β → Space a m → Int) (t δ : Int)
    (hd : ∀ j ∈ js, ∀ b, b ≠ zero a m → t ≤ sign (v j) * demand f b * z j b)
    (he : ∀ j ∈ js, ∀ b, b ≠ zero a m →
      mag (z j b - observation xs loc (c j) (l j) b) ≤ δ) :
    (t-δ) * norm js v * remaining E f ≤
      order a m * outside E xs loc (fun i => project js v (fun j => c j i)) -
        coeff E f (zero a m) * project js v l := by
  rw [Int.sub_mul t δ]
  apply obstruction ha f hf small xs loc _ _ (fun b => project js v (fun j => z j b))
  · intro b hb
    exact project_demand js v (fun j => z j b) _ _ (fun j hj => hd j hj b hb)
  · intro b hb
    have eq : project js v (fun j => observation xs loc (c j) (l j) b) =
        observation xs loc (fun i => project js v (fun j => c j i)) (project js v l) b := by
      unfold project observation
      simp only [Int.mul_add (v _), total_add]
      apply congrArg (fun t => total js (fun j => v j * l j) + t)
      simp only [← mul_total, ← total_mul]
      rw [total_swap]
      simp only [Int.mul_assoc]
    rw [← eq]
    exact project_error js v _ _ δ (fun j hj => he j hj b hb)

end Tensor

/-! ## The exact dual problem in arbitrary rank

On a single r-bit cube we use the same short transform as above.
Dnum is the numerator of the expected absolute value. In particular
no division, maximiser or even-rank formula is built into the norm.
-/

namespace General

open Tensor

variable {r : Nat}

def off (r : Nat) : List (Bits r) := (words r).filter fun b => decide (b ≠ zeros r)

theorem off_total (f : Bits r → Int) :
    total (off r) f = total (words r) f - f (zeros r) := by
  rw [off, total_filter_ne, words_delta]

theorem off_mem {b : Bits r} (hb : b ≠ zeros r) : b ∈ off r :=
  List.mem_filter.mpr ⟨words_mem b, decide_eq_true hb⟩

theorem off_nonzero {b : Bits r} (hb : b ∈ off r) : b ≠ zeros r := by
  simpa using (List.mem_filter.mp hb).2

def line (u : Bits r → Int) (g : Bits r) : Int :=
  total (off r) fun b => u b * dot b g

def Dnum (s : Bits r → Int) : Int := total (words r) fun g => mag (line s g)
def Wins (s : Bits r → Int) : Prop :=
  (∀ b, IsSign (s b)) ∧ ∀ t : Bits r → Int, (∀ b, IsSign (t b)) → Dnum t ≤ Dnum s

/-- Maximise an arbitrary score over sign assignments on a finite domain.
    The default values outside the list make the induction local. -/
theorem choose_signs [DecidableEq α] (score : (α → Int) → Int) (xs : List α)
    (base : α → Int) (hb : ∀ x, IsSign (base x)) :
    ∃ s, (∀ x, IsSign (s x)) ∧ ∀ t, (∀ x, IsSign (t x)) →
      (∀ x, x ∉ xs → t x = base x) → score t ≤ score s := by
  induction xs generalizing base with
  | nil =>
    refine ⟨base, hb, ?_⟩
    intro t _ he
    have ht := funext (fun x => he x (by simp))
    rw [ht]
    exact Int.le_refl _
  | cons x xs ih =>
    let upd (n : Int) (y : α) := if y = x then n else base y
    have hu (n : Int) (hs : IsSign n) : ∀ y, IsSign (upd n y) := by
      intro y
      unfold upd
      split
      · exact hs
      · exact hb _
    obtain ⟨s, h₁, p⟩ := ih (upd 1) (hu 1 (Or.inl rfl))
    obtain ⟨s', h₂, q⟩ := ih (upd (-1)) (hu (-1) (Or.inr rfl))
    have cover (t : α → Int) (ht : ∀ y, IsSign (t y))
        (he : ∀ y, y ∉ x :: xs → t y = base y) : score t ≤ score s ∨ score t ≤ score s' := by
      have hh (n : Int) (hn : t x = n) : ∀ y, y ∉ xs → t y = upd n y := by
        intro y hy
        by_cases h : y = x
        · subst y; simp [upd, hn]
        · simpa [upd, h] using he y (by simp [h, hy])
      rcases ht x with hx | hx
      · exact Or.inl (p t ht (hh _ hx))
      · exact Or.inr (q t ht (hh _ hx))
    rcases Int.le_total (score s) (score s') with h | h
    · exact ⟨s', h₂, fun t ht he => (cover t ht he).elim (fun k => Int.le_trans k h) id⟩
    · exact ⟨s, h₁, fun t ht he => (cover t ht he).elim id (fun k => Int.le_trans k h)⟩

theorem exists_winner (r : Nat) : ∃ s : Bits r → Int, Wins s := by
  obtain ⟨s, hs, h⟩ := choose_signs Dnum (words r) (fun _ => 1) (fun _ => Or.inl rfl)
  exact ⟨s, hs, fun t ht => h t ht (fun x hx => False.elim (hx (words_mem x)))⟩

theorem coupling (f s : Bits r → Int) :
    total (words r) (fun g => f g * line s g) = total (off r) (fun b => short f b * s b) := by
  unfold line short
  simp only [← mul_total, ← total_mul]
  rw [total_swap]
  apply total_congr
  intro b
  apply total_congr
  intro g
  rw [dot_symm b g]
  grind only

theorem dual_bound {s : Bits r → Int} (hs : Wins s) (f : Bits r → Int)
    (hf : ∀ g, mag (f g) ≤ 1) :
    total (off r) (fun b => mag (short f b)) ≤ Dnum s := by
  let t : Bits r → Int := fun b => sign (short f b)
  have he : total (off r) (fun b => mag (short f b)) =
      total (words r) (fun g => f g * line t g) := by
    rw [coupling]
    exact total_congr fun b => by rw [Int.mul_comm]; exact (sign_mul _).symm
  rw [he]
  apply Int.le_trans _ (hs.2 t (fun _ => sign_isSign _))
  apply total_le
  intro g _
  apply Int.le_trans (le_mag _)
  rw [mag_mul]
  simpa only [Int.one_mul] using Int.mul_le_mul_of_nonneg_right (hf g) (mag_nonneg (line t g))

def witness (s : Bits r → Int) (g : Bits r) : Int := sign (line s g)

theorem witness_signed (s : Bits r → Int) :
    total (off r) (fun b => short (witness s) b * s b) = Dnum s := by
  rw [← coupling]
  exact total_congr fun _ => sign_mul _

theorem dual_sharp {s : Bits r → Int} (hs : Wins s) :
    total (off r) (fun b => mag (short (witness s) b)) = Dnum s := by
  apply Int.le_antisymm (dual_bound hs _ (fun _ => Int.le_of_eq (sign_isSign _).abs))
  rw [← witness_signed s]
  apply total_le
  intro b _
  apply Int.le_trans (le_mag _)
  rw [mag_mul, (hs.1 b).abs, Int.mul_one]
  exact Int.le_refl _

theorem total_rigid (xs : List α) (f g : α → Int) (h : ∀ x, f x ≤ g x)
    (he : total xs f = total xs g) : ∀ x ∈ xs, f x = g x := by
  induction xs with
  | nil => simp
  | cons y xs ih =>
    rw [total_cons, total_cons] at he
    have hle := total_le xs (f := f) (g := g) (fun x _ => h x)
    have hy := h y
    intro x hx
    rcases List.mem_cons.mp hx with hx | hx
    · subst x; omega
    · exact ih (by omega) x hx

theorem dual_aligned {s : Bits r → Int} (hs : Wins s) (b : Bits r) (hb : b ≠ zeros r) :
    short (witness s) b * s b = mag (short (witness s) b) := by
  apply total_rigid (off r) (fun i => short (witness s) i * s i)
    (fun i => mag (short (witness s) i)) _ ((witness_signed s).trans (dual_sharp hs).symm)
    b (off_mem hb)
  intro i
  apply Int.le_trans (le_mag _)
  rw [mag_mul, (hs.1 i).abs, Int.mul_one]
  exact Int.le_refl _

theorem short_inverse (f : Bits r → Int) (b : Bits r) :
    short (short f) b = K r * f b := by
  unfold short
  simp only [← total_mul]
  rw [total_swap]
  apply Eq.trans _ (words_delta b (fun y => K r * f y))
  apply total_congr
  intro y
  have h (x : Bits r) : f y * dot y x * dot x b = f y * (dot b x * dot y x) := by
    rw [dot_symm x b]
    grind only
  simp only [h, mul_total, dot_orthogonal]
  split <;> simp [Int.mul_comm]

theorem line_eq (u : Bits r → Int) (g : Bits r) :
    line u g = short u g - u (zeros r) := by
  rw [line, off_total, dot_zero, Int.mul_one]
  rfl

theorem line_mean (u : Bits r → Int) : total (words r) (line u) = 0 := by
  have inv := short_inverse u (zeros r)
  rw [short] at inv
  have hz (x : Bits r) : dot x (zeros r) = 1 := by rw [dot_symm, dot_zero]
  simp only [hz, Int.mul_one] at inv
  have he : line u = fun g => short u g - u (zeros r) := funext (line_eq u)
  rw [he, total_sub, inv, total_const, words_card, Int.sub_self]

theorem nonzero_frequency (u : Bits r → Int) (b : Bits r) (hb : b ≠ zeros r) :
    short (line u) b = K r * u b := by
  have hz : total (words r) (fun x => dot x b) = 0 := by
    have ht := dot_orthogonal b (zeros r)
    simp only [hb, ite_false, dot_zero, Int.mul_one] at ht
    rw [← ht]
    exact total_congr fun x => dot_symm x b
  rw [short]
  simp only [line_eq, Int.sub_mul, total_sub, mul_total, hz, Int.mul_zero, Int.sub_zero]
  exact short_inverse _ _

theorem total_eq_on (xs : List α) {f g : α → Int} (h : ∀ x ∈ xs, f x = g x) :
    total xs f = total xs g :=
  Int.le_antisymm (total_le _ fun x hx => Int.le_of_eq (h x hx))
    (total_le _ fun x hx => Int.le_of_eq (h x hx).symm)

theorem line_pair (u s : Bits r → Int) :
    total (words r) (fun g => line u g * line s g) =
      K r * total (off r) (fun b => u b * s b) := by
  rw [coupling, ← mul_total]
  apply total_eq_on
  intro b hb
  rw [nonzero_frequency u b (off_nonzero hb), Int.mul_assoc]

theorem line_energy (s : Bits r → Int) (hs : ∀ b, IsSign (s b)) :
    total (words r) (fun g => line s g * line s g) = K r * (K r - 1) := by
  rw [line_pair, off_total]
  simp only [(hs _).sq, total_const, words_card, Int.mul_one]

/-- The sharp constant is Dnum s / K r for a winning s.
    This proof does not assume any parity of r. -/
theorem oscillation {s : Bits r → Int} (hs : Wins s) (u : Bits r → Int) (lo hi : Int)
    (bounds : ∀ g, lo ≤ line u g ∧ line u g ≤ hi) :
    2 * K r * total (off r) (fun b => mag (u b)) ≤ (hi-lo) * Dnum s := by
  let t : Bits r → Int := fun b => sign (u b)
  have h : total (words r) (fun g => (2*line u g - (hi+lo))*line t g) ≤
      total (words r) (fun g => (hi-lo)*mag (line t g)) :=
    total_le _ fun g _ => box_product (bounds g).1 (bounds g).2 _
  have prod (b : Bits r) : u b * t b = mag (u b) :=
    (Int.mul_comm _ _).trans (sign_mul _)
  simp only [Int.sub_mul (2 * _) (hi+lo), Int.mul_assoc 2, total_sub, mul_total,
    line_pair, line_mean, Int.mul_zero, Int.sub_zero, prod] at h
  rw [Int.mul_assoc]
  apply Int.le_trans h
  have ht := bounds (zeros r)
  exact Int.mul_le_mul_of_nonneg_left (hs.2 t (fun _ => sign_isSign _)) (by omega)

theorem sharp_interval (s : Bits r → Int) (g : Bits r) :
    -K r - short (witness s) (zeros r) ≤ line (short (witness s)) g ∧
      line (short (witness s)) g ≤ K r - short (witness s) (zeros r) := by
  rw [line_eq, short_inverse]
  have h := K_pos r
  have hw : IsSign (witness s g) := sign_isSign _
  rcases hw with hw | hw <;> rw [hw] <;> simp <;> omega

theorem sharp_mass {s : Bits r → Int} (hs : Wins s) :
    2 * K r * total (off r) (fun b => mag (short (witness s) b)) =
      ((K r - short (witness s) (zeros r)) - (-K r - short (witness s) (zeros r))) * Dnum s := by
  rw [dual_sharp hs]
  grind only

theorem cauchy (xs : List α) (f g : α → Int) :
    total xs (fun i => f i*g i) * total xs (fun i => f i*g i) ≤
      total xs (fun i => f i*f i) * total xs (fun i => g i*g i) := by
  have h (i j : α) :
      2 * (f i*g i) * (f j*g j) ≤ (f i*f i)*(g j*g j) + (g i*g i)*(f j*f j) := by
    have hs := square_nonneg (f i*g j - g i*f j)
    have he : (f i*g j - g i*f j)*(f i*g j - g i*f j) =
        (f i*f i)*(g j*g j) + (g i*g i)*(f j*f j) - 2*(f i*g i)*(f j*g j) := by
      grind only
    omega
  have hsum :
      total xs (fun i => total xs (fun j => 2 * (f i*g i) * (f j*g j))) ≤
      total xs (fun i => total xs (fun j => (f i*f i)*(g j*g j) + (g i*g i)*(f j*f j))) :=
    total_le _ fun i _ => total_le _ fun j _ => h i j
  simp only [total_add, mul_total, total_mul] at hsum
  rw [Int.mul_comm (total xs (fun i => g i*g i)), Int.mul_assoc 2] at hsum
  omega

def count (E : Bits r → Bool) : Int := total (words r) (fun g => if E g then 1 else 0)
def loss (E : Bits r → Bool) (s : Bits r → Int) : Int :=
  total (words r) fun g => if E g then mag (line s g) else 0

def delete (E : Bits r → Bool) (s : Bits r → Int) (g : Bits r) : Int :=
  if E g then 0 else witness s g

theorem loss_identity (E : Bits r → Bool) (s : Bits r → Int) :
    total (off r) (fun b => short (delete E s) b * s b) = Dnum s - loss E s := by
  rw [← coupling, Dnum, loss, ← total_sub]
  apply total_congr
  intro g
  by_cases h : E g = true
  · simp [h, delete]
  · simp [h, delete, witness, sign_mul]

theorem loss_squared (E : Bits r → Bool) (s : Bits r → Int) (hs : ∀ b, IsSign (s b)) :
    loss E s * loss E s ≤ count E * (K r * (K r - 1)) := by
  have h := cauchy (words r) (fun g => if E g then 1 else 0) (fun g => mag (line s g))
  have hh (g : Bits r) : (if E g then 1 else 0) * mag (line s g) =
      if E g then mag (line s g) else 0 := by split <;> simp
  have he (g : Bits r) : (if E g then 1 else 0 : Int) * (if E g then 1 else 0) =
      if E g then 1 else 0 := by split <;> simp
  simp only [hh, he, mag_square, line_energy s hs] at h
  exact h

/-- The two-sided test controls signed mass loss and absolute mass at once.
    It places no restriction on the deleted set. -/
theorem deletion_bound {s : Bits r → Int} (hs : Wins s) (E : Bits r → Bool) :
    let L := total (off r) (fun b => short (delete E s) b * s b)
    (Dnum s - L) * (Dnum s - L) ≤ count E * (K r * (K r - 1)) ∧
      total (off r) (fun b => mag (short (delete E s) b)) ≤ Dnum s := by
  constructor
  · rw [loss_identity, show Dnum s - (Dnum s - loss E s) = loss E s by omega]
    exact loss_squared E s hs.1
  · apply dual_bound hs
    intro g
    unfold delete
    split
    · decide
    · exact Int.le_of_eq (sign_isSign _).abs

/-! ## All-rank two-sided obstruction for ratios -/

theorem delete_response {E : Bits r → Bool} (h0 : E (zeros r) = true)
    (s : Bits r → Int) (g : Bits r) :
    total (off r) (fun b => short (delete E s) b * (dot b g - 1)) =
      K r * delete E s g := by
  have ht : total (off r) (short (delete E s)) = line (short (delete E s)) (zeros r) := by
    have hz (b : Bits r) : dot b (zeros r) = 1 := by rw [dot_symm, dot_zero]
    simp only [line, hz, Int.mul_one]
  simp only [Int.mul_sub, Int.mul_one, total_sub]
  rw [ht]
  change line (short (delete E s)) g - line (short (delete E s)) (zeros r) = _
  rw [line_eq, line_eq, short_inverse, short_inverse]
  have he : delete E s (zeros r) = 0 := by simp [delete, h0]
  rw [he, Int.mul_zero]
  omega

def ratio (xs : List α) (loc : α → Bits r) (c : α → Int) (b : Bits r) : Int :=
  total xs fun i => c i * (dot b (loc i) - 1)

def outside (E : Bits r → Bool) (xs : List α) (loc : α → Bits r) (c : α → Int) : Int :=
  total xs fun i => if E (loc i) then 0 else mag (c i)

theorem ratio_test {E : Bits r → Bool} (h0 : E (zeros r) = true)
    (s : Bits r → Int) (xs : List α) (loc : α → Bits r) (c : α → Int) :
    total (off r) (fun b => short (delete E s) b * ratio xs loc c b) ≤
      K r * outside E xs loc c := by
  unfold ratio outside
  simp only [← mul_total]
  rw [total_swap]
  apply total_le
  intro i _
  have h :
      total (off r) (fun b => short (delete E s) b * (c i * (dot b (loc i)-1))) =
        K r * (c i * delete E s (loc i)) := by
    rw [Int.mul_left_comm, ← delete_response h0, ← mul_total]
    exact total_congr fun b => by grind only
  rw [h]
  apply Int.mul_le_mul_of_nonneg_left _ (Int.le_of_lt (K_pos r))
  unfold delete
  split
  · simp
  · apply Int.le_trans (le_mag _)
    have hs : IsSign (witness s (loc i)) := sign_isSign _
    rw [mag_mul, hs.abs, Int.mul_one]
    exact Int.le_refl _

/-- No smallness condition on E. The error budget is the punctured optimum,
    and loss_squared bounds the shortfall in the coefficient of t. -/
theorem approximation {s : Bits r → Int} (hs : Wins s) {E : Bits r → Bool}
    (h0 : E (zeros r) = true) (xs : List α) (loc : α → Bits r) (c : α → Int)
    (z : Bits r → Int) (t η δ : Int) (hn : 0 ≤ η+δ)
    (target : ∀ b, b ≠ zeros r → mag (t*s b - z b) ≤ η)
    (error : ∀ b, b ≠ zeros r → mag (z b - ratio xs loc c b) ≤ δ) :
    t * (Dnum s - loss E s) - (η+δ) * Dnum s ≤ K r * outside E xs loc c := by
  apply Int.le_trans _ (ratio_test h0 s xs loc c)
  have budget := Int.mul_le_mul_of_nonneg_left (deletion_bound hs E).2 hn
  apply Int.le_trans (Int.sub_le_sub_left budget (t * (Dnum s - loss E s)))
  rw [← loss_identity, ← mul_total, ← mul_total, ← total_sub]
  apply total_le
  intro b hb
  have ht := mag_le.mp (target b (off_nonzero hb))
  have he := mag_le.mp (error b (off_nonzero hb))
  let d := t*s b - ratio xs loc c b
  have h : mag d ≤ η+δ := mag_le.mpr (by unfold d; omega)
  have hw : short (delete E s) b * d ≤ (η+δ) * mag (short (delete E s) b) := by
    apply Int.le_trans (le_mag _)
    rw [mag_mul, Int.mul_comm]
    exact Int.mul_le_mul_of_nonneg_right h (mag_nonneg _)
  have heq : short (delete E s) b * d = t * (short (delete E s) b * s b) -
      short (delete E s) b * ratio xs loc c b := by unfold d; grind only
  omega

theorem mixed_approximation {s : Bits r → Int} (hs : Wins s) {E : Bits r → Bool}
    (h0 : E (zeros r) = true) (js : List β) (v : β → Int)
    (xs : List α) (loc : α → Bits r) (c : β → α → Int)
    (z : β → Bits r → Int) (t η δ : Int) (hn : 0 ≤ η+δ)
    (target : ∀ j ∈ js, ∀ b, b ≠ zeros r → mag (t * (sign (v j) * s b) - z j b) ≤ η)
    (error : ∀ j ∈ js, ∀ b, b ≠ zeros r → mag (z j b - ratio xs loc (c j) b) ≤ δ) :
    t * norm js v * (Dnum s - loss E s) - ((η+δ) * norm js v) * Dnum s ≤
      K r * outside E xs loc (fun i => project js v (fun j => c j i)) := by
  rw [Int.add_mul η δ]
  apply approximation hs h0 xs loc _ (fun b => project js v (fun j => z j b))
  · rw [← Int.add_mul]
    exact Int.mul_nonneg hn (norm_nonneg _ _)
  · intro b hb
    have heq : t * norm js v * s b = project js v (fun j => t * (sign (v j) * s b)) := by
      unfold norm project
      rw [← mul_total, ← total_mul]
      apply total_congr
      intro j
      rw [← sign_mul]
      grind only
    rw [heq]
    exact project_error js v _ _ η (fun j hj => target j hj b hb)
  · intro b hb
    have eq : project js v (fun j => ratio xs loc (c j) b) =
        ratio xs loc (fun i => project js v (fun j => c j i)) b := by
      unfold project ratio
      simp only [← mul_total, ← total_mul]
      rw [total_swap]
      simp only [Int.mul_assoc]
    rw [← eq]
    exact project_error js v _ _ δ (fun j hj => error j hj b hb)

end General

/-! ## Small exact checks, by kernel reduction -/

namespace Checks

example : N 1 = 4 ∧ K 1 = 2 ∧ (punctured 1).length = 3 := by decide

example : total (grid 1) (fun g => mag (wave bent g)) = 6 := by decide

example : mass (m := 1) (fun g => decide (g = origin 1)) = 5 := by decide

private def e : Bits 2 := .cons true (.cons false .nil)
private def b : Point 2 := (zeros 2, e)

/-- A five-point deletion in rank four reverses a positive frequency. -/
private def wide (g : Point 2) : Bool := decide (g.2 = zeros 2 ∨ g = (e,e))

example : wide (origin 2) = true ∧ size wide = 5 ∧ b ≠ origin 2 ∧
    bent b = 1 ∧ weight wide b = -1 := by decide

example : Tensor.remaining (m := 1) (a := 1) (fun _ => false) (fun _ => 1) = 14 := by
  decide

private def oneMinus (b : Bits 3) : Int :=
  if b = .cons true (zeros 2) then -1 else 1

example : General.Dnum oneMinus = 18 := by decide

example : General.loss (fun b => decide (b = zeros 3)) oneMinus = 5 := by decide

end Checks

end TwistExtremes
