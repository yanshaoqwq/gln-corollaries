import Init

/-!
# Weighted sums for universal root tables

Finite cancellation with signed rational weights and binary counting.
The cyclic sum uses all residues, including when some local tests fail.
The construction of the group and the applications to primes are written arguments.
-/

set_option autoImplicit false

namespace RootTables

attribute [local simp] Rat.zero_add Rat.add_zero

variable {p : Nat} [NeZero p]

/-- A mass of size w at a single residue c. -/
def point (c : Fin p) (w : Rat) (t : Fin p) : Rat :=
  if t = c then w else 0

private theorem sum_add {α : Type} (xs : List α) (f g : α → Rat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind

omit [NeZero p] in
private theorem sum_point_aux (xs : List (Fin p)) (hn : xs.Nodup) (u : Fin p)
    (w : Rat) (f : Fin p → Rat) :
    (xs.map fun x => point u w x * f x).sum =
      if u ∈ xs then w * f u else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨h, hn⟩ := List.nodup_cons.mp hn
    simp only [List.map_cons, List.sum_cons, ih hn, List.mem_cons]
    by_cases he : x = u
    · subst x
      simp [point, h]
    · simp [point, he, Ne.symm he]

omit [NeZero p] in
theorem sum_point (u : Fin p) (w : Rat) (f : Fin p → Rat) :
    ((List.finRange p).map fun x => point u w x * f x).sum = w * f u := by
  rw [sum_point_aux _ (List.nodup_finRange p)]
  simp

private theorem sum_repeat (n : Nat) (a : Rat) :
    (List.replicate n a).sum = n * a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.sum_cons, ih, Rat.natCast_add]
    grind

theorem translated_point (t v : Fin p) (w : Rat) :
    ((List.finRange p).map fun x => point v w (t-x)).sum = w := by
  have h : (fun x => point v w (t-x)) = (fun x => point (t-v) w x * 1) := by
    funext x
    have e : t-x = v ↔ x = t-v := by grind
    simp only [point, e, Rat.mul_one]
  rw [h, sum_point, Rat.mul_one]

/-- Sum over the first residue, prescribing the total t of all the residues.
The first slot has weight 1 everywhere and an additional a at u. -/
def step (u : Fin p) (a : Rat) (f : Fin p → Rat) (t : Fin p) : Rat :=
  ((List.finRange p).map fun x => (1 + point u a x) * f (t-x)).sum

theorem single_step (u v t : Fin p) (a b d : Rat) :
    step u a (fun y => b + point v d y) t =
      (p*b+d+a*b) + point (u+v) (a*d) t := by
  unfold step
  simp only [Rat.add_mul, Rat.one_mul]
  rw [sum_add _ (fun x => b + point v d (t-x))
         (fun x => point u a x * (b + point v d (t-x))),
      sum_point u a (fun x => b + point v d (t-x)),
      sum_add _ (fun _ => b) (fun x => point v d (t-x)),
      List.map_const', sum_repeat, List.length_finRange,
      translated_point, Rat.mul_add]
  have h : t-u = v ↔ t = u+v := by grind
  simp only [point, h]
  split <;> grind

/-- Each pair gives the required residue and the extra weight at that residue. -/
def mass : List (Fin p × Rat) → Fin p → Rat
  | [] => point 0 1
  | (u,a)::xs => step u a (mass xs)

/-- The part independent of every required residue. -/
def background (p : Nat) : List Rat → Rat
  | [] => 0
  | a::ws => (p+a)*background p ws + ws.prod

/-- Exact separation of the term using every test, for arbitrary rational
weights and arbitrary modulus. -/
theorem cancellation (xs : List (Fin p × Rat)) (t : Fin p) :
    mass xs t = background p (xs.map Prod.snd) +
      point (xs.map Prod.fst).sum (xs.map Prod.snd).prod t := by
  induction xs generalizing t with
  | nil => simp [mass, background]
  | cons z xs ih =>
    obtain ⟨u,a⟩ := z
    simp only [mass, List.map_cons, List.sum_cons, List.prod_cons, background]
    rw [show mass xs = _ from funext ih, single_step, Rat.add_mul]
    grind

/-- A failed test at even one slot erases the entire dependence on the centres. -/
theorem failed_slot (xs : List (Fin p × Rat)) (h : 0 ∈ xs.map Prod.snd)
    (t : Fin p) :
    mass xs t = background p (xs.map Prod.snd) := by
  have hz : (xs.map Prod.snd).prod = 0 := by
    generalize xs.map Prod.snd = ws at h ⊢
    induction ws with
    | nil => simp at h
    | cons a ws ih =>
      simp only [List.mem_cons] at h
      rcases h with e | e
      · subst a
        simp
      · simp [ih e]
  simp [cancellation, hz, point]

private theorem prod_repeat (n : Nat) (a : Rat) :
    (List.replicate n a).prod = a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.prod_cons, ih, Rat.pow_succ, Rat.mul_comm]

/-- For equal weights the distinguishing contribution at total zero is
exactly the full power, and occurs only at zero sum of the centres. -/
theorem all_slots (us : List (Fin p)) (a : Rat) :
    mass (us.map fun u => (u,a)) 0 =
      background p (List.replicate us.length a) +
        if us.sum = 0 then a ^ us.length else 0 := by
  rw [cancellation]
  simp [List.map_map, Function.comp_def, List.map_const', point, eq_comm,
        prod_repeat]

/-- Enumerate all choices of residues, recording the total and product weight.
    Duplicate pairs retain their multiplicities. -/
def assignments : List (Fin p × Rat) → List (Fin p × Rat)
  | [] => [(0,1)]
  | (u,a)::xs => (List.finRange p).flatMap fun x =>
      (assignments xs).map fun r => (x+r.1, (1+point u a x)*r.2)

def readAt (xs : List (Fin p × Rat)) (t : Fin p) : Rat :=
  (xs.map fun r => point r.1 r.2 t).sum

theorem flat_sum {α β : Type} (xs : List α) (f : α → List β) (g : β → Rat) :
    ((xs.flatMap f).map g).sum =
    (xs.map fun x => ((f x).map g).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem translate (xs : List (Fin p × Rat)) (x t : Fin p) (b : Rat) :
    readAt (xs.map fun r => (x+r.1, b*r.2)) t = b * readAt xs (t-x) := by
  induction xs with
  | nil => simp [readAt]
  | cons r xs ih =>
    obtain ⟨y,w⟩ := r
    have h : t = x+y ↔ t-x = y := by grind
    unfold readAt at *
    simp only [List.map_cons, List.sum_cons, ih, Rat.mul_add]
    simp only [point, h]
    split <;> simp

theorem enumeration (xs : List (Fin p × Rat)) (t : Fin p) :
    readAt (assignments xs) t = mass xs t := by
  induction xs generalizing t with
  | nil => simp [readAt, assignments, mass]
  | cons r xs ih =>
    obtain ⟨u,a⟩ := r
    unfold readAt
    rw [assignments, flat_sum, mass, step]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    exact (translate (assignments xs) x t (1 + point u a x)).trans
      (congrArg (fun m => (1+point u a x)*m) (ih (t-x)))

/-- Sum over choices of omitting or keeping each weight. b counts omissions so
    far. The empty suffix rejects the full set and gives p^(b-1) otherwise. -/
def proper (p : Nat) : Nat → List Rat → Rat
  | b, [] => if b = 0 then 0 else (p : Rat)^(b-1)
  | b, w::ws => proper p (b+1) ws + w * proper p b ws

theorem extra_omission (p b : Nat) (ws : List Rat) :
    proper p (b+1) ws = p * proper p b ws + if b = 0 then ws.prod else 0 := by
  induction ws generalizing b with
  | nil =>
    cases b <;> simp [proper, Rat.pow_succ, Rat.mul_comm]
  | cons w ws ih =>
    rw [proper, proper]
    calc
      _ = (p * proper p (b+1) ws + if b+1 = 0 then ws.prod else 0) +
          w * (p * proper p b ws + if b = 0 then ws.prod else 0) := by
            rw [ih (b+1)]
            exact congrArg (fun n => (p * proper p (b+1) ws +
              if b+1 = 0 then ws.prod else 0) + w * n) (ih b)
      _ = _ := by
            cases b <;> simp [Rat.mul_add] <;> grind

theorem proper_background (p : Nat) (ws : List Rat) :
    proper p 0 ws = background p ws := by
  induction ws with
  | nil => simp [proper, background]
  | cons w ws ih =>
    rw [proper, extra_omission p 0, ih, background]
    simp [Rat.add_mul]
    grind

theorem explicit_sum (xs : List (Fin p × Rat)) (t : Fin p) :
    readAt (assignments xs) t = proper p 0 (xs.map Prod.snd) +
      point (xs.map Prod.fst).sum (xs.map Prod.snd).prod t := by
  rw [enumeration, cancellation, proper_background]

/-- Permuting the positions preserves both coefficients. -/
theorem permute_weights (p : Nat) {ws vs : List Rat} (h : ws.Perm vs) :
    background p ws = background p vs ∧ ws.prod = vs.prod := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons w _ ih =>
    simp only [background, List.prod_cons]
    rw [ih.1, ih.2]
    exact ⟨rfl,rfl⟩
  | swap a b tail =>
    simp only [background, List.prod_cons]
    grind
  | trans _ _ ih jk =>
    exact ⟨ih.1.trans jk.1, ih.2.trans jk.2⟩

/-- The centres may change arbitrarily when the weights are permuted.
Only the term using every position can detect this change. -/
theorem compare_assignments (xs ys : List (Fin p × Rat))
    (h : (xs.map Prod.snd).Perm (ys.map Prod.snd)) (t : Fin p) :
    readAt (assignments xs) t - readAt (assignments ys) t =
      point (xs.map Prod.fst).sum (xs.map Prod.snd).prod t -
      point (ys.map Prod.fst).sum (xs.map Prod.snd).prod t := by
  obtain ⟨hb,hp⟩ := permute_weights p h
  rw [enumeration, enumeration, cancellation, cancellation, hb, hp]
  grind

/-- On a normalized scalar x the two positions allow different extra
values. Their weights at the extra values may have either sign. -/
def pairedWeight (extra x : Nat) (a b : Rat) : Rat :=
  if x = 0 ∨ x = 1 then a else if x = extra then b else 0

theorem paired_product (x : Nat) (a b c d : Rat) :
    pairedWeight 2 x a b * pairedWeight 3 x c d =
    if x = 0 ∨ x = 1 then a * c else 0 := by
  unfold pairedWeight
  split
  · rfl
  · split <;> split <;> grind

/-- Two copies of a centre give zero precisely on the zero residue
when the modulus is odd. -/
theorem double_centre (hp : p % 2 = 1) (u : Fin p) : u + u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    rw [Fin.val_add, Fin.val_zero] at hv
    apply Fin.ext
    rw [Fin.val_zero]
    have hu := u.isLt
    by_cases ht : u.val + u.val < p
    · rw [Nat.mod_eq_of_lt ht] at hv
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv
      omega
  · intro h
    subst u
    simp

/-! ## The single transition in the binary construction -/

/-- Slots are read from the least significant bit. A transition must occur
at a set bit. Each step before that transition gives two choices. -/
def paths : Nat → Nat → Nat
  | 0, _ => 0
  | r+1, m => (if m.testBit 0 then 1 else 0) + 2 * paths r (m/2)

/-- Decoding all r bits counts exactly m paths. -/
theorem count_paths (r m : Nat) (hm : m < 2^r) : paths r m = m := by
  induction r generalizing m with
  | zero => simp at hm; simp [paths, hm]
  | succ r ih =>
    rw [Nat.pow_succ] at hm
    have h : m/2 < 2^r := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr hm
    rw [paths, ih _ h, Nat.testBit_zero]
    simp only [decide_eq_true_eq]
    split <;> omega

/-- Keep the contribution of every proper subset in b. For a valid path
the centre sum is zero on a set bit, and a nonzero residue otherwise. -/
def scored : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | r+1, m, b, d =>
    (b + if m.testBit 0 then d else 0) + 2 * scored r (m/2) b d

theorem score_decomposition (r m b d : Nat) :
    scored r m b d = (2^r - 1) * b + paths r m * d := by
  induction r generalizing m with
  | zero => simp [scored, paths]
  | succ r ih =>
    have h : 0 < 2^r := Nat.pow_pos (by decide)
    have e : 2^(r+1) - 1 = 1 + 2 * (2^r - 1) := by
      rw [Nat.pow_succ]
      omega
    rw [scored, ih, paths, e]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.one_mul]
    cases m.testBit 0 <;> simp <;> omega

theorem compare_scores (r m n b d : Nat) (hm : m < 2^r) (hn : n < 2^r) :
    scored r m b d + n * d = scored r n b d + m * d := by
  rw [score_decomposition, score_decomposition, count_paths r m hm, count_paths r n hn]
  omega

end RootTables
