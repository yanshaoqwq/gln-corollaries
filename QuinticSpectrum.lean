import Std

/-!
# QuinticSpectrum

Finite algebra and inequalities behind Sections 6 and 7 of QuinticSpectrum.md.
All products and inequalities of norms are integral. A list of rows represents
the places downstairs. Each row lists the residue degrees and signed exponents
above it. Validity is separate from the data so sublists need no casts.

The number field supplies the principal ideal and congruence data below.
No object from the automorphic or Galois declarations is imported.
-/

set_option autoImplicit false

namespace QuinticSpectrum

/-! ## The last unit layer at 7

Write a residue in F₇[i] as a pair. Conjugation changes the sign of
the second coordinate. Only its additive effect on the layer is used.
The four-coordinate map and its section describe the quotient without
having to construct a group quotient type.
-/

namespace LastLayer

abbrev Digit := Fin 7
abbrev Residue := Digit × Digit
abbrev Layer := Fin 5 → Residue
abbrev Code := Fin 4 → Digit

def anti (x : Layer) (i : Fin 5) : Digit := (x i).2 + (x i).2

def sumFive (g : Fin 5 → Digit) : Digit := g 0 + g 1 + g 2 + g 3 + g 4

def J (x : Layer) (i : Fin 5) : Digit := 5 * anti x i - sumFive (anti x)

def code (x : Layer) (i : Fin 4) : Digit := (x i.succ).2 - (x 0).2

def sectionOf (t : Code) : Layer := Fin.cases (0, 0) (fun i => (0, t i))

def Equivalent (x y : Layer) : Prop :=
  ∃ z : Residue, ∃ a : Fin 5 → Digit,
    ∀ i, (x i).1 = (y i).1 + z.1 + a i ∧ (x i).2 = (y i).2 + z.2

theorem section_code (t : Code) : code (sectionOf t) = t := by
  funext i
  simp only [code, sectionOf, Fin.cases_zero, Fin.cases_succ]
  grind

theorem code_iff (x y : Layer) : code x = code y ↔ Equivalent x y := by
  constructor
  · intro h
    refine ⟨(0, (x 0).2 - (y 0).2), fun i => (x i).1 - (y i).1, ?_⟩
    intro i
    refine ⟨by grind, ?_⟩
    cases i using Fin.cases with
    | zero => grind
    | succ j =>
      have e := congrFun h j
      unfold code at e
      grind
  · rintro ⟨z, a, ha⟩
    funext i
    unfold code
    rw [(ha i.succ).2, (ha 0).2]
    grind

theorem J_iff (x y : Layer) : J x = J y ↔ code x = code y := by
  constructor
  · intro h
    funext i
    have hs := congrFun h i.succ
    have hz := congrFun h 0
    have eq : 5 * (J x i.succ - J x 0) = 5 * (J y i.succ - J y 0) := by rw [hs, hz]
    unfold J anti at eq
    unfold code
    grind
  · intro h
    obtain ⟨z, a, ha⟩ := (code_iff x y).mp h
    funext i
    unfold J sumFive anti
    rw [(ha i).2, (ha 0).2, (ha 1).2, (ha 2).2, (ha 3).2, (ha 4).2]
    grind

/-- The arithmetic quotient needs only the two inclusions proved
in Section 3. They imply a bijective parametrization by four digits. -/
theorem four_digits {T : Type} (image : Layer → T)
    (subfields : ∀ x y, Equivalent x y → image x = image y)
    (units : ∀ x y, image x = image y → J x = J y) :
    (∀ x, image (sectionOf (code x)) = image x) ∧
    (∀ s t, image (sectionOf s) = image (sectionOf t) → s = t) := by
  constructor
  · intro x
    exact subfields _ _ ((code_iff _ _).mp (section_code _))
  · intro s t h
    have e := (J_iff _ _).mp (units _ _ h)
    rw [section_code, section_code] at e
    exact e

def coefficient (i : Fin 5) : Digit := ⟨i.val, by omega⟩ - 2

def character (x : Layer) : Digit := sumFive fun i => coefficient i * (x i).2

theorem descends {x y : Layer} (h : code x = code y) : character x = character y := by
  obtain ⟨z, a, ha⟩ := (code_iff x y).mp h
  have hc : sumFive coefficient = 0 := by
    change (0 - 2 : Digit) + (1 - 2) + (2 - 2) + (3 - 2) + (4 - 2) = 0
    grind
  have hz := congrArg (fun a : Digit => a * z.2) hc
  simp only [character, sumFive, (ha 0).2, (ha 1).2, (ha 2).2, (ha 3).2, (ha 4).2] at hz ⊢
  grind

theorem distinct {i j : Fin 5}
    (h : ∀ t : Digit, coefficient i * t = coefficient j * t) : i = j := by
  have e : coefficient i = coefficient j := by
    have he := h 1
    grind
  have ev := congrArg Fin.val e
  simp only [coefficient, Fin.sub_def] at ev
  apply Fin.ext
  omega

end LastLayer

structure Entry where
  f : Nat
  n : Int

structure Row where
  q : Nat
  fiber : List Entry

abbrev Monomial := List Row

def degree (l : List Entry) := (l.map Entry.f).sum
def trace (l : List Entry) := (l.map fun e => (e.f : Int) * e.n).sum
def weight (l : List Entry) := (l.map fun e => e.f * e.n.natAbs).sum

def Valid (d : Nat) (m : Monomial) : Prop :=
  ∀ r ∈ m, 0 < r.q ∧ degree r.fiber = d ∧ ∀ e ∈ r.fiber, 0 < e.f

def Diagonal (m : Monomial) : Prop :=
  ∀ r ∈ m, ∀ e ∈ r.fiber, ∀ e' ∈ r.fiber, e.n = e'.n

def valuation (d M : Nat) (s : Int) (e : Entry) : Int :=
  (M : Int) * ((d : Int) * e.n - s)

/-- One representative per conjugate pair. Both negative parts contribute. -/
def denWeight (d M : Nat) (s : Int) (l : List Entry) : Nat :=
  (l.map fun e =>
    let v := valuation d M s e
    e.f * ((-v).toNat + v.toNat)).sum

def height (m : Monomial) := (m.map fun r => r.q ^ weight r.fiber).prod
def denominator (d M : Nat) (m : Monomial) :=
  (m.map fun r => r.q ^ denWeight d M (trace r.fiber) r.fiber).prod

theorem trace_le (l : List Entry) : (trace l).natAbs ≤ weight l := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons e l ih =>
    change ((e.f : Int) * e.n + trace l).natAbs ≤ e.f * e.n.natAbs + weight l
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul]
    exact Nat.add_le_add_left ih _

theorem val_le (d M : Nat) (s : Int) (e : Entry) :
    (-(valuation d M s e)).toNat + (valuation d M s e).toNat ≤
      M * (d * e.n.natAbs + s.natAbs) := by
  have absval : (-(valuation d M s e)).toNat + (valuation d M s e).toNat =
      (valuation d M s e).natAbs := by omega
  rw [absval, valuation, Int.natAbs_mul]
  apply Nat.mul_le_mul_left
  apply Nat.le_trans (Int.natAbs_sub_le _ _)
  rw [Int.natAbs_mul]
  exact Nat.le_refl _

theorem denWeight_le (d M : Nat) (s : Int) (l : List Entry) :
    denWeight d M s l ≤ M * (d * weight l + degree l * s.natAbs) := by
  induction l with
  | nil => simp [denWeight, degree, weight]
  | cons e l ih =>
    change e.f * ((-valuation d M s e).toNat + (valuation d M s e).toNat) +
      denWeight d M s l ≤
      M * (d * (e.f * e.n.natAbs + weight l) + (e.f + degree l) * s.natAbs)
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left e.f (val_le d M s e)) ih)
    simp only [Nat.mul_add, Nat.add_mul]
    exact Nat.le_of_eq (by ac_rfl)

theorem row_bound (d M : Nat) (r : Row) (h : degree r.fiber = d) :
    denWeight d M (trace r.fiber) r.fiber ≤ weight r.fiber * (2 * d * M) := by
  apply Nat.le_trans (denWeight_le _ _ _ _)
  rw [h]
  apply Nat.le_trans (Nat.mul_le_mul_left M
    (Nat.add_le_add_left (Nat.mul_le_mul_left d (trace_le r.fiber)) _))
  rw [← Nat.two_mul]
  exact Nat.le_of_eq (by ac_rfl)

theorem denominator_bound {d : Nat} (M : Nat) (m : Monomial) (h : Valid d m) :
    denominator d M m ≤ height m ^ (2 * d * M) := by
  induction m with
  | nil => simp [denominator, height]
  | cons r m ih =>
    obtain ⟨hq, hd, _⟩ := h r (by simp)
    change r.q ^ denWeight d M (trace r.fiber) r.fiber * denominator d M m ≤
      (r.q ^ weight r.fiber * height m) ^ (2 * d * M)
    rw [Nat.mul_pow, ← Nat.pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hq (row_bound d M r hd))
      (ih fun t ht => h t (List.mem_cons_of_mem _ ht))

/-- Exact height cutoff at the averaging level, which is r - 1 in the paper. -/
def Short (d p level M : Nat) (m : Monomial) : Prop :=
  2 ^ (2 * d) * height m ^ (2 * d * M) < p ^ (2 * d * level)

/-- Arithmetic interface for a principal relation after applying J.

The natural number is the norm of (a - 1) times the denominator ideal,
with value zero for the zero ideal. Its vanishing makes a = 1, hence
all valuations of a vanish. The archimedean input is |σ(a) - 1| ≤ 2
at the 2d embeddings, multiplied together.
-/
structure Principal (d p level M : Nat) (m : Monomial) where
  diffNorm : Nat
  divides : p ^ (2 * d * level) ∣ diffNorm
  arch : diffNorm ≤ 2 ^ (2 * d) * denominator d M m
  atZero : diffNorm = 0 → ∀ r ∈ m, ∀ e ∈ r.fiber,
    valuation d M (trace r.fiber) e = 0

variable {d p level M : Nat} {m : Monomial}

theorem norm_vanishes (v : Valid d m) (s : Short d p level M m)
    (a : Principal d p level M m) : a.diffNorm = 0 := by
  have small := Nat.lt_of_le_of_lt
    (Nat.le_trans a.arch (Nat.mul_le_mul_left _ (denominator_bound M m v))) s
  by_cases hz : a.diffNorm = 0
  · exact hz
  · exact False.elim (Nat.not_le_of_lt small
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) a.divides))

theorem principal_diagonal (hd : 0 < d) (hM : 0 < M)
    (v : Valid d m) (s : Short d p level M m)
    (a : Principal d p level M m) : Diagonal m := by
  have van := a.atZero (norm_vanishes v s a)
  intro r hr e he e' he'
  apply Int.eq_of_mul_eq_mul_left (a := (d : Int)) (by omega)
  have eq : valuation d M (trace r.fiber) e = valuation d M (trace r.fiber) e' :=
    (van r hr e he).trans (van r hr e' he').symm
  unfold valuation at eq
  have sub := Int.eq_of_mul_eq_mul_left (by omega) eq
  omega

/-! ## Finite Fourier sums

The next lemmas work over any commutative integral domain. Only the
following elementary operations and laws are needed. We work with
unnormalized sums so that there is no division by a group cardinality.
-/

structure Scalars (K : Type) where
  zero : K
  one : K
  add : K → K → K
  mul : K → K → K
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_cancel : ∀ {x y z}, add x y = add x z → y = z
  zero_mul : ∀ x, mul zero x = zero
  one_mul : ∀ x, mul one x = x
  mul_comm : ∀ x y, mul x y = mul y x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  mul_cancel_or_zero : ∀ {x y z}, mul x z = mul y z → x = y ∨ z = zero

variable {K I J : Type} {A : Scalars K}

namespace Scalars

variable (S : Scalars K)

theorem add_zero (x : K) : S.add x S.zero = x := by
  rw [S.add_comm, S.zero_add]

theorem mul_zero (x : K) : S.mul x S.zero = S.zero := by
  rw [S.mul_comm, S.zero_mul]

theorem mul_one (x : K) : S.mul x S.one = x := by
  rw [S.mul_comm, S.one_mul]

theorem shuffle (a b c e : K) :
    S.add (S.add a b) (S.add c e) = S.add (S.add a c) (S.add b e) := by
  rw [S.add_assoc, S.add_assoc a c, ← S.add_assoc b, S.add_comm b c, S.add_assoc]

def total (l : List I) (f : I → K) := (l.map f).foldr S.add S.zero

theorem total_congr (l : List I) {f g : I → K} (h : ∀ i ∈ l, f i = g i) :
    S.total l f = S.total l g := by
  rw [total, total, List.map_congr_left h]

theorem total_zero (l : List I) : S.total l (fun _ => S.zero) = S.zero := by
  induction l with
  | nil => rfl
  | cons i l ih => exact (S.zero_add _).trans ih

theorem total_scale (l : List I) (a : K) (f : I → K) :
    S.total l (fun i => S.mul a (f i)) = S.mul a (S.total l f) := by
  induction l with
  | nil => exact (S.mul_zero a).symm
  | cons i l ih =>
    change S.add (S.mul a (f i)) (S.total l _) = S.mul a (S.add (f i) (S.total l f))
    rw [ih, S.distrib]

theorem total_scale_right (l : List I) (a : K) (f : I → K) :
    S.total l (fun i => S.mul (f i) a) = S.mul (S.total l f) a := by
  rw [S.mul_comm _ a, ← S.total_scale]
  exact S.total_congr _ fun _ _ => S.mul_comm _ _

theorem total_add (l : List I) (f g : I → K) :
    S.total l (fun i => S.add (f i) (g i)) = S.add (S.total l f) (S.total l g) := by
  induction l with
  | nil => exact (S.zero_add _).symm
  | cons i l ih =>
    change S.add (S.add (f i) (g i)) (S.total l _) =
      S.add (S.add (f i) (S.total l f)) (S.add (g i) (S.total l g))
    rw [ih, S.shuffle]

theorem total_swap (l : List I) (t : List J) (f : I → J → K) :
    S.total l (fun i => S.total t (f i)) =
    S.total t (fun j => S.total l (fun i => f i j)) := by
  induction l with
  | nil => exact (S.total_zero t).symm
  | cons i l ih =>
    change S.add (S.total t (f i)) (S.total l _) =
      S.total t (fun j => S.add (f i j) (S.total l (fun a => f a j)))
    rw [ih, S.total_add]

theorem total_append (l t : List I) (f : I → K) :
    S.total (l ++ t) f = S.add (S.total l f) (S.total t f) := by
  induction l with
  | nil => exact (S.zero_add _).symm
  | cons i l ih =>
    change S.add (f i) (S.total (l ++ t) f) =
      S.add (S.add (f i) (S.total l f)) (S.total t f)
    rw [ih, S.add_assoc]

theorem total_flatMap (l : List I) (g : I → List J) (f : J → K) :
    S.total (l.flatMap g) f = S.total l (fun i => S.total (g i) f) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons, S.total_append, ih]
    rfl

theorem total_map (l : List I) (g : I → J) (f : J → K) :
    S.total (l.map g) f = S.total l (fun i => f (g i)) := by
  simp only [total, List.map_map, Function.comp_def]

/-- The two endpoint terms of a finite geometric progression. -/
theorem endpoints (n : Nat) (x : K) (f : Nat → K)
    (h : ∀ j, f (j+1) = S.mul x (f j)) :
    S.add (f 0) (S.mul x (S.total (List.range n) f)) =
      S.add (S.total (List.range n) f) (f n) := by
  induction n with
  | zero => exact (congrArg (S.add (f 0)) (S.mul_zero x)).trans (S.add_comm _ _)
  | succ n ih =>
    rw [List.range_succ, S.total_append]
    change S.add (f 0) (S.mul x (S.add _ (S.add (f n) S.zero))) =
      S.add (S.add _ (S.add (f n) S.zero)) (f (n+1))
    rw [S.add_zero, S.distrib, ← S.add_assoc, ih, h]

theorem geometric_cancel (n : Nat) (x : K) (f : Nat → K)
    (step : ∀ j, f (j+1) = S.mul x (f j)) (wrap : f n = f 0) (hx : x ≠ S.one) :
    S.total (List.range n) f = S.zero := by
  have endpts := S.endpoints n x f step
  rw [wrap, S.add_comm _ (f 0)] at endpts
  have fixed := S.add_cancel endpts
  exact (S.mul_cancel_or_zero (fixed.trans (S.one_mul _).symm)).resolve_left hx

end Scalars

/-! ## The primary dual in cyclic coordinates

A cyclic factor has order u * p^e. Its prime-to-p part u divides M.
The value of the class is represented by any natural number modulo
this order. A wave is evaluation of a primitive p^e-th root of unity.
No orthogonality or injectivity of the sampling map is assumed.
-/

structure Axis (S : Scalars K) (p M : Nat) where
  e : Nat
  u : Nat
  factor : u ∣ M
  coord : Monomial → Nat
  base : ∀ x, Diagonal x → u * p ^ e ∣ coord x
  wave : Nat → K
  character : ∀ a b, wave (a + b) = S.mul (wave a) (wave b)
  primitive : ∀ a, wave a = S.one ↔ p ^ e ∣ a

abbrev Axes (S : Scalars K) (p M : Nat) := List (Axis S p M)

namespace Axis

variable (c : Axis A p M)

def size : Nat := p ^ c.e

def value (x : Monomial) (j : Nat) := c.wave (c.coord x * j)

theorem at_zero (x : Monomial) : c.value x 0 = A.one := by
  apply (c.primitive _).mpr
  rw [Nat.mul_zero]
  exact Nat.dvd_zero _

theorem value_one (x : Monomial) (h : c.size ∣ c.coord x) (j : Nat) :
    c.value x j = A.one :=
  (c.primitive _).mpr (Nat.dvd_mul_right_of_dvd h _)

theorem orthogonal (x : Monomial) (h : ¬ c.size ∣ c.coord x) :
    A.total (List.range c.size) (c.value x) = A.zero := by
  apply A.geometric_cancel _ (c.wave (c.coord x)) _
  · intro j
    unfold value
    rw [Nat.mul_succ, Nat.add_comm, c.character]
  · rw [c.at_zero]
    exact (c.primitive _).mpr (Nat.dvd_mul_left _ _)
  · exact fun he => h ((c.primitive _).mp he)

theorem kill_by_M (x : Monomial) (h : c.size ∣ c.coord x) :
    c.u * c.size ∣ M * c.coord x :=
  Nat.mul_dvd_mul c.factor h

end Axis

def labels : Axes A p M → List (List Nat)
  | [] => [[]]
  | c :: cs => (List.range c.size).flatMap fun j => (labels cs).map (j :: ·)

def evaluate (x : Monomial) : Axes A p M → List Nat → K
  | [], _ => A.one
  | _ :: _, [] => A.one
  | c :: cs, j :: js => A.mul (c.value x j) (evaluate x cs js)

def Invisible (cs : Axes A p M) (x : Monomial) : Prop :=
  ∀ c ∈ cs, c.size ∣ c.coord x

/-- The principal ideal calculation is required only for relations
in the full ray quotient, and only for the support in question. -/
def Realized (d level : Nat) (cs : Axes A p M) (x : Monomial) : Prop :=
  (∀ c ∈ cs, c.u * c.size ∣ M * c.coord x) → Nonempty (Principal d p level M x)

variable {cs : Axes A p M}

theorem diagonal_invisible (cs : Axes A p M) (h : Diagonal m) :
    Invisible cs m := by
  intro c _
  exact Nat.dvd_trans (Nat.dvd_mul_left c.size c.u) (c.base m h)

theorem invisible_iff_diagonal (hd : 0 < d) (hM : 0 < M)
    (v : Valid d m) (s : Short d p level M m) (real : Realized d level cs m) :
    Invisible cs m ↔ Diagonal m := by
  constructor
  · intro h
    obtain ⟨a⟩ := real fun c hc => c.kill_by_M m (h c hc)
    exact principal_diagonal hd hM v s a
  · exact diagonal_invisible cs

theorem evaluate_one (h : Invisible cs m) (js : List Nat) :
    evaluate m cs js = A.one := by
  induction cs generalizing js with
  | nil => rfl
  | cons c cs ih =>
    cases js with
    | nil => rfl
    | cons j js =>
      rw [evaluate, c.value_one _ (h c (by simp)), A.one_mul]
      exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) js

theorem factor_total (c : Axis A p M) (t : Axes A p M) (x : Monomial) :
    A.total (labels (c :: t)) (evaluate x (c :: t)) =
      A.mul (A.total (List.range c.size) (c.value x))
        (A.total (labels t) (evaluate x t)) := by
  rw [labels, A.total_flatMap, ← A.total_scale_right]
  apply A.total_congr
  intro j _
  rw [A.total_map, ← A.total_scale]
  rfl

theorem character_cancellation (h : ¬ Invisible cs m) :
    A.total (labels cs) (evaluate m cs) = A.zero := by
  induction cs with
  | nil => exact False.elim (h fun _ hc => by cases hc)
  | cons c cs ih =>
    rw [factor_total]
    by_cases hc : c.size ∣ c.coord m
    · have ht : ¬ Invisible cs m := by
        intro ht
        apply h
        intro b hb
        cases List.mem_cons.mp hb with
        | inl he => exact he.symm ▸ hc
        | inr hm => exact ht b hm
      rw [ih ht, A.mul_zero]
    · rw [c.orthogonal m hc, A.zero_mul]

/-- Even in positive characteristic the annihilator criterion follows
pointwise. It does not use a nonzero scalar group order. -/
theorem zero_label (hp : 0 < p) (t : Axes A p M) (x : Monomial) :
    ∃ js ∈ labels t, evaluate x t js = A.one := by
  induction t with
  | nil => exact ⟨[], by simp [labels], rfl⟩
  | cons c t ih =>
    obtain ⟨js, hj, he⟩ := ih
    have hs : 0 < c.size := Nat.pow_pos hp
    refine ⟨0 :: js, ?_, ?_⟩
    · exact List.mem_flatMap.mpr ⟨0, List.mem_range.mpr hs, List.mem_map.mpr ⟨js, hj, rfl⟩⟩
    · rw [evaluate, he, c.at_zero, A.one_mul]

theorem invisible_of_trivial (hp : 0 < p)
    (h : ∀ js ∈ labels cs, evaluate m cs js = A.one) : Invisible cs m := by
  induction cs with
  | nil => intro _ hc; cases hc
  | cons c cs ih =>
    have ins : ∀ j, j < c.size → ∀ js ∈ labels cs, j :: js ∈ labels (c :: cs) :=
      fun j hj js hjs => List.mem_flatMap.mpr
        ⟨j, List.mem_range.mpr hj, List.mem_map.mpr ⟨js, hjs, rfl⟩⟩
    have hs : 0 < c.size := Nat.pow_pos hp
    intro b hb
    cases List.mem_cons.mp hb with
    | inl he =>
      subst b
      by_cases h1 : c.size = 1
      · rw [h1]
        exact Nat.one_dvd _
      · obtain ⟨js, hj, he⟩ := zero_label hp cs m
        have hu := h _ (ins 1 (by omega) js hj)
        rw [evaluate, he, A.mul_one, Axis.value, Nat.mul_one] at hu
        exact (c.primitive _).mp hu
    | inr hm =>
      apply ih _ b hm
      intro js hj
      have hz := h _ (ins 0 hs js hj)
      rw [evaluate, c.at_zero, A.one_mul] at hz
      exact hz

theorem annihilator (hp : 0 < p) (hd : 0 < d) (hM : 0 < M)
    (v : Valid d m) (s : Short d p level M m) (real : Realized d level cs m) :
    (∀ js ∈ labels cs, evaluate m cs js = A.one) ↔ Diagonal m := by
  rw [← invisible_iff_diagonal hd hM v s real]
  exact ⟨invisible_of_trivial hp, fun h j _ => evaluate_one h j⟩

/-! ## Exact polynomial cubature

The scalar attached to each monomial includes its coefficient and its
fixed phase (the coset representative and the fixed Hecke character).
The Haar functional in this finite statement is the formal constant
term on the product-one tori after those phases have been extracted.
-/

private def constantRow (r : Row) : Bool :=
  r.fiber.all fun e => r.fiber.all fun a => e.n == a.n

def isDiagonal (x : Monomial) : Bool := x.all constantRow

theorem isDiagonal_iff (x : Monomial) : isDiagonal x = true ↔ Diagonal x := by
  simp only [isDiagonal, constantRow, List.all_eq_true, beq_iff_eq, Diagonal]

abbrev Polynomial (K : Type) := List (Monomial × K)

def constantTerm (S : Scalars K) (P : Polynomial K) : K :=
  S.total P fun t => if isDiagonal t.1 then t.2 else S.zero

def polynomialAt (t : Axes A p M) (P : Polynomial K) (j : List Nat) : K :=
  A.total P fun a => A.mul a.2 (evaluate a.1 t j)

theorem monomial_total (hd : 0 < d) (hM : 0 < M)
    (v : Valid d m) (s : Short d p level M m) (real : Realized d level cs m)
    (z : K) :
    A.total (labels cs) (fun j => A.mul z (evaluate m cs j)) =
      A.total (labels cs) (fun _ => if isDiagonal m then z else A.zero) := by
  cases ht : isDiagonal m with
  | true =>
    have h := diagonal_invisible cs ((isDiagonal_iff m).mp ht)
    apply A.total_congr
    intro j _
    rw [evaluate_one h, A.mul_one]
    rfl
  | false =>
    have h : ¬ Invisible cs m := by
      intro hi
      have ht' := (isDiagonal_iff m).mpr ((invisible_iff_diagonal hd hM v s real).mp hi)
      rw [ht] at ht'
      cases ht'
    rw [A.total_scale, character_cancellation h, A.mul_zero]
    exact (A.total_zero _).symm

theorem cubature (hd : 0 < d) (hM : 0 < M)
    (t : Axes A p M) (P : Polynomial K)
    (ok : ∀ a ∈ P, Valid d a.1 ∧ Short d p level M a.1 ∧ Realized d level t a.1) :
    A.total (labels t) (polynomialAt t P) =
    A.total (labels t) (fun _ => constantTerm A P) := by
  unfold polynomialAt constantTerm
  rw [A.total_swap (labels t) P (fun j a => A.mul a.2 (evaluate a.1 t j)),
      A.total_swap (labels t) P (fun _ a => if isDiagonal a.1 then a.2 else A.zero)]
  apply A.total_congr
  intro a ha
  obtain ⟨v, s, real⟩ := ok a ha
  exact monomial_total hd hM v s real _

/-! ## Ratio frequencies

These two lemmas allow arbitrary degree and arbitrary numbers of rows.
The non-designated coordinates are a list of independent frequencies.
-/

structure Frequencies where
  q : Nat
  k : List Int

def l1 (k : List Int) := (k.map Int.natAbs).sum

def splitRow (x : Frequencies) : Row :=
  ⟨x.q, ⟨1, -x.k.sum⟩ :: x.k.map (fun a => ⟨1, a⟩)⟩

def ratioHeight (l : List Frequencies) : Nat :=
  (l.map fun x => x.q ^ (2 * l1 x.k)).prod

theorem sum_abs_le (k : List Int) : k.sum.natAbs ≤ l1 k := by
  induction k with
  | nil => exact Nat.le_refl 0
  | cons a k ih =>
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih a.natAbs)

theorem split_weight (x : Frequencies) : weight (splitRow x).fiber ≤ 2 * l1 x.k := by
  simp only [weight, splitRow, List.map_cons, Nat.one_mul, List.sum_cons,
    List.map_map, Function.comp_def, Int.natAbs_neg]
  rw [Nat.two_mul]
  exact Nat.add_le_add_right (sum_abs_le x.k) _

theorem ratio_height_le (l : List Frequencies) (pos : ∀ x ∈ l, 0 < x.q) :
    height (l.map splitRow) ≤ ratioHeight l := by
  induction l with
  | nil => exact Nat.le_refl 1
  | cons x l ih =>
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (pos x (by simp)) (split_weight x))
      (ih fun y hy => pos y (List.mem_cons_of_mem _ hy))

theorem sum_constant (k : List Int) (z : Int) (h : ∀ a ∈ k, a = z) :
    k.sum = (k.length : Int) * z := by
  induction k with
  | nil => simp
  | cons a k ih =>
    rw [List.sum_cons, h a (by simp), ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    simp only [List.length_cons, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    exact Int.add_comm _ _

theorem diagonal_ratios_zero {l : List Frequencies} (h : Diagonal (l.map splitRow)) :
    ∀ x ∈ l, ∀ a ∈ x.k, a = 0 := by
  intro x hx
  have hs := h (splitRow x) (List.mem_map.mpr ⟨x, hx, rfl⟩)
  have he : ∀ a ∈ x.k, a = -x.k.sum := by
    intro a ha
    exact hs ⟨1, a⟩ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨a, ha, rfl⟩)) ⟨1, -x.k.sum⟩ (by simp [splitRow])
  have e := sum_constant x.k _ he
  have hz : ((x.k.length : Int) + 1) * x.k.sum = 0 := by
    rw [Int.add_mul, Int.one_mul]
    rw [Int.mul_neg] at e
    omega
  have h0 := Int.eq_of_mul_eq_mul_left (a := (x.k.length : Int) + 1)
    (c := 0) (by omega) (hz.trans (Int.mul_zero _).symm)
  intro a ha
  exact (he a ha).trans (by rw [h0, Int.neg_zero])

theorem split_valid (l : List Frequencies)
    (ok : ∀ x ∈ l, 0 < x.q ∧ x.k.length + 1 = d) : Valid d (l.map splitRow) := by
  intro r hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  refine ⟨(ok x hx).1, ?_, ?_⟩
  · have ones (k : List Int) : degree (k.map fun a => ⟨1, a⟩) = k.length := by
      induction k with
      | nil => rfl
      | cons a k ih =>
        change 1 + degree (k.map fun b => ⟨1, b⟩) = k.length + 1
        rw [ih, Nat.add_comm]
    change 1 + degree (x.k.map fun a => ⟨1, a⟩) = d
    rw [ones, Nat.add_comm, (ok x hx).2]
  · simp [splitRow]

/-- The exact multiplicative counterpart of the frequency gap (1). -/
theorem ratio_gap (hp : 0 < p) (hd : 0 < d) (hM : 0 < M)
    (l : List Frequencies) (ok : ∀ x ∈ l, 0 < x.q ∧ x.k.length + 1 = d)
    (real : Realized d level cs (l.map splitRow))
    (nonzero : ∃ x ∈ l, ∃ a ∈ x.k, a ≠ 0)
    (trivial : ∀ js ∈ labels cs, evaluate (l.map splitRow) cs js = A.one) :
    p ^ (2 * d * level) ≤ 2 ^ (2 * d) * ratioHeight l ^ (2 * d * M) := by
  apply Nat.le_of_not_lt
  intro small
  have h := ratio_height_le l fun x hx => (ok x hx).1
  have s : Short d p level M (l.map splitRow) := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)) small
  have diag := (annihilator hp hd hM (split_valid l ok) s real).mp trivial
  obtain ⟨x, hx, a, ha, ne⟩ := nonzero
  exact ne (diagonal_ratios_zero diag x hx a ha)

/-! ## Weighted localization

All ordered-ring algebra below uses interfaces from the Lean distribution.
The data for the real application have L.value = log. A channel on a split
row has integer frequency k, width δ and price b / δ where b = 2 log q.
Writing the price as data avoids division and works for unequal widths.
-/

namespace Boxes

open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R] [LE R]

structure Logarithm (R : Type) [CommRing R] [LE R] where
  value : Nat → R
  one : value 1 = 0
  product : ∀ n m : Nat, 0 < n → 0 < m → value (n*m) = value n + value m
  monotone : ∀ n m : Nat, 0 < n → n ≤ m → value n ≤ value m

theorem log_power (L : Logarithm R) (n : Nat) (hn : 0 < n) (a : Nat) :
    L.value (n ^ a) = (a : R) * L.value n := by
  induction a with
  | zero => rw [Nat.pow_zero, L.one, Semiring.natCast_zero, Semiring.zero_mul]
  | succ a ih =>
    rw [Nat.pow_succ, L.product _ _ (Nat.pow_pos hn) hn, ih, Semiring.natCast_succ,
      Semiring.right_distrib, Semiring.one_mul]

structure Channel (R : Type) where
  k : Int
  width : R
  price : R

structure Band (R : Type) where
  q : Nat
  channels : List (Channel R)

abbrev Mode (R : Type) := List (Band R)

def frequencies (z : Mode R) : List Frequencies :=
  z.map fun t => ⟨t.q, t.channels.map Channel.k⟩

def channelsOf (z : Mode R) := z.flatMap Band.channels

def scaled (a : Channel R) := a.width * (a.k.natAbs : R)
def budget (l : List (Channel R)) := (l.map Channel.price).sum
def charge (l : List (Channel R)) := (l.map fun a => a.price * scaled a).sum
def energy (l : List (Channel R)) := (l.map fun a => a.price * (scaled a)^2).sum

def Priced (L : Logarithm R) (z : Mode R) : Prop :=
  ∀ t ∈ z, 0 < t.q ∧ ∀ a ∈ t.channels,
    0 ≤ a.price ∧ a.price * a.width = 2 * L.value t.q

theorem charge_band (L : Logarithm R) (q : Nat) (l : List (Channel R))
    (h : ∀ a ∈ l, a.price * a.width = 2 * L.value q) :
    charge l = ((2 * l1 (l.map Channel.k) : Nat) : R) * L.value q := by
  induction l with
  | nil => simp [charge, l1, Semiring.natCast_zero, Semiring.zero_mul]
  | cons a l ih =>
    change a.price * (a.width * (a.k.natAbs : R)) + charge l =
      ((2 * (a.k.natAbs + l1 (l.map Channel.k)) : Nat) : R) * L.value q
    rw [← Semiring.mul_assoc, h a (by simp), ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    grind

omit [LE R] in
theorem charge_append (l u : List (Channel R)) :
    charge (l ++ u) = charge l + charge u := by
  induction l with
  | nil =>
    change charge u = 0 + charge u
    rw [Semiring.add_comm, Semiring.add_zero]
  | cons a l ih =>
    change a.price * scaled a + charge (l ++ u) =
      a.price * scaled a + charge l + charge u
    rw [ih, Semiring.add_assoc]

theorem ratioHeight_pos (l : List Frequencies) (h : ∀ x ∈ l, 0 < x.q) :
    0 < ratioHeight l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons a l ih =>
    exact Nat.mul_pos (Nat.pow_pos (h a (by simp))) (ih fun t ht => h t (List.mem_cons_of_mem _ ht))

theorem charge_mode (L : Logarithm R) (z : Mode R) (h : Priced L z) :
    charge (channelsOf z) = L.value (ratioHeight (frequencies z)) := by
  induction z with
  | nil => exact L.one.symm
  | cons a z ih =>
    obtain ⟨hq, he⟩ := h a (by simp)
    have hz : Priced L z := fun t ht => h t (List.mem_cons_of_mem _ ht)
    have hpos : 0 < ratioHeight (frequencies z) := by
      apply ratioHeight_pos
      intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      exact (hz t ht).1
    change charge (a.channels ++ channelsOf z) =
      L.value (a.q ^ (2 * l1 (a.channels.map Channel.k)) * ratioHeight (frequencies z))
    rw [charge_append, ih hz, L.product _ _ (Nat.pow_pos hq) hpos, log_power L a.q hq]
    rw [charge_band L a.q _ (fun t ht => (he t ht).2)]

variable [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

theorem squares (l : List (Channel R)) (pos : ∀ a ∈ l, 0 ≤ a.price) :
    2 * charge l ≤ energy l + budget l := by
  induction l with
  | nil => simp [charge, energy, budget, Semiring.mul_zero, Semiring.add_zero, Std.le_refl]
  | cons a l ih =>
    have tail := ih fun b hb => pos b (List.mem_cons_of_mem _ hb)
    have term := OrderedRing.mul_nonneg (pos a (by simp))
      (OrderedRing.sq_nonneg (a := scaled a - 1))
    change 2 * (a.price * scaled a + charge l) ≤
      a.price * (scaled a)^2 + energy l + (a.price + budget l)
    grind

theorem cancel_order {a b c : R} (h : a * b ≤ a * c) (pos : 0 < a) : b ≤ c := by
  apply Std.not_lt.mp
  intro lt
  exact (Std.not_lt.mpr h) (OrderedRing.mul_lt_mul_of_pos_left lt pos)

theorem positive_cast (n : Nat) (h : 0 < n) : (0 : R) < (n : R) := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl _ h)
  | succ n =>
    have hh : (0 : R) ≤ (n : R) := OrderedRing.natCast_nonneg
    have h1 : (0 : R) < 1 := OrderedRing.zero_lt_one
    rw [Semiring.natCast_succ]
    grind

/-- A cost threshold obtained from the same arithmetic as cubature. -/
def Fits (L : Logarithm R) (d p level M : Nat) (P : R) : Prop :=
  L.value (2 ^ (2*d)) + ((2*d*M : Nat) : R) * P ≤ L.value (p ^ (2*d*level))

/-- One nonconstant frequency surviving the subgroup average. -/
structure Survives (L : Logarithm R) (d level : Nat) (t : Axes A p M)
    (P : R) (z : Mode R) : Prop where
  price : Priced L z
  cost : budget (channelsOf z) = P
  sizes : ∀ x ∈ frequencies z, 0 < x.q ∧ x.k.length + 1 = d
  relation : Realized d level t ((frequencies z).map splitRow)
  nonzero : ∃ x ∈ frequencies z, ∃ a ∈ x.k, a ≠ 0
  trivial : ∀ js ∈ labels t,
    evaluate ((frequencies z).map splitRow) t js = A.one

variable {L : Logarithm R} {P : R}

theorem energy_gap (hp : 0 < p) (hd : 0 < d) (hM : 0 < M)
    (fits : Fits L d p level M P) {z : Mode R} (hz : Survives L d level cs P z) :
    P ≤ energy (channelsOf z) := by
  have g := ratio_gap hp hd hM _ hz.sizes hz.relation hz.nonzero hz.trivial
  have lg := L.monotone _ _ (Nat.pow_pos hp) g
  have hpos := ratioHeight_pos _ fun x hx => (hz.sizes x hx).1
  rw [L.product _ _ (Nat.pow_pos (by omega)) (Nat.pow_pos hpos),
    log_power L _ hpos, ← charge_mode L z hz.price] at lg
  have coeff : (0 : R) < ((2*d*M : Nat) : R) :=
    positive_cast _ (Nat.mul_pos (Nat.mul_pos (by omega) hd) hM)
  have hcharge : P ≤ charge (channelsOf z) := by
    apply cancel_order (a := ((2*d*M : Nat) : R)) _ coeff
    unfold Fits at fits
    grind
  have hs := squares (channelsOf z) fun a ha => by
    obtain ⟨t, ht, ha'⟩ := List.mem_flatMap.mp ha
    exact ((hz.price t ht).2 a ha').1
  rw [hz.cost] at hs
  grind

/-! ## Finite subsums and translated averages

A term has a nonnegative Fourier coefficient and its real contribution
after translation. The zero mode is kept separate. A finite subsum can
contain any number of nonzero modes and any number of channels.
-/

structure Term (R : Type) where
  mode : Mode R
  coeff : R
  translated : R

def mass (l : List (Term R)) := (l.map Term.coeff).sum
def shifted (l : List (Term R)) := (l.map Term.translated).sum
def moment (l : List (Term R)) :=
  (l.map fun a => energy (channelsOf a.mode) * a.coeff).sum

def Supported (L : Logarithm R) (d level : Nat) (t : Axes A p M) (P : R)
    (l : List (Term R)) : Prop :=
  ∀ a ∈ l, Survives L d level t P a.mode ∧ 0 ≤ a.coeff ∧
    -a.coeff ≤ a.translated ∧ a.translated ≤ a.coeff

theorem finite_subsum (hp : 0 < p) (hd : 0 < d) (hM : 0 < M)
    (fits : Fits L d p level M P) (l : List (Term R))
    (ok : Supported L d level cs P l) :
    P * mass l ≤ moment l ∧ -mass l ≤ shifted l ∧ shifted l ≤ mass l := by
  induction l with
  | nil =>
    change P * 0 ≤ 0 ∧ -(0 : R) ≤ 0 ∧ (0 : R) ≤ 0
    grind
  | cons a l ih =>
    obtain ⟨hz, hn, lo, hi⟩ := ok a (by simp)
    obtain ⟨hm, hl, hh⟩ := ih (fun t ht => ok t (List.mem_cons_of_mem _ ht))
    have he := OrderedRing.mul_le_mul_of_nonneg_right (energy_gap hp hd hM fits hz) hn
    change P * (a.coeff + mass l) ≤ energy (channelsOf a.mode) * a.coeff + moment l ∧
      -(a.coeff + mass l) ≤ a.translated + shifted l ∧
      a.translated + shifted l ≤ a.coeff + mass l
    rw [Semiring.left_distrib]
    exact ⟨OrderedAdd.add_le_add he hm, by grind, OrderedAdd.add_le_add hi hh⟩

/-- Only this consequence of convergence is needed. Every scaled limit
can be approached from below to any positive tolerance. -/
def Approaches (f : Nat → R) (x : R) : Prop :=
  ∀ c ε : R, 0 < ε → ∃ n, c * (x - f n) < ε

theorem closed_bound {f : Nat → R} {x : R} (limit : Approaches f x)
    (c u : R) (each : ∀ n, c * f n ≤ u) : c * x ≤ u := by
  apply Std.not_lt.mp
  intro h
  obtain ⟨n, hε⟩ := limit c (c*x - u) (by grind)
  have he := each n
  grind

/-- Analytic inputs. Use the nonzero annihilator modes in expanding
finite truncations. The upper bound for each partial second moment is
the averaged differential inequality and positivity of the omitted
terms. The last equation is the real Fourier expansion on the translate.
-/
structure Expansion (L : Logarithm R) (d level : Nat) (t : Axes A p M)
    (P a₀ : R) (kernel : List Nat → R) where
  part : Nat → List (Term R)
  tail : R
  error : R
  support : ∀ n, Supported L d level t P (part n)
  differential : ∀ n, 4 * moment (part n) ≤ P * (a₀ + tail)
  unshifted_limit : Approaches (fun n => mass (part n)) tail
  shifted_limit : Approaches (fun n => shifted (part n)) error
  expansion : ((labels t).map kernel).sum = ((labels t).length : R) * (a₀ + error)

variable {a₀ : R} {kernel : List Nat → R}

theorem translated_bounds (hp : 0 < p) (hd : 0 < d) (hM : 0 < M)
    (pos : 0 < P) (fits : Fits L d p level M P)
    (E : Expansion L d level cs P a₀ kernel) :
    2 * a₀ ≤ 3 * (a₀ + E.error) ∧ 3 * (a₀ + E.error) ≤ 4 * a₀ := by
  have pieces (n : Nat) := finite_subsum hp hd hM fits (E.part n) (E.support n)
  have quarter (n : Nat) : 4 * mass (E.part n) ≤ a₀ + E.tail := by
    have he := (pieces n).1
    have hu := E.differential n
    apply cancel_order (a := P) _ pos
    grind
  have htail := closed_bound E.unshifted_limit 4 (a₀ + E.tail) quarter
  have hm (n : Nat) : 3 * mass (E.part n) ≤ a₀ := by
    have hh := quarter n
    grind
  have upper : 3 * E.error ≤ a₀ := by
    apply closed_bound E.shifted_limit
    intro n
    have h := (pieces n).2.2
    have h' := hm n
    grind
  have lower : (-3) * E.error ≤ a₀ := by
    apply closed_bound E.shifted_limit
    intro n
    have h := (pieces n).2.1
    have h' := hm n
    grind
  grind

omit [Std.LawfulOrderLT R] in
theorem sum_mono (l : List I) {f g : I → R} (h : ∀ i ∈ l, f i ≤ g i) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Std.le_refl _
  | cons i l ih =>
    exact OrderedAdd.add_le_add (h i (by simp)) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem indicator_sum (l : List I) (inside : I → Bool) (w : R) :
    (l.map fun i => if inside i then w else 0).sum = ((l.filter inside).length : R) * w := by
  induction l with
  | nil => simp [Semiring.natCast_zero, Semiring.zero_mul]
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.filter_cons]
    cases h : inside i <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons,
      Semiring.natCast_succ] <;> grind

/-- A pointwise minorant of the box indicator gives a simultaneous
lower bound for the number of labels, counting all fibers. -/
theorem box_lower (hp : 0 < p) (hd : 0 < d) (hM : 0 < M)
    (pos : 0 < P) (fits : Fits L d p level M P)
    (E : Expansion L d level cs P a₀ kernel)
    (inside : List Nat → Bool)
    (minor : ∀ j ∈ labels cs, kernel j ≤ if inside j then 1 else 0) :
    2 * a₀ * ((labels cs).length : R) ≤
      3 * (((labels cs).filter inside).length : R) := by
  have h := sum_mono (labels cs) (f := kernel)
    (g := fun j => if inside j then 1 else 0) minor
  rw [E.expansion, indicator_sum, Semiring.mul_one] at h
  have lo := (translated_bounds hp hd hM pos fits E).1
  have cnt : (0 : R) ≤ ((labels cs).length : R) := OrderedRing.natCast_nonneg
  have he := OrderedRing.mul_le_mul_of_nonneg_right lo cnt
  grind

/-- For the upper bound use the expansion with doubled widths and
a positive lower value w on the original box. -/
theorem box_upper (hp : 0 < p) (hd : 0 < d) (hM : 0 < M)
    (pos : 0 < P) (fits : Fits L d p level M P)
    (E : Expansion L d level cs P a₀ kernel)
    (inside : List Nat → Bool) (w : R)
    (major : ∀ j ∈ labels cs, (if inside j then w else 0) ≤ kernel j) :
    3 * (((labels cs).filter inside).length : R) * w ≤
      4 * a₀ * ((labels cs).length : R) := by
  have h := sum_mono (labels cs) (f := fun j => if inside j then w else 0)
    (g := kernel) major
  rw [E.expansion, indicator_sum] at h
  have hi := (translated_bounds hp hd hM pos fits E).2
  have cnt : (0 : R) ≤ ((labels cs).length : R) := OrderedRing.natCast_nonneg
  have he := OrderedRing.mul_le_mul_of_nonneg_right hi cnt
  grind

end Boxes

/-! ## From individual norm factors to the principal relation

This finer input to Realized suffices in the split-at-p CM situation.
At each of the d primes the residue degree is two. For the zero ideal
one may set the away factor to zero and list the level at each prime.
-/

namespace Norms

open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

def localProduct (p : Nat) (l : List Nat) := (l.map fun a => p ^ (2*a)).prod

theorem local_divides (l : List Nat) (h : ∀ a ∈ l, level ≤ a) :
    p ^ (2 * l.length * level) ∣ localProduct p l := by
  induction l with
  | nil => simp [localProduct]
  | cons a l ih =>
    change p ^ (2 * (l.length + 1) * level) ∣ p ^ (2*a) * localProduct p l
    rw [show 2 * (l.length + 1) * level = 2*level + 2*l.length*level by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_comm], Nat.pow_add]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (Nat.mul_le_mul_left 2 (h a (by simp))))
      (ih fun t ht => h t (List.mem_cons_of_mem _ ht))

variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

theorem product_bound (l : List R) (h : ∀ a ∈ l, 0 ≤ a ∧ a ≤ 2) :
    0 ≤ l.prod ∧ l.prod ≤ (2 : R)^l.length := by
  induction l with
  | nil =>
    rw [List.prod_nil, List.length_nil, Semiring.pow_zero]
    exact ⟨OrderedRing.zero_le_one, Std.le_refl _⟩
  | cons a l ih =>
    obtain ⟨ha, hb⟩ := h a (by simp)
    obtain ⟨hc, he⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    rw [List.prod_cons, List.length_cons, Semiring.pow_succ, CommSemiring.mul_comm _ 2]
    exact ⟨OrderedRing.mul_nonneg ha hc,
      Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right hb hc)
        (OrderedRing.mul_le_mul_of_nonneg_left he (Std.le_trans ha hb))⟩

theorem reflect_nat {n k : Nat} (h : (n : R) ≤ (k : R)) : n ≤ k := by
  apply Nat.le_of_not_lt
  intro lt
  have e : (n : R) = (k : R) + ((n-k : Nat) : R) := by
    rw [← Semiring.natCast_add, Nat.add_sub_of_le (Nat.le_of_lt lt)]
  have pos : (0 : R) < ((n-k : Nat) : R) := Boxes.positive_cast _ (by omega)
  grind

structure Factors (R : Type) [CommRing R] [LE R]
    (d p level M : Nat) (x : Monomial) where
  away : Nat
  orders : List Nat
  finite_count : orders.length = d
  local_congruence : ∀ a ∈ orders, level ≤ a
  distances : List R
  infinite_count : distances.length = 2 * d
  triangle : ∀ a ∈ distances, 0 ≤ a ∧ a ≤ 2
  norm_identity : ((away * localProduct p orders : Nat) : R) =
    distances.prod * (denominator d M x : R)
  vanishing : away * localProduct p orders = 0 →
    ∀ r ∈ x, ∀ e ∈ r.fiber, valuation d M (trace r.fiber) e = 0

def principalOfFactors (f : Factors R d p level M m) :
    Principal d p level M m where
  diffNorm := f.away * localProduct p f.orders
  divides := by
    have h := local_divides (p := p) f.orders f.local_congruence
    rw [f.finite_count] at h
    exact Nat.dvd_mul_left_of_dvd h _
  arch := by
    have h := (product_bound f.distances f.triangle).2
    rw [f.infinite_count] at h
    apply reflect_nat (R := R)
    rw [f.norm_identity, Semiring.natCast_mul, Semiring.natCast_pow]
    have two : ((2 : Nat) : R) = 2 := by grind
    rw [two]
    exact OrderedRing.mul_le_mul_of_nonneg_right h OrderedRing.natCast_nonneg
  atZero := f.vanishing

theorem realized_of_factors
    (input : (∀ c ∈ cs, c.u * c.size ∣ M * c.coord m) →
      Nonempty (Factors R d p level M m)) : Realized d level cs m := by
  intro rel
  obtain ⟨f⟩ := input rel
  exact ⟨principalOfFactors f⟩

end Norms

/-! ## A Hecke observable

The first moment uses one row with arbitrary residue-degree pattern.
Points of the list l are distinct identifiers of the primes over v.
The fixed lines are exactly the entries with residue degree one.
-/

private theorem sum_copies (l : List I) (n : Nat) :
    (l.map (fun _ => n)).sum = l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul,
      Nat.add_comm]

theorem label_count (t : Axes A p M) :
    (labels t).length = (t.map Axis.size).prod := by
  induction t with
  | nil => rfl
  | cons c t ih =>
    rw [labels, List.length_flatMap]
    simp only [List.length_map, sum_copies, List.length_range, ih, List.map_cons, List.prod_cons]

namespace FirstMoment

variable [DecidableEq I]

def lineSet (l : List I) (f : I → Nat) := l.filter fun i => f i == 1

def indicator (i k : I) : Int := if k = i then 1 else 0

def fiber (l : List I) (f : I → Nat) (i j : I) : List Entry :=
  l.map fun k => ⟨f k, indicator i k - indicator j k⟩

def pair (q : Nat) (l : List I) (f : I → Nat) (i j : I) : Monomial :=
  [⟨q, fiber l f i j⟩]

variable {l : List I} {f : I → Nat} {q : Nat}

theorem pair_valid (hq : 0 < q) (hf : ∀ k ∈ l, 0 < f k) (deg : (l.map f).sum = d)
    (i j : I) : Valid d (pair q l f i j) := by
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  refine ⟨hq, ?_, ?_⟩
  · simpa only [degree, fiber, List.map_map, Function.comp_def] using deg
  · intro a ha
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    exact hf k hk

theorem pair_diag (q : Nat) (f : I → Nat) {i j : I} (hi : i ∈ l) (hj : j ∈ l) :
    Diagonal (pair q l f i j) ↔ i = j := by
  constructor
  · intro h
    have h' := h ⟨q, fiber l f i j⟩ (by simp [pair])
      ⟨f i, indicator i i - indicator j i⟩ (List.mem_map.mpr ⟨i, hi, rfl⟩)
      ⟨f j, indicator i j - indicator j j⟩ (List.mem_map.mpr ⟨j, hj, rfl⟩)
    by_cases e : i = j
    · exact e
    · simp [indicator, e, Ne.symm e] at h'
  · intro e r hr
    obtain rfl := List.mem_singleton.mp hr
    intro a ha b hb
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨k', _, rfl⟩ := List.mem_map.mp hb
    simp [e]

theorem weighted_indicator (nd : l.Nodup) {i : I} (h : f i = 1) :
    (l.map fun k => f k * (indicator i k).natAbs).sum =
      if i ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons k l ih =>
    obtain ⟨hk, hn⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.sum_cons, ih hn]
    by_cases hki : k = i
    · subst k
      simp [indicator, h, hk]
    · simp [indicator, hki, Ne.symm hki]

theorem pair_weight_le (l : List I) (f : I → Nat) (i j : I) :
    weight (fiber l f i j) ≤
      (l.map fun k => f k * (indicator i k).natAbs).sum +
      (l.map fun k => f k * (indicator j k).natAbs).sum := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons k l ih =>
    have hk := Nat.mul_le_mul_left (f k) (Int.natAbs_sub_le (indicator i k) (indicator j k))
    rw [Nat.mul_add] at hk
    simp only [List.map_cons, List.sum_cons]
    change f k * (indicator i k - indicator j k).natAbs + weight (fiber l f i j) ≤ _
    omega

theorem pair_short (nd : l.Nodup) {i j : I} (hi : f i = 1) (hj : f j = 1)
    (hq : 0 < q)
    (cut : 2 ^ (2*d) * (q ^ 2) ^ (2*d*M) < p ^ (2*d*level)) :
    Short d p level M (pair q l f i j) := by
  have hw := pair_weight_le l f i j
  rw [weighted_indicator nd hi, weighted_indicator nd hj] at hw
  have hu : weight (fiber l f i j) ≤ 2 := by split at hw <;> split at hw <;> omega
  have hh : height (pair q l f i j) ≤ q ^ 2 := by
    change q ^ weight (fiber l f i j) * 1 ≤ _
    rw [Nat.mul_one]
    exact Nat.pow_le_pow_right hq hu
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh _)) cut

omit [DecidableEq I] in
theorem distinct_lines (nd : l.Nodup) (f : I → Nat) : (lineSet l f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons k l ih =>
    obtain ⟨hk, hn⟩ := List.nodup_cons.mp nd
    unfold lineSet
    rw [List.filter_cons]
    split
    · exact List.nodup_cons.mpr ⟨fun he => hk (List.mem_filter.mp he).1, ih hn⟩
    · exact ih hn

theorem single_total (S : Scalars K) (nd : l.Nodup) {i : I} (hi : i ∈ l) :
    S.total l (fun j => if i = j then S.one else S.zero) = S.one := by
  induction l with
  | nil => cases hi
  | cons j l ih =>
    obtain ⟨hj, hn⟩ := List.nodup_cons.mp nd
    change S.add (if i = j then S.one else S.zero)
      (S.total l (fun k => if i = k then S.one else S.zero)) = S.one
    cases List.mem_cons.mp hi with
    | inl e =>
      subst j
      have h : S.total l (fun k => if i = k then S.one else S.zero) = S.zero := by
        apply Eq.trans _ (S.total_zero l)
        apply S.total_congr
        intro k hk
        have ne : i ≠ k := fun he => hj (he.symm ▸ hk)
        exact ite_eq_right ne
      simp only [↓reduceIte, h, S.add_zero]
    | inr hm =>
      have ne : i ≠ j := by intro he; exact hj (he ▸ hm)
      simp only [ne, ↓reduceIte, S.zero_add, ih hn hm]

/-- A diagonal phase is one because it is a circle value times its inverse.
All off-diagonal phases may be arbitrary. -/
def observable (t : Axes A p M) (q : Nat) (l : List I) (f : I → Nat)
    (phase : I → I → K) (js : List Nat) : K :=
  A.total (lineSet l f) fun i => A.total (lineSet l f) fun j =>
    A.mul (phase i j) (evaluate (pair q l f i j) t js)

theorem trace_formula (hd : 0 < d) (hM : 0 < M) (nd : l.Nodup)
    (hq : 0 < q) (hf : ∀ k ∈ l, 0 < f k) (deg : (l.map f).sum = d)
    (cut : 2 ^ (2*d) * (q ^ 2) ^ (2*d*M) < p ^ (2*d*level))
    (t : Axes A p M) (phase : I → I → K)
    (unit : ∀ i ∈ lineSet l f, phase i i = A.one)
    (real : ∀ i ∈ lineSet l f, ∀ j ∈ lineSet l f, Realized d level t (pair q l f i j)) :
    A.total (labels t) (observable t q l f phase) =
      A.total (labels t) (fun _ => A.total (lineSet l f) (fun _ => A.one)) := by
  let u := lineSet l f
  let val := fun i j js => A.mul (phase i j) (evaluate (pair q l f i j) t js)
  have entry (i : I) (hi : i ∈ u) (j : I) (hj : j ∈ u) :
      A.total (labels t) (val i j) =
      A.total (labels t) (fun _ => if i = j then A.one else A.zero) := by
    obtain ⟨mi, fi⟩ := List.mem_filter.mp hi
    obtain ⟨mj, fj⟩ := List.mem_filter.mp hj
    have short := pair_short nd (beq_iff_eq.mp fi) (beq_iff_eq.mp fj) hq cut
    apply Eq.trans (monomial_total hd hM (pair_valid hq hf deg i j) short
      (real i hi j hj) (phase i j))
    apply A.total_congr
    intro _ _
    have diag := (isDiagonal_iff _).trans (pair_diag q f mi mj)
    by_cases e : i = j
    · rw [ite_eq_left (diag.mpr e), ite_eq_left e]
      subst j
      exact unit i hi
    · have hne := mt diag.mp e
      simp [hne, e]
  unfold observable
  rw [A.total_swap (labels t) u (fun js i => A.total u (fun j => val i j js)),
      A.total_swap (labels t) u (fun _ _ => A.one)]
  apply A.total_congr
  intro i hi
  rw [A.total_swap (labels t) u (fun js j => val i j js)]
  apply Eq.trans (A.total_congr u (entry i hi))
  rw [A.total_swap u (labels t) (fun j _ => if i = j then A.one else A.zero)]
  exact A.total_congr _ fun _ _ => single_total A (distinct_lines nd f) hi

end FirstMoment

/-! ## The edge identity

Real and imaginary parts are treated as coordinates over an arbitrary
linearly ordered commutative ring. The identity itself needs no order.
The bounds are in squared chord length, so no square roots occur.
-/

namespace Edge

open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R]

structure Point (R : Type) where
  x : R
  y : R

def square (a : Point R) : R := a.x ^ 2 + a.y ^ 2

def chord (a b : Point R) : R :=
  (a.x - b.x)^2 + (a.y - b.y)^2

def pairs : List (Point R) → List R
  | [] => []
  | a :: t => (t.map (chord a)) ++ pairs t

def traceSquare (t : List (Point R)) : R :=
  (t.map Point.x).sum ^ 2 + (t.map Point.y).sum ^ 2

theorem add_sums (t u : List R) : (t ++ u).sum = t.sum + u.sum := by
  induction t with
  | nil =>
    change u.sum = 0 + u.sum
    rw [Semiring.add_comm, Semiring.add_zero]
  | cons a t ih =>
    rw [List.cons_append, List.sum_cons, ih, List.sum_cons, Semiring.add_assoc]

theorem chords_from (a : Point R) (t : List (Point R)) :
    (t.map (chord a)).sum =
    (t.length : R) * square a + (t.map square).sum -
    2 * (a.x * (t.map Point.x).sum + a.y * (t.map Point.y).sum) := by
  induction t with
  | nil => simp only [List.length_nil, List.map_nil, List.sum_nil, Semiring.natCast_zero]; grind
  | cons b t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Semiring.natCast_succ, ih]
    unfold chord square
    grind

theorem pair_identity (t : List (Point R)) :
    (pairs t).sum = (t.length : R) * (t.map square).sum - traceSquare t := by
  induction t with
  | nil =>
    simp only [pairs, traceSquare, List.map_nil, List.sum_nil, List.length_nil, Semiring.natCast_zero]
    grind
  | cons a t ih =>
    rw [pairs, add_sums, chords_from, ih]
    simp only [List.map_cons, List.sum_cons, List.length_cons, Semiring.natCast_succ, traceSquare]
    unfold square
    grind

theorem circle_identity (t : List (Point R)) (unit : ∀ a ∈ t, square a = 1) :
    (t.length : R)^2 - traceSquare t = (pairs t).sum := by
  have h : (t.map square).sum = (t.length : R) := by
    induction t with
    | nil => exact Semiring.natCast_zero.symm
    | cons a t ih =>
      rw [List.map_cons, List.sum_cons, unit a (by simp),
        ih (fun b hb => unit b (List.mem_cons_of_mem _ hb)),
        List.length_cons, Semiring.natCast_succ, Semiring.add_comm]
  rw [pair_identity, h]
  grind

theorem count_pairs (t : List (Point R)) :
    2 * (pairs t).length + t.length = t.length * t.length := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    rw [pairs, List.length_append, List.length_map, List.length_cons,
      Nat.succ_mul t.length (t.length + 1), Nat.mul_succ t.length t.length]
    omega

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

theorem distances_nonneg (t : List (Point R)) :
    ∀ u ∈ pairs t, 0 ≤ u := by
  induction t with
  | nil => intro u hu; cases hu
  | cons a t ih =>
    intro u hu
    cases List.mem_append.mp hu with
    | inl h =>
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
      have h := OrderedAdd.add_le_add (OrderedRing.sq_nonneg (a := a.x - b.x))
        (OrderedRing.sq_nonneg (a := a.y - b.y))
      rw [Semiring.add_zero] at h
      exact h
    | inr h => exact ih u h

theorem interval_sum (t : List R) (hi : R) (h : ∀ u ∈ t, 0 ≤ u ∧ u ≤ hi) :
    (∀ u ∈ t, u ≤ t.sum) ∧ 0 ≤ t.sum ∧ t.sum ≤ (t.length : R) * hi := by
  induction t with
  | nil =>
    simp only [List.sum_nil, List.length_nil, Semiring.natCast_zero, Semiring.zero_mul]
    simp [Std.le_refl]
  | cons a t ih =>
    obtain ⟨ha, hb⟩ := h a (by simp)
    obtain ⟨hc, hd, he⟩ := ih (fun b ht => h b (List.mem_cons_of_mem _ ht))
    rw [List.sum_cons, List.length_cons, Semiring.natCast_succ]
    refine ⟨?_, by grind, by grind⟩
    intro b ht
    cases List.mem_cons.mp ht with
    | inl e => rw [e]; grind
    | inr hm =>
      have hh := hc b hm
      grind

/-- The two inequalities used for localization. One separated pair gives
the lower defect. Every pair is controlled by the defect in the reverse
direction. -/
theorem quintic_window (t : List (Point R)) (size : t.length = 5)
    (unit : ∀ a ∈ t, square a = 1) (lo hi : R)
    (one : ∃ u ∈ pairs t, lo ≤ u) (every : ∀ u ∈ pairs t, u ≤ hi) :
    lo ≤ 25 - traceSquare t ∧ 25 - traceSquare t ≤ 10 * hi ∧
    ∀ u ∈ pairs t, u ≤ 25 - traceSquare t := by
  have hc := count_pairs t
  rw [size] at hc
  have count : (pairs t).length = 10 := by omega
  have eq := circle_identity t unit
  rw [size] at eq
  have defeq : 25 - traceSquare t = (pairs t).sum := by grind
  rw [defeq]
  obtain ⟨h, _, hu⟩ := interval_sum (pairs t) hi
    (fun u h => ⟨distances_nonneg t u h, every u h⟩)
  obtain ⟨u, hm, hl⟩ := one
  rw [count] at hu
  exact ⟨Std.le_trans hl (h u hm), by grind, h⟩

end Edge

end QuinticSpectrum
