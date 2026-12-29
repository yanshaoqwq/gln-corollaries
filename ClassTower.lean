import TensorMatching

/-!
# A fixed base and growing ranks

The word model below separates the group theory used in the degree argument
from the finite counting argument. Later sections concern the split primes,
the many choices of inducing character, and power traces on the product.
See ClassTower.md for the interpretations and the arithmetic inputs.
-/

namespace ClassTower

/-! ## Finite tables on a fixed alphabet -/

private def tables {α : Type} (xs : List α) : (n : Nat) → List (Fin n → α)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => xs.flatMap fun x =>
    (tables xs n).map fun f => fun i => Fin.cases x f i

private theorem tables_complete {α : Type} {xs : List α} (full : ∀ x, x ∈ xs)
    {n : Nat} (f : Fin n → α) : f ∈ tables xs n := by
  induction n with
  | zero =>
    rw [tables, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [tables, List.mem_flatMap]
    refine ⟨f 0, full _, List.mem_map.mpr ⟨fun i => f i.succ, ih _, ?_⟩⟩
    funext i
    cases i using Fin.cases <;> simp

private theorem flat_length {α β : Type} (xs : List α) (f : α → List β) (m : Nat)
    (h : ∀ a, (f a).length = m) : (xs.flatMap f).length = xs.length * m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, h, ih, List.length_cons, Nat.succ_mul,
      Nat.add_comm]

private theorem tables_length {α : Type} (xs : List α) (n : Nat) :
    (tables xs n).length = xs.length ^ n := by
  induction n with
  | zero => simp [tables]
  | succ n ih =>
    rw [tables, Nat.pow_succ, Nat.mul_comm]
    exact flat_length _ _ _ (fun _ => by rw [List.length_map, ih])

namespace Tower

abbrev Word (d : Nat) := List (Fin d)

/-- An indexed family of finite quotients, recorded only by the action of
the generators on their elements and the state representing the identity. -/
structure System (d : Nat) (U : Type) where
  index : U → Nat
  start : (u : U) → Fin (index u)
  step : (u : U) → Fin d → Fin (index u) → Fin (index u)

variable {d : Nat} {U : Type} (Q : System d U)

def readWord {n : Nat} (s : Fin n) (t : Fin d → Fin n → Fin n) (w : Word d) :=
  w.foldl (fun a i => t i a) s

def eval (u : U) : Word d → Fin (Q.index u) := readWord (Q.start u) (Q.step u)

def kernel (u : U) (w : Word d) := eval Q u w = Q.start u

def Refines (u v : U) := ∀ w, kernel Q u w → kernel Q v w

def Directed := ∀ u v, ∃ w, Refines Q w u ∧ Refines Q w v

def Unbounded := ∀ b : Nat, ∃ u, b < Q.index u

def CommutesOn {A : Type} (u : U) (f : Word d → A) :=
  ∀ x y, kernel Q u x → kernel Q u y → f (x ++ y) = f (y ++ x)

/-- The index version of FAb. The quotients in which the image of a
fixed open normal subgroup is abelian have uniformly bounded order. -/
def FAb := ∀ u, ∃ b, ∀ v, CommutesOn Q u (eval Q v) → Q.index v ≤ b

def Onto := ∀ u, ∀ i : Fin (Q.index u), ∃ x, eval Q u x = i

def Inverses := ∀ u x, ∃ y, kernel Q u (x ++ y) ∧ kernel Q u (y ++ x)

/-- Evaluation by generator transitions automatically respects appending
a suffix. In a group quotient it also respects prepending a prefix. -/
def LeftCompatible := ∀ u x y z, eval Q u y = eval Q u z →
    eval Q u (x ++ y) = eval Q u (x ++ z)

/-- Words representing a finite abelianization of an open normal subgroup.
Each word in the subgroup can be replaced by one representative in all
quotients whose restrictions to that subgroup have abelian image. -/
def FiniteAbelianizations := ∀ u, ∃ reps : List (Word d), ∀ x, kernel Q u x →
    ∃ r ∈ reps, kernel Q u r ∧
      ∀ v, CommutesOn Q u (eval Q v) → eval Q v x = eval Q v r

private theorem append_eq (u : U) {x y : Word d} (h : eval Q u x = eval Q u y)
    (z : Word d) : eval Q u (x ++ z) = eval Q u (y ++ z) := by
  unfold eval readWord at *
  rw [List.foldl_append, List.foldl_append, h]

/-- The bound is the index times the number of representatives.
The inverse word is chosen in a common refinement of two quotients. -/
theorem index_bound (dir : Directed Q) (onto : Onto Q) (inv : Inverses Q) (lc : LeftCompatible Q)
    (fin : FiniteAbelianizations Q) : FAb Q := by
  intro u
  obtain ⟨reps, hr⟩ := fin u
  let sectionWord (i : Fin (Q.index u)) := Classical.choose (onto u i)
  refine ⟨Q.index u * reps.length, fun v hv => ?_⟩
  let images (i : Fin (Q.index u)) := reps.map fun r => eval Q v (r ++ sectionWord i)
  have cover : List.finRange (Q.index v) ⊆ (List.finRange (Q.index u)).flatMap images := by
    intro j _
    obtain ⟨x, hx⟩ := onto v j
    let i := eval Q u x
    let z := sectionWord i
    have hz : eval Q u z = eval Q u x := Classical.choose_spec (onto u i)
    obtain ⟨q, hqu, hqv⟩ := dir u v
    obtain ⟨y, hy, hy'⟩ := inv q z
    have hm : kernel Q u (x ++ y) := (append_eq Q u hz y).symm.trans (hqu _ hy)
    obtain ⟨r, hmem, _, he⟩ := hr _ hm
    refine List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_map.mpr ⟨r, hmem, ?_⟩⟩
    change eval Q v (r ++ z) = j
    rw [← append_eq Q v (he v hv) z, List.append_assoc]
    rw [lc v x (y ++ z) [] (hqv _ hy'), List.append_nil, hx]
  have size := (List.nodup_finRange _).length_le_of_subset cover
  rw [List.length_finRange, flat_length _ _ reps.length
    (fun _ => List.length_map _), List.length_finRange] at size
  exact size

private def tests (d b : Nat) : List (Word d → Prop) :=
  (List.range (b + 1)).flatMap fun n =>
    (List.finRange n).flatMap fun s =>
      (tables (tables (List.finRange n) n) d).map fun t => fun w => readWord s t w = s

private theorem in_tests (b : Nat) (u : U) (h : Q.index u ≤ b) :
    kernel Q u ∈ tests d b := by
  refine List.mem_flatMap.mpr ⟨Q.index u, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨Q.start u, List.mem_finRange _, ?_⟩
  exact List.mem_map.mpr ⟨Q.step u, tables_complete
    (fun _ => tables_complete List.mem_finRange _) _, rfl⟩

private theorem refine_list (dir : Directed Q) (u₀ : U) (ps : List (Word d → Prop)) :
    ∃ u, ∀ v, kernel Q v ∈ ps → Refines Q u v := by
  induction ps with
  | nil => exact ⟨u₀, by simp⟩
  | cons p ps ih =>
    obtain ⟨u, hu⟩ := ih
    by_cases he : ∃ v, kernel Q v = p
    · obtain ⟨v, rfl⟩ := he
      obtain ⟨w, hwu, hwv⟩ := dir u v
      refine ⟨w, fun z hz x hx => ?_⟩
      rcases List.mem_cons.mp hz with h | h
      · rw [h]
        exact hwv x hx
      · exact hu z h x (hwu x hx)
    · refine ⟨u, fun z hz => hu z ?_⟩
      exact (List.mem_cons.mp hz).resolve_left (fun h => he ⟨z, h⟩)

/-- Finite generation, via finite transition tables, supplies a single
quotient refining every quotient of bounded order. -/
theorem common_refinement (dir : Directed Q) (inf : Unbounded Q) (b : Nat) :
    ∃ u, ∀ v, Q.index v ≤ b → Refines Q u v := by
  obtain ⟨u₀, _⟩ := inf 0
  obtain ⟨u, h⟩ := refine_list Q dir u₀ (tests d b)
  exact ⟨u, fun v hv => h v (in_tests Q b v hv)⟩

variable {R A : Type} (degree : R → Nat) (ρ : R → Word d → A)

/-- Jordan's conclusion pulled back along each finite-image representation.
The target A can be a disjoint union of matrix spaces. -/
def Jordan := ∀ D : Nat, ∃ J, ∀ r, degree r ≤ D →
  ∃ v, Q.index v ≤ J ∧ CommutesOn Q v (ρ r)

def Separates := ∀ x y, (∀ r, ρ r x = ρ r y) → ∀ v, eval Q v x = eval Q v y

/-- Applies to any number of levels. No bound on the sizes of the
abelianizations, uniform over all open subgroups, is assumed. -/
theorem unbounded_degrees (dir : Directed Q) (inf : Unbounded Q) (fab : FAb Q)
    (jordan : Jordan Q degree ρ) (sep : Separates Q ρ) (D : Nat) :
    ∃ r, D < degree r := by
  obtain ⟨J, hj⟩ := jordan D
  obtain ⟨u, hu⟩ := common_refinement Q dir inf J
  obtain ⟨b, hb⟩ := fab u
  obtain ⟨v, hv⟩ := inf b
  apply Classical.byContradiction
  intro h
  refine Nat.not_lt.mpr (hb v ?_) hv
  intro x y hx hy
  refine sep _ _ (fun r => ?_) v
  obtain ⟨z, hz, hc⟩ := hj r (Nat.le_of_not_gt (fun hr => h ⟨r, hr⟩))
  exact hc x y (hu z hz x hx) (hu z hz y hy)

theorem from_finite_abelianizations (dir : Directed Q) (inf : Unbounded Q)
    (onto : Onto Q) (inv : Inverses Q) (lc : LeftCompatible Q)
    (fin : FiniteAbelianizations Q) (jordan : Jordan Q degree ρ)
    (sep : Separates Q ρ) (D : Nat) : ∃ r, D < degree r :=
  unbounded_degrees Q degree ρ dir inf (index_bound Q dir onto inv lc fin) jordan sep D

end Tower

/-! ## A discriminant congruence used at every selected prime -/

namespace Discriminant

def D (x : Int) : Int := 6^6 - 7^7 * x^6
def slope (x : Int) : Int := -(6 * 7^7) * x^5
def Once (p x : Int) : Prop := p ∣ D x ∧ ¬ p * p ∣ D x

private theorem taylor (x h : Int) :
    ∃ a, D (x + h) = D x + h * slope x + h * h * a := by
  refine ⟨-(7^7) * (15*x^4 + 20*x^3*h + 15*x^2*h^2 + 6*x*h^3 + h^4), ?_⟩
  unfold D slope
  grind

theorem lift (p x : Int) (hp : p ≠ 0) (root : p ∣ D x) (simple : ¬ p ∣ slope x) :
    Once p x ∨ Once p (x + p) := by
  by_cases h : p * p ∣ D x
  · right
    obtain ⟨a, ha⟩ := taylor x p
    unfold Once
    rw [ha]
    refine ⟨Int.dvd_add (Int.dvd_add root (Int.dvd_mul_right _ _))
      (Int.dvd_trans (Int.dvd_mul_right _ _) (Int.dvd_mul_right _ _)), ?_⟩
    intro hh
    have h₁ := (Int.dvd_add_left (Int.dvd_mul_right (p * p) a)).mp hh
    exact simple (Int.dvd_of_mul_dvd_mul_left hp ((Int.dvd_add_right h).mp h₁))
  · exact Or.inl ⟨root, h⟩

theorem stable {p x y : Int} (once : Once p x) (h : p * p ∣ y - x) : Once p y := by
  obtain ⟨k, hk⟩ := h
  have hy : y = x + p * p * k := by omega
  obtain ⟨a, ha⟩ := taylor x (p * p * k)
  have h₁ : p * p ∣ p * p * k := Int.dvd_mul_right _ _
  have h₂ := Int.dvd_trans h₁ (Int.dvd_mul_right _ (slope x))
  have h₃ := Int.dvd_trans (Int.dvd_trans h₁ (Int.dvd_mul_right _ (p * p * k)))
    (Int.dvd_mul_right _ a)
  have h₄ := Int.dvd_mul_right p p
  unfold Once
  rw [hy, ha]
  exact ⟨Int.dvd_add (Int.dvd_add once.1 (Int.dvd_trans h₄ h₂)) (Int.dvd_trans h₄ h₃),
    fun h' => once.2 ((Int.dvd_add_left h₂).mp ((Int.dvd_add_left h₃).mp h'))⟩

/-- Combine ordinary congruences with simple roots of D. -/
inductive Condition where
  | residue (q a : Int)
  | root (p x : Int)

def Condition.modulus : Condition → Int
  | .residue q _ => q
  | .root p _ => p * p

def Condition.Valid : Condition → Prop
  | .residue q _ => 0 < q
  | .root p x => 0 < p ∧ p ∣ D x ∧ ¬ p ∣ slope x

def Condition.Holds : Condition → Int → Prop
  | .residue q a, m => q ∣ m - a
  | .root p _, m => Once p m

private theorem one_class (c : Condition) (h : c.Valid) :
    0 < c.modulus ∧ ∃ a, ∀ m, c.modulus ∣ m - a → c.Holds m := by
  cases c with
  | residue q a => exact ⟨h, a, fun _ hm => hm⟩
  | root p x =>
    obtain ⟨hp, hd, hs⟩ := h
    refine ⟨Int.mul_pos hp hp, ?_⟩
    rcases lift p x (by omega) hd hs with hx | hx
    · exact ⟨x, fun _ h' => stable hx h'⟩
    · exact ⟨x + p, fun _ h' => stable hx h'⟩

def Bezout (q r : Int) := ∃ x y, q * x + r * y = 1

def period (cs : List Condition) := (cs.map Condition.modulus).prod

private theorem bezout_prod (q : Int) (cs : List Condition)
    (h : ∀ c ∈ cs, Bezout q c.modulus) : Bezout q (period cs) := by
  induction cs with
  | nil => exact ⟨0, 1, by simp [period]⟩
  | cons c cs ih =>
    obtain ⟨x,y,h₁⟩ := h c (by simp)
    obtain ⟨u,v,h₂⟩ := ih (fun d hd => h d (by simp [hd]))
    refine ⟨x + c.modulus * y * u, y * v, ?_⟩
    change q * _ + (c.modulus * period cs) * _ = 1
    calc
      _ = q*x + c.modulus*y*(q*u + period cs*v) := by grind
      _ = 1 := by rw [h₂, Int.mul_one, h₁]

def Independent (cs : List Condition) :=
  cs.Pairwise fun c d => Bezout c.modulus d.modulus

/-- The full progression, with modulus the product of the given moduli. -/
theorem progression (cs : List Condition) (valid : ∀ c ∈ cs, Condition.Valid c)
    (ind : Independent cs) :
    0 < period cs ∧ ∃ z, ∀ m, period cs ∣ m - z → ∀ c ∈ cs, Condition.Holds c m := by
  induction cs with
  | nil => exact ⟨Int.one_pos, 0, by simp⟩
  | cons c cs ih =>
    obtain ⟨cop, tail⟩ := List.pairwise_cons.mp ind
    obtain ⟨hq, a, ha⟩ := one_class c (valid c (by simp))
    obtain ⟨hr, z, hz⟩ := ih (fun d hd => valid d (by simp [hd])) tail
    obtain ⟨u,v,h⟩ := bezout_prod c.modulus cs cop
    let y := a + c.modulus * (u * (z - a))
    have h₁ : c.modulus ∣ y - a := ⟨u * (z - a), by unfold y; omega⟩
    have h₂ : period cs ∣ y - z := by
      refine ⟨v * (a - z), ?_⟩
      calc
        _ = (a-z) + (c.modulus*u) * (z-a) := by unfold y; grind
        _ = period cs * (v * (a-z)) := by
          have h' : c.modulus * u = 1 - period cs * v := by omega
          rw [h']
          grind
    refine ⟨Int.mul_pos hq hr, y, fun m hm d hd => ?_⟩
    change c.modulus * period cs ∣ m - y at hm
    rcases List.mem_cons.mp hd with rfl | hd
    · apply ha
      rw [show m - a = (m - y) + (y - a) by omega]
      exact Int.dvd_add (Int.dvd_trans (Int.dvd_mul_right _ _) hm) h₁
    · apply hz m _ d hd
      rw [show m - z = (m - y) + (y - z) by omega]
      exact Int.dvd_add (Int.dvd_trans (Int.dvd_mul_left _ _) hm) h₂

theorem positive_solution (cs : List Condition) (valid : ∀ c ∈ cs, Condition.Valid c)
    (ind : Independent cs) : ∃ m, 0 < m ∧ ∀ c ∈ cs, Condition.Holds c m := by
  obtain ⟨hp, z, hz⟩ := progression cs valid ind
  have h := Int.emod_nonneg z (show period cs ≠ 0 by omega)
  refine ⟨z % period cs + period cs, by omega, hz _ ?_⟩
  exact ⟨1 - z / period cs, by rw [Int.emod_def, Int.mul_sub, Int.mul_one]; omega⟩

end Discriminant

/-! ## Numerical margins for the auxiliary field -/

namespace Bounds

/-- At most b old relations and two per marked rational prime. -/
theorem marked (b r : Nat) (hb : 64 ≤ b) (hr : r ≤ b + 2 * (4 * b)) :
    4 * r < (b - 1) ^ 2 := by
  have h := Nat.mul_le_mul_right (b - 1) (show 63 ≤ b - 1 by omega)
  rw [Nat.pow_two]
  omega

/-- Schreier, the ray condition at 2, and the conditions over S.
Here c bounds the dimension lost, and w is the remaining dimension. -/
theorem dimension (s b n c w : Nat) (hb : 6 + 4 * s ≤ b) (hn : 2 ≤ n)
    (hc : c ≤ 1 + n / 2 * (b - 2) + 2 * n + 2 * s * n)
    (hw : 4 * b * n ≤ w + c) : 3 * b * n ≤ w := by
  have h₁ := Nat.mul_le_mul (show 2 * (n / 2) ≤ n by omega)
    (show b - 2 ≤ b by omega)
  have h₂ := Nat.mul_le_mul_right n (show 6 + 4 * s ≤ b by omega)
  rw [Nat.mul_assoc, Nat.mul_comm n b] at h₁
  rw [Nat.add_mul, Nat.mul_assoc 4] at h₂
  rw [Nat.mul_assoc 2 s] at hc
  rw [Nat.mul_assoc 4] at hw
  rw [Nat.mul_assoc 3]
  omega

private theorem twice_le_pow (n : Nat) (hn : 1 ≤ n) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Nat.pow_succ]
    by_cases h : 1 ≤ n
    · have := ih h
      omega
    · have : n = 0 := by omega
      subst n
      decide

/-- Even after throwing out all fixed patterns and covering an entire
twist class for each choice, the pool suffices. -/
theorem packing (b n : Nat) (hb : 1 ≤ b) (hn : 2 ≤ n) :
    n * 2 ^ (2 * b * n) + 2 ^ ((b - 1) * n) * (n * 2 ^ (4 * b)) ≤
      2 ^ (3 * b * n) := by
  let a := 2 * b * n
  let c := (b - 1) * n
  have h : 4 * b ≤ a := by
    have h' := Nat.mul_le_mul_left (2 * b) hn
    unfold a
    omega
  have hc : n + (c + a) = 3 * b * n := by
    unfold a c
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_assoc]
    have := Nat.mul_le_mul_right n hb
    omega
  calc
    _ ≤ n * 2 ^ (c + a) + 2 ^ c * (n * 2 ^ a) :=
      Nat.add_le_add
        (Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by decide) (Nat.le_add_left a c)))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by decide) h)))
    _ = (2 * n) * 2 ^ (c + a) := by
      rw [Nat.two_mul, Nat.add_mul, Nat.pow_add]
      ac_rfl
    _ ≤ 2 ^ n * 2 ^ (c + a) :=
      Nat.mul_le_mul_right _ (twice_le_pow n (by omega))
    _ = _ := by rw [← Nat.pow_add, hc]

end Bounds

/-! ## Free orbits modulo translations and invariant differences -/

namespace Patterns

abbrev Bits (m : Nat) := Fin m → Bool
abbrev Grid (t n : Nat) := Fin t → Bits n

/-- The rows are marked rational primes. Each column set is a copy of
the regular H-set. For each nonidentity translation, consecutive columns
in its even cycles can be paired. The data below record such pairings. -/
structure Translations (n : Nat) where
  e : Fin n
  move : Fin n → Fin n → Fin n
  id_move : ∀ j, move e j = j
  rep : Fin n → Fin (n / 2) → Fin n
  slot : Fin n → Fin n → Fin (n / 2)
  paired : ∀ g, g ≠ e → ∀ j,
    rep g (slot g j) = j ∨ move g (rep g (slot g j)) = j

variable {t n : Nat} (H : Translations n)

def Free (x : Grid t n) : Prop :=
  ∀ g, (∀ i j, x i (H.move g j) = x i j) → g = H.e

def change (x : Grid t n) (g : Fin n) (c : Bits t) : Grid t n :=
  fun i j => x i (H.move g j) ^^ c i

def Separated (x y : Grid t n) : Prop := ∀ g c, change H x g c ≠ y

def Transitive := ∀ j k, ∃ g, H.move g j = k

def translate (g : Fin n) (x : Grid t n) : Grid t n :=
  fun i j => x i (H.move g j)

/-- An invariant difference is a row flip. The difference is taken
in characteristic two, after the same translation on every row. -/
theorem excludes_invariant (trans : Transitive H) {x y : Grid t n}
    (sep : Separated H x y) (g : Fin n) (z : Grid t n)
    (diff : ∀ i j, z i j = (y i j ^^ translate H g x i j))
    (invariant : ∀ a, translate H a z = z) : False := by
  apply sep g (fun i => z i H.e)
  funext i j
  obtain ⟨a, ha⟩ := trans H.e j
  have h := congrFun (congrFun (invariant a) i) H.e
  change z i (H.move a H.e) = z i H.e at h
  rw [ha] at h
  rw [change, ← h, diff, translate]
  cases y i j <;> cases x i (H.move g j) <;> rfl

/-- V models the chosen squareclasses. Their restriction to characters is
injective and both restriction and the pattern map commute with translation.
The difference character coming from a twist would be invariant. -/
theorem excludes_twist {V C : Type} (trans : Transitive H) (pattern : V → Grid t n)
    (act : Fin n → V → V) (restrict : V → C) (conj : Fin n → C → C)
    (inj : ∀ u v, restrict u = restrict v → u = v)
    (eqv : ∀ a v, restrict (act a v) = conj a (restrict v))
    (eqp : ∀ a v, pattern (act a v) = translate H a (pattern v))
    (x y : V) (sep : Separated H (pattern x) (pattern y)) (g : Fin n) (z : V)
    (diff : ∀ i j, pattern z i j = (pattern y i j ^^ pattern (act g x) i j))
    (twist : ∀ a, conj a (restrict z) = restrict z) : False := by
  refine excludes_invariant H trans sep g (pattern z) ?_ ?_
  · intro i j
    rw [diff, eqp]
  · intro a
    have he : act a z = z := inj _ _ ((eqv a z).trans (twist a))
    rw [← eqp, he]

private def bits (m : Nat) := tables [false, true] m

private theorem mem_bits {m : Nat} (x : Bits m) : x ∈ bits m :=
  tables_complete (fun b => by cases b <;> simp) x

private theorem length_bits (m : Nat) : (bits m).length = 2 ^ m := by
  rw [bits, tables_length]
  rfl

private def expand (g : Fin n) (z : Grid t (n / 2)) : Grid t n :=
  fun i j => z i (H.slot g j)

private def forbidden (t : Nat) : List (Grid t n) :=
  (List.finRange n).flatMap fun g => (tables (bits (n / 2)) t).map (expand H g)

private theorem free_of_avoiding {x : Grid t n} (hx : x ∉ forbidden H t) :
    Free H x := by
  intro g hg
  apply Classical.byContradiction
  intro h
  apply hx
  refine List.mem_flatMap.mpr ⟨g, List.mem_finRange _, List.mem_map.mpr ?_⟩
  refine ⟨fun i k => x i (H.rep g k), tables_complete mem_bits _, ?_⟩
  funext i j
  change x i (H.rep g (H.slot g j)) = x i j
  rcases H.paired g h j with he | he
  · rw [he]
  · exact (hg i _).symm.trans (congrArg (x i) he)

private theorem length_forbidden (b : Nat) (heven : 2 ∣ n) :
    (forbidden H (4 * b)).length = n * 2 ^ (2 * b * n) := by
  unfold forbidden
  rw [flat_length _ _ (2 ^ (2 * b * n)), List.length_finRange]
  intro g
  rw [List.length_map, tables_length, length_bits, ← Nat.pow_mul]
  have h : n / 2 * (4 * b) = 2 * b * n := by
    calc
      _ = n / 2 * 2 * (2 * b) := by rw [Nat.mul_assoc, ← Nat.mul_assoc 2 2]
      _ = _ := by rw [Nat.div_mul_cancel heven, Nat.mul_comm n]
  rw [h]

private def neighbors (x : Grid t n) :=
  (List.finRange n).flatMap fun g => (bits t).map (change H x g)

private theorem length_neighbors (x : Grid t n) :
    (neighbors H x).length = n * 2 ^ t := by
  unfold neighbors
  rw [flat_length _ _ (2 ^ t), List.length_finRange]
  intro g
  rw [List.length_map, length_bits]

private theorem greedy (pool : List (Grid t n)) (nd : pool.Nodup)
    (m : Nat) (blocked : List (Grid t n))
    (room : blocked.length + m * (n * 2 ^ t) ≤ pool.length) :
    ∃ out : List (Grid t n), out.length = m ∧
      (∀ x ∈ out, x ∈ pool ∧ x ∉ blocked) ∧ out.Pairwise (Separated H) := by
  induction m generalizing blocked with
  | zero => exact ⟨[], by simp⟩
  | succ m ih =>
    rw [Nat.succ_mul] at room
    have pos := Nat.mul_pos (Nat.zero_lt_of_lt H.e.isLt) (Nat.pow_pos (n := t) (by decide : 0 < 2))
    have hex : ∃ x ∈ pool, x ∉ blocked := by
      apply Classical.byContradiction
      intro h
      have sub : pool ⊆ blocked := by
        intro x hx
        exact Classical.byContradiction (fun hn => h ⟨x, hx, hn⟩)
      have := nd.length_le_of_subset sub
      omega
    obtain ⟨x, hx, hxb⟩ := hex
    obtain ⟨ys, hlen, hok, hp⟩ := ih (blocked ++ neighbors H x)
      (by rw [List.length_append, length_neighbors]; omega)
    refine ⟨x :: ys, by simp [hlen], ?_, List.pairwise_cons.mpr ⟨?_, hp⟩⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨hx, hxb⟩
      · exact ⟨(hok y hy).1, fun h => (hok y hy).2 (List.mem_append.mpr (.inl h))⟩
    · intro y hy g c he
      apply (hok y hy).2
      exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨g, List.mem_finRange _,
        List.mem_map.mpr ⟨c, mem_bits _, he⟩⟩))

/-- The sole size input on the pool is a lower bound. It need not be
translation invariant or closed under changing entire rows. -/
theorem many (b : Nat) (hb : 1 ≤ b) (hn : 2 ≤ n) (heven : 2 ∣ n)
    (pool : List (Grid (4 * b) n)) (nd : pool.Nodup)
    (large : 2 ^ (3 * b * n) ≤ pool.length) :
    ∃ out : List (Grid (4 * b) n), out.length = 2 ^ ((b - 1) * n) ∧ out.Nodup ∧
      (∀ x ∈ out, x ∈ pool ∧ Free H x) ∧ out.Pairwise (Separated H) := by
  obtain ⟨out, hl, ho, hs⟩ := greedy H pool nd (2 ^ ((b - 1) * n)) (forbidden H _)
    (by rw [length_forbidden H b heven]; exact Nat.le_trans (Bounds.packing b n hb hn) large)
  refine ⟨out, hl, List.nodup_iff_pairwise_ne.mpr (hs.imp ?_),
    fun x hx => ⟨(ho x hx).1, free_of_avoiding H (ho x hx).2⟩, hs⟩
  intro x y h he
  subst y
  exact h H.e (fun _ => false) (by funext i j; simp [change, H.id_move])

end Patterns

/-! ## Tensoring with arbitrary spectra of 2-power order -/

namespace Powers

open SubsetPairs

/-- Work over the 2^(e+1)-th roots, including the case e = 0.
The first 2^e powers of a primitive root give the power basis. -/
def modulus (e : Nat) := 2 ^ (e + 1)

def entry (e k j x : Nat) : Int :=
  let r := x * k % modulus e
  if r = j then 1 else if r = j + 2 ^ e then -1 else 0

/-- For 0 ≤ j < 2^e this is coefficient j of the kth power trace
of the eigenvalues with exponents xs. No integrality of that trace
as a rational integer is required. -/
def coeff (e : Nat) (xs : List Nat) (k j : Nat) : Int :=
  (xs.map (entry e k j)).sum

def tensor (e : Nat) (xs p : List Nat) (b : Bool) (k j : Nat) : Int :=
  value p b k * coeff e xs k j

theorem clear (e : Nat) (xs : List Nat) (j : Nat) :
    coeff e xs (modulus e) j = if j = 0 then (xs.length : Int) else 0 := by
  have h : 0 < 2 ^ e := Nat.pow_pos (by decide)
  induction xs with
  | nil => simp [coeff]
  | cons x xs ih =>
    change entry e (modulus e) j x + coeff e xs (modulus e) j = _
    rw [ih, List.length_cons, entry, Nat.mul_mod_left]
    split <;> split <;> omega

theorem prime_to_three (a : Nat) : 2 ^ a % 3 ≠ 0 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    omega

theorem matching {p : List Nat} (hp : p ∈ alternating) (h : primeToThree p = true)
    (k : Nat) : value p false k = value p true k := by
  rw [factor_trace p hp, factor_trace p hp true]
  simp [score, h]

theorem cube {p : List Nat} (hp : p ∈ alternating) (e : Nat) (xs : List Nat)
    (k j : Nat) : tensor e xs p false (3 * k) j = tensor e xs p true (3 * k) j := by
  unfold tensor
  rw [factor_trace p hp, factor_trace p hp true]
  simp [base, Nat.mul_mod_right, Int.one_pow]

private theorem mismatch_values {p : List Nat} (hp : p ∈ alternating)
    (h : primeToThree p = false) (k : Nat) (hk : k % 3 ≠ 0) :
    (value p false k = 2 ∧ value p true k = -1) ∨
    (value p false k = -1 ∧ value p true k = 2) := by
  have hs : (score p false = 1 ∧ score p true = 0) ∨
      (score p false = 0 ∧ score p true = 1) := by
    have check : (alternating.filter fun q => !primeToThree q).all (fun q =>
        (score q false == 1 && score q true == 0) ||
        (score q false == 0 && score q true == 1)) = true := by
      decide +kernel
    simpa using List.all_eq_true.mp check p (List.mem_filter.mpr ⟨hp, by simp [h]⟩)
  rw [factor_trace p hp, factor_trace p hp true]
  rcases hs with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp [h₁, h₂, common, base, h, hk]

/-- Different tower spectra of the same size are also allowed in this
obstruction. At the indicated power all nonconstant coefficients vanish. -/
theorem mismatch_probe {p : List Nat} (hp : p ∈ alternating)
    (h : primeToThree p = false) (e : Nat) (xs ys : List Nat) (hl : xs.length = ys.length) :
    let l := tensor e xs p false (modulus e) 0
    let r := tensor e ys p true (modulus e) 0
    let m := (xs.length : Int)
    (l = 2 * m ∧ r = -m) ∨ (l = -m ∧ r = 2 * m) := by
  have hv := mismatch_values hp h (modulus e) (prime_to_three _)
  rcases hv with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp [tensor, clear, h₁, h₂, hl]

theorem abs_detector {p : List Nat} (hp : p ∈ alternating)
    (e : Nat) (xs ys : List Nat) (hl : xs.length = ys.length) (pos : 0 < xs.length) :
    (tensor e xs p false (modulus e) 0).natAbs =
      (tensor e ys p true (modulus e) 0).natAbs ↔ primeToThree p = true := by
  constructor
  · intro he
    apply Classical.byContradiction
    intro h
    have h' := mismatch_probe hp (Bool.eq_false_iff.mpr h) e xs ys hl
    dsimp only at h'
    rcases h' with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> omega
  · intro h
    simp only [tensor, clear, matching hp h, hl]

/-- A common extra factor can be arbitrary, including repeated eigenvalues
and vanishing original trace. -/
theorem all_powers {p : List Nat} (hp : p ∈ alternating) (e : Nat)
    (xs : List Nat) (pos : 0 < xs.length) :
    (∀ k, 0 < k → ∀ j, j < 2 ^ e → tensor e xs p false k j = tensor e xs p true k j)
      ↔ primeToThree p = true := by
  constructor
  · intro he
    exact (abs_detector hp e xs xs rfl pos).mp (congrArg Int.natAbs
      (he (modulus e) (Nat.pow_pos (by decide)) 0 (Nat.pow_pos (by decide))))
  · intro h k _ j _
    rw [tensor, tensor, matching hp h k]

theorem trace_mod_three {p : List Nat} (hp : p ∈ alternating) (e : Nat)
    (xs : List Nat) (k j : Nat) :
    3 ∣ tensor e xs p false k j - tensor e xs p true k j := by
  by_cases h : primeToThree p = true
  · simp [tensor, matching hp h]
  by_cases hk : k % 3 = 0
  · obtain ⟨a, rfl⟩ := Nat.dvd_iff_mod_eq_zero.mpr hk
    rw [cube hp, Int.sub_self]
    exact ⟨0, rfl⟩
  rcases mismatch_values hp (Bool.eq_false_iff.mpr h) k hk with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
    rw [tensor, tensor, h₁, h₂] <;> omega

theorem sharp_at_probe {p : List Nat} (hp : p ∈ alternating) (h : primeToThree p = false)
    (e : Nat) (xs : List Nat) (a : Nat) (hl : xs.length = 2 ^ a) :
    ¬ (9 ∣ tensor e xs p false (modulus e) 0 - tensor e xs p true (modulus e) 0) := by
  have hv := mismatch_probe hp h e xs xs rfl
  dsimp only at hv
  have hn : xs.length % 3 ≠ 0 := hl ▸ prime_to_three a
  rcases hv with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> omega

/-- Simultaneous comparisons are within each pair. The spectra may
vary freely from one pair to the next. -/
def allMatch (e : Nat) (family : List (List Nat)) (p : List Nat) : Bool :=
  family.all fun xs =>
    (tensor e xs p false (modulus e) 0).natAbs ==
      (tensor e xs p true (modulus e) 0).natAbs

theorem simultaneous_mass (e : Nat) (family : List (List Nat)) (hne : family ≠ [])
    (pos : ∀ xs ∈ family, 0 < xs.length) :
    9 * mass (alternating.filter (allMatch e family)) = 7 * mass alternating := by
  have hf : alternating.filter (allMatch e family) = alternating.filter samePowers := by
    apply List.filter_congr
    intro p hp
    rw [(even_criterion p hp).1]
    apply Bool.eq_iff_iff.mpr
    rw [allMatch, List.all_eq_true]
    constructor
    · intro h
      obtain ⟨xs, hx⟩ := List.exists_mem_of_ne_nil family hne
      exact (abs_detector hp e xs xs rfl (pos xs hx)).mp (beq_iff_eq.mp (h xs hx))
    · intro h xs hx
      exact beq_iff_eq.mpr ((abs_detector hp e xs xs rfl (pos xs hx)).mpr h)
  rw [hf]
  exact even_density

end Powers

/-! ## A polynomial congruence before specializing the root of unity -/

namespace Euler

/-- Coefficients indexed by the powers of T and U, extended by zero for
a polynomial. The congruence works for arbitrary coefficient arrays. -/
abbrev Coeffs := Int → Int → Int

/-- Multiply by 1 + c U^x T + U^(2x) T^2. -/
def adjoin (c : Int) (x : Nat) (f : Coeffs) : Coeffs :=
  fun i j => f i j + c * f (i - 1) (j - x) + f (i - 2) (j - 2 * (x : Int))

def extend (c : Int) (f : Coeffs) : List Nat → Coeffs
  | [] => f
  | x :: xs => adjoin c x (extend c f xs)

/-- Attach the two exceptional eigenvalue pairs to any common part,
once for each eigenvalue U^x in the auxiliary spectrum. -/
theorem mod_three (f : Coeffs) (xs : List Nat) (i j : Int) :
    3 ∣ extend (-2) f xs i j - extend 1 f xs i j := by
  induction xs generalizing i j with
  | nil => simp [extend]
  | cons x xs ih =>
    have h₀ := ih i j
    have h₁ := ih (i - 1) (j - x)
    have h₂ := ih (i - 2) (j - 2 * (x : Int))
    rw [extend, extend, adjoin, adjoin]
    omega

end Euler

/-! ## Ordinary traces of a whole collection of signed permutation factors -/

namespace Support

open SubsetPairs

variable {n : Nat} (H : Patterns.Translations n)

def Regular := ∀ g j, H.move g j = j → g = H.e

def signedTrace (g : Fin n) (signs : Fin n → Bool) : Int :=
  ((List.finRange n).map fun j =>
    if H.move g j = j then (if signs j then (-1 : Int) else 1) else 0).sum

theorem vanishes (reg : Regular H) (g : Fin n) (hg : g ≠ H.e) (signs : Fin n → Bool) :
    signedTrace H g signs = 0 := by
  have aux (js : List (Fin n)) :
      (js.map fun j =>
        if H.move g j = j then (if signs j then (-1 : Int) else 1) else 0).sum = 0 := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      have hne : H.move g j ≠ j := fun h => hg (reg g j h)
      rw [List.map_cons, List.sum_cons, ite_eq_right hne, ih, Int.add_zero]
  exact aux _

/-- One row per element of the joint 2-group. The first component is its
projection to the regular quotient. One sign vector per selected pair. -/
abbrev Row (n : Nat) := Fin n × List (Fin n → Bool)

def disagrees (r : Row n) (p : List Nat) : Bool :=
  let values := r.2.flatMap fun signs =>
    [trace p 2 * signedTrace H r.1 signs, trace p 3 * signedTrace H r.1 signs]
  values.any fun x => values.any fun y => x != y

private theorem same_zero {r : Row n} {p : List Nat}
    (h : ∀ s, trace p 2 * signedTrace H r.1 s = 0 ∧
      trace p 3 * signedTrace H r.1 s = 0) : disagrees H r p = false := by
  let vs := r.2.flatMap fun signs =>
    [trace p 2 * signedTrace H r.1 signs, trace p 3 * signedTrace H r.1 signs]
  have hv : ∀ x ∈ vs, x = 0 := by
    intro x hx
    obtain ⟨s, _, hs⟩ := List.mem_flatMap.mp hx
    simpa [(h s).1, (h s).2] using hs
  apply List.any_eq_false.mpr
  intro x hx he
  obtain ⟨y, hy, hne⟩ := List.any_eq_true.mp he
  simp [hv x hx, hv y hy] at hne

private theorem mass_mono (ps : List (List Nat)) (f g : List Nat → Bool)
    (h : ∀ p, f p = true → g p = true) :
    mass (ps.filter f) ≤ mass (ps.filter g) := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    unfold mass at *
    cases hf : f p with
    | true =>
      simp only [List.filter_cons, hf, h p hf, ite_true, List.map_cons, List.sum_cons]
      exact Nat.add_le_add_left ih _
    | false =>
      cases hg : g p <;> simp [hf, hg] <;> omega

def failures (rs : List (Row n)) : Nat :=
  (rs.map fun r => mass (alternating.filter (disagrees H r))).sum

def overIdentity (rs : List (Row n)) := rs.filter fun r => r.1 == H.e

theorem support_bound (reg : Regular H) (rs : List (Row n)) :
    failures H rs ≤ 1170 * (overIdentity H rs).length := by
  induction rs with
  | nil => simp [failures, overIdentity]
  | cons r rs ih =>
    change mass (alternating.filter (disagrees H r)) + failures H rs ≤ _
    by_cases he : r.1 = H.e
    · let active := fun p => trace p 2 != 0 || trace p 3 != 0
      have count : mass (alternating.filter active) = 1170 := by decide +kernel
      have bound : mass (alternating.filter (disagrees H r)) ≤ 1170 := by
        rw [← count]
        apply mass_mono
        intro p hp
        by_cases h : trace p 2 = 0 ∧ trace p 3 = 0
        · have hf : disagrees H r p = false := same_zero H (fun s => by simp [h.1, h.2])
          simp [hf] at hp
        · simp only [active, Bool.or_eq_true, bne_iff_ne]
          by_cases h₂ : trace p 2 = 0
          · exact Or.inr (fun h₃ => h ⟨h₂, h₃⟩)
          · exact Or.inl h₂
      have len : (overIdentity H (r :: rs)).length = (overIdentity H rs).length + 1 := by
        simp [overIdentity, he]
      rw [len]
      omega
    · have empty : alternating.filter (disagrees H r) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro p _
        have hf : disagrees H r p = false := same_zero H
          (fun s => by simp [vanishes H reg _ he])
        simp [hf]
      have len : overIdentity H (r :: rs) = overIdentity H rs := by
        simp [overIdentity, he]
      rw [len, empty]
      exact Nat.zero_add _ ▸ ih

/-- Every element in a quotient of order n has the same number of lifts.
The conclusion bounds the fraction of failures by 13 / (28 n). -/
theorem trace_bound (reg : Regular H) (rs : List (Row n))
    (balanced : n * (overIdentity H rs).length = rs.length) :
    28 * n * failures H rs ≤ 13 * (mass alternating * rs.length) := by
  have h := Nat.mul_le_mul_left (28 * n) (support_bound H reg rs)
  apply Nat.le_trans h
  rw [even_count.1, ← balanced]
  have eq : 28 * 1170 = 13 * 2520 := by decide
  rw [Nat.mul_assoc 28, Nat.mul_left_comm n 1170, ← Nat.mul_assoc 28, eq, Nat.mul_assoc 13]
  exact Nat.le_refl _

end Support

end ClassTower
