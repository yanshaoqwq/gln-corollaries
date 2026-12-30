import Init

/-!
# The cyclic cubic exclusion in degree three

The finite example of §7.1 of the Walji referee report. The group has two
three-dimensional monomial actions. Both are induced from the stabilizer
of a coordinate line. Neither allows a transitive cyclic action on three
lines, even after pullback along a surjection. All counts are of elements.
The collected statement is cyclic_only_counterexample. See Scope.md for
the scalar assumptions and the separate question about prime densities.
-/

set_option autoImplicit false

namespace WaljiDensity

/-! ## Three indices and the full permutation action -/

/-- Residues 0, 1, 2. Also used to index the three coordinates. -/
inductive I where
  | z | u | v
  deriving DecidableEq

open I

instance (P : I → Prop) [DecidablePred P] : Decidable (∀ i, P i) :=
  decidable_of_iff (P z ∧ P u ∧ P v)
    ⟨fun h i => by cases i
                   · exact h.1
                   · exact h.2.1
                   · exact h.2.2,
     fun h => ⟨h z, h u, h v⟩⟩

def plus : I → I → I
  | z, i => i
  | u, z => u
  | u, u => v
  | u, v => z
  | v, z => v
  | v, u => z
  | v, v => u

def opp : I → I
  | z => z
  | u => v
  | v => u

private theorem plus_assoc : ∀ i j k, plus (plus i j) k = plus i (plus j k) := by
  decide

/-- The affine permutations i ↦ r ± i. The minus sign gives a transposition. -/
structure Perm where
  r : I
  flip : Bool
  deriving DecidableEq

instance (P : Perm → Prop) [DecidablePred P] : Decidable (∀ p, P p) :=
  decidable_of_iff (∀ r f, P ⟨r, f⟩) ⟨fun h p => h p.r p.flip, fun h r f => h ⟨r, f⟩⟩

def rot (i : I) : Perm := ⟨i, false⟩
def swap (i : I) : Perm := ⟨i, true⟩

def move (p : Perm) (i : I) : I := plus p.r (if p.flip then opp i else i)
def comp (p q : Perm) : Perm := ⟨move p q.r, p.flip ^^ q.flip⟩
def rev (p : Perm) : Perm := ⟨if p.flip then p.r else opp p.r, p.flip⟩
def back (p : Perm) : I → I := move (rev p)

theorem move_comp : ∀ p q i, move (comp p q) i = move p (move q i) := by decide
theorem move_back : ∀ p i, move p (back p i) = i := by decide
theorem back_move : ∀ p i, back p (move p i) = i := by decide
theorem move_rot : ∀ i, move (rot i) z = i := by decide

private theorem back_comp : ∀ p q i, back (comp p q) i = back q (back p i) := by decide

private theorem perm_ext (p q : Perm) (h : ∀ i, move p i = move q i) : p = q :=
  (by decide : ∀ a b, move a z = move b z → move a u = move b u → a = b)
    p q (h z) (h u)

/-- Every permutation occurs. The images of 0 and 1 determine the third. -/
theorem all_permutations (f : I → I) (inj : ∀ i j, f i = f j → i = j) :
    ∃ p, ∀ i, move p i = f i := by
  have aux : ∀ a b c : I, a ≠ b → a ≠ c → b ≠ c →
      let p : Perm := ⟨a, decide (plus a u ≠ b)⟩
      move p z = a ∧ move p u = b ∧ move p v = c := by decide
  have h := aux (f z) (f u) (f v) (fun e => I.noConfusion (inj z u e))
    (fun e => I.noConfusion (inj z v e)) (fun e => I.noConfusion (inj u v e))
  refine ⟨⟨f z, decide (plus (f z) u ≠ f u)⟩, ?_⟩
  intro i
  cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

/-! ## The determinant-one diagonal subgroup and the semidirect product -/

structure D where
  x : I
  y : I
  deriving DecidableEq

instance (P : D → Prop) [DecidablePred P] : Decidable (∀ d, P d) :=
  decidable_of_iff (∀ x y, P ⟨x, y⟩) ⟨fun h d => h d.x d.y, fun h x y => h ⟨x, y⟩⟩

def weight (d : D) : I → I
  | z => d.x
  | u => d.y
  | v => opp (plus d.x d.y)

theorem diagonal_condition : ∀ x y t,
    plus (plus x y) t = z ↔ t = weight ⟨x, y⟩ v := by decide

def diagonal (f : I → I) : D := ⟨f z, f u⟩

def combine (d : D) (p : Perm) (e : D) : D :=
  diagonal fun i => plus (weight d i) (weight e (back p i))

def undo (d : D) (p : Perm) : D :=
  diagonal fun i => opp (weight d (move p i))

set_option maxHeartbeats 800000 in
theorem weight_combine : ∀ d p e i,
    weight (combine d p e) i = plus (weight d i) (weight e (back p i)) := by
  decide +kernel

structure J where
  d : D
  p : Perm
  bit : Bool
  deriving DecidableEq

instance (P : J → Prop) [DecidablePred P] : Decidable (∀ g, P g) :=
  decidable_of_iff (∀ d p b, P ⟨d, p, b⟩)
    ⟨fun h g => h g.d g.p g.bit, fun h d p b => h ⟨d, p, b⟩⟩

def unit : J := ⟨⟨z, z⟩, rot z, false⟩
def mul (g h : J) : J := ⟨combine g.d g.p h.d, comp g.p h.p, g.bit ^^ h.bit⟩
def inv (g : J) : J := ⟨undo g.d g.p, rev g.p, g.bit⟩

private theorem group_ext (g h : J) (hd : ∀ i, weight g.d i = weight h.d i)
    (hp : ∀ i, move g.p i = move h.p i) (hb : g.bit = h.bit) : g = h :=
  congr (congr (congrArg J.mk (congr (congrArg D.mk (hd z)) (hd u)))
    (perm_ext g.p h.p hp)) hb

theorem mul_assoc (g h k : J) : mul (mul g h) k = mul g (mul h k) := by
  apply group_ext
  · intro i
    change weight (combine (combine g.d g.p h.d) (comp g.p h.p) k.d) i =
      weight (combine g.d g.p (combine h.d h.p k.d)) i
    rw [weight_combine, weight_combine, weight_combine, weight_combine, back_comp, plus_assoc]
  · intro i
    change move (comp (comp g.p h.p) k.p) i = move (comp g.p (comp h.p k.p)) i
    rw [move_comp, move_comp, move_comp, move_comp]
  · exact (by decide : ∀ a b c : Bool, (a ^^ b ^^ c) = (a ^^ (b ^^ c))) g.bit h.bit k.bit

theorem unit_mul : ∀ g, mul unit g = g := by decide +kernel
theorem mul_unit : ∀ g, mul g unit = g := by decide +kernel
theorem inv_mul : ∀ g, mul (inv g) g = unit := by decide +kernel
theorem mul_inv : ∀ g, mul g (inv g) = unit := by decide +kernel

/-! ## An exhaustive list without multiplicities -/

def indices : List I := [z, u, v]
def bits : List Bool := [false, true]
def diagonals : List D := indices.flatMap fun i => indices.map (D.mk i)
def perms : List Perm := indices.flatMap fun i => bits.map (Perm.mk i)
def elements : List J :=
  diagonals.flatMap fun d => perms.flatMap fun p => bits.map (J.mk d p)

theorem order : elements.length = 108 := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem enumeration : ∀ g, elements.countP (fun h => decide (g = h)) = 1 := by
  decide +kernel

/-! ## Generators of order at most two -/

/-- The two coordinate differences times their respective transpositions. -/
def first (x : I) : J := ⟨⟨x, z⟩, swap v, false⟩
def second (y : I) : J := ⟨⟨z, y⟩, swap z, false⟩
def reflect (r : I) (b : Bool) : J := ⟨⟨z, z⟩, swap r, b⟩
def last (f : Bool) : J := if f then unit else reflect z false

private theorem first_sq : ∀ x, mul (first x) (first x) = unit := by decide
private theorem second_sq : ∀ y, mul (second y) (second y) = unit := by decide
private theorem reflect_sq : ∀ r b, mul (reflect r b) (reflect r b) = unit := by decide
private theorem last_sq : ∀ f, mul (last f) (last f) = unit := by decide

theorem decomposition : ∀ g : J,
    mul (mul (mul (first g.d.x) (first z)) (mul (second g.d.y) (second z)))
        (mul (reflect g.p.r g.bit) (last g.p.flip)) = g := by
  decide +kernel

/-- A property containing every element whose square is the identity and
closed under multiplication holds on the entire group. -/
theorem generated (P : J → Prop) (sq : ∀ g, mul g g = unit → P g)
    (closed : ∀ g h, P g → P h → P (mul g h)) (g : J) : P g := by
  rw [← decomposition g]
  exact closed _ _
    (closed _ _ (closed _ _ (sq _ (first_sq _)) (sq _ (first_sq _)))
                (closed _ _ (sq _ (second_sq _)) (sq _ (second_sq _))))
    (closed _ _ (sq _ (reflect_sq _ _)) (sq _ (last_sq _)))

theorem no_cubic_quotient (q : J → I)
    (hom : ∀ g h, q (mul g h) = plus (q g) (q h)) (g : J) : q g = z := by
  have one : q unit = z := by
    have e := hom unit unit
    rw [unit_mul] at e
    exact (by decide : ∀ i, i = plus i i → i = z) _ e
  apply generated (fun x => q x = z) _ _ g
  · intro x hx
    have e := hom x x
    rw [hx, one] at e
    exact (by decide : ∀ i, z = plus i i → i = z) _ e
  · intro x y hx hy
    change q (mul x y) = z
    rw [hom, hx, hy]
    rfl

/-! ## The nonnormal subgroup and the left cosets -/

def rep (i : I) : J := ⟨⟨z, z⟩, rot i, false⟩
def fixes (g : J) : Prop := move g.p z = z
instance (g : J) : Decidable (fixes g) := inferInstanceAs (Decidable (move g.p z = z))

theorem fixes_unit : fixes unit := rfl

theorem fixes_mul {g h : J} (hg : fixes g) (hh : fixes h) : fixes (mul g h) := by
  change move (comp g.p h.p) z = z
  rw [move_comp, show move h.p z = z from hh]
  exact hg

theorem fixes_inv {g : J} (hg : fixes g) : fixes (inv g) := by
  change back g.p z = z
  exact (congrArg (back g.p) hg).symm.trans (back_move g.p z)

theorem stabilizer_order : (elements.filter fun g => decide (fixes g)).length = 36 := by
  decide +kernel

theorem not_normal :
    ¬ (∀ g h, fixes h → fixes (mul (mul g h) (inv g))) := by
  intro normal
  exact (by decide : ¬ fixes (mul (mul (rep u) (reflect z false)) (inv (rep u))))
    (normal (rep u) (reflect z false) rfl)

theorem left_coset (g : J) (i : I) :
    fixes (mul (inv (rep i)) g) ↔ move g.p z = i := by
  change move (comp (rev (rot i)) g.p) z = z ↔ _
  rw [move_comp]
  exact (by decide : ∀ i j, back (rot i) j = z ↔ j = i) i (move g.p z)

theorem coset_representatives (g : J) :
    ∃ i, fixes (mul (inv (rep i)) g) ∧ ∀ j, fixes (mul (inv (rep j)) g) → j = i :=
  ⟨move g.p z, (left_coset _ _).mpr rfl, fun j hj => ((left_coset g j).mp hj).symm⟩

def transporter (g : J) (i j : I) : J := mul (inv (rep i)) (mul g (rep j))

theorem transporter_fixes (g : J) (i j : I) :
    fixes (transporter g i j) ↔ back g.p i = j := by
  apply (left_coset (mul g (rep j)) i).trans
  change move (comp g.p (rot j)) z = i ↔ _
  rw [move_comp, move_rot]
  exact (by decide : ∀ p i j, move p j = i ↔ back p i = j) g.p i j

theorem transporter_weight (g : J) (i j : I) :
    weight (transporter g i j).d z = weight g.d i := by
  change weight (combine (inv (rep i)).d (rev (rot i)) (combine g.d g.p (rep j).d)) z = _
  rw [weight_combine, weight_combine]
  have h : ∀ i, back (rev (rot i)) z = i := by decide
  rw [h]
  have zero : ∀ j k, weight (rep j).d k = z := by decide
  rw [zero, (by decide : ∀ i, weight (inv (rep i)).d z = z) i]
  exact (by decide : ∀ t, plus z (plus t z) = t) _

theorem transporter_bit (g : J) (i j : I) :
    (transporter g i j).bit = g.bit :=
  (by decide : ∀ b : Bool, (false ^^ (b ^^ false)) = b) g.bit

/-! ## Scalars

We use only the field laws of Init and a root of 1 + X + X².
The two nonvanishing conditions exclude characteristics two and three.
-/

open Lean.Grind

structure Cubic (K : Type) [Field K] where
  w : K
  relation : 1 + w + w*w = 0
  two : (1 : K) + 1 ≠ 0
  three : (1 : K) + 1 + 1 ≠ 0

variable {K : Type} [Field K]

private theorem nz_mul {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a*b ≠ 0 := by
  intro h
  have e := congrArg (fun t => a⁻¹ * t) h
  change a⁻¹ * (a*b) = a⁻¹ * 0 at e
  rw [← Semiring.mul_assoc, Field.inv_mul_cancel ha, Semiring.one_mul, Semiring.mul_zero] at e
  exact hb e

private theorem zero_add (a : K) : 0 + a = a := by
  rw [Semiring.add_comm, Semiring.add_zero]

private theorem unique_neg {a b c : K} (h : a+b = 0) (k : a+c = 0) : b = c := by
  calc
    b = (a+c) + b := by rw [k, zero_add]
    _ = (a+b) + c := by rw [Semiring.add_assoc, Semiring.add_comm c, ← Semiring.add_assoc]
    _ = c := by rw [h, zero_add]

private theorem neg_one_mul (a : K) : -1 * a = -a := by
  apply unique_neg (a := a)
  · calc
      _ = (1 + -1) * a := by rw [Semiring.right_distrib, Semiring.one_mul]
      _ = 0 := by rw [Semiring.add_comm, Ring.neg_add_cancel, Semiring.zero_mul]
  · rw [Semiring.add_comm, Ring.neg_add_cancel]

private theorem neg_neg (a : K) : - -a = a :=
  unique_neg (a := -a) (by rw [Semiring.add_comm, Ring.neg_add_cancel]) (Ring.neg_add_cancel a)

private theorem sign_separates (C : Cubic K) (a : K) (ha : a ≠ 0) : a ≠ -a := by
  intro e
  apply nz_mul C.two ha
  rw [Semiring.right_distrib, Semiring.one_mul]
  exact (congrArg (fun t => t + a) e).trans (Ring.neg_add_cancel a)

variable (C : Cubic K)

def root : I → K
  | z => 1
  | u => C.w
  | v => C.w * C.w

private theorem cube : C.w * C.w * C.w = 1 := by
  have h := congrArg (fun a => a * C.w) C.relation
  change (1 + C.w + C.w*C.w) * C.w = 0 * C.w at h
  rw [Semiring.right_distrib, Semiring.right_distrib, Semiring.one_mul, Semiring.zero_mul] at h
  apply unique_neg h
  rw [Semiring.add_comm, ← Semiring.add_assoc]
  exact C.relation

theorem root_plus (i j : I) : root C (plus i j) = root C i * root C j := by
  cases i
  all_goals cases j
  · exact (Semiring.one_mul _).symm
  · exact (Semiring.one_mul _).symm
  · exact (Semiring.one_mul _).symm
  · exact (Semiring.mul_one _).symm
  · rfl
  · exact (cube C).symm.trans (Semiring.mul_assoc _ _ _)
  · exact (Semiring.mul_one _).symm
  · exact (cube C).symm
  · change C.w = C.w*C.w * (C.w*C.w)
    rw [← Semiring.mul_assoc, cube, Semiring.one_mul]

theorem root_ne_zero (i : I) : root C i ≠ 0 := by
  intro e
  have h := (root_plus C i (opp i)).symm
  rw [e, Semiring.zero_mul, (by decide : ∀ j, plus j (opp j) = z) i] at h
  exact Field.zero_ne_one h

private theorem root_ne_one (i : I) (hi : i ≠ z) : root C i ≠ 1 := by
  intro e
  have h : C.w = 1 := by
    cases i
    · exact False.elim (hi rfl)
    · exact e
    · have h := root_plus C v v
      rw [e, Semiring.mul_one] at h
      exact h
  have r := C.relation
  rw [h, Semiring.mul_one] at r
  exact C.three r

theorem root_injective (i j : I) (e : root C i = root C j) : i = j := by
  have h : root C (plus i (opp j)) = 1 := by
    rw [root_plus, e, ← root_plus, (by decide : ∀ a, plus a (opp a) = z) j]
    rfl
  exact (by decide : ∀ a b, ¬ (plus a (opp b) ≠ z) → a = b)
    i j (fun hn => root_ne_one C _ hn h)

def sign (K : Type) [Field K] (b : Bool) : K := if b then -1 else 1

private theorem sign_xor (a b : Bool) : sign K (a ^^ b) = sign K a * sign K b := by
  cases a
  all_goals cases b
  · exact (Semiring.one_mul _).symm
  · exact (Semiring.one_mul _).symm
  · exact (Semiring.mul_one _).symm
  · change (1 : K) = -1 * -1
    rw [neg_one_mul, neg_neg]

private theorem sign_nz (b : Bool) : sign K b ≠ 0 := by
  intro e
  have h := sign_xor (K := K) b b
  rw [e, Semiring.zero_mul, (by decide : ∀ a : Bool, (a ^^ a) = false) b] at h
  exact Field.zero_ne_one h.symm

/-- false selects V and true selects W. Each row has just this one multiplier. -/
def coeff (t : Bool) (g : J) (i : I) : K :=
  sign K (t && g.bit) * root C (weight g.d i)

theorem coeff_nonzero (t : Bool) (g : J) (i : I) : coeff C t g i ≠ 0 :=
  nz_mul (sign_nz _) (root_ne_zero C _)

theorem coeff_mul (t : Bool) (g h : J) (i : I) :
    coeff C t (mul g h) i = coeff C t g i * coeff C t h (back g.p i) := by
  unfold coeff mul
  change sign K (t && (g.bit ^^ h.bit)) * root C (weight (combine g.d g.p h.d) i) = _
  have b : ∀ a x y : Bool, (a && (x ^^ y)) = ((a && x) ^^ (a && y)) := by decide
  rw [b, sign_xor, weight_combine, root_plus]
  rw [Semiring.mul_assoc, ← Semiring.mul_assoc (sign K (t && h.bit)),
      CommRing.mul_comm (sign K (t && h.bit)) (root C (weight g.d i)),
      Semiring.mul_assoc, Semiring.mul_assoc]

/-! ## Two linear representations on triples -/

structure Vec (A : Type) where
  a : A
  b : A
  c : A

def get (x : Vec K) : I → K
  | z => x.a
  | u => x.b
  | v => x.c

def tab (f : I → K) : Vec K := ⟨f z, f u, f v⟩

omit [Field K] in
private theorem get_tab (f : I → K) (i : I) : get (tab f) i = f i := by
  cases i
  all_goals rfl

omit [Field K] in
private theorem vec_ext {x y : Vec K} (h : ∀ i, get x i = get y i) : x = y :=
  congr (congr (congrArg Vec.mk (h z)) (h u)) (h v)

def zero (K : Type) [Field K] : Vec K := ⟨0, 0, 0⟩
def add (x y : Vec K) : Vec K := tab fun i => get x i + get y i
def scale (a : K) (x : Vec K) : Vec K := tab fun i => a * get x i
def basis (K : Type) [Field K] (j : I) : Vec K := tab fun i => if i = j then 1 else 0

private theorem get_zero (i : I) : get (zero K) i = 0 := by
  cases i
  all_goals rfl

private theorem get_add (x y : Vec K) (i : I) :
    get (add x y) i = get x i + get y i := get_tab _ _

private theorem get_scale (a : K) (x : Vec K) (i : I) :
    get (scale a x) i = a * get x i := get_tab _ _

private theorem get_basis (i j : I) :
    get (basis K j) i = if i = j then 1 else 0 := get_tab _ _

theorem basis_expansion (x : Vec K) :
    x = add (add (scale x.a (basis K z)) (scale x.b (basis K u)))
      (scale x.c (basis K v)) := by
  apply vec_ext
  intro i
  rw [get_add, get_add, get_scale, get_scale, get_scale, get_basis, get_basis, get_basis]
  cases i
  · change x.a = x.a * 1 + x.b * 0 + x.c * 0
    rw [Semiring.mul_one, Semiring.mul_zero, Semiring.mul_zero, Semiring.add_zero, Semiring.add_zero]
  · change x.b = x.a * 0 + x.b * 1 + x.c * 0
    rw [Semiring.mul_zero, Semiring.mul_one, Semiring.mul_zero, zero_add, Semiring.add_zero]
  · change x.c = x.a * 0 + x.b * 0 + x.c * 1
    rw [Semiring.mul_zero, Semiring.mul_zero, Semiring.mul_one, zero_add, zero_add]

def act (t : Bool) (g : J) (x : Vec K) : Vec K :=
  tab fun i => coeff C t g i * get x (back g.p i)

theorem get_act (t : Bool) (g : J) (x : Vec K) (i : I) :
    get (act C t g x) i = coeff C t g i * get x (back g.p i) := get_tab _ _

theorem act_unit (t : Bool) (x : Vec K) : act C t unit x = x := by
  apply vec_ext
  intro i
  rw [get_act]
  have h : coeff C t unit i = 1 := by
    unfold coeff
    rw [(by decide : ∀ b : Bool, (b && unit.bit) = false) t,
        (by decide : ∀ j, weight unit.d j = z) i]
    exact Semiring.one_mul 1
  rw [h, Semiring.one_mul, (by decide : ∀ j, back unit.p j = j) i]

theorem act_mul (t : Bool) (g h : J) (x : Vec K) :
    act C t (mul g h) x = act C t g (act C t h x) := by
  apply vec_ext
  intro i
  rw [get_act, get_act, get_act, coeff_mul, Semiring.mul_assoc, show
    back (mul g h).p i = back h.p (back g.p i) from back_comp _ _ _]

theorem act_add (t : Bool) (g : J) (x y : Vec K) :
    act C t g (add x y) = add (act C t g x) (act C t g y) := by
  apply vec_ext
  intro i
  rw [get_act, get_add, get_add, get_act, get_act, Semiring.left_distrib]

theorem act_scale (t : Bool) (g : J) (a : K) (x : Vec K) :
    act C t g (scale a x) = scale a (act C t g x) := by
  apply vec_ext
  intro i
  rw [get_act, get_scale, get_scale, get_act, ← Semiring.mul_assoc,
      CommRing.mul_comm _ a, Semiring.mul_assoc]

/-- The matrix entry is defined by applying the action to the j-th basis vector. -/
def entry (t : Bool) (g : J) (i j : I) : K := get (act C t g (basis K j)) i

theorem entry_eq (t : Bool) (g : J) (i j : I) :
    entry C t g i j = if back g.p i = j then coeff C t g i else 0 := by
  unfold entry
  rw [get_act, get_basis]
  split
  · exact Semiring.mul_one _
  · exact Semiring.mul_zero _

theorem act_basis (t : Bool) (g : J) (j : I) :
    act C t g (basis K j) =
      scale (coeff C t g (move g.p j)) (basis K (move g.p j)) := by
  apply vec_ext
  intro i
  change entry C t g i j = _
  rw [entry_eq, get_scale, get_basis]
  have h : back g.p i = j ↔ i = move g.p j :=
    (by decide : ∀ p a b, back p a = b ↔ a = move p b) _ _ _
  by_cases e : i = move g.p j
  · rw [ite_eq_left (h.mpr e), ite_eq_left e, Semiring.mul_one, e]
  · rw [ite_eq_right (fun a => e (h.mp a)), ite_eq_right e, Semiring.mul_zero]

theorem send_basis (t : Bool) (i j : I) :
    act C t (rep (plus j (opp i))) (basis K i) = basis K j := by
  rw [act_basis, (by decide : ∀ a b, move (rep (plus b (opp a))).p a = b) i j]
  have h : ∀ k, coeff C t (rep k) j = 1 := by
    intro k
    unfold coeff
    rw [(by decide : ∀ a b, (a && (rep b).bit) = false) t k,
        (by decide : ∀ a b, weight (rep a).d b = z) k j]
    exact Semiring.one_mul 1
  rw [h]
  apply vec_ext
  intro k
  rw [get_scale, Semiring.one_mul]

/-! ## Induction with the character extended by zero -/

def lineChar (t : Bool) (g : J) : K := if fixes g then coeff C t g z else 0

theorem lineChar_unit (t : Bool) : lineChar C t unit = 1 := by
  unfold lineChar coeff
  rw [ite_eq_left fixes_unit, (by decide : ∀ b : Bool, (b && unit.bit) = false) t]
  exact Semiring.one_mul 1

theorem lineChar_mul (t : Bool) {g h : J} (hg : fixes g) (hh : fixes h) :
    lineChar C t (mul g h) = lineChar C t g * lineChar C t h := by
  unfold lineChar
  rw [ite_eq_left (fixes_mul hg hh), ite_eq_left hg, ite_eq_left hh, coeff_mul,
      show back g.p z = z from fixes_inv hg]

theorem lineChar_nonzero (t : Bool) {g : J} (hg : fixes g) :
    lineChar C t g ≠ 0 := by
  unfold lineChar
  rw [ite_eq_left hg]
  exact coeff_nonzero C t _ _

theorem induced_entry (t : Bool) (g : J) (i j : I) :
    entry C t g i j = lineChar C t (mul (inv (rep i)) (mul g (rep j))) := by
  change entry C t g i j = lineChar C t (transporter g i j)
  rw [entry_eq]
  unfold lineChar coeff
  rw [transporter_bit, transporter_weight]
  by_cases h : back g.p i = j
  · rw [ite_eq_left h, ite_eq_left ((transporter_fixes g i j).mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun e => h ((transporter_fixes g i j).mp e))]

/-! ## Irreducibility by projection onto a coordinate -/

structure Invariant (t : Bool) (S : Vec K → Prop) : Prop where
  zero_mem : S (zero K)
  add_mem : ∀ x y, S x → S y → S (add x y)
  scale_mem : ∀ a x, S x → S (scale a x)
  act_mem : ∀ g x, S x → S (act C t g x)

/-- The two diagonal elements with weights (0,1,2) and (0,2,1). -/
def diag (r : I) : J := ⟨⟨z, r⟩, rot z, false⟩

private theorem diag_apply (t : Bool) (r : I) (x : Vec K) (i : I) :
    get (act C t (diag r) x) i = root C (weight (diag r).d i) * get x i := by
  rw [get_act, (by decide : ∀ a b, back (diag a).p b = b) r i]
  unfold coeff
  rw [(by decide : ∀ a b, (a && (diag b).bit) = false) t r]
  exact congrArg (fun k => k * get x i) (Semiring.one_mul _)

theorem coordinate_sum (t : Bool) (x : Vec K) :
    add (add x (act C t (diag u) x)) (act C t (diag v) x) =
      scale ((1 + 1 + 1) * x.a) (basis K z) := by
  apply vec_ext
  intro i
  rw [get_add, get_add, diag_apply, diag_apply, get_scale, get_basis]
  have h (a b r : K) : r + a*r + b*r = (1 + a + b) * r := by
    rw [Semiring.right_distrib, Semiring.right_distrib, Semiring.one_mul]
  rw [h]
  cases i
  · exact (Semiring.mul_one _).symm
  · change (1 + C.w + C.w*C.w) * x.b = _ * 0
    rw [C.relation, Semiring.zero_mul, Semiring.mul_zero]
  · change (1 + C.w*C.w + C.w) * x.c = _ * 0
    rw [Semiring.add_assoc, Semiring.add_comm (C.w*C.w), ← Semiring.add_assoc,
      C.relation, Semiring.zero_mul, Semiring.mul_zero]

private theorem recover_basis (t : Bool) {S : Vec K → Prop} (H : Invariant C t S)
    (x : Vec K) (hx : S x) (hn : x.a ≠ 0) : S (basis K z) := by
  have p := H.add_mem _ _ (H.add_mem _ _ hx (H.act_mem (diag u) _ hx)) (H.act_mem (diag v) _ hx)
  rw [coordinate_sum] at p
  have h := H.scale_mem ((1 + 1 + 1) * x.a)⁻¹ _ p
  have e : scale ((1 + 1 + 1) * x.a)⁻¹ (scale ((1 + 1 + 1) * x.a) (basis K z)) =
      basis K z := by
    apply vec_ext
    intro i
    rw [get_scale, get_scale, ← Semiring.mul_assoc,
        Field.inv_mul_cancel (nz_mul C.three hn), Semiring.one_mul]
  rw [e] at h
  exact h

/-- A stable subspace containing a vector with a nonzero coordinate contains
every vector. This version needs no decision procedure for scalar equality. -/
theorem span_orbit (t : Bool) {S : Vec K → Prop} (H : Invariant C t S)
    (x : Vec K) (hx : S x) (i : I) (hn : get x i ≠ 0) (y : Vec K) : S y := by
  have e : get (act C t (rep (opp i)) x) z ≠ 0 := by
    rw [get_act, (by decide : ∀ a, back (rep (opp a)).p z = a) i]
    exact nz_mul (coeff_nonzero C t _ _) hn
  have h := recover_basis C t H _ (H.act_mem (rep (opp i)) _ hx) e
  have b (j : I) : S (basis K j) := by
    rw [← send_basis C t z j]
    exact H.act_mem _ _ h
  rw [basis_expansion y]
  exact H.add_mem _ _ (H.add_mem _ _ (H.scale_mem _ _ (b z)) (H.scale_mem _ _ (b u)))
    (H.scale_mem _ _ (b v))

/-- Irreducibility in the nonzero invariant subspace formulation. -/
theorem irreducible [DecidableEq K] (t : Bool) {S : Vec K → Prop} (H : Invariant C t S)
    (nonzero : ∃ x, S x ∧ x ≠ zero K) (y : Vec K) : S y := by
  obtain ⟨x, hx, hn⟩ := nonzero
  by_cases a : x.a = 0
  · by_cases b : x.b = 0
    · by_cases c : x.c = 0
      · exact False.elim (hn (congr (congr (congrArg Vec.mk a) b) c))
      · exact span_orbit C t H x hx v c y
    · exact span_orbit C t H x hx u b y
  · exact span_orbit C t H x hx z a y

/-! ## The twist and inequivalence -/

def centralSign : J := ⟨⟨z, z⟩, rot z, true⟩

theorem twist_character (g h : J) :
    sign K (mul g h).bit = sign K g.bit * sign K h.bit :=
  sign_xor _ _

theorem twist (g : J) (x : Vec K) :
    act C true g x = scale (sign K g.bit) (act C false g x) := by
  apply vec_ext
  intro i
  rw [get_act, get_scale, get_act]
  change (sign K g.bit * root C (weight g.d i)) * _ =
    sign K g.bit * ((1 * root C (weight g.d i)) * _)
  rw [Semiring.one_mul, Semiring.mul_assoc]

private theorem center_V (x : Vec K) : act C false centralSign x = x := by
  apply vec_ext
  intro i
  rw [get_act, (by decide : ∀ a, back centralSign.p a = a) i]
  unfold coeff
  rw [(by decide : ∀ a, weight centralSign.d a = z) i]
  change 1 * (1 : K) * get x i = _
  rw [Semiring.one_mul, Semiring.one_mul]

/-- Even a set map intertwining V with W has image contained in zero. -/
theorem intertwiner_zero (F : Vec K → Vec K)
    (inter : ∀ g x, F (act C false g x) = act C true g (F x))
    (x : Vec K) : F x = zero K := by
  have e := inter centralSign x
  rw [center_V, twist, center_V] at e
  apply vec_ext
  intro i
  have h := congrArg (fun y => get y i) e
  change get (F x) i = get (scale (-1) (F x)) i at h
  rw [get_scale, neg_one_mul] at h
  rw [get_zero]
  have q : ((1 : K) + 1) * get (F x) i = 0 := by
    rw [Semiring.right_distrib, Semiring.one_mul]
    exact (congrArg (fun a => a + get (F x) i) h).trans (Ring.neg_add_cancel _)
  calc
    _ = ((1 : K) + 1)⁻¹ * (((1 : K) + 1) * get (F x) i) := by
      rw [← Semiring.mul_assoc, Field.inv_mul_cancel C.two, Semiring.one_mul]
    _ = 0 := by rw [q, Semiring.mul_zero]

theorem inequivalent :
    ¬ ∃ F : Vec K → Vec K, (∀ y, ∃ x, F x = y) ∧
      ∀ g x, F (act C false g x) = act C true g (F x) := by
  rintro ⟨F, onto, inter⟩
  obtain ⟨x, hx⟩ := onto (basis K z)
  have e := (intertwiner_zero C F inter x).symm.trans hx
  exact Field.zero_ne_one (congrArg (fun y => get y z) e)

/-! ## Systems of lines

We express a block as a predicate on vectors, so equality of blocks
can be tested by mutual inclusion. No action on a new choice of blocks
is assumed to use the coordinate permutation.
-/

def line (x : Vec K) (y : Vec K) : Prop := ∃ a, y = scale a x

def separated (L : I → Vec K → Prop) : Prop :=
  ∀ i j, (∀ x, L i x ↔ L j x) → i = j

private theorem scale_one (x : Vec K) : scale 1 x = x := by
  apply vec_ext
  intro i
  rw [get_scale, Semiring.one_mul]

private theorem scale_mul (a b : K) (x : Vec K) :
    scale (a*b) x = scale a (scale b x) := by
  apply vec_ext
  intro i
  rw [get_scale, get_scale, get_scale, Semiring.mul_assoc]

private theorem act_cancel (t : Bool) (g : J) {x y : Vec K}
    (h : act C t g x = act C t g y) : x = y := by
  have e := congrArg (act C t (inv g)) h
  change act C t (inv g) (act C t g x) = act C t (inv g) (act C t g y) at e
  rw [← act_mul, ← act_mul, inv_mul, act_unit, act_unit] at e
  exact e

theorem maps_line (t : Bool) (g : J) (v w : Vec K) (a : K) (ha : a ≠ 0)
    (hv : act C t g v = scale a w) (x : Vec K) :
    line v x ↔ line w (act C t g x) := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b*a, by rw [act_scale, hv, scale_mul]⟩
  · rintro ⟨b, hb⟩
    refine ⟨b * a⁻¹, act_cancel C t g ?_⟩
    rw [hb, act_scale, hv, ← scale_mul, Semiring.mul_assoc, Field.inv_mul_cancel ha,
        Semiring.mul_one]

theorem coordinate_separated : separated (fun j => line (basis K j)) := by
  intro i j h
  have e := (h (basis K i)).mp ⟨1, (scale_one _).symm⟩
  obtain ⟨a, ha⟩ := e
  by_cases hij : i = j
  · exact hij
  · have r := congrArg (fun x => get x i) ha
    change get (basis K i) i = get (scale a (basis K j)) i at r
    rw [get_basis, ite_eq_left rfl, get_scale, get_basis, ite_eq_right hij, Semiring.mul_zero] at r
    exact False.elim (Field.zero_ne_one r.symm)

theorem coordinate_action (t : Bool) (g : J) (j : I) (x : Vec K) :
    line (basis K j) x ↔ line (basis K (move g.p j)) (act C t g x) :=
  maps_line C t g _ _ _ (coeff_nonzero C t g _) (act_basis C t g j) x

theorem transitive (i j : I) : ∃ g : J, move g.p i = j :=
  ⟨rep (plus j (opp i)), (by decide : ∀ a b, move (rep (plus b (opp a))).p a = b) i j⟩

/-- Three lines in direct sum. Existence and uniqueness of their scalar
coordinates are phrased in the given order of the three generators. -/
def combination (e : I → Vec K) (x : Vec K) : Vec K :=
  add (add (scale x.a (e z)) (scale x.b (e u))) (scale x.c (e v))

def DirectBasis (e : I → Vec K) : Prop :=
  ∀ y, ∃ x, combination e x = y ∧ ∀ x', combination e x' = y → x' = x

theorem coordinate_basis : DirectBasis (basis K) := by
  intro y
  exact ⟨y, (basis_expansion y).symm, fun x hx => (basis_expansion x).trans hx⟩

def Imprimitive (t : Bool) : Prop :=
  ∃ (e : I → Vec K) (p : J → Perm), DirectBasis e ∧ separated (fun i => line (e i)) ∧
    (∀ g h, p (mul g h) = comp (p g) (p h)) ∧
    (∀ i j, ∃ g, move (p g) i = j) ∧
    (∀ g i x, line (e i) x ↔ line (e (move (p g) i)) (act C t g x))

theorem imprimitive (t : Bool) : Imprimitive C t :=
  ⟨basis K, J.p, coordinate_basis, coordinate_separated, fun _ _ => rfl,
    transitive, coordinate_action C t⟩

/-- Even on a covering set Γ, suppose each action permutes three distinct
blocks by a translation of I. Each translation is trivial. No group law
on Γ or constancy of the proposed shifts on fibers needs to be assumed. -/
theorem cyclic_shifts_trivial {Γ : Type} (t : Bool) (π : Γ → J)
    (onto : ∀ g, ∃ a, π a = g) (L : I → Vec K → Prop) (sep : separated L)
    (q : Γ → I) (moves : ∀ a i x, L i x ↔ L (plus (q a) i) (act C t (π a) x))
    (a : Γ) : q a = z := by
  let P (g : J) := ∀ i x, L i x ↔ L i (act C t g x)
  have sq (g : J) (hg : mul g g = unit) : P g := by
    obtain ⟨b, rfl⟩ := onto g
    have e : z = plus (q b) (plus (q b) z) := by
      apply sep
      intro x
      have h := (moves b z x).trans (moves b (plus (q b) z) (act C t (π b) x))
      rw [← act_mul, hg, act_unit] at h
      exact h
    have hb := (by decide : ∀ j, z = plus j (plus j z) → j = z) _ e
    intro i x
    have h := moves b i x
    rw [hb] at h
    exact h
  have closed (g h : J) (f : P g) (k : P h) : P (mul g h) := by
    intro i x
    rw [act_mul]
    exact (k i x).trans (f i _)
  have fixed := generated P sq closed (π a)
  have e : z = plus (q a) z :=
    sep _ _ (fun x => (moves a z x).trans (fixed _ x).symm)
  exact (by decide : ∀ j, z = plus j z → j = z) _ e

/-- A cyclic coset basis would supply just such a triple of lines, with
a nontrivial translation and nonzero multipliers. This excludes all choices
of distinct lines and all surjective pullbacks, for both representations. -/
theorem no_cyclic_lines {Γ : Type} (t : Bool) (π : Γ → J) (onto : ∀ g, ∃ a, π a = g) :
    ¬ ∃ (e : I → Vec K) (q : Γ → I), separated (fun i => line (e i)) ∧
      (∃ a, q a ≠ z) ∧
      ∀ a i, ∃ b : K, b ≠ 0 ∧ act C t (π a) (e i) = scale b (e (plus (q a) i)) := by
  rintro ⟨e, q, sep, ⟨a, ha⟩, acts⟩
  apply ha
  refine cyclic_shifts_trivial C t π onto _ sep q ?_ a
  intro b i x
  obtain ⟨k, hk, he⟩ := acts b i
  exact maps_line C t _ _ _ k hk he x

/-! ## The trace from the three diagonal entries -/

def trace (t : Bool) (g : J) : K :=
  entry C t g z z + entry C t g u u + entry C t g v v

private def fixedTerm (d : D) (p : Perm) (i : I) : K :=
  if back p i = i then root C (weight d i) else 0

private theorem fixed_entry (t : Bool) (g : J) (i : I) :
    entry C t g i i = sign K (t && g.bit) * fixedTerm C g.d g.p i := by
  rw [entry_eq]
  unfold fixedTerm coeff
  split
  · rfl
  · exact (Semiring.mul_zero _).symm

private theorem diag_total (x y : I) :
    root C x + root C y + root C (opp (plus x y)) =
    if x = y then (1 + 1 + 1) * root C x else 0 := by
  have eq (a : K) : a + a + a = (1 + 1 + 1) * a := by
    rw [Semiring.right_distrib, Semiring.right_distrib, Semiring.one_mul]
  have h : root C z + root C u + root C v = 0 := C.relation
  have flip (a b c : K) (e : a+b+c = 0) : b+a+c = 0 := by
    rw [Semiring.add_comm b a]
    exact e
  have turn (a b c : K) (e : a+b+c = 0) : b+c+a = 0 := by
    rw [Semiring.add_comm _ a, ← Semiring.add_assoc]
    exact e
  have k := turn _ _ _ h
  have l := turn _ _ _ k
  cases x
  all_goals cases y
  · exact eq _
  · exact h
  · exact flip _ _ _ l
  · exact flip _ _ _ h
  · exact eq _
  · exact k
  · exact l
  · exact flip _ _ _ k
  · exact eq _

/-- Identity permutations contribute three equal roots or zero.
A reflection fixes the index opposite to its offset. -/
def value (d : D) (p : Perm) : K :=
  if p.flip then root C (weight d (opp p.r))
  else if p.r = z then
    if d.x = d.y then (1 + 1 + 1) * root C d.x else 0
  else 0

private theorem fixed_total (d : D) (p : Perm) :
    fixedTerm C d p z + fixedTerm C d p u + fixedTerm C d p v = value C d p := by
  rcases p with ⟨r, f⟩
  cases r
  all_goals cases f
  · exact diag_total C d.x d.y
  · change root C (weight d z) + 0 + 0 = root C (weight d z)
    rw [Semiring.add_zero, Semiring.add_zero]
  · change (0 : K) + 0 + 0 = 0
    rw [zero_add, zero_add]
  · change 0 + 0 + root C (weight d v) = root C (weight d v)
    rw [zero_add, zero_add]
  · change (0 : K) + 0 + 0 = 0
    rw [zero_add, zero_add]
  · change 0 + root C (weight d u) + 0 = root C (weight d u)
    rw [zero_add, Semiring.add_zero]

theorem trace_formula (t : Bool) (g : J) :
    trace C t g = sign K (t && g.bit) * value C g.d g.p := by
  unfold trace
  rw [fixed_entry, fixed_entry, fixed_entry, ← Semiring.left_distrib,
    ← Semiring.left_distrib, fixed_total]

def support (d : D) (p : Perm) : Bool :=
  if p.flip then true else if p.r = z then decide (d.x = d.y) else false

private theorem value_support (d : D) (p : Perm) :
    value C d p ≠ 0 ↔ support d p = true := by
  unfold value support
  split
  · exact ⟨fun _ => rfl, fun _ => root_ne_zero C _⟩
  · split
    · split
      next h =>
        exact ⟨fun _ => _root_.decide_eq_true h, fun _ => nz_mul C.three (root_ne_zero C _)⟩
      next h =>
        exact ⟨fun e => False.elim (e rfl), fun a => False.elim (h (_root_.of_decide_eq_true a))⟩
    · exact ⟨fun e => False.elim (e rfl), fun a => Bool.noConfusion a⟩

theorem trace_nonzero (t : Bool) (g : J) :
    trace C t g ≠ 0 ↔ support g.d g.p = true := by
  rw [trace_formula]
  apply Iff.trans _ (value_support C g.d g.p)
  exact ⟨fun h e => h (by rw [e, Semiring.mul_zero]), nz_mul (sign_nz _)⟩

def mismatch (g : J) : Bool := g.bit && support g.d g.p

theorem mismatch_iff (g : J) :
    trace C false g ≠ trace C true g ↔ mismatch g = true := by
  rw [trace_formula, trace_formula]
  unfold mismatch
  cases e : g.bit
  · exact ⟨fun h => False.elim (h rfl), fun h => Bool.noConfusion h⟩
  · change 1 * value C g.d g.p ≠ -1 * value C g.d g.p ↔ support g.d g.p = true
    rw [Semiring.one_mul, neg_one_mul]
    apply Iff.trans _ (value_support C _ _)
    constructor
    · intro h eq
      apply h
      rw [eq, ← neg_one_mul, Semiring.mul_zero]
    · exact sign_separates C _

/-! ## Exact element counts -/

/-- The sizes in the half with negative sign, grouped by permutation type.
The second component of each pair counts the elements of nonzero trace. -/
def row (kind : Perm → Bool) : Nat × Nat :=
  let xs := elements.filter fun g => g.bit && kind g.p
  (xs.length, (xs.filter fun g => support g.d g.p).length)

def identityType (p : Perm) : Bool := decide (p = rot z)
def reflectionType (p : Perm) : Bool := p.flip
def cycleType (p : Perm) : Bool := !p.flip && decide (p.r ≠ z)

theorem table :
    row identityType = (9, 3) ∧ row reflectionType = (27, 27) ∧
    row cycleType = (18, 0) := by decide +kernel

theorem exact_count : (elements.filter mismatch).length = 30 := by decide +kernel

private theorem filter_eq {p q : J → Bool} (h : ∀ g, p g = q g) (xs : List J) :
    xs.filter p = xs.filter q := by
  induction xs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.filter, List.filter, h, ih]

private theorem test_eq {P : Prop} [Decidable P] {b : Bool}
    (h : P ↔ b = true) : decide P = b := by
  cases b
  · exact _root_.decide_eq_false (fun e => Bool.noConfusion (h.mp e))
  · exact _root_.decide_eq_true (h.mpr rfl)

section Counting

variable [DecidableEq K]

def disagreements : List J :=
  elements.filter (fun g => decide (trace C false g ≠ trace C true g))

theorem disagreement_list : disagreements C = elements.filter mismatch :=
  filter_eq (fun g => test_eq (mismatch_iff C g)) elements

theorem character_count : (disagreements C).length = 30 := by
  rw [disagreement_list, exact_count]

theorem nonzero_count (t : Bool) :
    (elements.filter fun g => decide (trace C t g ≠ 0)).length = 60 := by
  rw [filter_eq (q := fun g => support g.d g.p) (fun g => test_eq (trace_nonzero C t g))]
  decide +kernel

/-- Cross multiplication records the fraction 5/18 and its strict comparison
with 2/7 for the actual traces. The denominator counts the entire group. -/
theorem density :
    elements.length = 108 ∧ (disagreements C).length = 30 ∧
    18 * (disagreements C).length = 5 * elements.length ∧
    7 * (disagreements C).length < 2 * elements.length := by
  rw [character_count, order]
  decide

end Counting

/-! ## Conjugacy invariance and preservation of the standard form -/

private theorem reindex (p : Perm) (f : I → K) :
    f (back p z) + f (back p u) + f (back p v) = f z + f u + f v := by
  have turn (a b c : K) : b+c+a = a+b+c := by
    rw [Semiring.add_comm _ a, ← Semiring.add_assoc]
  have flip (a b c : K) : b+a+c = a+b+c := by rw [Semiring.add_comm b a]
  have h := turn (f z) (f u) (f v)
  have k := (turn (f u) (f v) (f z)).trans h
  rcases p with ⟨r, b⟩
  cases r
  all_goals cases b
  · rfl
  · exact (flip _ _ _).trans k
  · exact k
  · exact flip (f z) (f u) (f v)
  · exact h
  · exact (flip _ _ _).trans h

private theorem swap_entry (t : Bool) (g h : J) (i : I) :
    entry C t (mul g h) i i =
      entry C t (mul h g) (back g.p i) (back g.p i) := by
  rw [entry_eq, entry_eq, coeff_mul, coeff_mul]
  change (if back (comp g.p h.p) i = i then _ else _) =
    (if back (comp h.p g.p) (back g.p i) = back g.p i then _ else _)
  rw [back_comp, back_comp]
  by_cases e : back h.p (back g.p i) = i
  · rw [e, ite_eq_left rfl, ite_eq_left rfl, CommRing.mul_comm]
  · have ne : back g.p (back h.p (back g.p i)) ≠ back g.p i := by
      intro q
      have a := congrArg (move g.p) q
      rw [move_back, move_back] at a
      exact e a
    rw [ite_eq_right e, ite_eq_right ne]

theorem trace_comm (t : Bool) (g h : J) :
    trace C t (mul g h) = trace C t (mul h g) := by
  unfold trace
  rw [swap_entry C t g h z, swap_entry C t g h u, swap_entry C t g h v]
  exact reindex g.p (fun i => entry C t (mul h g) i i)

theorem trace_conjugate (t : Bool) (g h : J) :
    trace C t (mul (mul g h) (inv g)) = trace C t h := by
  rw [trace_comm, ← mul_assoc, inv_mul, unit_mul]

/-- Only these values and multiplicativity of conjugation are needed.
There is no topology on K in this development. -/
structure Conjugation where
  bar : K → K
  one : bar 1 = 1
  minus : bar (-1) = -1
  mul : ∀ a b, bar (a*b) = bar a * bar b
  primitive : bar C.w = C.w * C.w

def form (B : Conjugation C) (x y : Vec K) : K :=
  B.bar x.a * y.a + B.bar x.b * y.b + B.bar x.c * y.c

private theorem bar_root (B : Conjugation C) (i : I) :
    B.bar (root C i) = root C (opp i) := by
  cases i
  · exact B.one
  · exact B.primitive
  · change B.bar (C.w * C.w) = C.w
    rw [B.mul, B.primitive, ← Semiring.mul_assoc, cube, Semiring.one_mul]

private theorem unit_coeff (B : Conjugation C) (t : Bool) (g : J) (i : I) :
    B.bar (coeff C t g i) * coeff C t g i = 1 := by
  have h (b : Bool) : B.bar (sign K b) * sign K b = 1 := by
    have s : B.bar (sign K b) = sign K b := by
      cases b
      · exact B.one
      · exact B.minus
    rw [s, ← sign_xor, (by decide : ∀ a : Bool, (a ^^ a) = false) b]
    rfl
  unfold coeff
  rw [B.mul, bar_root, Semiring.mul_assoc, ← Semiring.mul_assoc (root C _),
      CommRing.mul_comm (root C (opp _)) (sign K _), Semiring.mul_assoc (sign K _),
      ← root_plus, (by decide : ∀ j, plus (opp j) j = z) (weight g.d i)]
  change B.bar (sign K _) * (sign K _ * 1) = 1
  rw [Semiring.mul_one, h]

theorem preserves_form (B : Conjugation C) (t : Bool) (g : J) (x y : Vec K) :
    form C B (act C t g x) (act C t g y) = form C B x y := by
  have h (i : I) :
      B.bar (get (act C t g x) i) * get (act C t g y) i =
        B.bar (get x (back g.p i)) * get y (back g.p i) := by
    rw [get_act, get_act, B.mul,
      CommRing.mul_comm (B.bar (coeff C t g i)), Semiring.mul_assoc,
      ← Semiring.mul_assoc (B.bar (coeff C t g i)), unit_coeff, Semiring.one_mul]
  exact (congr (congrArg (· + ·) (congr (congrArg (· + ·) (h z)) (h u))) (h v)).trans
    (reindex g.p (fun i => B.bar (get x i) * get y i))

/-! ## The two kernels -/

def InKernel (t : Bool) (g : J) : Prop := ∀ x, act C t g x = x

private theorem phase_one (b : Bool) (i : I) (h : sign K b * root C i = 1) :
    b = false ∧ i = z := by
  have hs : root C i = sign K b := by
    have e := congrArg (fun a => sign K b * a) h
    change sign K b * (sign K b * root C i) = sign K b * 1 at e
    rw [← Semiring.mul_assoc, ← sign_xor, (by decide : ∀ a : Bool, (a ^^ a) = false) b,
      Semiring.mul_one] at e
    exact (Semiring.one_mul _).symm.trans e
  have he : root C (plus i i) = root C z := by
    rw [root_plus, hs, ← sign_xor, (by decide : ∀ a : Bool, (a ^^ a) = false) b]
    rfl
  have hi := (by decide : ∀ j, plus j j = z → j = z) i (root_injective C _ _ he)
  refine ⟨?_, hi⟩
  rw [hi] at hs
  cases b
  · rfl
  · exact False.elim (sign_separates C 1 (fun e => Field.zero_ne_one e.symm) hs)

private theorem kernel_row {t : Bool} {g : J} (h : InKernel C t g) (i : I) :
    move g.p i = i ∧ (t && g.bit) = false ∧ weight g.d i = z := by
  have e : entry C t g i i = 1 := by
    unfold entry
    rw [h, get_basis, ite_eq_left rfl]
  rw [entry_eq] at e
  split at e
  next hi =>
    have f := move_back g.p i
    rw [hi] at f
    exact ⟨f, phase_one C _ _ e⟩
  next => exact False.elim (Field.zero_ne_one e)

theorem kernel_iff (t : Bool) (g : J) :
    InKernel C t g ↔ g.p = rot z ∧ g.d = ⟨z, z⟩ ∧ (t && g.bit) = false := by
  constructor
  · intro h
    have a := kernel_row C h z
    have b := kernel_row C h u
    exact ⟨perm_ext _ _ (fun i => (kernel_row C h i).1),
      congr (congrArg D.mk a.2.2) b.2.2, a.2.1⟩
  · rintro ⟨hp, hd, hb⟩
    intro x
    apply vec_ext
    intro i
    rw [get_act, hp]
    unfold coeff
    rw [hb, hd, (by decide : ∀ j, weight ⟨z, z⟩ j = z) i,
        (by decide : ∀ j, back (rot z) j = j) i]
    change (1 : K) * 1 * get x i = _
    rw [Semiring.one_mul, Semiring.one_mul]

theorem kernel_V (g : J) : InKernel C false g ↔ g = unit ∨ g = centralSign := by
  apply (kernel_iff C false g).trans
  exact (by decide +kernel : ∀ h : J,
    (h.p = rot z ∧ h.d = ⟨z, z⟩ ∧ (false && h.bit) = false) ↔
      h = unit ∨ h = centralSign) g

theorem kernel_W (g : J) : InKernel C true g ↔ g = unit := by
  apply (kernel_iff C true g).trans
  exact (by decide +kernel : ∀ h : J,
    (h.p = rot z ∧ h.d = ⟨z, z⟩ ∧ (true && h.bit) = false) ↔ h = unit) g

theorem faithful_W (g h : J) (e : ∀ x, act C true g x = act C true h x) : g = h := by
  have hk : InKernel C true (mul (inv h) g) := by
    intro x
    rw [act_mul, e, ← act_mul, inv_mul, act_unit]
  have q := (kernel_W C _).mp hk
  calc
    g = mul h (mul (inv h) g) := by rw [← mul_assoc, mul_inv, unit_mul]
    _ = h := by rw [q, mul_unit]

/-! ## The cyclic induction matrix in an arbitrary basis

Only the quotient law, inverse law on the quotient, a section, and the
support of the extended character are needed for the obstruction.
These conditions allow more data than actual character inductions.
-/

structure CyclicData (Γ K : Type) [Field K] where
  prod : Γ → Γ → Γ
  invert : Γ → Γ
  q : Γ → I
  lift : I → Γ
  extChar : Γ → K
  product : ∀ a b, q (prod a b) = plus (q a) (q b)
  inverse : ∀ a, q (invert a) = opp (q a)
  section_eq : ∀ i, q (lift i) = i
  support : ∀ a, extChar a ≠ 0 ↔ q a = z
  outside : ∀ a, q a ≠ z → extChar a = 0

variable {Γ : Type}

def cyclicTransport (A : CyclicData Γ K) (a : Γ) (i j : I) : Γ :=
  A.prod (A.invert (A.lift i)) (A.prod a (A.lift j))

def cyclicColumn (A : CyclicData Γ K) (a : Γ) (j : I) : Vec K :=
  tab fun i => A.extChar (cyclicTransport A a i j)

theorem cyclic_transport (A : CyclicData Γ K) (a : Γ) (i j : I) :
    A.q (cyclicTransport A a i j) = z ↔ i = plus (A.q a) j := by
  unfold cyclicTransport
  rw [A.product, A.product, A.inverse, A.section_eq, A.section_eq]
  exact (by decide : ∀ r s, plus (opp r) s = z ↔ r = s) _ _

theorem cyclic_column (A : CyclicData Γ K) (a : Γ) (j : I) :
    ∃ b : K, b ≠ 0 ∧ cyclicColumn A a j = scale b (basis K (plus (A.q a) j)) := by
  let k := plus (A.q a) j
  refine ⟨A.extChar (cyclicTransport A a k j),
    (A.support _).mpr ((cyclic_transport A a k j).mpr rfl), ?_⟩
  apply vec_ext
  intro i
  unfold cyclicColumn
  rw [get_tab, get_scale, get_basis]
  by_cases h : i = plus (A.q a) j
  · rw [ite_eq_left h, Semiring.mul_one, h]
  · rw [ite_eq_right h, Semiring.mul_zero]
    exact A.outside _ (fun e => h ((cyclic_transport A a i j).mp e))

/-- No invertible linear change of basis can turn a pullback of V or W
into the left coset matrix of a cyclic induction. Injectivity and
compatibility with scaling suffice for the change of basis. -/
theorem no_cyclic_induction (t : Bool) (π : Γ → J) (onto : ∀ g, ∃ a, π a = g)
    (A : CyclicData Γ K) (T : Vec K → Vec K)
    (inj : ∀ x y, T x = T y → x = y) (hom : ∀ b x, T (scale b x) = scale b (T x)) :
    ¬ ∀ a j, act C t (π a) (T (basis K j)) = T (cyclicColumn A a j) := by
  intro inter
  apply no_cyclic_lines C t π onto
  let e := fun j => T (basis K j)
  refine ⟨e, A.q, ?_, ⟨A.lift u, ?_⟩, ?_⟩
  · intro i j h
    apply coordinate_separated (K := K) i j
    intro x
    have he (k : I) : line (basis K k) x ↔ line (e k) (T x) := by
      constructor
      · rintro ⟨b, rfl⟩
        exact ⟨b, hom b _⟩
      · rintro ⟨b, hb⟩
        exact ⟨b, inj _ _ (hb.trans (hom b _).symm)⟩
    exact (he i).trans ((h (T x)).trans (he j).symm)
  · rw [A.section_eq]
    decide
  · intro a i
    obtain ⟨b, hb, h⟩ := cyclic_column A a i
    exact ⟨b, hb, (inter a i).trans ((congrArg T h).trans (hom b _))⟩

/-! ## The finite Euler factor

The row index comes first. We use the ordinary six-term determinant.
Each cycle contributes a factor 1 minus the indicated multiplier.
In a two-cycle we start at its first index in the order z, u, v.
-/

def det3 (m : I → I → K) : K :=
  (m z z * m u u * m v v + m z v * m u z * m v u + m z u * m u v * m v z) +
  -(m z z * m u v * m v u + m z u * m u z * m v v + m z v * m u u * m v z)

/-- The functions give the multipliers around cycles of lengths 1, 2, 3. -/
def cycleProduct (p : Perm) (a b c : I → K) : K :=
  match p with
  | ⟨z, false⟩ => (1 + -(a z)) * (1 + -(a u)) * (1 + -(a v))
  | ⟨u, false⟩ | ⟨v, false⟩ => 1 + -(c z)
  | ⟨z, true⟩ => (1 + -(a z)) * (1 + -(b u))
  | ⟨u, true⟩ => (1 + -(a v)) * (1 + -(b z))
  | ⟨v, true⟩ => (1 + -(a u)) * (1 + -(b z))

private def sparse (p : Perm) (a : I → K) (i j : I) : K :=
  if back p i = j then
    if i = j then 1 + -(a i) else -(a i)
  else if i = j then 1 else 0

private def determinant (a b c d e f g h i : K) : K :=
  (a*e*i + c*d*h + b*f*g) + -(a*f*h + b*d*i + c*e*g)

private theorem minus_zero : -(0 : K) = 0 := by
  rw [← neg_one_mul, Semiring.mul_zero]

private theorem minus_left (a b : K) : -a * b = -(a*b) := by
  rw [← neg_one_mul a, Semiring.mul_assoc, neg_one_mul]

private theorem minus_right (a b : K) : a * -b = -(a*b) := by
  rw [CommRing.mul_comm, minus_left, CommRing.mul_comm b a]

private theorem det_sparse (p : Perm) (a : I → K) (m : I → I → K)
    (h : ∀ i j, m i j = sparse p a i j) :
    det3 m = cycleProduct p a (fun i => a i * a (back p i))
      (fun i => a i * (a (back p i) * a (back p (back p i)))) := by
  unfold det3
  rw [h z z, h u u, h v v, h z v, h u z, h v u, h z u, h u v, h v z]
  rcases p with ⟨r, f⟩
  let x := a z
  let y := a u
  let w := a v
  let X := 1 + -x
  let Y := 1 + -y
  let W := 1 + -w
  cases r
  all_goals cases f
  · change determinant X 0 0  0 Y 0  0 0 W = X*Y*W
    conv =>
      lhs
      simp only [determinant, Semiring.mul_zero, Semiring.zero_mul, minus_zero, Semiring.add_zero]
  · change determinant X 0 0  0 1 (-y)  0 (-w) 1 = X * (1 + -(y*w))
    conv =>
      lhs
      simp only [determinant, Semiring.mul_zero, Semiring.zero_mul, Semiring.mul_one,
        Semiring.add_zero, minus_left, minus_right, minus_zero, neg_neg]
    rw [Semiring.left_distrib X 1, Semiring.mul_one, minus_right, Semiring.mul_assoc]
  · change determinant 1 0 (-x)  (-y) 1 0  0 (-w) 1 = 1 + -(x*(w*y))
    conv =>
      lhs
      simp only [determinant, Semiring.mul_zero, Semiring.zero_mul, Semiring.mul_one,
        Semiring.add_zero, minus_left, minus_right, minus_zero, neg_neg]
    rw [Semiring.mul_assoc, CommRing.mul_comm y w]
  · change determinant 1 (-x) 0  (-y) 1 0  0 0 W = W * (1 + -(x*y))
    conv =>
      lhs
      simp only [determinant, Semiring.mul_zero, Semiring.zero_mul, Semiring.one_mul,
        Semiring.add_zero, zero_add, minus_left, minus_right, neg_neg]
    rw [Semiring.left_distrib W 1, Semiring.mul_one, minus_right, CommRing.mul_comm W (x*y)]
  · change determinant 1 (-x) 0  0 1 (-y)  (-w) 0 1 = 1 + -(x*(y*w))
    conv =>
      lhs
      simp only [determinant, Semiring.mul_zero, Semiring.zero_mul, Semiring.mul_one,
        Semiring.add_zero, minus_left, minus_right, minus_zero, neg_neg]
    rw [Semiring.mul_assoc]
  · change determinant 1 0 (-x)  0 Y 0  (-w) 0 1 = Y * (1 + -(x*w))
    conv =>
      lhs
      simp only [determinant, Semiring.mul_zero, Semiring.zero_mul, Semiring.one_mul,
        Semiring.mul_one, Semiring.add_zero, zero_add, minus_left, minus_right, minus_zero, neg_neg]
    rw [Semiring.left_distrib Y 1, Semiring.mul_one, minus_right, CommRing.mul_comm x Y,
      Semiring.mul_assoc]

def eulerMatrix (t : Bool) (g : J) (X : K) (i j : I) : K :=
  (if i = j then 1 else 0) + -(X * entry C t g i j)

private theorem euler_sparse (t : Bool) (g : J) (X : K) (i j : I) :
    eulerMatrix C t g X i j = sparse g.p (fun k => X * coeff C t g k) i j := by
  unfold eulerMatrix sparse
  rw [entry_eq]
  by_cases e : back g.p i = j
  · rw [ite_eq_left e, ite_eq_left e]
    split
    · rfl
    · exact zero_add _
  · rw [ite_eq_right e, ite_eq_right e, Semiring.mul_zero, minus_zero, Semiring.add_zero]

/-- The product of line multipliers on returning to the starting coset. -/
def loopChar (t : Bool) (g : J) (i : I) : K :=
  lineChar C t (transporter g i i)

private theorem loop_eq (t : Bool) (g : J) (i : I) (hi : back g.p i = i) :
    loopChar C t g i = coeff C t g i := by
  change lineChar C t (mul (inv (rep i)) (mul g (rep i))) = _
  rw [← induced_entry, entry_eq, ite_eq_left hi]

private theorem cycles_congr (p : Perm) (a b c a' b' c' : I → K)
    (one : ∀ i, back p i = i → a i = a' i)
    (two : ∀ i, back p (back p i) = i → b i = b' i)
    (three : ∀ i, back p (back p (back p i)) = i → c i = c' i) :
    cycleProduct p a b c = cycleProduct p a' b' c' := by
  rcases p with ⟨r, f⟩
  cases r
  all_goals cases f
  all_goals unfold cycleProduct
  · rw [one z rfl, one u rfl, one v rfl]
  · rw [one z rfl, two u rfl]
  · rw [three z rfl]
  · rw [one v rfl, two z rfl]
  · rw [three z rfl]
  · rw [one u rfl, two z rfl]

private theorem shuffle (a b c d : K) : a*b*(c*d) = a*c*(b*d) := by
  rw [Semiring.mul_assoc, ← Semiring.mul_assoc b, CommRing.mul_comm b c,
    Semiring.mul_assoc c, ← Semiring.mul_assoc]

/-- For either representation and every scalar X, the determinant of
I minus X times the action is the product over the permutation cycles.
A length f cycle at i uses the extended character on yᵢ⁻¹ gᶠ yᵢ. -/
theorem euler_factor (t : Bool) (g : J) (X : K) :
    det3 (eulerMatrix C t g X) =
      cycleProduct g.p
        (fun i => X * loopChar C t g i)
        (fun i => X*X * loopChar C t (mul g g) i)
        (fun i => X*(X*X) * loopChar C t (mul g (mul g g)) i) := by
  rw [det_sparse _ _ _ (euler_sparse C t g X)]
  apply cycles_congr
  · intro i hi
    rw [loop_eq C t g i hi]
  · intro i hi
    have e : back (mul g g).p i = i := (back_comp g.p g.p i).trans hi
    rw [loop_eq C t _ _ e, coeff_mul, shuffle X (coeff C t g i)]
  · intro i hi
    have e : back (mul g (mul g g)).p i = i := by
      change back (comp g.p (comp g.p g.p)) i = i
      rw [back_comp, back_comp, hi]
    rw [loop_eq C t _ _ e, coeff_mul, coeff_mul, shuffle X (coeff C t g (back g.p i)),
      shuffle X (coeff C t g i)]

/-! ## Cubic self-twists -/

/-- A cubic twist equivalent to the original action must be trivial.
Here the covering map respects multiplication. A twist on the covering
group is allowed, without assuming that its character descends. -/
theorem no_cubic_self_twist (t : Bool) (π : Γ → J) (onto : ∀ g, ∃ a, π a = g)
    (prod : Γ → Γ → Γ) (cover : ∀ a b, π (prod a b) = mul (π a) (π b))
    (q : Γ → I) (hom : ∀ a b, q (prod a b) = plus (q a) (q b))
    (F : Vec K → Vec K) (surj : ∀ y, ∃ x, F x = y)
    (inter : ∀ a x, F (act C t (π a) x) = scale (root C (q a)) (act C t (π a) (F x)))
    (a : Γ) : q a = z := by
  have fiber (b c : Γ) (h : π b = π c) : q b = q c := by
    obtain ⟨x, hx⟩ := surj (act C t (inv (π c)) (basis K z))
    have e := inter b x
    rw [h, inter c, hx, ← act_mul, mul_inv, act_unit] at e
    have r := congrArg (fun y => get y z) e
    change get (scale (root C (q c)) (basis K z)) z =
      get (scale (root C (q b)) (basis K z)) z at r
    rw [get_scale, get_scale, get_basis, ite_eq_left rfl, Semiring.mul_one,
      Semiring.mul_one] at r
    exact root_injective C _ _ r.symm
  let P (g : J) := ∀ b, π b = g → q b = z
  have one : P unit := by
    intro b h
    have e := fiber b (prod b b) (by rw [cover, h, unit_mul])
    rw [hom] at e
    exact (by decide : ∀ i, i = plus i i → i = z) _ e
  have sq (g : J) (hg : mul g g = unit) : P g := by
    intro b h
    have e := one (prod b b) (by rw [cover, h, hg])
    rw [hom] at e
    exact (by decide : ∀ i, plus i i = z → i = z) _ e
  have closed (g h : J) (x : P g) (y : P h) : P (mul g h) := by
    intro b hb
    obtain ⟨r, hr⟩ := onto g
    obtain ⟨s, hs⟩ := onto h
    rw [fiber b (prod r s) (by rw [hb, cover, hr, hs]), hom, x r hr, y s hs]
    rfl
  exact generated P sq closed (π a) a rfl

/-! ## Collected result -/

/-- A necessary form of a cyclic induction after pullback and change of basis. -/
def CyclicModel (t : Bool) (π : Γ → J) : Prop :=
  ∃ (A : CyclicData Γ K) (T : Vec K → Vec K),
    (∀ x y, T x = T y → x = y) ∧
    (∀ b x, T (scale b x) = scale b (T x)) ∧
    (∀ a j, act C t (π a) (T (basis K j)) = T (cyclicColumn A a j))

/-- The same pair is irreducible, inequivalent and induced from a nonnormal
subgroup. It passes the cyclic exclusion and falls below two sevenths.
The representation laws, the subgroup and its index, and the character
laws used here are proved separately above. -/
theorem cyclic_only_counterexample [DecidableEq K] :
    (∀ g, elements.countP (fun h => decide (g = h)) = 1) ∧
    (elements.filter fun g => decide (fixes g)).length = 36 ∧
    (∀ t : Bool,
      (∀ S, Invariant C t S → (∃ x, S x ∧ x ≠ zero K) → ∀ y, S y) ∧
      Imprimitive C t ∧
      (∀ g i j, entry C t g i j = lineChar C t (mul (inv (rep i)) (mul g (rep j)))) ∧
      (∀ (Δ : Type) (π : Δ → J), (∀ g, ∃ a, π a = g) → ¬ CyclicModel C t π)) ∧
    (¬ ∀ g h, fixes h → fixes (mul (mul g h) (inv g))) ∧
    (¬ ∃ F : Vec K → Vec K, (∀ y, ∃ x, F x = y) ∧
      ∀ g x, F (act C false g x) = act C true g (F x)) ∧
    elements.length = 108 ∧ (disagreements C).length = 30 ∧
    18 * (disagreements C).length = 5 * elements.length ∧
    7 * (disagreements C).length < 2 * elements.length := by
  refine ⟨enumeration, stabilizer_order, ?_, not_normal, inequivalent C, density C⟩
  intro t
  refine ⟨fun _ => irreducible C t, imprimitive C t, induced_entry C t, ?_⟩
  rintro Δ π onto ⟨A, T, inj, hom, inter⟩
  exact no_cyclic_induction C t π onto A T inj hom inter

end WaljiDensity
