/-!
# The icosahedral pair in degree three

Lean core only. The first part checks identities for the quintic and the
infinite sequence of discriminants. The second part checks the character
and Euler polynomial calculations used in Icosahedral.md.
-/

namespace Icosahedral

namespace Quintic

open Lean.Grind

section Identities

variable {R : Type} [CommRing R]

def f (m x : R) := x^5 - x - m
def df (x : R) := 5*x^4 - 1
def homogeneous (m x z : R) := x^5 - x*z^4 - m*z^5

/-- Multiply the derivative by a root before taking the product over roots. -/
theorem linear_identity (m x : R) :
    x * df x - 5 * f m x = 4*x + 5*m := by
  unfold f df
  grind

/-- The negative of 4^5 f_m(-5m/4), with no division. -/
theorem resultant_identity (m : R) :
    -homogeneous m (-5*m) 4 = m * (3125*m^4 - 256) := by
  unfold homogeneous
  grind

theorem factor_mod_two [IsCharP R 2] (k x : R) :
    f (6*k+1) x = (x^2+x+1)*(x^3+x^2+1) := by
  unfold f
  grind

theorem no_root_mod_two [IsCharP R 2] (x : R) (hx : x^2 = x) :
    x^2+x+1 ≠ 0 ∧ x^3+x^2+1 ≠ 0 := by
  grind

/-- Any linear or quadratic factor over F₃ would give a root in F₉. -/
theorem no_root_in_nine [IsCharP R 3] (k x : R) (hx : x^9 = x) :
    f (6*k+1) x ≠ 0 := by
  unfold f
  intro h
  have h4 : x^4 + 1 = 0 := by grind
  have h1 : x = 1 := by grind
  grind

theorem simple_mod_two [IsCharP R 2] (k x : R) (h : f (6*k+1) x = 0) :
    df x ≠ 0 := by
  unfold f at h
  unfold df
  grind

theorem simple_mod_five [IsCharP R 5] (x : R) : df x ≠ 0 := by
  unfold df
  grind

end Identities

section Roots

variable {K : Type} [Field K]

/-- For a complete factorization into linear factors, the product of
the five derivatives is the discriminant (the sign in degree 5 is +1). -/
theorem discriminant (m a b c d e : K) (hm : m ≠ 0)
    (split : ∀ x z : K, homogeneous m x z =
      (x-a*z)*(x-b*z)*(x-c*z)*(x-d*z)*(x-e*z)) :
    df a * df b * df c * df d * df e = 3125*m^4 - 256 := by
  have h0 : a*b*c*d*e = m := by
    have h := split 0 1
    unfold homogeneous at h
    grind
  have root (x : K) (hx : homogeneous m x 1 = 0) : x * df x = 4*x+5*m := by
    have h := linear_identity m x
    unfold homogeneous at hx
    unfold f at h
    grind
  have ha := root a (by rw [split]; grind)
  have hb := root b (by rw [split]; grind)
  have hc := root c (by rw [split]; grind)
  have hd := root d (by rw [split]; grind)
  have he := root e (by rw [split]; grind)
  have prod : m * (df a * df b * df c * df d * df e) = m * (3125*m^4 - 256) := by
    calc
      _ = (a*df a)*(b*df b)*(c*df c)*(d*df d)*(e*df e) := by
        rw [← h0]
        grind
      _ = -homogeneous m (-5*m) 4 := by
        rw [ha, hb, hc, hd, he, split]
        grind
      _ = _ := resultant_identity m
  grind

theorem unique_multiple (m x y : K) (h4 : (4 : K) ≠ 0)
    (hx : f m x = 0) (hdx : df x = 0) (hy : f m y = 0) (hdy : df y = 0) :
    x = y := by
  have h := linear_identity m x
  have h' := linear_identity m y
  have : 4 * (x - y) = 0 := by grind
  grind

theorem second_derivative (x : K) (h4 : (4 : K) ≠ 0) (hd : df x = 0) :
    20*x^3 ≠ 0 := by
  unfold df at hd
  grind

end Roots

/-! The recursion stays in the progression and gives coprime discriminants. -/

def disc (m : Nat) := 3125*m^4 - 256

theorem disc_residues {m : Nat} (h : m % 6 = 1) :
    0 < disc m ∧ disc m % 6 = 1 ∧ disc m % 8 = 5 := by
  have hm : 0 < m := by omega
  have hp := Nat.one_le_pow 4 m hm
  have h6 : m^4 % 6 = 1 := by rw [Nat.pow_mod, h]
  have hodd : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by omega
  have h8 : m^4 % 8 = 1 := by
    rw [Nat.pow_mod]
    rcases hodd with h' | h' | h' | h' <;> rw [h'] <;> decide
  unfold disc
  omega

theorem nonsquare {m : Nat} (h : m % 6 = 1) (r : Nat) : disc m ≠ r^2 := by
  have hr := (disc_residues h).2.2
  intro he
  rw [he, Nat.pow_mod] at hr
  have check : ∀ x : Fin 8, x.val ^ 2 % 8 ≠ 5 := by decide +kernel
  exact check ⟨r % 8, Nat.mod_lt _ (by decide)⟩ hr

def parameter : Nat → Nat
  | 0 => 1
  | i+1 => parameter i * disc (parameter i)

theorem in_progression (i : Nat) : parameter i % 6 = 1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [parameter, Nat.mul_mod, ih, (disc_residues ih).2.1]

theorem earlier_divides {i j : Nat} (h : i < j) :
    disc (parameter i) ∣ parameter j := by
  induction h with
  | refl => rw [parameter]; exact Nat.dvd_mul_left _ _
  | step _ ih =>
    rw [parameter]
    exact Nat.dvd_trans ih (Nat.dvd_mul_right _ _)

theorem pairwise_coprime {i j : Nat} (h : i < j) :
    (disc (parameter i)).Coprime (disc (parameter j)) := by
  have hi := (disc_residues (in_progression i)).2.2
  have h2 : (disc (parameter i)).Coprime 2 := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec,
        show disc (parameter i) % 2 = 1 by omega]
    decide
  have h256 : (disc (parameter i)).Coprime 256 := h2.pow_right 8
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_eq_one_iff] at h256 ⊢
  intro c hci hcj
  apply h256 c hci
  apply (Nat.dvd_add_iff_right hcj).mpr
  have hj := in_progression j
  have hp := Nat.one_le_pow 4 (parameter j) (by omega)
  unfold disc at hcj ⊢
  rw [Nat.sub_add_cancel (by omega)]
  have hcd := Nat.dvd_trans hci (earlier_divides h)
  rw [Nat.pow_succ]
  exact Nat.dvd_trans hcd (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _))

/-- Extract a square factor from a coprime product which is a square. -/
theorem square_factor {a b r : Nat} (ha : 0 < a) (hc : a.Coprime b)
    (hr : a * b = r^2) : a = (a.gcd r)^2 := by
  have ht := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left r ha)
  have ht2 := (ht.pow_left 2).pow_right 2
  rw [Nat.coprime_iff_gcd_eq_one] at ht2 hc
  calc
    a = Nat.gcd (a^2) (r^2) := by
      rw [← hr, Nat.pow_two, Nat.gcd_mul_left, hc, Nat.mul_one]
    _ = Nat.gcd ((a / a.gcd r * a.gcd r)^2) ((r / a.gcd r * a.gcd r)^2) := by
      rw [Nat.div_mul_cancel (Nat.gcd_dvd_left ..), Nat.div_mul_cancel (Nat.gcd_dvd_right ..)]
    _ = (a.gcd r)^2 := by
      rw [Nat.mul_pow, Nat.mul_pow, Nat.gcd_mul_right, ht2, Nat.one_mul]

theorem distinct_square_classes {i j : Nat} (h : i < j) (r : Nat) :
    disc (parameter i) * disc (parameter j) ≠ r^2 := by
  intro hr
  have hi := in_progression i
  exact nonsquare hi _ (square_factor (disc_residues hi).1 (pairwise_coprime h) hr)

end Quintic

/-- The pair (a,b) denotes a + bφ, where φ² = φ + 1. -/
structure ZPhi where
  a : Int
  b : Int
deriving DecidableEq, Repr

namespace ZPhi

instance (n : Nat) : OfNat ZPhi n := ⟨⟨n,0⟩⟩
instance : Add ZPhi := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg ZPhi := ⟨fun x => ⟨-x.a,-x.b⟩⟩
instance : Sub ZPhi := ⟨fun x y => ⟨x.a-y.a,x.b-y.b⟩⟩
instance : Mul ZPhi :=
  ⟨fun x y => ⟨x.a*y.a+x.b*y.b, x.a*y.b+x.b*y.a+x.b*y.b⟩⟩

def phi : ZPhi := ⟨0,1⟩
def root5 : ZPhi := ⟨-1,2⟩
def conj (x : ZPhi) : ZPhi := ⟨x.a+x.b, -x.b⟩
def residue (x : ZPhi) := (x.a+3*x.b)%5

theorem relation : phi*phi = phi+1 ∧ root5*root5 = 5 := by decide +kernel

theorem sub_conj (x : ZPhi) : x - x.conj = root5 * ⟨x.b,0⟩ := by
  apply ZPhi.mk.injEq .. |>.mpr
  dsimp [root5, conj]
  omega

theorem div_iff (x : ZPhi) :
    x.residue = 0 ↔ ∃ y : ZPhi, x = root5 * y := by
  rcases x with ⟨a,b⟩
  change (a+3*b)%5 = 0 ↔ _
  constructor
  · intro h
    refine ⟨⟨(-a+2*b)/5,(2*a+b)/5⟩, ?_⟩
    apply ZPhi.mk.injEq .. |>.mpr
    dsimp [root5]
    omega
  · rintro ⟨⟨c,d⟩, h⟩
    have he := ZPhi.mk.inj h
    dsimp [root5] at he
    omega

theorem congruent_iff (x y : ZPhi) :
    x.residue = y.residue ↔ ∃ z : ZPhi, x - y = root5 * z := by
  rw [← div_iff]
  change (x.a+3*x.b)%5 = (y.a+3*y.b)%5 ↔ ((x.a-y.a)+3*(x.b-y.b))%5 = 0
  omega

open Lean.Grind
attribute [local instance] Ring.intCast

def eval {R : Type} [CommRing R] (r : R) (x : ZPhi) : R := Int.cast x.a + Int.cast x.b*r

/-- The multiplication formula is valid at either root of X² - X - 1. -/
theorem mul_eval {R : Type} [CommRing R] (r : R) (hr : r^2 = r+1) (x y : ZPhi) :
   (x*y).eval r = x.eval r * y.eval r := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  change Int.cast (a*c+b*d) + Int.cast (a*d+b*c+b*d)*r =
    (Int.cast a+Int.cast b*r)*(Int.cast c+Int.cast d*r)
  grind

end ZPhi

open ZPhi

/-- The two classes of 5-cycles are distinguished by choosing a generator. -/
inductive Cl where
  | id | two | three | fiveA | fiveB
  deriving DecidableEq, Repr

def classes : List Cl := [.id, .two, .three, .fiveA, .fiveB]

theorem classes_exhaustive (c : Cl) : c ∈ classes := by
  cases c <;> decide +kernel

theorem classes_nodup : classes.Nodup := by decide +kernel

def order : Cl → Nat
  | .id => 1
  | .two => 2
  | .three => 3
  | .fiveA | .fiveB => 5

def centralizer : Cl → Nat
  | .id => 60
  | .two => 4
  | .three => 3
  | .fiveA | .fiveB => 5

def weight (c : Cl) := 60 / centralizer c

def square : Cl → Cl
  | .id | .two => .id
  | .three => .three
  | .fiveA => .fiveB
  | .fiveB => .fiveA

def cube : Cl → Cl
  | .id | .three => .id
  | .two => .two
  | .fiveA => .fiveB
  | .fiveB => .fiveA

def points : Cl → Nat
  | .id => 5
  | .two => 1
  | .three => 2
  | .fiveA | .fiveB => 0

def pairs (c : Cl) : Nat :=
  points c * (points c - 1) / 2 + if c = .two then 2 else 0

def tr : Cl → ZPhi
  | .id => 3
  | .two => -1
  | .three => 0
  | .fiveA => phi
  | .fiveB => 1 - phi

def tr' (c : Cl) := (tr c).conj

inductive Row where
  | trivial | standard | degreeFive | first | second
  deriving DecidableEq, Repr

def character : Row → Cl → ZPhi
  | .trivial, _ => 1
  | .standard, c => (⟨points c, 0⟩ : ZPhi) - 1
  | .degreeFive, c => (⟨pairs c, 0⟩ : ZPhi) - ⟨points c, 0⟩
  | .first, c => tr c
  | .second, c => tr' c

theorem table :
    (classes.map fun c =>
      (weight c, character .standard c, character .degreeFive c, tr c, tr' c)) =
    [(1,4,5,3,3), (15,0,1,-1,-1), (20,1,-1,0,0),
     (12,-1,0,phi,1-phi), (12,-1,0,1-phi,phi)] := by
  decide +kernel

/-- All values are real. The inner product has been multiplied by 60. -/
def pairing (r s : Row) : ZPhi :=
  (classes.map fun c =>
    (⟨weight c, 0⟩ : ZPhi) * character r c * character s c).foldr (· + ·) 0

theorem orthogonality (r s : Row) : pairing r s = if r = s then 60 else 0 := by
  cases r <;> cases s <;> decide +kernel

/-- The two missing irreducible degrees are forced by the sum of squares. -/
theorem remaining_degrees (u v : Nat)
    (h : 1 + 4^2 + 5^2 + u^2 + v^2 = 60) : u = 3 ∧ v = 3 := by
  have bound (n : Nat) (hn : n^2 ≤ 18) : n < 5 := by
    apply Nat.lt_of_not_le
    intro ge
    have := Nat.pow_le_pow_left ge 2
    omega
  have check : ∀ x y : Fin 5, x.val^2 + y.val^2 = 18 → x.val = 3 ∧ y.val = 3 := by
    decide +kernel
  exact check ⟨u, bound u (by omega)⟩ ⟨v, bound v (by omega)⟩ (by dsimp; omega)

/-- Newton identities with denominators cleared, for both characters. -/
theorem newton (r : Row) (hr : r = .first ∨ r = .second) (c : Cl) :
    let t := character r c
    let s := character r (square c)
    let u := character r (cube c)
    t*t - s = 2*t ∧ t*t*t - 3*t*s + 2*u = 6 := by
  rcases hr with rfl | rfl <;> cases c <;> decide +kernel

/-- Coefficients in ascending degree of det(1 - T g). -/
def euler (t : ZPhi) : List ZPhi := [1,-t,t,-1]

theorem criterion (c : Cl) :
    (tr c = tr' c ↔ order c ≠ 5) ∧
    (euler (tr c) = euler (tr' c) ↔ order c ≠ 5) ∧
    (tr c * tr c * tr c = tr' c * tr' c * tr' c ↔ order c ≠ 5) := by
  cases c <;> decide +kernel

attribute [local instance] Lean.Grind.Ring.intCast
open Lean.Grind

/-- Scalar multiplication of a determinant-one triple forces z³ = 1. -/
theorem scalar_criterion {R : Type} [CommRing R] [IsCharP R 0] (a : R) (ha : a^2 = a+1)
    (c : Cl) : (∃ z : R, z^3 = 1 ∧ (tr c).eval a = z * (tr' c).eval a) ↔ order c ≠ 5 := by
  constructor
  · rintro ⟨z,hz,he⟩
    have h3 : ((tr c).eval a)^3 = ((tr' c).eval a)^3 := by grind
    have hh : a^3 ≠ (1-a)^3 := by
      intro h
      have : 2*a = 1 := by grind
      grind
    have hp : phi.eval a = a := by
      unfold eval phi
      grind
    have hq : (1-phi).eval a = 1-a := by
      change Int.cast (1:Int) + Int.cast (-1:Int) * a = 1-a
      grind
    cases c with
    | fiveA =>
      change (phi.eval a)^3 = ((1-phi).eval a)^3 at h3
      rw [hp, hq] at h3
      contradiction
    | fiveB =>
      change ((1-phi).eval a)^3 = (phi.eval a)^3 at h3
      rw [hp, hq] at h3
      exact False.elim (hh h3.symm)
    | _ => decide
  · intro h
    rw [(criterion c).1.mpr h]
    exact ⟨1, by grind, by grind⟩

/-- Reduction of every coefficient via φ ↦ 3 in F₅. -/
theorem congruence (c : Cl) :
    (euler (tr c)).map residue = (euler (tr' c)).map residue := by
  cases c <;> decide +kernel

theorem exact_difference (c : Cl) :
    tr c - tr' c =
      match c with
      | .fiveA => root5
      | .fiveB => -root5
      | _ => 0 := by
  cases c <;> decide +kernel

theorem sharp (c : Cl) (h : order c = 5) : ¬ ∃ y : ZPhi, tr c - tr' c = 5*y := by
  rintro ⟨⟨u,v⟩,hv⟩
  rw [exact_difference] at hv
  cases c with
  | fiveA =>
    have he := ZPhi.mk.inj hv
    change -1 = 5*u + 0*v ∧ _ at he
    omega
  | fiveB =>
    have he := ZPhi.mk.inj hv
    change 1 = 5*u + 0*v ∧ _ at he
    omega
  | _ => contradiction

theorem infinity_type :
    euler (tr .two) = [1,1,-1,-1] ∧ euler (tr' .two) = [1,1,-1,-1] := by
  decide +kernel

def sameEuler (c : Cl) : Bool := decide (euler (tr c) = euler (tr' c))
def mass (cs : List Cl) : Nat := (cs.map weight).sum

theorem counts :
    classes.filter sameEuler = [.id,.two,.three] ∧
    mass classes = 60 ∧ mass (classes.filter sameEuler) = 36 ∧
    mass (classes.filter (fun c => !sameEuler c)) = 24 := by
  decide +kernel

theorem density :
    5 * mass (classes.filter sameEuler) = 3 * mass classes ∧
    5 * mass (classes.filter (fun c => !sameEuler c)) = 2 * mass classes := by
  rw [counts.2.1, counts.2.2.1, counts.2.2.2]
  decide +kernel

/-- Fixed points on G/H for H generated by a 5-cycle. A class meets H
in 1, 0, 0, 2 or 2 elements, in the order used in the table. -/
def cosetFix (c : Cl) : Nat :=
  let hits := match c with
    | .id => 1
    | .two | .three => 0
    | .fiveA | .fiveB => 2
  centralizer c * hits / 5

def regularFix (c : Cl) : Nat := if c = .id then 60 else 0

theorem fixed_point_formula (c : Cl) :
    5 * cosetFix c = regularFix c + (if sameEuler c then 0 else 10) := by
  cases c <;> decide +kernel

end Icosahedral
