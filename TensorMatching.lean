import SubsetPairs

/-!
# One power detects matching in arbitrary tensor products

A coordinate consists of a common A₇ cycle type and two choices of the
fourteen-dimensional character. Equality of the two tensor traces at
power 140 is equivalent to equality of their traces at every power.
-/

namespace SubsetPairs

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

def value (p : List Nat) (b : Bool) (k : Nat) : Int :=
  trace (powerType p k) (if b then 3 else 2)

/-- Count a two only at a disagreement, never at a common trace of two. -/
def score (p : List Nat) (b : Bool) : Nat :=
  if !primeToThree p && trace p (if b then 3 else 2) == 2 then 1 else 0

def base (k : Nat) : Int := if k % 3 = 0 then 1 else -2

def common (p : List Nat) (k : Nat) : Int :=
  if primeToThree p || k % 3 == 0 then value p false k else -1

private theorem reducePower (p : List Nat) (k m : Nat) (h : ∀ d ∈ p, d ∣ m) :
    powerType p (k % m) = powerType p k := by
  induction p with
  | nil => rfl
  | cons d ds ih =>
    have hd := h d (by simp)
    have hg : Nat.gcd d (k % m) = Nat.gcd d k := by
      rw [Nat.gcd_rec d (k % m), Nat.mod_mod_of_dvd k hd, ← Nat.gcd_rec]
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [powerType, List.flatMap_cons] at ht ⊢
    rw [hg, ht]

/-- A multiple of every cycle length and of three. -/
def period (p : List Nat) : Nat := 3 * p.prod

private theorem period_ok (p : List Nat) (hp : p ∈ alternating) :
    0 < period p ∧ ∀ d ∈ p, d ∣ period p := by
  have check : alternating.all (fun q =>
      decide (0 < period q) && q.all (fun d => decide (d ∣ period q))) = true := by
    decide +kernel
  simpa [List.all_eq_true] using List.all_eq_true.mp check p hp

private theorem onePeriod :
    alternating.all (fun p => (List.range (period p)).all (fun k =>
      [false, true].all (fun b =>
        value p b k == common p k * base k ^ score p b))) = true := by
  decide +kernel

theorem factor_trace (p : List Nat) (hp : p ∈ alternating) (b : Bool) (k : Nat) :
    value p b k = common p k * base k ^ score p b := by
  have ⟨hpos, hd⟩ := period_ok p hp
  have h₁ := List.all_eq_true.mp onePeriod p hp
  have h₂ := List.all_eq_true.mp h₁ (k % period p) (List.mem_range.mpr (Nat.mod_lt _ hpos))
  have h₃ := beq_iff_eq.mp (List.all_eq_true.mp h₂ b (by cases b <;> simp))
  have hm : k % period p % 3 = k % 3 := Nat.mod_mod_of_dvd k (Nat.dvd_mul_right _ _)
  simpa only [common, value, base, reducePower p k _ hd, hm] using h₃

structure Coordinate where
  cycles : List Nat
  valid : cycles ∈ alternating
  left : Bool
  right : Bool

abbrev Choice := Coordinate → Bool

def total (xs : List Coordinate) (f : Choice) : Nat :=
  (xs.map fun x => score x.cycles (f x)).sum

def tensorTrace (xs : List Coordinate) (f : Choice) (k : Nat) : Int :=
  (xs.map fun x => value x.cycles (f x) k).prod

def commonProduct (xs : List Coordinate) (k : Nat) : Int :=
  (xs.map fun x => common x.cycles k).prod

theorem tensor_formula (xs : List Coordinate) (f : Choice) (k : Nat) :
    tensorTrace xs f k = commonProduct xs k * base k ^ total xs f := by
  induction xs with
  | nil => simp [tensorTrace, commonProduct, total]
  | cons x xs ih =>
    change value x.cycles (f x) k * tensorTrace xs f k =
      (common x.cycles k * commonProduct xs k) * base k ^ (score x.cycles (f x) + total xs f)
    rw [factor_trace _ x.valid, ih, Int.pow_add]
    ac_rfl

private theorem nonzero (xs : List Coordinate) : commonProduct xs 140 ≠ 0 := by
  have check : alternating.all (fun p => common p 140 != 0) = true := by
    decide +kernel
  induction xs with
  | nil => decide +kernel
  | cons x xs ih =>
    have hx : common x.cycles 140 ≠ 0 := by
      simpa using List.all_eq_true.mp check x.cycles x.valid
    exact Int.mul_ne_zero hx ih

private theorem injective_power (a b : Nat) (h : (-2 : Int) ^ a = (-2 : Int) ^ b) :
    a = b := by
  have he := congrArg Int.natAbs h
  rw [Int.natAbs_pow, Int.natAbs_pow] at he
  change 2 ^ a = (2 : Nat) ^ b at he
  by_cases hab : a < b
  · exact False.elim ((Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hab)) he)
  by_cases hba : b < a
  · exact False.elim ((Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hba)) he.symm)
  omega

theorem detector (xs : List Coordinate) (f g : Choice) :
    tensorTrace xs f 140 = tensorTrace xs g 140 ↔ total xs f = total xs g := by
  rw [tensor_formula, tensor_formula]
  constructor
  · intro h
    have hn := nonzero xs
    apply injective_power
    change commonProduct xs 140 * (-2 : Int) ^ total xs f =
      commonProduct xs 140 * (-2 : Int) ^ total xs g at h
    exact Int.eq_of_mul_eq_mul_left hn h
  · intro h
    rw [h]

theorem all_powers_iff (xs : List Coordinate) (f g : Choice) :
    (∀ k : Nat, 0 < k → tensorTrace xs f k = tensorTrace xs g k) ↔
      total xs f = total xs g := by
  constructor
  · intro h
    exact (detector xs f g).mp (h 140 (by decide))
  · intro h k _
    rw [tensor_formula, tensor_formula, h]

/-! ## Exact counting for a pair of words of any length -/

/-- Multiplicity and the two possible contributions to the score. -/
def rows : List (Nat × Int × Int) :=
  alternating.map fun p => (weight p, (score p false : Int), (score p true : Int))

theorem score_table : rows =
    [(1,0,0), (70,1,0), (105,0,0), (504,0,0), (630,0,0),
     (280,0,1), (210,1,0), (720,0,0)] := by
  decide +kernel

abbrev Pair := Bool × Bool

/-- Extend the distribution of the score difference by one coordinate. -/
def extend (b : Pair) (f : Int → Nat) (z : Int) : Nat :=
  (rows.map fun r =>
    let choose := fun t : Bool => if t then r.2.2 else r.2.1
    r.1 * f (z - (choose b.1 - choose b.2))).sum

theorem single_step (b : Pair) (f : Int → Nat) (z : Int) :
    extend b f z = if b.1 = b.2 then 2520 * f z
      else 280 * (f (z - 1) + 7 * f z + f (z + 1)) := by
  rcases b with ⟨a,b⟩
  cases a <;> cases b <;> simp [extend, score_table] <;> omega

def weightedCount : List Pair → Int → Nat
  | [], z => if z = 0 then 1 else 0
  | b :: bs, z => extend b (weightedCount bs) z

def distance : List Pair → Nat
  | [] => 0
  | b :: bs => if b.1 = b.2 then distance bs else distance bs + 1

/-- Coefficient of X^z in (X⁻¹ + 7 + X)^d. -/
def coeff : Nat → Int → Nat
  | 0, z => if z = 0 then 1 else 0
  | d + 1, z => coeff d (z - 1) + 7 * coeff d z + coeff d (z + 1)

theorem density_formula (bs : List Pair) (z : Int) :
    9 ^ distance bs * weightedCount bs z = 2520 ^ bs.length * coeff (distance bs) z := by
  induction bs generalizing z with
  | nil => simp [weightedCount, distance, coeff]
  | cons b bs ih =>
    rw [weightedCount, single_step, distance, List.length_cons, Nat.pow_succ]
    by_cases h : b.1 = b.2
    · rw [ite_eq_left h, ite_eq_left h]
      have hz := ih z
      grind
    · rw [ite_eq_right h, ite_eq_right h, Nat.pow_succ, coeff]
      have hz := ih z
      have hm := ih (z - 1)
      have hp := ih (z + 1)
      grind

theorem examples :
    coeff 1 0 = 7 ∧ coeff 2 0 = 51 ∧ coeff 3 0 = 385 ∧ coeff 4 0 = 2995 := by
  decide +kernel

end SubsetPairs
