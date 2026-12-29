import SubsetPairs

/-!
# Trace matching and matching all power traces for products of the A₇ pair

A list of choices encodes two words, one letter from each word at each
position. A sample assigns one independent cycle type to each position.
All weights are unnormalized element counts. The power-trace criterion is
converted to a polynomial criterion by Newton identities in TraceGap.md.
-/

namespace TraceGap
open SubsetPairs

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

abbrev Row := List Nat
abbrev Choice := Bool × Bool
abbrev Entry := Choice × Row
abbrev Sample := List Entry

/-- The letter false selects χ₂ and true selects χ₃. -/
def value (b : Bool) (p : Row) : Int := trace p (if b then 3 else 2)

def live (p : Row) : Bool := trace p 2 != 0

/-- For the ordered pair (2,3), record the exponent of -2 in the trace ratio.
The two-zero case is neutral. -/
def direction (p : Row) : Int :=
  if trace p 2 = trace p 3 then 0 else if trace p 2 = 2 then 1 else -1

def orient (c : Choice) (j : Int) : Int :=
  if c.1 = c.2 then 0 else if c.1 then -j else j

def step (c : Choice) (p : Row) : Int := orient c (direction p)

def valid (xs : Sample) : Prop := ∀ x ∈ xs, x.2 ∈ alternating

def balance : Sample → Int
  | [] => 0
  | (c,p) :: xs => step c p + balance xs

def noZero (xs : Sample) : Bool := xs.all (fun x => live x.2)

def productTrace (side : Choice → Bool) (k : Nat) : Sample → Int
  | [] => 1
  | (c,p) :: xs => value (side c) (powerType p k) * productTrace side k xs

def agreeAt (k : Nat) (xs : Sample) : Prop :=
  productTrace Prod.fst k xs = productTrace Prod.snd k xs

def fullMatch (xs : Sample) : Prop := ∀ k : Nat, 0 < k → agreeAt k xs

/-! ## Single rows and all exponents -/

theorem row_masses :
    mass alternating = 2520 ∧
    mass (alternating.filter (fun p => !live p)) = 1350 ∧
    mass (alternating.filter live) = 1170 ∧
    mass (alternating.filter (fun p => direction p == 0)) = 1960 ∧
    mass (alternating.filter (fun p => live p && direction p == 0)) = 610 ∧
    mass (alternating.filter (fun p => live p && direction p == 1)) = 280 ∧
    mass (alternating.filter (fun p => live p && direction p == -1)) = 280 := by
  decide +kernel

theorem row_zeros (p : Row) (hp : p ∈ alternating) (b : Bool) :
    (value b (powerType p 1) = 0 ↔ live p = false) ∧
    value b (powerType p 140) ≠ 0 := by
  have check : alternating.all (fun q =>
      [false, true].all fun s => decide (
        (value s (powerType q 1) = 0 ↔ live q = false) ∧
        value s (powerType q 140) ≠ 0)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check p hp) b
    (by cases b <;> simp))

/-- Cross multiplication works even when both traces vanish. -/
def RatioStep (u j a b : Int) : Prop :=
  (j = 0 ∧ a = b) ∨ (j = 1 ∧ a = b * u) ∨ (j = -1 ∧ a * u = b)

instance (u j a b : Int) : Decidable (RatioStep u j a b) := by
  unfold RatioStep
  infer_instance

def factor (k : Nat) : Int := if k % 3 = 0 then 1 else -2

def rowRule (p : Row) (k : Nat) : Bool :=
  decide (RatioStep (factor k) (direction p)
    (trace (powerType p k) 2) (trace (powerType p k) 3))

/-- This period includes both the order of the permutation and the factor 3. -/
def period (p : Row) := 3 * p.prod

theorem period_check :
    alternating.all (fun p => 0 < period p &&
      (List.range (period p)).all (rowRule p)) = true := by
  decide +kernel

private theorem power_mod (p : Row) (k m : Nat) (h : ∀ d ∈ p, d ∣ m) :
    powerType p (k % m) = powerType p k := by
  induction p with
  | nil => rfl
  | cons d ds ih =>
    have hg : Nat.gcd d (k % m) = Nat.gcd d k := by
      rw [Nat.gcd_rec d (k % m), Nat.mod_mod_of_dvd k (h d (by simp)), ← Nat.gcd_rec]
    have ht := ih (fun e he => h e (by simp [he]))
    unfold powerType at *
    simp only [List.flatMap_cons, hg, ht]

private theorem divides_prod (p : Row) (d : Nat) (hd : d ∈ p) : d ∣ p.prod := by
  induction p with
  | nil => simp at hd
  | cons e es ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp hd with rfl | h
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih h) (Nat.dvd_mul_left _ _)

theorem all_exponents (p : Row) (hp : p ∈ alternating) (k : Nat) :
    RatioStep (factor k) (direction p)
      (trace (powerType p k) 2) (trace (powerType p k) 3) := by
  obtain ⟨hpos, htest⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp period_check p hp)
  have h := List.all_eq_true.mp htest (k % period p)
    (List.mem_range.mpr (Nat.mod_lt _ (of_decide_eq_true hpos)))
  have hdiv (d) (hd : d ∈ p) : d ∣ period p :=
    Nat.dvd_trans (divides_prod p d hd) (Nat.dvd_mul_left _ 3)
  have hf : factor (k % period p) = factor k := by
    unfold factor
    rw [Nat.mod_mod_of_dvd k (show 3 ∣ period p from Nat.dvd_mul_right _ _)]
  unfold rowRule at h
  rw [power_mod p k _ hdiv, hf] at h
  exact of_decide_eq_true h

theorem coordinate (c : Choice) (p : Row) (hp : p ∈ alternating) (k : Nat) :
    RatioStep (factor k) (step c p)
      (value c.1 (powerType p k)) (value c.2 (powerType p k)) := by
  have h := all_exponents p hp k
  obtain ⟨s,t⟩ := c
  cases s <;> cases t
  · exact Or.inl ⟨rfl, rfl⟩
  · exact h
  · change RatioStep (factor k) (-direction p) (trace (powerType p k) 3)
      (trace (powerType p k) 2)
    rcases h with ⟨hj,ha⟩ | ⟨hj,ha⟩ | ⟨hj,ha⟩
    · exact Or.inl ⟨by omega, ha.symm⟩
    · exact Or.inr (Or.inr ⟨by omega, ha.symm⟩)
    · exact Or.inr (Or.inl ⟨by omega, ha.symm⟩)
  · exact Or.inl ⟨rfl, rfl⟩

/-! ## Tensor products -/

private theorem valid_cons {x : Entry} {xs : Sample} (h : valid (x :: xs)) :
    x.2 ∈ alternating ∧ valid xs :=
  ⟨h x (by simp), fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

theorem zero_test (xs : Sample) (h : valid xs) (side : Choice → Bool) :
    (productTrace side 1 xs = 0 ↔ noZero xs = false) ∧
    productTrace side 140 xs ≠ 0 := by
  induction xs with
  | nil => simp [productTrace, noZero]
  | cons x xs ih =>
    obtain ⟨c,p⟩ := x
    obtain ⟨hp,ht⟩ := valid_cons h
    obtain ⟨h1,h140⟩ := row_zeros p hp (side c)
    obtain ⟨t1,t140⟩ := ih ht
    constructor
    · rw [productTrace, Int.mul_eq_zero, h1, t1]
      change _ ↔ (live p && noZero xs) = false
      cases live p <;> simp
    · exact Int.mul_ne_zero h140 t140

/-- Clearing the two powers separately avoids any division by traces. -/
def Ratio (u z a b : Int) : Prop :=
  ∃ m n : Nat, z = (m : Int) - n ∧ a * u ^ n = b * u ^ m

theorem RatioStep.toRatio {u j a b : Int} (h : RatioStep u j a b) :
    Ratio u j a b := by
  rcases h with ⟨rfl,ha⟩ | ⟨rfl,ha⟩ | ⟨rfl,ha⟩
  · exact ⟨0,0,rfl,by simp [ha]⟩
  · exact ⟨1,0,rfl,by simp [ha, Int.pow_one]⟩
  · exact ⟨0,1,rfl,by simp [ha, Int.pow_one]⟩

theorem Ratio.mul {u z w a b c d : Int} (h : Ratio u z a b) (g : Ratio u w c d) :
    Ratio u (z+w) (a*c) (b*d) := by
  obtain ⟨m,n,hz,hab⟩ := h
  obtain ⟨i,j,hw,hcd⟩ := g
  refine ⟨m+i,n+j,by omega,?_⟩
  rw [Int.pow_add, Int.pow_add]
  calc
    _ = (a * u^n) * (c * u^j) := by ac_rfl
    _ = (b * u^m) * (d * u^i) := by rw [hab, hcd]
    _ = _ := by ac_rfl

theorem tensor_ratio (xs : Sample) (h : valid xs) (k : Nat) :
    Ratio (factor k) (balance xs) (productTrace Prod.fst k xs)
      (productTrace Prod.snd k xs) := by
  induction xs with
  | nil => exact ⟨0,0,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨c,p⟩ := x
    obtain ⟨hp,ht⟩ := valid_cons h
    exact (coordinate c p hp k).toRatio.mul (ih ht)

theorem balanced_agree (xs : Sample) (h : valid xs) (hz : balance xs = 0)
    (k : Nat) : agreeAt k xs := by
  obtain ⟨m,n,hmn,he⟩ := tensor_ratio xs h k
  have hmn' : m = n := by omega
  subst m
  apply Int.eq_of_mul_eq_mul_right _ he
  rw [← Int.natAbs_ne_zero, Int.natAbs_pow]
  exact Nat.ne_of_gt (Nat.pow_pos (by unfold factor; split <;> decide))

private theorem neg_two_injective {m n : Nat} (h : (-2 : Int)^m = (-2 : Int)^n) :
    m = n := by
  have ha := congrArg Int.natAbs h
  rw [Int.natAbs_pow, Int.natAbs_pow] at ha
  change (2 : Nat)^m = 2^n at ha
  rcases Nat.lt_trichotomy m n with hlt | he | hgt
  · exact False.elim ((Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide) hlt)) ha)
  · exact he
  · exact False.elim ((Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide) hgt)) ha.symm)

private theorem detect (xs : Sample) (h : valid xs) (k : Nat) (hk : factor k = -2)
    (hn : productTrace Prod.fst k xs ≠ 0) (he : agreeAt k xs) : balance xs = 0 := by
  obtain ⟨m,n,hmn,hp⟩ := tensor_ratio xs h k
  unfold agreeAt at he
  rw [hk, ← he] at hp
  have := neg_two_injective (Int.eq_of_mul_eq_mul_left hn hp)
  omega

theorem ordinary_iff (xs : Sample) (h : valid xs) :
    agreeAt 1 xs ↔ noZero xs = false ∨ balance xs = 0 := by
  have left := (zero_test xs h Prod.fst).1
  have right := (zero_test xs h Prod.snd).1
  constructor
  · intro he
    by_cases hz : noZero xs = false
    · exact Or.inl hz
    · exact Or.inr (detect xs h 1 rfl (mt left.mp hz) he)
  · rintro (hz | hb)
    · exact (left.mpr hz).trans (right.mpr hz).symm
    · exact balanced_agree xs h hb 1

theorem detecting_iff (xs : Sample) (h : valid xs) :
    agreeAt 140 xs ↔ balance xs = 0 :=
  ⟨detect xs h 140 rfl (zero_test xs h Prod.fst).2, fun hz => balanced_agree xs h hz 140⟩

theorem full_iff (xs : Sample) (h : valid xs) :
    fullMatch xs ↔ balance xs = 0 :=
  ⟨fun ha => (detecting_iff xs h).mp (ha 140 (by decide)),
   fun hz k _ => balanced_agree xs h hz k⟩

theorem gap_iff (xs : Sample) (h : valid xs) :
    (agreeAt 1 xs ∧ ¬fullMatch xs) ↔ noZero xs = false ∧ balance xs ≠ 0 := by
  rw [ordinary_iff xs h, full_iff xs h]
  exact ⟨fun ⟨he,hb⟩ => ⟨he.resolve_right hb,hb⟩, fun ⟨hz,hb⟩ => ⟨Or.inl hz,hb⟩⟩

/-! ## Weighted sampling

`weighted cs test` sums products of class sizes over all samples for `cs`
accepted by `test`. No enumeration of the exponentially many samples is
needed in the proofs. -/

def rowSum (f : Row → Nat) : Nat := (alternating.map (fun p => weight p * f p)).sum

/-- The joint law includes the common-zero indicator and all three directions. -/
theorem joint_law (f : Int → Bool → Nat) :
    rowSum (fun p => f (direction p) (live p)) =
      610 * f 0 true + 280 * f 1 true + 280 * f (-1) true + 1350 * f 0 false := by
  have rows : alternating = [[1,1,1,1,1,1,1], [1,1,1,1,3], [1,1,1,2,2], [1,1,5],
      [1,2,4], [1,3,3], [2,2,3], [7]] := by decide +kernel
  unfold rowSum
  rw [rows]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  change 1 * f 0 true + (70 * f 1 true + (105 * f 0 true + (504 * f 0 true +
    (630 * f 0 false + (280 * f (-1) true + (210 * f 1 true +
    (720 * f 0 false + 0))))))) = _
  omega

private theorem rowSum_congr {f g : Row → Nat} (h : ∀ p ∈ alternating, f p = g p) :
    rowSum f = rowSum g :=
  congrArg List.sum (List.map_congr_left (fun p hp => congrArg (weight p * ·) (h p hp)))

private theorem rowSum_add (f g : Row → Nat) :
    rowSum (fun p => f p + g p) = rowSum f + rowSum g := by
  unfold rowSum
  induction alternating with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [Nat.mul_add]
    omega

def weighted : List Choice → (Sample → Bool) → Nat
  | [], test => (test []).toNat
  | c :: cs, test => rowSum (fun p => weighted cs (fun xs => test ((c,p) :: xs)))

private theorem weighted_add (cs : List Choice) (f g t : Sample → Bool)
    (h : ∀ xs, valid xs → (f xs).toNat + (g xs).toNat = (t xs).toNat) :
    weighted cs f + weighted cs g = weighted cs t := by
  induction cs generalizing f g t with
  | nil => exact h [] (by simp [valid])
  | cons c cs ih =>
    rw [weighted, weighted, weighted, ← rowSum_add]
    apply rowSum_congr
    intro p hp
    apply ih
    intro xs hx
    apply h
    intro x hmem
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact hp
    · exact hx x hm

private theorem weighted_false (cs : List Choice) :
    weighted cs (fun _ => false) = 0 := by
  have h := weighted_add cs (fun _ => false) (fun _ => false) (fun _ => false)
    (fun _ _ => rfl)
  omega

/-- Setting `nz` to true keeps only the samples without a zero. -/
def kept (nz : Bool) (xs : Sample) : Bool := !nz || noZero xs
def total (nz : Bool) : Nat := if nz then 1170 else 2520
def neutral (nz : Bool) : Nat := if nz then 610 else 1960

theorem transition (nz : Bool) (c : Choice) (f : Int → Nat) :
    rowSum (fun p => if !nz || live p then f (step c p) else 0) =
      if c.1 = c.2 then total nz * f 0 else
        neutral nz * f 0 + 280 * f 1 + 280 * f (-1) := by
  unfold step
  rw [joint_law (fun j l => if !nz || l then f (orient c j) else 0)]
  obtain ⟨s,t⟩ := c
  cases nz <;> cases s <;> cases t <;>
    simp [orient, total, neutral] <;> omega

private theorem kept_cons (nz : Bool) (c : Choice) (p : Row) (xs : Sample) :
    kept nz ((c,p) :: xs) = ((!nz || live p) && kept nz xs) := by
  cases nz <;> rfl

theorem kept_count (nz : Bool) (cs : List Choice) :
    weighted cs (kept nz) = total nz ^ cs.length := by
  induction cs with
  | nil => cases nz <;> rfl
  | cons c cs ih =>
    rw [weighted, List.length_cons, Nat.pow_succ, Nat.mul_comm, ← ih]
    refine Eq.trans ?_ (transition nz (false,false) (fun _ => weighted cs (kept nz)))
    apply rowSum_congr
    intro p _
    simp only [kept_cons]
    cases hl : (!nz || live p) <;> simp [weighted_false]

def hasZero (xs : Sample) := !noZero xs

theorem zero_count (cs : List Choice) :
    weighted cs hasZero = 2520 ^ cs.length - 1170 ^ cs.length := by
  have h := weighted_add cs hasZero (kept true) (kept false) (by
    intro xs _
    unfold hasZero kept
    cases noZero xs <;> rfl)
  rw [kept_count, kept_count] at h
  change weighted cs hasZero + 1170 ^ cs.length = 2520 ^ cs.length at h
  omega

/-! ## The distribution at every integer, for words of arbitrary length -/

def bucket (nz : Bool) (z : Int) (xs : Sample) : Bool :=
  kept nz xs && balance xs == z

theorem recurrence (nz : Bool) (c : Choice) (cs : List Choice) (z : Int) :
    weighted (c :: cs) (bucket nz z) =
      if c.1 = c.2 then total nz * weighted cs (bucket nz z) else
        neutral nz * weighted cs (bucket nz z) +
        280 * weighted cs (bucket nz (z-1)) + 280 * weighted cs (bucket nz (z+1)) := by
  have trans := transition nz c (fun j => weighted cs (bucket nz (z-j)))
  rw [Int.sub_zero, Int.sub_neg] at trans
  rw [weighted, ← trans]
  apply rowSum_congr
  intro p _
  have push (xs : Sample) :
      bucket nz z ((c,p) :: xs) = ((!nz || live p) && bucket nz (z - step c p) xs) := by
    have shift : (step c p + balance xs == z) = (balance xs == z - step c p) := by
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq, beq_iff_eq]
      omega
    simp only [bucket, kept_cons, balance, shift, Bool.and_assoc]
  simp only [push]
  cases hl : (!nz || live p) <;> simp [weighted_false]

def differences : List Choice → Nat
  | [] => 0
  | c :: cs => if c.1 = c.2 then differences cs else differences cs + 1

theorem differences_le (cs : List Choice) : differences cs ≤ cs.length := by
  induction cs with
  | nil => exact Nat.le_refl 0
  | cons c cs ih => rw [differences, List.length_cons]; split <;> omega

/-- Counts on just the differing coordinates. -/
def walk (nz : Bool) : Nat → Int → Nat
  | 0, z => if z = 0 then 1 else 0
  | d+1, z => neutral nz * walk nz d z +
      280 * walk nz d (z-1) + 280 * walk nz d (z+1)

theorem distribution (nz : Bool) (cs : List Choice) (z : Int) :
    weighted cs (bucket nz z) =
      total nz ^ (cs.length - differences cs) * walk nz (differences cs) z := by
  induction cs generalizing z with
  | nil =>
    by_cases hz : z = 0
    · subst z; cases nz <;> rfl
    · have he : ((0 : Int) == z) = false := by simp [Ne.symm hz]
      simp [weighted, bucket, balance, differences, walk, hz, he]
  | cons c cs ih =>
    rw [recurrence, List.length_cons, differences]
    have hd := differences_le cs
    split
    · rw [ih, show cs.length + 1 - differences cs = cs.length - differences cs + 1 by omega,
          Nat.pow_succ]
      ac_rfl
    · rw [ih, ih, ih, Nat.succ_sub_succ_eq_sub, walk]
      simp only [Nat.mul_add, Nat.mul_left_comm]

theorem nonzero_distribution (cs : List Choice) (z : Int) :
    weighted cs (fun xs => noZero xs && balance xs == z) =
      1170 ^ (cs.length - differences cs) * walk true (differences cs) z :=
  distribution true cs z

theorem zero_distribution (cs : List Choice) (z : Int) :
    weighted cs (fun xs => hasZero xs && balance xs == z) =
      2520 ^ (cs.length - differences cs) * walk false (differences cs) z -
      1170 ^ (cs.length - differences cs) * walk true (differences cs) z := by
  have h := weighted_add cs (fun xs => hasZero xs && balance xs == z)
    (bucket true z) (bucket false z) (by
      intro xs _
      unfold hasZero bucket kept
      cases noZero xs <;> cases (balance xs == z) <;> rfl)
  rw [distribution, distribution] at h
  exact Nat.eq_sub_of_add_eq h

/-! ## Exact numerator formulas over the common denominator 2520^r -/

def testAt (k : Nat) (xs : Sample) : Bool :=
  productTrace Prod.fst k xs == productTrace Prod.snd k xs

theorem testAt_iff (k : Nat) (xs : Sample) : testAt k xs = true ↔ agreeAt k xs :=
  beq_iff_eq

theorem test_full (xs : Sample) (h : valid xs) : testAt 140 xs = true ↔ fullMatch xs := by
  rw [testAt_iff, detecting_iff xs h, full_iff xs h]

theorem trace_count (cs : List Choice) :
    weighted cs (testAt 1) = 2520 ^ cs.length - 1170 ^ cs.length +
      1170 ^ (cs.length - differences cs) * walk true (differences cs) 0 := by
  have h := weighted_add cs hasZero (bucket true 0) (testAt 1) (by
    intro xs hx
    have ht : testAt 1 xs = (!noZero xs || balance xs == 0) := by
      apply Bool.eq_iff_iff.mpr
      rw [testAt_iff, ordinary_iff xs hx]
      simp
    rw [ht]
    unfold hasZero bucket kept
    cases noZero xs <;> cases (balance xs == 0) <;> rfl)
  rw [← h, zero_count, distribution]
  rfl

theorem full_count (cs : List Choice) :
    weighted cs (testAt 140) =
      2520 ^ (cs.length - differences cs) * walk false (differences cs) 0 := by
  have h := weighted_add cs (fun _ => false) (testAt 140) (bucket false 0) (by
    intro xs hx
    have ht : testAt 140 xs = (balance xs == 0) := by
      apply Bool.eq_iff_iff.mpr
      rw [testAt_iff, detecting_iff xs hx, beq_iff_eq]
    rw [ht]
    simp [bucket, kept])
  rw [weighted_false, Nat.zero_add, distribution] at h
  exact h

def gapTest (xs : Sample) := testAt 1 xs && !testAt 140 xs

theorem gapTest_iff (xs : Sample) (h : valid xs) :
    gapTest xs = true ↔ agreeAt 1 xs ∧ ¬fullMatch xs := by
  rw [← testAt_iff, ← test_full xs h]
  simp [gapTest]

theorem gap_add_full (cs : List Choice) :
    weighted cs gapTest + weighted cs (testAt 140) = weighted cs (testAt 1) := by
  exact weighted_add cs gapTest (testAt 140) (testAt 1) (by
    intro xs hx
    have himp (ht : testAt 140 xs = true) : testAt 1 xs = true :=
      (testAt_iff _ _).mpr ((test_full xs hx).mp ht 1 (by decide))
    unfold gapTest
    cases he : testAt 140 xs
    · simp
    · rw [himp he]; rfl)

theorem gap_count (cs : List Choice) :
    weighted cs gapTest =
      (2520 ^ cs.length - 1170 ^ cs.length +
        1170 ^ (cs.length - differences cs) * walk true (differences cs) 0) -
      2520 ^ (cs.length - differences cs) * walk false (differences cs) 0 := by
  have h := gap_add_full cs
  rw [full_count, trace_count] at h
  omega

/-! ## Quantitative separation in integer arithmetic

The two central coefficients of the unrestricted walk satisfy a closed
recursion. This gives a uniform upper bound on the full matching probability
without real analysis. -/

private def coeff (n : Nat) (j : Int) : Int := walk false n j

private theorem coeff_next (n : Nat) (j : Int) :
    coeff (n+1) j = 1960 * coeff n j + 280 * coeff n (j-1) + 280 * coeff n (j+1) := by
  unfold coeff
  rw [walk]
  simp only [Int.natCast_add, Int.natCast_mul]
  rfl

/-- Coefficient form of the product rule for the Laurent polynomial. -/
private theorem mark_step (n : Nat) (j : Int) :
    j * coeff (n+1) j = ((n : Int)+1) * 280 * (coeff n (j-1) - coeff n (j+1)) := by
  induction n generalizing j with
  | zero =>
    rw [coeff_next]
    simp only [coeff, walk]
    split <;> split <;> split <;> simp_all <;> omega
  | succ n ih =>
    have h₀ := ih j
    have h₁ := ih (j-1)
    have h₂ := ih (j+1)
    rw [coeff_next (n+1)]
    rw [Int.natCast_succ]
    have e₁ := coeff_next n (j-1)
    have e₂ := coeff_next n (j+1)
    grind

private theorem first_next (n : Nat) :
    (n+2) * walk false (n+1) 1 =
      (n+1) * (1960 * walk false n 1 + 560 * walk false n 0) := by
  have h := mark_step n 1
  have e := coeff_next n 1
  change 1 * coeff (n+1) 1 = ((n : Int)+1) * 280 * (coeff n 0 - coeff n 2) at h
  change coeff (n+1) 1 = 1960 * coeff n 1 + 280 * coeff n 0 + 280 * coeff n 2 at e
  apply Int.ofNat_inj.mp
  simp only [Int.natCast_add, Int.natCast_mul]
  change ((n : Int)+2) * coeff (n+1) 1 =
    ((n : Int)+1) * (1960 * coeff n 1 + 560 * coeff n 0)
  grind

private theorem reflect_walk (n : Nat) (j : Int) :
    walk false n (-j) = walk false n j := by
  induction n generalizing j with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk, walk, show -j-1 = -(j+1) by omega, show -j+1 = -(j-1) by omega,
        ih, ih, ih]
    omega

private theorem center_next (n : Nat) :
    walk false (n+1) 0 = 1960 * walk false n 0 + 560 * walk false n 1 := by
  rw [walk, Int.zero_sub, Int.zero_add, reflect_walk]
  unfold neutral
  simp
  omega

private theorem neighbor_bound (n : Nat) :
    (4*n+9) * walk false n 1 ≤ 4*n * walk false n 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    let a := walk false n 0
    let b := walk false n 1
    have hba : b ≤ a := Nat.le_of_mul_le_mul_left
      (Nat.le_trans ih (Nat.mul_le_mul_right _ (show 4*n ≤ 4*n+9 by omega))) (by omega)
    have aux : (4*n+13) * (1960*b + 560*a) ≤ 4*(n+2) * (1960*a + 560*b) := by
      have h : (4*n+13) * (1960*b + 560*a) + 1400 * (4*n*a) + 8400*a =
          4*(n+2) * (1960*a + 560*b) + 1400 * ((4*n+9)*b) + 8400*b := by grind
      change (4*n+9)*b ≤ 4*n*a at ih
      omega
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n+2 by omega)
    calc
      _ = (4*n+13) * ((n+2) * walk false (n+1) 1) := by grind
      _ = (n+1) * ((4*n+13) * (1960*b + 560*a)) := by rw [first_next]; unfold a b; ac_rfl
      _ ≤ (n+1) * (4*(n+2) * (1960*a + 560*b)) := Nat.mul_le_mul_left _ aux
      _ = _ := by rw [center_next]; unfold a b; grind

private theorem center_ratio (n : Nat) :
    (4*n+9) * walk false (n+1) 0 ≤ 2520 * (4*n+7) * walk false n 0 := by
  rw [center_next]
  calc
    _ = (4*n+9) * (1960 * walk false n 0) + 560 * ((4*n+9) * walk false n 1) := by grind
    _ ≤ (4*n+9) * (1960 * walk false n 0) + 560 * (4*n * walk false n 0) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (neighbor_bound n)) _
    _ = _ := by grind

theorem return_bound (n : Nat) :
    (n+2) * (walk false n 0)^2 ≤ 2 * (2520^n)^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h : (n+3) * (4*n+7)^2 ≤ (n+2) * (4*n+9)^2 := by
      have he : (n+3) * (4*n+7)^2 + 8*n + 15 = (n+2) * (4*n+9)^2 := by grind
      omega
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (4*n+9)^2 from Nat.pow_pos (by omega))
    calc
      _ = (n+3) * ((4*n+9) * walk false (n+1) 0)^2 := by grind
      _ ≤ (n+3) * (2520 * (4*n+7) * walk false n 0)^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (center_ratio n) _)
      _ = ((n+3) * (4*n+7)^2) * (2520 * walk false n 0)^2 := by grind
      _ ≤ ((n+2) * (4*n+9)^2) * (2520 * walk false n 0)^2 := Nat.mul_le_mul_right _ h
      _ = (4*n+9)^2 * 2520^2 * ((n+2) * (walk false n 0)^2) := by grind
      _ ≤ (4*n+9)^2 * 2520^2 * (2 * (2520^n)^2) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [Nat.pow_succ 2520 n]; grind

theorem full_bound (cs : List Choice) :
    (differences cs + 2) * (weighted cs (testAt 140))^2 ≤ 2 * (2520^cs.length)^2 := by
  have hp := Nat.pow_add 2520 (cs.length - differences cs) (differences cs)
  rw [Nat.sub_add_cancel (differences_le cs)] at hp
  rw [full_count]
  calc
    _ = (2520^(cs.length - differences cs))^2 *
        ((differences cs + 2) * (walk false (differences cs) 0)^2) := by
      rw [Nat.mul_pow]; ac_rfl
    _ ≤ (2520^(cs.length - differences cs))^2 * (2 * (2520^differences cs)^2) :=
      Nat.mul_le_mul_left _ (return_bound _)
    _ = _ := by rw [hp, Nat.mul_pow]; ac_rfl

private theorem decay (n : Nat) : (n+1) * 1170^n ≤ 2520^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ 1170, Nat.pow_succ 2520]
    calc
      _ = ((n+2)*1170) * 1170^n := by ac_rfl
      _ ≤ ((n+1)*2520) * 1170^n := Nat.mul_le_mul_right _ (by omega)
      _ = ((n+1)*1170^n) * 2520 := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ ih

/-- For any positive m and d ≥ 8m², at least 1 - 1/m of the tuples
match in ordinary trace alone. In particular this applies when r = d. -/
theorem asymptotic_separation (m : Nat) (cs : List Choice) (hd : 8*m^2 ≤ differences cs) :
    m * 2520^cs.length ≤ m * weighted cs gapTest + 2520^cs.length := by
  have hf : 2*m * weighted cs (testAt 140) ≤ 2520^cs.length := by
    have hs : 2 * (2*m * weighted cs (testAt 140))^2 ≤ 2 * (2520^cs.length)^2 := by
      calc
        _ = (8*m^2) * (weighted cs (testAt 140))^2 := by grind
        _ ≤ (differences cs + 2) * (weighted cs (testAt 140))^2 :=
          Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := full_bound cs
    apply Nat.le_of_not_gt
    intro he
    have hlt := Nat.mul_self_lt_mul_self he
    rw [← Nat.pow_two, ← Nat.pow_two] at hlt
    omega
  have ht : 2*m * 1170^cs.length ≤ 2520^cs.length := by
    have := Nat.le_self_pow (show 2 ≠ 0 by decide) m
    have := differences_le cs
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (decay _)
  have h : 2520^cs.length ≤ weighted cs gapTest + weighted cs (testAt 140) + 1170^cs.length := by
    rw [gap_add_full, trace_count]
    omega
  have h' := Nat.mul_le_mul_left (2*m) h
  simp only [Nat.mul_add, Nat.mul_assoc] at h' hf ht
  omega

end TraceGap
