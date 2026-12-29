import SubsetPairs

/-!
# The point stabilizer A₆ in A₇

Adjoining the distinguished fixed letter sends the cycle list p to 1 :: p.
The rows for five-cycles include both halves of the split class.
-/

namespace PointStabilizer

open SubsetPairs

abbrev B (p : List Nat) : Int := trace p 1
abbrev C (p : List Nat) : Int := trace p 2
abbrev D (p : List Nat) : Int := trace p 3

theorem subset_differences (p : List Nat) :
    C p = (fixed p 2 : Int) - fixed p 1 ∧
    B p = (fixed p 1 : Int) - fixed p 0 ∧
    D p = (fixed p 3 : Int) - fixed p 2 := ⟨rfl, rfl, rfl⟩

/-! ## Restriction and cancellation, before any enumeration -/

theorem restriction (p : List Nat) (j : Nat) :
    trace (1 :: p) (j + 2) = trace p (j + 1) + trace p (j + 2) := by
  simp [trace, fixed]
  omega

theorem branching (p : List Nat) :
    trace (1 :: p) 2 = C p + B p ∧ trace (1 :: p) 3 = C p + D p :=
  ⟨(restriction p 0).trans (Int.add_comm _ _), restriction p 1⟩

theorem power_fix (p : List Nat) (k : Nat) :
    powerType (1 :: p) k = 1 :: powerType p k := by
  simp [powerType]

theorem power_gap (p : List Nat) (k : Nat) :
    trace (powerType (1 :: p) k) 2 - trace (powerType (1 :: p) k) 3 =
    B (powerType p k) - D (powerType p k) := by
  rw [power_fix, (branching _).1, (branching _).2]
  omega

def match5 (p : List Nat) : Bool := B p == D p

def powers5 (p : List Nat) : Bool :=
  (List.range 5).all fun i => match5 (powerType p (i + 1))

theorem cancel_trace (p : List Nat) : sameTrace (1 :: p) = match5 p := by
  rw [Bool.eq_iff_iff, sameTrace, match5, beq_iff_eq, beq_iff_eq,
    (branching p).1, (branching p).2]
  omega

/-! ## Classes and inner products -/

def types6 := parts 6 1 6
def even6 (p : List Nat) : Bool := p.length % 2 == 0
def alternating6 := types6.filter even6
def weight6 (p : List Nat) := factorial 6 / centralizer p
def mass6 (ps : List (List Nat)) := (ps.map weight6).sum

theorem parity (p : List Nat) : evenType (1 :: p) = even6 p := by
  rw [Bool.eq_iff_iff, evenType, even6, List.length_cons, beq_iff_eq, beq_iff_eq]
  omega

theorem all_types6 (p : List Nat) (hpos : ∀ d ∈ p, 0 < d)
    (hsort : p.Pairwise (· ≤ ·)) (hsum : p.sum = 6) : p ∈ types6 := by
  have bound (q : List Nat) (h : ∀ d ∈ q, 0 < d) : q.length ≤ q.sum := by
    induction q with
    | nil => simp
    | cons x xs ih =>
      have hx := h x (by simp)
      have ht := ih (fun d hd => h d (by simp [hd]))
      simp only [List.length_cons, List.sum_cons]
      omega
  exact covered p 6 1 6 (by have := bound p hpos; omega) (by decide) hpos hsort hsum

theorem all_even_types6 (p : List Nat) (hpos : ∀ d ∈ p, 0 < d)
    (hsort : p.Pairwise (· ≤ ·)) (hsum : p.sum = 6) (heven : even6 p = true) :
    p ∈ alternating6 :=
  List.mem_filter.mpr ⟨all_types6 p hpos hsort hsum, heven⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem enumeration :
    types6.Nodup ∧ types6.length = 11 ∧ alternating6.length = 6 ∧
    (∀ p ∈ types6, (∀ d ∈ p, 0 < d) ∧ p.Pairwise (· ≤ ·) ∧ p.sum = 6) := by
  decide +kernel

theorem degrees : C [1,1,1,1,1,1] = 9 ∧ B [1,1,1,1,1,1] = 5 ∧ D [1,1,1,1,1,1] = 5 := by
  decide +kernel

theorem table6 :
    alternating6.map (fun p => (p, weight6 p, C p, B p, D p)) =
      [([1,1,1,1,1,1], 1, 9, 5, 5),
       ([1,1,1,3], 40, 0, 2, -1),
       ([1,1,2,2], 45, 1, 1, 1),
       ([1,5], 144, -1, 0, 0),
       ([2,4], 90, 1, -1, -1),
       ([3,3], 40, 0, -1, 2)] := by
  decide +kernel

/-- Unnormalized real inner product on A₆. -/
def pairing6 (f g : List Nat → Int) : Int :=
  (alternating6.map fun p => (weight6 p : Int) * f p * g p).sum

theorem orthogonality6 :
    pairing6 C C = 360 ∧ pairing6 B B = 360 ∧ pairing6 D D = 360 ∧
    pairing6 C B = 0 ∧ pairing6 C D = 0 ∧ pairing6 B D = 0 := by
  decide +kernel

/-- Count the seven-letter permutations with one of their fixed letters marked. -/
theorem marked_classes :
    alternating.filter (fun p => p.contains 1) = alternating6.map (1 :: ·) ∧
    (∀ p ∈ alternating6, weight (1 :: p) * (p.count 1 + 1) = 7 * weight6 p) := by
  decide +kernel

/-! ## An arbitrary exponent reduces to one period -/

def period (p : List Nat) := p.foldr Nat.lcm 1

theorem part_dvd_period (p : List Nat) (d : Nat) (hd : d ∈ p) : d ∣ period p := by
  induction p with
  | nil => simp at hd
  | cons a p ih =>
    change d ∣ Nat.lcm a (period p)
    rcases List.mem_cons.mp hd with rfl | h
    · exact Nat.dvd_lcm_left _ _
    · exact Nat.dvd_trans (ih h) (Nat.dvd_lcm_right _ _)

theorem power_mod (p : List Nat) (k : Nat) :
    powerType p (k % period p) = powerType p k := by
  unfold powerType
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro d hd
  have e : Nat.gcd d (k % period p) = Nat.gcd d k := by
    rw [Nat.gcd_rec d (k % period p), Nat.mod_mod_of_dvd k (part_dvd_period p d hd),
        ← Nat.gcd_rec]
  rw [e]

theorem power_one (p : List Nat) : powerType p 1 = p := by
  induction p with
  | nil => rfl
  | cons x xs ih => simp [powerType] at ih ⊢

theorem period_check : ∀ p ∈ alternating6,
    (0 < period p ∧ period p ≤ 5) ∧
    (B p = D p ↔ primeToThree p = true) ∧
    (primeToThree p = true ↔ period p % 3 ≠ 0) ∧
    (B p = D p → ∀ k ∈ List.range (period p),
      B (powerType p k) = D (powerType p k)) := by
  decide +kernel

theorem all_powers (p : List Nat) (hp : p ∈ alternating6) :
    (∀ k : Nat, B (powerType p k) = D (powerType p k)) ↔ B p = D p := by
  constructor
  · intro h
    simpa only [power_one] using h 1
  · intro h k
    obtain ⟨⟨hpos, _⟩, _, _, hcheck⟩ := period_check p hp
    rw [← power_mod p k]
    exact hcheck h _ (List.mem_range.mpr (Nat.mod_lt k hpos))

/-! ## Remove the ordering convention on the cycles -/

theorem fixed_perm {p q : List Nat} (h : p.Perm q) (j : Nat) :
    fixed p j = fixed q j := by
  induction h generalizing j with
  | nil => rfl
  | cons x _ ih => simp only [fixed, ih]
  | swap x y p =>
    simp only [fixed, Nat.sub_right_comm j y x]
    repeat' first | omega | split
  | trans _ _ ih₁ ih₂ => exact (ih₁ j).trans (ih₂ j)

theorem trace_perm {p q : List Nat} (h : p.Perm q) (j : Nat) :
    trace p j = trace q j := by
  simp only [trace, fixed_perm h]

theorem sorted_mem (p : List Nat) (hpos : ∀ d ∈ p, 0 < d) (hsum : p.sum = 6)
    (heven : even6 p = true) : p.mergeSort (· ≤ ·) ∈ alternating6 := by
  let q := p.mergeSort (· ≤ ·)
  have perm : q.Perm p := List.mergeSort_perm _ _
  have sorted : q.Pairwise (· ≤ ·) := by
    have h := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by simp; omega) (by simp; omega) p
    simpa [q] using h
  have par : even6 q = even6 p := by simp only [even6, perm.length_eq]
  exact all_even_types6 q (fun d hd => hpos d (perm.mem_iff.mp hd))
    sorted (perm.sum_nat.trans hsum) (par.trans heven)

/-- No hypothesis on the order of the input cycles or bound on the power. -/
theorem criterion (p : List Nat) (hpos : ∀ d ∈ p, 0 < d) (hsum : p.sum = 6)
    (heven : even6 p = true) :
    (B p = D p ↔ primeToThree p = true) ∧
    ((∀ k : Nat, B (powerType p k) = D (powerType p k)) ↔ B p = D p) := by
  let q := p.mergeSort (· ≤ ·)
  have perm : q.Perm p := List.mergeSort_perm _ _
  have hq : q ∈ alternating6 := sorted_mem p hpos hsum heven
  have reg : primeToThree q = primeToThree p := perm.all_eq
  have pp (k : Nat) : (powerType q k).Perm (powerType p k) :=
    List.Perm.flatMap_right _ perm
  constructor
  · simpa only [B, D, trace_perm perm, reg] using (period_check q hq).2.1
  · simpa only [B, D, trace_perm perm, trace_perm (pp _)] using all_powers q hq

/-- The Newton tests in dimensions 5 and 14 give the same answer. -/
theorem finite_tests (p : List Nat) (hpos : ∀ d ∈ p, 0 < d) (hsum : p.sum = 6)
    (heven : even6 p = true) :
    powers5 p = match5 p ∧ samePowers (1 :: p) = match5 p := by
  have test (n : Nat) (hn : 0 < n) :
      ((List.range n).all fun i => match5 (powerType p (i + 1))) = match5 p := by
    rw [Bool.eq_iff_iff, List.all_eq_true]
    simp only [match5, beq_iff_eq]
    constructor
    · intro h
      simpa only [Nat.zero_add, power_one] using h 0 (List.mem_range.mpr hn)
    · intro h i _
      exact (criterion p hpos hsum heven).2.mpr h (i + 1)
  refine ⟨test 5 (by decide), ?_⟩
  simp only [samePowers, power_fix, cancel_trace]
  exact test 14 (by decide)

/-! ## Exact masses and the two exceptional even types -/

theorem matching_classes :
    alternating6.filter match5 = [[1,1,1,1,1,1], [1,1,2,2], [1,5], [2,4]] ∧
    (alternating6.filter match5).map weight6 = [1,45,144,90] := by
  decide +kernel

theorem counts :
    mass6 alternating6 = 360 ∧ mass6 (alternating6.filter match5) = 280 ∧
    mass6 (alternating6.filter powers5) = 280 := by
  decide +kernel

theorem density6 :
    9 * mass6 (alternating6.filter powers5) = 7 * mass6 alternating6 := by
  rw [counts.1, counts.2.2]

theorem transfer :
    mass alternating = 7 * mass6 alternating6 ∧
    mass (alternating.filter samePowers) = 7 * mass6 (alternating6.filter powers5) := by
  rw [even_count.1, even_count.2.1, counts.1, counts.2.2]
  decide

theorem exceptional_classes :
    alternating6.filter (fun p => !match5 p) = [[1,1,1,3], [3,3]] ∧
    mass6 (alternating6.filter fun p => B p > D p) = 40 ∧
    mass6 (alternating6.filter fun p => B p < D p) = 40 := by
  decide +kernel

theorem non_twist_witness :
    [1,1,1,3] ∈ alternating6 ∧ (B [1,1,1,3]).natAbs = 2 ∧ (D [1,1,1,3]).natAbs = 1 := by
  decide +kernel

def values (p : List Nat) := (B p, C p, D p)

theorem exceptional_powers (p : List Nat) (hp : p ∈ alternating6)
    (h : match5 p = false) (k : Nat) :
    (values p = (2,0,-1) ∨ values p = (-1,0,2)) ∧
    values (powerType p k) = if k % 3 = 0 then (5,9,5) else values p := by
  have check : ∀ q ∈ alternating6, match5 q = false →
      (values q = (2,0,-1) ∨ values q = (-1,0,2)) ∧ period q = 3 ∧
      (∀ r ∈ List.range 3, values (powerType q r) =
        if r = 0 then (5,9,5) else values q) := by
    decide +kernel
  obtain ⟨hv, ht, hr⟩ := check p hp h
  rw [← power_mod p k, ht]
  exact ⟨hv, hr _ (List.mem_range.mpr (Nat.mod_lt k (by decide)))⟩

theorem detecting_power6 : ∀ p ∈ alternating6,
    values (powerType p 20) = if primeToThree p then (5,9,5) else values p := by
  decide +kernel

/-! ## Full degree-five Euler polynomials -/

/-- Coefficients of det(1 - T g) in increasing order, specified by the
Newton identities with s k the trace of g^k. Indexing starts at zero. -/
def Newton5 (s : Nat → Int) (a : List Int) : Prop :=
  a.length = 6 ∧ a[0]?.getD 0 = 1 ∧
  ∀ i ∈ List.range 5, ((i + 1 : Nat) : Int) * a[i+1]?.getD 0 =
    -((List.range (i + 1)).map fun j => a[j]?.getD 0 * s (i + 1 - j)).sum

theorem newton_first {s : Nat → Int} {a : List Int} (h : Newton5 s a) :
    a[1]?.getD 0 = -s 1 := by
  simpa [List.range_succ, h.2.1] using h.2.2 0 (by decide)

theorem newton_unique {s : Nat → Int} {a b : List Int}
    (ha : Newton5 s a) (hb : Newton5 s b) : a = b := by
  have eq (k : Nat) (hk : k < 6) : a[k]?.getD 0 = b[k]?.getD 0 := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      cases k with
      | zero => exact ha.2.1.trans hb.2.1.symm
      | succ i =>
        have hi : i ∈ List.range 5 := List.mem_range.mpr (by omega)
        apply Int.eq_of_mul_eq_mul_left (a := ((i+1 : Nat) : Int)) (by omega)
        rw [ha.2.2 i hi, hb.2.2 i hi]
        congr 2
        apply List.map_congr_left
        intro j hj
        have hj' := List.mem_range.mp hj
        rw [ih j hj' (by omega)]
  apply List.ext_getElem (ha.1.trans hb.1.symm)
  intro i h₁ h₂
  simpa only [List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂, Option.getD_some]
    using eq i (by rw [← ha.1]; exact h₁)

/-- Generate a candidate list. The certificate below checks the equations
without division, so no assumption about rounding is needed. -/
def coefficients (s : Nat → Int) : Nat → List Int
  | 0 => [1]
  | i + 1 =>
    let a := coefficients s i
    let n := ((List.range (i+1)).map fun j => a[j]?.getD 0 * s (i+1-j)).sum
    a ++ [(-n) / ((i+1 : Nat) : Int)]

def euler5 (f : List Nat → Int) (p : List Nat) :=
  coefficients (fun k => f (powerType p k)) 5

theorem polynomial_check : ∀ p ∈ alternating6,
    Newton5 (fun k => B (powerType p k)) (euler5 B p) ∧
    Newton5 (fun k => D (powerType p k)) (euler5 D p) := by
  unfold Newton5
  decide +kernel

theorem euler_criterion (p : List Nat) (hp : p ∈ alternating6) :
    euler5 B p = euler5 D p ↔ primeToThree p = true := by
  obtain ⟨hb, hd⟩ := polynomial_check p hp
  rw [← (period_check p hp).2.1]
  constructor
  · intro h
    rw [h] at hb
    simpa only [power_one, Int.neg_inj] using (newton_first hb).symm.trans (newton_first hd)
  · intro h
    have hs : (fun k => B (powerType p k)) = (fun k => D (powerType p k)) :=
      funext ((all_powers p hp).mpr h)
    rw [hs] at hb
    exact newton_unique hb hd

theorem euler_density :
    9 * mass6 (alternating6.filter fun p => euler5 B p == euler5 D p) =
    7 * mass6 alternating6 := by
  decide +kernel

/-- The factorizations are (1-T³)(1-T)² and (1-T³)(1+T+T²). -/
theorem exceptional_polynomials :
    euler5 B [1,1,1,3] = [1,-2,1,-1,2,-1] ∧
    euler5 D [1,1,1,3] = [1,1,1,-1,-1,-1] ∧
    euler5 B [3,3] = euler5 D [1,1,1,3] ∧
    euler5 D [3,3] = euler5 B [1,1,1,3] := by
  decide +kernel

/-! ## A place of residue degree f corresponds to an f-cycle on seven letters -/

/-- Remove the marked fixed point after powering, then order the six-letter type. -/
def pointType (p : List Nat) (f : Nat) : List Nat :=
  ((powerType p f).erase 1).mergeSort (· ≤ ·)

theorem residue_types : ∀ p ∈ alternating, ∀ f ∈ p,
    let q := (powerType p f).erase 1
    1 ∈ powerType p f ∧ (∀ d ∈ q, 0 < d) ∧ q.sum = 6 ∧ even6 q = true ∧
    (primeToThree q = true ↔ primeToThree p = true ∨ 3 ∣ f) := by
  decide +kernel

theorem point_stabilizer_law (p : List Nat) (hp : p ∈ alternating)
    (f : Nat) (hf : f ∈ p) :
    (powerType p f).Perm (1 :: pointType p f) ∧
    (euler5 B (pointType p f) = euler5 D (pointType p f) ↔
      samePowers p = true ∨ 3 ∣ f) := by
  obtain ⟨hfix, hpos, hsum, heven, hreg⟩ := residue_types p hp f hf
  have perm : (pointType p f).Perm ((powerType p f).erase 1) := List.mergeSort_perm _ _
  have htype : pointType p f ∈ alternating6 := sorted_mem _ hpos hsum heven
  have hprime : primeToThree (pointType p f) = primeToThree ((powerType p f).erase 1) :=
    perm.all_eq
  constructor
  · exact (List.perm_cons_erase hfix).trans (List.Perm.cons 1 perm.symm)
  · rw [euler_criterion _ htype, (even_criterion p hp).1, hprime, hreg]

end PointStabilizer
