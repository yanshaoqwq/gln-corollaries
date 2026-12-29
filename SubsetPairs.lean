/-!
# Matching two adjacent subset representations of S₇ and A₇

The proof uses only Lean's core library. The bridge from cycle types to places
of a number field is proved in the README, conditional on finite-image reciprocity.
-/

namespace SubsetPairs

/-- Enumerate nondecreasing lists of positive parts. The fuel bounds the length. -/
def parts : Nat → Nat → Nat → List (List Nat)
  | 0, _, n => if n = 0 then [[]] else []
  | k + 1, lo, n =>
    if n = 0 then [[]] else
      (List.range (n + 1)).flatMap fun x =>
        if lo ≤ x then (parts k x (n - x)).map (x :: ·) else []

/-- The list completed by the finite check below covers every sorted cycle type. -/
theorem covered (p : List Nat) (fuel lo n : Nat) (hlen : p.length ≤ fuel)
    (hpos : 0 < lo) (hlo : ∀ x ∈ p, lo ≤ x)
    (hsort : p.Pairwise (· ≤ ·)) (hsum : p.sum = n) :
    p ∈ parts fuel lo n := by
  induction p generalizing fuel lo n with
  | nil =>
    simp at hsum
    subst n
    cases fuel <;> simp [parts]
  | cons x xs ih =>
    simp only [List.length_cons] at hlen
    simp only [List.sum_cons] at hsum
    have hx := hlo x (by simp)
    have hxpos : 0 < x := by omega
    have hn : n ≠ 0 := by omega
    obtain ⟨hmin, htail⟩ := List.pairwise_cons.mp hsort
    cases fuel with
    | zero => omega
    | succ k =>
      rw [parts, ite_eq_right hn, List.mem_flatMap]
      refine ⟨x, List.mem_range.mpr (by omega), ?_⟩
      rw [ite_eq_left hx, List.mem_map]
      exact ⟨xs, ih k x (n - x) (by omega) hxpos hmin htail (by omega), rfl⟩

def types7 := parts 7 1 7

theorem all_types7 (p : List Nat) (hpos : ∀ x ∈ p, 0 < x)
    (hsort : p.Pairwise (· ≤ ·)) (hsum : p.sum = 7) : p ∈ types7 := by
  have bound (q : List Nat) (h : ∀ x ∈ q, 0 < x) : q.length ≤ q.sum := by
    induction q with
    | nil => simp
    | cons x xs ih =>
      have hx := h x (by simp)
      have ht := ih (fun y hy => h y (by simp [hy]))
      simp only [List.length_cons, List.sum_cons]
      omega
  exact covered p 7 1 7 (by have := bound p hpos; omega) (by decide) hpos hsort hsum

/-- Coefficient of u^j in the product of (1 + u^d) over cycles of length d. -/
def fixed : List Nat → Nat → Nat
  | [], j => if j = 0 then 1 else 0
  | d :: ds, j => fixed ds j + if d ≤ j then fixed ds (j - d) else 0

def trace (p : List Nat) (j : Nat) : Int :=
  (fixed p j : Int) - fixed p (j - 1)

def sameTrace (p : List Nat) : Bool := trace p 2 == trace p 3

/-- Raising a d-cycle to the kth power splits it into gcd(d,k) cycles. -/
def powerType (p : List Nat) (k : Nat) : List Nat :=
  p.flatMap fun d => List.replicate (Nat.gcd d k) (d / Nat.gcd d k)

def samePowers (p : List Nat) : Bool :=
  (List.range 14).all fun i => sameTrace (powerType p (i + 1))

/-- Removing one d-cycle divides the centralizer order by d times its multiplicity. -/
def centralizer : List Nat → Nat
  | [] => 1
  | d :: ds => d * (ds.count d + 1) * centralizer ds

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

def weight (p : List Nat) := factorial 7 / centralizer p

def mass (ps : List (List Nat)) := (ps.map weight).sum

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem ranks : trace [1,1,1,1,1,1,1] 2 = 14 ∧ trace [1,1,1,1,1,1,1] 3 = 14 := by
  decide +kernel

theorem distinct : trace [1,1,1,1,1,2] 2 = 6 ∧ trace [1,1,1,1,1,2] 3 = 4 := by
  decide +kernel

theorem matching_types : types7.filter sameTrace =
    [[1,1,1,1,1,1,1], [1,1,1,2,2], [1,1,5], [1,2,4], [7]] := by
  decide +kernel

theorem power_check : types7.all (fun p => sameTrace p == samePowers p) = true := by
  decide +kernel

theorem trace_criterion (p : List Nat) (hpos : ∀ x ∈ p, 0 < x)
    (hsort : p.Pairwise (· ≤ ·)) (hsum : p.sum = 7) :
    sameTrace p = samePowers p := by
  exact beq_iff_eq.mp (List.all_eq_true.mp power_check p (all_types7 p hpos hsort hsum))

theorem class_count : types7.length = 15 ∧ mass types7 = 5040 ∧
    mass (types7.filter samePowers) = 1960 := by
  decide +kernel

theorem density : 18 * mass (types7.filter samePowers) = 7 * mass types7 := by
  rw [class_count.2.2, class_count.2.1]

/-- Unnormalized inner product of two real-valued virtual characters. -/
def pairing (i j : Nat) : Int :=
  (types7.map fun p => (weight p : Int) * trace p i * trace p j).sum

theorem orthogonality : pairing 2 2 = 5040 ∧ pairing 3 3 = 5040 ∧ pairing 2 3 = 0 := by
  decide +kernel

theorem matching_weights : (types7.filter sameTrace).map weight = [1,105,504,630,720] := by
  decide +kernel

/-! ## Restriction to A₇

The sign of a permutation of seven letters is (-1)^(7 - number of cycles).
We retain S₇ class weights, including both A₇ classes of seven-cycles.
-/

def evenType (p : List Nat) : Bool := p.length % 2 == 1

def alternating := types7.filter evenType

def evenPairing (i j : Nat) : Int :=
  (alternating.map fun p => (weight p : Int) * trace p i * trace p j).sum

theorem even_orthogonality :
    evenPairing 2 2 = 2520 ∧ evenPairing 3 3 = 2520 ∧ evenPairing 2 3 = 0 := by
  decide +kernel

theorem even_table :
    alternating.map (fun p => (p, weight p, trace p 2, trace p 3)) =
      [([1,1,1,1,1,1,1],1,14,14), ([1,1,1,1,3],70,2,-1),
       ([1,1,1,2,2],105,2,2), ([1,1,5],504,-1,-1),
       ([1,2,4],630,0,0), ([1,3,3],280,-1,2),
       ([2,2,3],210,2,-1), ([7],720,0,0)] := by
  decide +kernel

def primeToThree (p : List Nat) : Bool := p.all (fun d => d % 3 != 0)

theorem even_criterion (p : List Nat) (hp : p ∈ alternating) :
    samePowers p = primeToThree p ∧ sameTrace p = primeToThree p := by
  have h : alternating.all (fun q =>
      (samePowers q == primeToThree q) && (sameTrace q == primeToThree q)) = true := by
    decide +kernel
  simpa using List.all_eq_true.mp h p hp

theorem even_count :
    mass alternating = 2520 ∧ mass (alternating.filter samePowers) = 1960 ∧
    mass (alternating.filter fun p => trace p 2 > trace p 3) = 280 ∧
    mass (alternating.filter fun p => trace p 2 < trace p 3) = 280 := by
  decide +kernel

theorem even_density : 9 * mass (alternating.filter samePowers) = 7 * mass alternating := by
  rw [even_count.1, even_count.2.1]

/-- The exceptional pair of eigenvalues has traces 2 (two ones) or -1
    (the primitive cube roots), and both pairs have trace 2 on cubes. -/
def expected (p : List Nat) (j k : Nat) : Int :=
  if k % 3 == 0 then 2 else trace p j

def exceptionalCheck (p : List Nat) : Bool :=
  ((trace p 2 == 2 && trace p 3 == -1) || (trace p 2 == -1 && trace p 3 == 2)) &&
  (List.range 14).all fun i =>
    let q := powerType p (i + 1)
    trace q 2 - trace q 3 == expected p 2 (i + 1) - expected p 3 (i + 1)

theorem exceptional (p : List Nat) (hp : p ∈ alternating) (h : primeToThree p = false) :
    exceptionalCheck p = true := by
  have test : (alternating.filter fun q => !(primeToThree q)).all exceptionalCheck = true := by
    decide +kernel
  exact List.all_eq_true.mp test p (List.mem_filter.mpr ⟨hp, by simp [h]⟩)

/-- The 140th power removes every prime-to-three part. Its trace never
    vanishes, even on a class with zero original trace. -/
theorem detecting_power :
    alternating.all (fun p =>
      let q := powerType p 140
      if primeToThree p then trace q 2 == 14 && trace q 3 == 14
      else trace q 2 == trace p 2 && trace q 3 == trace p 3) = true := by
  decide +kernel

/-- After cancelling the common binomial coefficient, equal dimensions for
    consecutive differences occur exactly at n = t² - 2, with t = n - 2j. -/
theorem equal_rank_test (n j t : Int) (ht : t = n - 2 * j) :
    (t + 1) * (j + 1) = (t - 1) * (n - j + 1) ↔ n + 2 = t * t := by
  grind

end SubsetPairs
