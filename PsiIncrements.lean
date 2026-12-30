import Init

/-!
# Finite increment estimates for the infinite-height Chebyshev model

This file isolates finite algebra from Theorems B and C of the companion
manuscript. A coefficient bound of two gives uniqueness of Fourier
collisions, and hence an exact diagonal energy identity for a finite Fourier
support. A separate list lemma adds exceptional increments when every term
has the local cap coming from a cosine increment.

No zero ordinates, trigonometric functions, limits, densities, or analytic
estimates are introduced here. Those are inputs to the manuscript. The
formalized statements are the finite combinatorial and ordered-field steps
used after those inputs have supplied their bounds.
-/

set_option autoImplicit false

namespace PsiIncrements

open Std Lean.Grind
open Semiring CommSemiring OrderedAdd OrderedRing Field.IsOrdered

attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [Field R]

/-! ## Finite Fourier support and restricted relations -/

/-- A finite sum which retains the order and multiplicity of a list. -/
def total {alpha : Type} (xs : List alpha) (f : alpha -> R) : R :=
  xs.foldr (fun x s => f x + s) 0

@[simp] private theorem total_nil {alpha : Type} (f : alpha -> R) :
    total [] f = 0 := rfl

@[simp] private theorem total_cons {alpha : Type} (x : alpha) (xs : List alpha)
    (f : alpha -> R) : total (x :: xs) f = f x + total xs f := rfl

private theorem total_congr {alpha : Type} {xs : List alpha} {f g : alpha -> R}
    (h : forall x, List.Mem x xs -> f x = g x) : total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [total_cons, total_cons]
    rw [h x List.mem_cons_self]
    rw [ih]
    intro y hy
    exact h y (List.mem_cons_of_mem x hy)

private theorem total_zero {alpha : Type} (xs : List alpha) :
    total xs (fun _ => (0 : R)) = (0 : R) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [total_cons, ih]
    grind

/-- A frequency map for integer coefficient vectors.

In the manuscript, `eval` is the real linear combination of the retained
ordinates. The two displayed laws are the only algebraic properties needed
by the finite collision proof. -/
structure FrequencyMap (n : Nat) (S : Type) [Sub S] [Zero S] where
  eval : (Fin n -> Int) -> S
  sub_rule : forall k l, eval (fun i => k i - l i) = eval k - eval l
  zero_rule : eval (fun _ => 0) = 0

def frequency {n : Nat} (F : FrequencyMap n R) (k : Fin n -> Int) : R :=
  F.eval k

/-- Every coordinate of `k` lies in the displayed integer interval. -/
def CoefficientBound {n : Nat} (k : Fin n -> Int) (m : Nat) : Prop :=
  forall i, -(m : Int) <= k i /\ k i <= (m : Int)

/-- No nonzero relation with coefficient size at most `m` occurs. -/
def RestrictedIndependent {n : Nat} (F : FrequencyMap n R) (m : Nat) : Prop :=
  forall k : Fin n -> Int, CoefficientBound k m ->
    frequency F k = 0 -> forall i, k i = 0

private theorem frequency_sub {n : Nat} (F : FrequencyMap n R)
    (k l : Fin n -> Int) :
    frequency F (fun i => k i - l i) = frequency F k - frequency F l :=
  F.sub_rule k l

private theorem frequency_zero {n : Nat} (F : FrequencyMap n R) :
    frequency F (fun _ => 0) = 0 := F.zero_rule

private theorem coefficient_difference_bound {n : Nat}
    {k l : Fin n -> Int} (hk : CoefficientBound k 1)
    (hl : CoefficientBound l 1) : CoefficientBound (fun i => k i - l i) 2 := by
  intro i
  have hk' := hk i
  have hl' := hl i
  change -(2 : Int) <= k i - l i /\ k i - l i <= (2 : Int)
  constructor <;> omega

/-- A collision between two coefficient-one words is diagonal.

The difference of two words has coefficient size at most two, which is the
finite form of the dissociation step used in the moment expansion. -/
theorem collision_unique {n : Nat} {F : FrequencyMap n R}
    (hInd : RestrictedIndependent F 2)
    {k l : Fin n -> Int} (hk : CoefficientBound k 1)
    (hl : CoefficientBound l 1)
    (hfreq : frequency F k = frequency F l) : k = l := by
  have hd : CoefficientBound (fun i => k i - l i) 2 :=
    coefficient_difference_bound hk hl
  have hz : frequency F (fun i => k i - l i) = 0 := by
    rw [frequency_sub, hfreq]
    grind
  have hzero := hInd (fun i => k i - l i) hd hz
  funext i
  have hi := hzero i
  omega

/-- The relation predicate is equivalent to equality on a bounded support. -/
theorem collision_iff_diagonal {n : Nat} {F : FrequencyMap n R}
    (hInd : RestrictedIndependent F 2)
    {k l : Fin n -> Int} (hk : CoefficientBound k 1)
    (hl : CoefficientBound l 1) :
    frequency F (fun i => k i - l i) = 0 <-> k = l := by
  constructor
  · intro h
    have hd : CoefficientBound (fun i => k i - l i) 2 :=
      coefficient_difference_bound hk hl
    have hzero := hInd (fun i => k i - l i) hd h
    funext i
    have hi := hzero i
    omega
  · intro h
    subst l
    simpa using frequency_zero F

/-! The energy definition needs equality in the target to be decidable.
This is an explicit finite computation interface, not an analytic conclusion. -/

variable [DecidableEq R]

/-- The finite Fourier energy keeps exactly the zero-frequency pairs. -/
def relationEnergy {n : Nat} (F : FrequencyMap n R)
    (ks : List (Fin n -> Int)) (c : (Fin n -> Int) -> R) : R :=
  total ks (fun k => total ks (fun l =>
    if frequency F (fun i => k i - l i) = 0
    then c k * c l else 0))

omit [DecidableEq R] in
private theorem total_eq_single {alpha : Type} [DecidableEq alpha]
    (ks : List alpha) (nd : ks.Nodup) {k : alpha} (hk : List.Mem k ks)
    (c : alpha -> R) :
    total ks (fun l => if k = l then c k * c l else 0) = c k * c k := by
  induction ks with
  | nil => cases hk
  | cons x xs ih =>
    have nd' := List.nodup_cons.mp nd
    by_cases hkx : k = x
    · subst x
      have hnot : List.Mem k xs -> False := nd'.1
      have htail : total xs (fun l => if k = l then c k * c l else 0) = 0 := by
        calc
          total xs (fun l => if k = l then c k * c l else 0) =
              total xs (fun _ => 0) := by
            apply total_congr
            intro y hy
            have hne : Not (k = y) := by
              intro h
              subst y
              exact hnot hy
            rw [ite_eq_right hne]
          _ = 0 := total_zero xs
      rw [total_cons, ite_eq_left (by rfl), htail]
      grind
    · rw [total_cons, ite_eq_right hkx]
      have htail := ih nd'.2 ((List.mem_cons.mp hk).resolve_left hkx)
      grind

private theorem inner_energy_diag {n : Nat} {F : FrequencyMap n R}
    (ks : List (Fin n -> Int)) (nd : ks.Nodup)
    {k : Fin n -> Int} (hk : List.Mem k ks)
    (hSep : forall a b, List.Mem a ks -> List.Mem b ks ->
      frequency F (fun i => a i - b i) = 0 -> a = b)
    (c : (Fin n -> Int) -> R) [DecidableEq (Fin n -> Int)] :
    total ks (fun l =>
      if frequency F (fun i => k i - l i) = 0
      then c k * c l else 0) = c k * c k := by
  have hc : total ks (fun l =>
      if frequency F (fun i => k i - l i) = 0
      then c k * c l else 0) =
      total ks (fun l => if k = l then c k * c l else 0) := by
    apply total_congr
    intro l hl
    by_cases hr : frequency F (fun i => k i - l i) = 0
    · have heq := hSep k l hk hl hr
      subst l
      simp [frequency_zero F]
    · have hne : Not (k = l) := by
        intro heq
        subst l
        apply hr
        simpa using frequency_zero F
      simp [hr, hne]
  rw [hc]
  exact total_eq_single ks nd hk c

private theorem relation_energy_congr {n : Nat} {F : FrequencyMap n R}
    (ks : List (Fin n -> Int)) (nd : ks.Nodup)
    (hSep : forall a b, List.Mem a ks -> List.Mem b ks ->
      frequency F (fun i => a i - b i) = 0 -> a = b)
    (c : (Fin n -> Int) -> R) [DecidableEq (Fin n -> Int)] :
    relationEnergy F ks c = total ks (fun k => c k * c k) := by
  unfold relationEnergy
  apply total_congr
  intro k hk
  exact inner_energy_diag ks nd hk hSep c

/-- Exact finite diagonal energy under coefficient-two independence.

This is the reusable moment-combinatorics statement. After a Fourier
expansion, `c k * c l` is an off-diagonal contribution precisely when the
coefficient difference has zero frequency. -/
theorem diagonal_energy {n : Nat} {F : FrequencyMap n R}
    (hInd : RestrictedIndependent F 2)
    (ks : List (Fin n -> Int)) (nd : ks.Nodup)
    (bound : forall k, List.Mem k ks -> CoefficientBound k 1)
    (c : (Fin n -> Int) -> R) [DecidableEq (Fin n -> Int)] :
    relationEnergy F ks c = total ks (fun k => c k * c k) := by
  exact relation_energy_congr ks nd (fun a b ha hb hr =>
    collision_unique hInd (bound a ha) (bound b hb) (by
      have hdiff := hr
      rw [frequency_sub] at hdiff
      grind)) c

/-! ## A sharp finite exceptional-increment bound -/

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]
  [OrderedRing R] [DecidableLE R]

/-- The local cap used for one cosine increment. -/
def incrementCap (h q : R) : R := if h * q <= 2 then h * q else 2

omit [DecidableEq R] in
private theorem incrementCap_nonneg {h q : R} (hh : 0 <= h) (hq : 0 <= q) :
    0 <= incrementCap h q := by
  have hprod : 0 <= h * q := mul_nonneg hh hq
  unfold incrementCap
  split <;> grind

/-- The finite sum of the local caps `A / gamma * min (h * gamma) 2`. -/
def exceptionalEnvelope (heights : List Nat) (h A : R) : R :=
  total heights (fun q => (A / (q : R)) * incrementCap h (q : R))

/-- The signed exceptional increment assembled from finitely many terms. -/
def exceptionalIncrement (heights : List Nat) (amplitude delta : Nat -> R) : R :=
  total heights (fun q => amplitude q * delta q)

omit [DecidableEq R] [DecidableLE R] in
private theorem total_two_sided {alpha : Type} {xs : List alpha}
    {f bound : alpha -> R}
    (h : forall x, List.Mem x xs -> -bound x <= f x /\ f x <= bound x) :
    -total xs bound <= total xs f /\ total xs f <= total xs bound := by
  induction xs with
  | nil => simp [total]; grind
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [total_cons]
    constructor <;> grind

omit [DecidableEq R] [DecidableLE R] in
private theorem local_product_bound {a A d q g : R}
    (ha : 0 <= a) (haA : a <= A / g) (hq : 0 <= q)
    (hd : -q <= d /\ d <= q) :
    -(A / g) * q <= a * d /\ a * d <= (A / g) * q := by
  have hleft := mul_le_mul_of_nonneg_left hd.1 ha
  have hright := mul_le_mul_of_nonneg_left hd.2 ha
  have hscale := mul_le_mul_of_nonneg_right haA hq
  have hnegscale : -(A / g) * q <= a * (-q) := by
    have hreverse := mul_le_mul_of_nonpos_right haA (by grind : -q <= 0)
    grind
  constructor
  · exact le_trans hnegscale hleft
  · exact le_trans hright hscale

omit [DecidableEq R] in
/-- Sum of the per-term amplitude and increment bounds.

For a height `q`, assume the amplitude is at most `A/q` and the increment
has magnitude at most `incrementCap h q`. The conclusion is the precise
finite sum used for the exceptional part of equation (7), including the
bounded large-increment cap. -/
theorem exceptional_increment_bound
    (heights : List Nat) (amplitude delta : Nat -> R) (h A : R)
    (positive : forall q, List.Mem q heights -> 0 < (q : R))
    (amp_nonneg : forall q, List.Mem q heights -> 0 <= amplitude q)
    (amp_bound : forall q, List.Mem q heights -> amplitude q <= A / (q : R))
    (hh : 0 <= h)
    (delta_bound : forall q, List.Mem q heights ->
      -incrementCap h (q : R) <= delta q /\
        delta q <= incrementCap h (q : R)) :
    -exceptionalEnvelope heights h A <=
        exceptionalIncrement heights amplitude delta /\
      exceptionalIncrement heights amplitude delta <=
        exceptionalEnvelope heights h A := by
  unfold exceptionalIncrement exceptionalEnvelope
  have hterm : forall q, List.Mem q heights ->
      -((A / (q : R)) * incrementCap h (q : R)) <=
        amplitude q * delta q /\
      amplitude q * delta q <=
        (A / (q : R)) * incrementCap h (q : R) := by
    intro q hq
    have hp : 0 <= (q : R) := by have := positive q hq; grind
    have hlocal := local_product_bound (amp_nonneg q hq) (amp_bound q hq)
      (incrementCap_nonneg hh hp) (delta_bound q hq)
    constructor <;> grind
  exact total_two_sided (fun q hq => hterm q hq)

end PsiIncrements
