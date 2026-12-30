import Init

/-!
# Simultaneous radicals at primitive integral points

Finite steps in §§1–4 of the manuscript. The parameter degree is a natural
number. Targets, logarithms and box coordinates may be taken in any linearly
ordered field. The interpolation calculation works over an arbitrary field.

Finite parts of Theorem 2 include the image count `primitive_outputs` and
`binary_form_bounds` from (11). The plan in `uniform_constants` depends
only on the degrees and the assigned orders. For Theorem 1 see
`three_radicals`, `triple_window`, `triple_scale` and `triple_converse`.
The arithmetic estimates, generic interpolation and real map belong
to the written argument.
-/

set_option autoImplicit false

namespace RadicalLimits

open Std Lean.Grind
open Semiring CommSemiring OrderedAdd OrderedRing Field.IsOrdered
attribute [local instance] Semiring.natCast

universe u v
variable {R : Type u} {ι : Type v}

/-! ## Rounding the targets and counting the conditions -/

section Targets
variable [Field R]

/-- A sum over the forms, with one entry for each occurrence in the list. -/
def total (rows : List ι) (f : ι → R) : R :=
  rows.foldr (fun i s => f i + s) 0

@[simp] private theorem total_nil (f : ι → R) : total [] f = 0 := rfl
@[simp] private theorem total_cons (i : ι) (is : List ι) (f : ι → R) :
    total (i :: is) f = f i + total is f := rfl

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- The closed target region of Theorem 2, including positivity of the degrees. -/
def Admissible (rows : List ι) (h : ι → Nat) (x : ι → R) : Prop :=
  (∀ i ∈ rows, 0 < h i ∧ 0 ≤ x i ∧ x i ≤ (h i : R)) ∧
  total rows (fun i => (h i : R) - x i) ≤ 2

/-- Degree of the reduced pullback. Each of the h fibers has one assigned
point when k is positive and d - k other points. -/
def reduced (d h k : Nat) : Nat := h * (d - (k - 1))

/-- Count once per distinct point, including the case of no assignment. -/
theorem fiber_count {d h k : Nat} (hk : k ≤ d) :
    reduced d h k = h * (d - k + if k = 0 then 0 else 1) := by
  unfold reduced
  congr 1
  split <;> omega

variable [DecidableLE R]

/-- Search downward for the largest allowed order. This bounded search
needs no floor operation on the field. -/
private def lastOrder (a y : R) : Nat → Nat
  | 0 => 0
  | n+1 => if a * ((n : R) + 1) ≤ y then n+1 else lastOrder a y n

omit [OrderedRing R] in
private theorem lastOrder_spec {a y : R} (hy : 0 ≤ y) (n : Nat) :
    let k := lastOrder a y n
    k ≤ n ∧ a * (k : R) ≤ y ∧ (k = n ∨ y < a * ((k : R) + 1)) := by
  induction n with
  | zero => simp [lastOrder, Semiring.natCast_zero, mul_zero, hy]
  | succ n ih =>
    dsimp only at *
    rw [lastOrder]
    split
    · simp [Semiring.natCast_succ, *]
    · obtain ⟨h, h', e | e⟩ := ih
      · exact ⟨by omega, h', .inr (by rw [e]; exact not_le.mp (by assumption))⟩
      · exact ⟨by omega, h', .inr e⟩

/-- Order assigned at each root of a form of degree h. -/
def order (d h : Nat) (x : R) : Nat :=
  lastOrder (h : R) (((d - 1 : Nat) : R) * ((h : R) - x)) (d - 1)

/-- Exact floor inequalities, without division or an Archimedean assumption. -/
theorem order_spec {d h : Nat} {x : R} (hh : 0 < h) (hx : 0 ≤ x) (xh : x ≤ (h : R)) :
    let k := order d h x
    let y := ((d - 1 : Nat) : R) * ((h : R) - x)
    k ≤ d - 1 ∧ (h : R) * (k : R) ≤ y ∧ y < (h : R) * ((k : R) + 1) := by
  have dn := natCast_nonneg (R := R) (a := d - 1)
  have hp := pos_natCast_of_pos (R := R) _ hh
  have h₀ := mul_nonneg dn (show 0 ≤ (h : R) - x by grind)
  have h₁ := mul_nonneg dn hx
  obtain ⟨cap, lo, eq | hi⟩ := lastOrder_spec (a := (h : R)) h₀ (d - 1)
  · exact ⟨cap, lo, by unfold order; rw [eq]; grind⟩
  · exact ⟨cap, lo, hi⟩

/-- The error from the prescribed target before paying any radical loss. -/
theorem rounding_error {d h : Nat} {x : R} (hd : 1 ≤ d)
    (hh : 0 < h) (hx : 0 ≤ x) (xh : x ≤ (h : R)) :
    let w := reduced d h (order d h x)
    0 ≤ (w : R) - (d : R) * x ∧
    (w : R) - (d : R) * x < ((h : R) - x) + 2 * (h : R) := by
  obtain ⟨hk, low, high⟩ := order_spec (d := d) hh hx xh
  let k := order d h x
  have de : ((d - 1 : Nat) : R) + 1 = (d : R) := by
    rw [← Semiring.natCast_succ, Nat.sub_add_cancel hd]
  have cap : k - 1 ≤ d := by unfold k; omega
  have we : (reduced d h k : R) + (h : R) * ((k - 1 : Nat) : R) = (h : R) * (d : R) := by
    rw [reduced, Semiring.natCast_mul, ← left_distrib, ← Semiring.natCast_add,
      Nat.sub_add_cancel cap]
  have a := natCast_le_natCast_of_le (R := R) (k - 1) k (by omega)
  have b := natCast_le_natCast_of_le (R := R) k (k - 1 + 1) (by omega)
  rw [Semiring.natCast_succ] at b
  have h₀ := mul_le_mul_of_nonneg_left a (natCast_nonneg (a := h))
  have h₁ := mul_le_mul_of_nonneg_left b (natCast_nonneg (a := h))
  have e : ((d - 1 : Nat) : R) = (d : R) - 1 := by grind
  rw [e] at low high
  dsimp only
  grind

/-- The assignments remember the degree as well as the order for each form. -/
def plan (d : Nat) (rows : List ι) (h : ι → Nat) (x : ι → R) : List (Nat × Nat) :=
  rows.map fun i => (h i, order d (h i) (x i))

/-- One entry per projective root, including the roots assigned order zero. -/
def rootOrders (p : List (Nat × Nat)) : List Nat :=
  p.flatMap fun hk => List.replicate hk.1 hk.2

private theorem weighted_sum {d : Nat} {rows : List ι} {h : ι → Nat} {x : ι → R}
    (hx : ∀ i ∈ rows, 0 < h i ∧ 0 ≤ x i ∧ x i ≤ (h i : R)) :
    ((rootOrders (plan d rows h x)).sum : R) ≤
      ((d - 1 : Nat) : R) * total rows (fun i => (h i : R) - x i) := by
  induction rows with
  | nil => simp [plan, rootOrders, Semiring.natCast_zero, mul_zero]
  | cons i is ih =>
    obtain ⟨hp, nn, le⟩ := hx i (by simp)
    have lo := (order_spec (d := d) hp nn le).2.1
    have tail := ih (fun j hj => hx j (by simp [hj]))
    have splitSum : (rootOrders (plan d (i :: is) h x)).sum =
        h i * order d (h i) (x i) + (rootOrders (plan d is h x)).sum := by
      simp [plan, rootOrders, List.sum_append, List.sum_replicate_nat]
    rw [splitSum, Semiring.natCast_add, Semiring.natCast_mul, total_cons, left_distrib]
    exact add_le_add lo tail

/-- Both interpolation constraints (10) follow from the closed deficit bound.
The sum counts all roots with their assigned orders. -/
theorem multiplicity_budget {d : Nat} {rows : List ι} {h : ι → Nat} {x : ι → R}
    (hx : Admissible rows h x) :
    let ms := rootOrders (plan d rows h x)
    (∀ k ∈ ms, k ≤ d - 1) ∧ ms.sum ≤ 2 * (d - 1) := by
  constructor
  · intro k hk
    obtain ⟨p, hp, hk⟩ := List.mem_flatMap.mp hk
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    obtain ⟨pos, nn, le⟩ := hx.1 i hi
    have eq : k = order d (h i) (x i) := (List.mem_replicate.mp hk).2
    exact eq ▸ (order_spec (d := d) pos nn le).1
  · apply le_of_natCast_le_natCast (R := R)
    have t := mul_le_mul_of_nonneg_left hx.2 (natCast_nonneg (R := R) (a := d - 1))
    refine le_trans (weighted_sum hx.1) (le_trans t ?_)
    rw [Semiring.natCast_mul]
    grind

end Targets

/-! ## Interpolation in Lemma 4 -/

section Interpolation
variable {K : Type u} [Field K]

/-- A pair of polynomial coefficient lists stored together, constant terms first.
A list of length at most n represents a pair of degree at most n - 1. -/
abbrev PairPoly (K : Type u) := List (K × K)

/-- The two entries of l give the coefficients of the target linear form. -/
def project (l c : K × K) : K := l.1 * c.1 + l.2 * c.2

/-- Coefficient of X^j after projection and substitution t = z + X.
This Horner recurrence also works for the direction at infinity. -/
def jet (l : K × K) (z : K) : PairPoly K → Nat → K
  | [], _ => 0
  | c :: p, 0 => project l c + z * jet l z p 0
  | _ :: p, j+1 => jet l z p j + z * jet l z p (j+1)

private def combine (a : K) (b c : K × K) : K × K :=
  (b.1 + a * c.1, b.2 + a * c.2)

/-- Coefficients of p + a q with implicit zero padding. -/
private def addMultiple (a : K) : PairPoly K → PairPoly K → PairPoly K
  | p, [] => p
  | [], c :: q => combine a (0, 0) c :: addMultiple a [] q
  | b :: p, c :: q => combine a b c :: addMultiple a p q

private theorem length_addMultiple (a : K) (p q : PairPoly K) :
    (addMultiple a p q).length = max p.length q.length := by
  induction q generalizing p with
  | nil => simp [addMultiple]
  | cons c q ih =>
    cases p <;> simp only [addMultiple, List.length_cons, List.length_nil, ih] <;> omega

private theorem jet_addMultiple (l : K × K) (z a : K) (p q : PairPoly K) (j : Nat) :
    jet l z (addMultiple a p q) j = jet l z p j + a * jet l z q j := by
  induction q generalizing p j with
  | nil => simp [addMultiple, jet, mul_zero, add_zero]
  | cons c q ih =>
    cases p <;> cases j <;> simp only [addMultiple, jet, ih, project, combine] <;> grind

/-- The pair (t - a) p, or multiplication by U - a V after homogenizing. -/
private def linearTimes (a : K) (p : PairPoly K) : PairPoly K :=
  addMultiple (-a) ((0, 0) :: p) p

private theorem length_linearTimes (a : K) (p : PairPoly K) :
    (linearTimes a p).length = p.length + 1 := by
  rw [linearTimes, length_addMultiple, List.length_cons]
  omega

private theorem jet_linear_zero (l : K × K) (z a : K) (p : PairPoly K) :
    jet l z (linearTimes a p) 0 = (z - a) * jet l z p 0 := by
  rw [linearTimes, jet_addMultiple, jet]
  simp only [project]
  grind

private theorem jet_linear_succ (l : K × K) (z a : K) (p : PairPoly K) (j : Nat) :
    jet l z (linearTimes a p) (j+1) =
      jet l z p j + (z - a) * jet l z p (j+1) := by
  rw [linearTimes, jet_addMultiple, jet]
  grind

/-- Surjectivity of the actual list of jet conditions at width n. -/
def Interpolates (n : Nat) (l : ι → K × K) (z : ι → K) (m : ι → Nat) : Prop :=
  ∀ y : ι → Nat → K, ∃ p : PairPoly K, p.length ≤ n ∧
    ∀ i j, j < m i → jet (l i) (z i) p j = y i j

variable {n : Nat} {l : ι → K × K} {z : ι → K} {m : ι → Nat}

/-- The same lifts give the tests at larger degrees and with lowered orders. -/
theorem Interpolates.weaken (rank : Interpolates n l z m) {n' : Nat} {m' : ι → Nat}
    (hn : n ≤ n') (hm : ∀ i, m' i ≤ m i) : Interpolates n' l z m' := by
  intro y
  obtain ⟨p, hp, lift⟩ := rank y
  exact ⟨p, Nat.le_trans hp hn, fun i j h => lift i j (Nat.lt_of_lt_of_le h (hm i))⟩

/-- Lift the last old unit vector and multiply by the point factor.
The next Taylor coefficient is one while every old coefficient is zero. -/
theorem Interpolates.leading (rank : Interpolates n l z m) (i : ι) (hi : 0 < m i) :
    ∃ q : PairPoly K, q.length ≤ n + 1 ∧
      (∀ t j, j < m t → jet (l t) (z t) q j = 0) ∧
      jet (l i) (z i) q (m i) = 1 := by
  classical
  obtain ⟨p, hp, lift⟩ := rank (fun t j => if t = i ∧ j + 1 = m i then 1 else 0)
  refine ⟨linearTimes (z i) p, by rw [length_linearTimes]; omega, ?_, ?_⟩
  · intro t j hj
    cases j with
    | zero =>
      rw [jet_linear_zero, lift t 0 hj]
      split <;> grind
    | succ j =>
      rw [jet_linear_succ, lift t j (by omega), lift t (j+1) hj]
      split <;> split <;> grind
  · have e := lift i (m i - 1) (by omega)
    rw [ite_eq_left ⟨rfl, by omega⟩] at e
    conv => lhs; arg 4; rw [← Nat.sub_add_cancel hi]
    rw [jet_linear_succ, e]
    grind

private theorem raiseWith [DecidableEq ι] (rank : Interpolates n l z m) (i : ι)
    (unit : ∃ q : PairPoly K, q.length ≤ n + 1 ∧
      (∀ t j, j < m t → jet (l t) (z t) q j = 0) ∧ jet (l i) (z i) q (m i) = 1) :
    Interpolates (n+1) l z (fun t => if t = i then m t + 1 else m t) := by
  intro y
  obtain ⟨p, hp, lift⟩ := rank y
  obtain ⟨q, hq, vanish, one⟩ := unit
  refine ⟨addMultiple (y i (m i) - jet (l i) (z i) p (m i)) p q,
    by rw [length_addMultiple]; omega, ?_⟩
  intro t j hj
  rw [jet_addMultiple]
  by_cases h : j < m t
  · rw [vanish t j h, lift t j h, mul_zero, add_zero]
  · dsimp only at hj
    split at hj
    · subst t
      rw [show j = m i by omega, one]
      grind
    · omega

/-- For an active node one full rank test at degree d - 2 suffices for
the raised list at degree d - 1, even at the maximal total order. -/
theorem Interpolates.raise [DecidableEq ι] (rank : Interpolates n l z m)
    (i : ι) (hi : 0 < m i) :
    Interpolates (n+1) l z (fun t => if t = i then m t + 1 else m t) :=
  raiseWith rank i (rank.leading i hi)

/-- Solve the triangular equations for the correction to a constant pair.
At an active node equal to the evaluation point we use the zero correction. -/
private def correction (u b : K) : Nat → K
  | 0 => -b / u
  | j+1 => -correction u b j / u

private theorem correction_spec (u b : K) (h : u = 0 → b = 0) :
    b + u * correction u b 0 = 0 ∧
    ∀ j, correction u b j + u * correction u b (j+1) = 0 := by
  by_cases hu : u = 0
  · have hz := h hu
    have hc (j : Nat) : correction u b j = 0 := by
      induction j with
      | zero => rw [correction, hz, Field.div_eq_mul_inv]
                grind
      | succ j ih => rw [correction, ih, Field.div_eq_mul_inv]
                     grind
    simp only [hc, mul_zero, add_zero]
    exact ⟨hz, fun _ => trivial⟩
  · constructor
    · rw [correction, mul_comm u, Field.div_mul_cancel hu]
      grind
    · intro j
      rw [correction.eq_2, mul_comm u, Field.div_mul_cancel hu]
      grind

/-- The finite evaluation image of the homogeneous kernel in the next
degree. At an ordinary point any vector is allowed. At an active point
it suffices for its target projection to vanish. -/
theorem Interpolates.evaluate (rank : Interpolates n l z m) (a : K) (v : K × K)
    (compat : ∀ i, 0 < m i → z i = a → project (l i) v = 0) :
    ∃ p : PairPoly K, p.length ≤ n + 1 ∧
      (∀ i j, j < m i → jet (l i) (z i) p j = 0) ∧
      ∀ L : K × K, jet L a p 0 = project L v := by
  obtain ⟨q, hq, lift⟩ := rank (fun i => correction (z i - a) (project (l i) v))
  refine ⟨addMultiple 1 [v] (linearTimes a q), ?_, ?_, ?_⟩
  · rw [length_addMultiple, length_linearTimes]
    simp only [List.length_cons, List.length_nil]
    omega
  · intro i j hj
    have hc := correction_spec (z i - a) (project (l i) v)
      (fun he => compat i (by omega) (by grind))
    rw [jet_addMultiple, one_mul]
    cases j with
    | zero =>
      rw [jet, jet, mul_zero, add_zero, jet_linear_zero, lift i 0 hj]
      exact hc.1
    | succ j =>
      rw [jet, jet, jet, mul_zero, add_zero, show ∀ t : K, 0 + t = t by intro t; grind,
        jet_linear_succ, lift i j (by omega),
        lift i (j+1) hj]
      exact hc.2 j
  · intro L
    rw [jet_addMultiple, jet, jet, jet_linear_zero]
    grind

/-- All single raises for distinct source nodes and nonzero directions.
For a previously inactive node, prescribe a vector projecting to one. -/
theorem Interpolates.raise_any [DecidableEq ι] (rank : Interpolates n l z m)
    (distinct : ∀ i j, z i = z j → i = j) (i : ι) (active : l i ≠ (0,0)) :
    Interpolates (n+1) l z (fun t => if t = i then m t + 1 else m t) := by
  by_cases h : 0 < m i
  · exact rank.raise i h
  have hz : m i = 0 := by omega
  obtain ⟨v, hv⟩ : ∃ v : K × K, project (l i) v = 1 := by
    by_cases h₁ : (l i).1 = 0
    · have h₂ : (l i).2 ≠ 0 := fun he => active (Prod.ext h₁ he)
      exact ⟨(0, (l i).2⁻¹), by
        simp only [project, mul_zero, Field.mul_inv_cancel h₂]
        grind⟩
    · exact ⟨((l i).1⁻¹, 0), by
        simp only [project, mul_zero, Field.mul_inv_cancel h₁, add_zero]⟩
  obtain ⟨p, hp, zero, eval⟩ := rank.evaluate (z i) v (by
    intro j hj he
    rw [distinct j i he, hz] at hj
    omega)
  exact raiseWith rank i ⟨p, hp, zero, by rw [hz, eval, hv]⟩

private theorem top_preserved (n : Nat) (v : K × K) (q : PairPoly K) (hq : q.length ≤ n) :
    (addMultiple (-1) (List.replicate n (0,0) ++ [v]) q)[n]? = some v := by
  induction n generalizing q with
  | zero =>
    have nil : q = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [nil, addMultiple]
  | succ n ih =>
    cases q with
    | nil =>
      rw [addMultiple, List.getElem?_append_right (by simp)]
      simp
    | cons a q =>
      rw [List.replicate_succ, List.cons_append, addMultiple, List.getElem?_cons_succ]
      exact ih q (by simpa using hq)

/-- Evaluation at the source point at infinity. The degree n coefficient
of the pair is prescribed, and lower coefficients cancel all finite jets. -/
theorem Interpolates.atInfinity (rank : Interpolates n l z m) (v : K × K) :
    ∃ p : PairPoly K, p.length = n + 1 ∧ p[n]? = some v ∧
      ∀ i j, j < m i → jet (l i) (z i) p j = 0 := by
  let top := List.replicate n (0,0) ++ [v]
  obtain ⟨q,hq,lift⟩ := rank (fun i j => jet (l i) (z i) top j)
  refine ⟨addMultiple (-1) top q, ?_, top_preserved n v q hq, ?_⟩
  · rw [length_addMultiple, show top.length = n + 1 by simp [top]]
    omega
  · intro i j hj
    rw [jet_addMultiple, lift i j hj]
    grind

end Interpolation

/-! ## Primitive values and the prescribed residue class -/

/-- The two identities (6) at one parameter pair. The auxiliary form
values and the common exponent may depend on the certificate. -/
def ChartIdentities (B : Nat) (u v p q : Int) : Prop :=
  ∃ (N : Nat) (s t r w : Int), (B : Int) * u ^ N = p * s + q * t ∧
    (B : Int) * v ^ N = p * r + q * w

/-- The gcd bound in §2 follows at every primitive parameter pair. -/
theorem ChartIdentities.gcd_dvd {B : Nat} {u v p q : Int}
    (ids : ChartIdentities B u v p q) (huv : Int.gcd u v = 1) : Int.gcd p q ∣ B := by
  obtain ⟨N, s, t, r, w, h₁, h₂⟩ := ids
  have linear (x y : Int) : (Int.gcd p q : Int) ∣ p * x + q * y :=
    Int.dvd_add (Int.dvd_mul_of_dvd_left (Int.gcd_dvd_left ..))
      (Int.dvd_mul_of_dvd_left (Int.gcd_dvd_right ..))
  have h := Int.dvd_gcd (h₁.symm ▸ linear s t : (Int.gcd p q : Int) ∣ (B : Int) * u ^ N)
    (h₂.symm ▸ linear r w : (Int.gcd p q : Int) ∣ (B : Int) * v ^ N)
  rwa [Int.gcd_mul_left, Int.natAbs_natCast, Int.pow_gcd_pow_of_gcd_eq_one huv,
    Nat.mul_one] at h

/-- A homogeneous form with coefficients in ascending powers of U.
The list [c₀,…,cₙ] represents the sum of cᵢ Uⁱ Vⁿ⁻ⁱ. -/
def form (u v : Int) : List Int → Int
  | [] => 0
  | c :: cs => c * v ^ cs.length + u * form u v cs

private theorem pow_congr_one {v R : Int} (hv : R ∣ v - 1) (n : Nat) : R ∣ v ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ, show v ^ n * v - 1 = v ^ n * (v - 1) + (v ^ n - 1) by grind]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_right hv) ih

/-- Congruence at the anchor, valid for signed parameters and arbitrary degree. -/
theorem form_congr_anchor {u v R : Int} (hu : R ∣ u) (hv : R ∣ v - 1) (P : List Int) :
    R ∣ form u v P - form 0 1 P := by
  cases P with
  | nil => simp [form]
  | cons c cs =>
    simp only [form, Int.one_pow, Int.mul_one, Int.zero_mul, Int.add_zero]
    rw [show c * v ^ cs.length + u * form u v cs - c =
      c * (v ^ cs.length - 1) + u * form u v cs by grind]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_right (pow_congr_one hv _))
      (Int.dvd_mul_of_dvd_left hu)

private theorem divide_class {A B M : Nat} {p a₀ : Int} (hab : A ∣ B)
    (hp : (B : Int) * M ∣ p - (A : Int) * a₀) :
    ∃ a : Int, p = (A : Int) * a ∧ (M : Int) ∣ a - a₀ := by
  obtain ⟨k, hk⟩ := Int.natCast_dvd_natCast.mpr hab
  obtain ⟨t, ht⟩ := hp
  rw [hk] at ht
  refine ⟨a₀ + M * (k * t), ?_, k * t, ?_⟩ <;> grind

/-- Exact normalization in §4. A common chart bound at the anchor and
at the chosen parameter suffices. No inverse of A modulo M is used. -/
theorem primitive_values {A B M : Nat} {u v a₀ b₀ : Int} (P Q : List Int)
    (ha : 0 < A) (base : Int.gcd a₀ b₀ = 1)
    (p₀ : form 0 1 P = (A : Int) * a₀) (q₀ : form 0 1 Q = (A : Int) * b₀)
    (anchor : ChartIdentities B 0 1 (form 0 1 P) (form 0 1 Q))
    (ids : ChartIdentities B u v (form u v P) (form u v Q))
    (prim : Int.gcd u v = 1) (hu : (B : Int) * M ∣ u) (hv : (B : Int) * M ∣ v - 1) :
    Int.gcd (form u v P) (form u v Q) = A ∧
    ∃ a b : Int, form u v P = (A : Int) * a ∧ form u v Q = (A : Int) * b ∧
      Int.gcd a b = 1 ∧ (M : Int) ∣ a - a₀ ∧ (M : Int) ∣ b - b₀ := by
  have ga : Int.gcd (form 0 1 P) (form 0 1 Q) = A := by
    rw [p₀, q₀, Int.gcd_mul_left, Int.natAbs_natCast, base, Nat.mul_one]
  have hab := anchor.gcd_dvd (by decide)
  rw [ga] at hab
  have cp := form_congr_anchor hu hv P
  have cq := form_congr_anchor hu hv Q
  have bound := ids.gcd_dvd prim
  let g := Int.gcd (form u v P) (form u v Q)
  have gbm : (g : Int) ∣ (B : Int) * M :=
    Int.dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr bound)
  have recover {x y : Int} (h : (g : Int) ∣ x) (e : (B : Int) * M ∣ x - y) :
      (g : Int) ∣ y := by
    have t := Int.dvd_sub h (Int.dvd_trans gbm e)
    rwa [show x - (x - y) = y by omega] at t
  have upper : g ∣ A := by
    rw [← ga]
    exact Int.dvd_gcd (recover (Int.gcd_dvd_left ..) cp) (recover (Int.gcd_dvd_right ..) cq)
  rw [p₀] at cp
  rw [q₀] at cq
  obtain ⟨a, pa, ca⟩ := divide_class hab cp
  obtain ⟨b, qb, cb⟩ := divide_class hab cq
  have scale : g = A * Int.gcd a b := by
    unfold g
    rw [pa, qb, Int.gcd_mul_left, Int.natAbs_natCast]
  have eq : g = A := Nat.dvd_antisymm upper ⟨_, scale⟩
  exact ⟨eq, a, b, pa, qb, Nat.eq_of_mul_eq_mul_left ha
    (scale.symm.trans (eq.trans (Nat.mul_one A).symm)), ca, cb⟩

/-! ## The simultaneous loss in (11) -/

section Bounds

variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem total_nn {rows : List ι} {f : ι → R} (h : ∀ i ∈ rows, 0 ≤ f i) :
    0 ≤ total rows f := by
  induction rows with
  | nil => exact le_refl _
  | cons i is ih =>
    have hi := h i (by simp)
    have ht := ih (fun j hj => h j (by simp [hj]))
    rw [total_cons]
    grind

private theorem term_le {rows : List ι} {f : ι → R} (h : ∀ i ∈ rows, 0 ≤ f i)
    {i : ι} (hi : i ∈ rows) : f i ≤ total rows f := by
  induction rows with
  | nil => simp at hi
  | cons j js ih =>
    rw [total_cons]
    have ht : ∀ k ∈ js, 0 ≤ f k := fun k hk => h k (by simp [hk])
    rcases List.mem_cons.mp hi with rfl | hit
    · have := total_nn ht
      grind
    · have := ih ht hit
      have := h j (by simp)
      grind

/-- Total fixed error after multiplying all logarithmic inequalities by four.
C bounds the lower constant in (11), E bounds each upper constant and
b bounds the distance from log W to (log Z)/d. -/
def errorCost (rows : List ι) (w E : ι → R) (C b : R) : R :=
  4 * (C + total rows E) + (4 * total rows w + 9) * b

variable [DecidableLE R]

/-- Loss in one coordinate, with no credit for exceeding the expected size. -/
def loss (expected actual : R) : R :=
  if expected ≤ actual then 0 else expected - actual

private theorem loss_bounds (x y : R) : 0 ≤ loss x y ∧ x - y ≤ loss x y := by
  unfold loss
  split <;> grind

private theorem loss_sum {rows : List ι} {w r E : ι → R} {u s b : R}
    (hb : 0 ≤ b) (hs : s ≤ u + b)
    (hw : ∀ i ∈ rows, 0 ≤ w i) (hE : ∀ i ∈ rows, 0 ≤ E i)
    (upper : ∀ i ∈ rows, r i ≤ w i * u + E i) :
    total rows (fun i => loss (w i * s) (r i)) ≤
      total rows w * (u + b) - total rows r + total rows E := by
  induction rows with
  | nil => simp only [total_nil]; grind
  | cons i is ih =>
    have tail := ih (fun j hj => hw j (by simp [hj])) (fun j hj => hE j (by simp [hj]))
      (fun j hj => upper j (by simp [hj]))
    have ei := hE i (by simp)
    have wi := hw i (by simp)
    have h₁ := upper i (by simp)
    have h₂ := mul_le_mul_of_nonneg_left hs wi
    have h₃ := mul_nonneg wi hb
    have point : loss (w i * s) (r i) ≤ w i * (u + b) - r i + E i := by
      unfold loss
      split <;> grind
    simp only [total_cons]
    grind

/-- Pay the exponent 9/4 only once for the entire list. Here u = log W,
s = (log Z)/d and r holds the logarithms of the individual radicals.
Only the product lower bound and individual upper bounds of (11) enter. -/
theorem simultaneous_loss {rows : List ι} {w r E : ι → R} {u s C b : R}
    (hw : ∀ i ∈ rows, 0 ≤ w i) (hC : 0 ≤ C) (hE : ∀ i ∈ rows, 0 ≤ E i)
    (lower : (4 * total rows w - 9) * u ≤ 4 * (total rows r + C))
    (upper : ∀ i ∈ rows, r i ≤ w i * u + E i)
    (close : u ≤ s + b ∧ s ≤ u + b) :
    4 * total rows (fun i => loss (w i * s) (r i)) ≤ 9 * s + errorCost rows w E C b ∧
    ∀ i ∈ rows, 4 * (r i - w i * s) ≤ errorCost rows w E C b := by
  obtain ⟨hu, hs⟩ := close
  have hb : 0 ≤ b := by grind
  unfold errorCost
  constructor
  · have := loss_sum hb hs hw hE upper
    grind
  · intro i hi
    have up := upper i hi
    have ew := mul_le_mul_of_nonneg_left hu (hw i hi)
    have bw := mul_le_mul_of_nonneg_right (term_le hw hi) hb
    have ee := term_le hE hi
    grind

/-- The strict bands (5), also valid for w below 9/4. The positive losses
together are strictly below 11s/4 after absorption. -/
theorem radical_bands {rows : List ι} {w r E : ι → R} {u s C b : R}
    (hw : ∀ i ∈ rows, 0 ≤ w i) (hC : 0 ≤ C) (hE : ∀ i ∈ rows, 0 ≤ E i)
    (lower : (4 * total rows w - 9) * u ≤ 4 * (total rows r + C))
    (upper : ∀ i ∈ rows, r i ≤ w i * u + E i)
    (hs : 0 < s) (close : u ≤ s + b ∧ s ≤ u + b)
    (large : errorCost rows w E C b < 2 * s) :
    4 * total rows (fun i => loss (w i * s) (r i)) < 11 * s ∧
    ∀ i ∈ rows, (w i - 3) * s < r i ∧ 2 * r i < (2 * w i + 1) * s := by
  obtain ⟨lo, up⟩ := simultaneous_loss hw hC hE lower upper close
  have allLoss : 4 * total rows (fun i => loss (w i * s) (r i)) < 11 * s := by grind
  refine ⟨allLoss, ?_⟩
  intro i hi
  have term := term_le (f := fun j => loss (w j * s) (r j))
    (fun _ _ => (loss_bounds _ _).1) hi
  have deficit := (loss_bounds (w i * s) (r i)).2
  have excess := up i hi
  grind

/-- The reduced degrees determined by the target vector. -/
def weights (d : Nat) (h : ι → Nat) (x : ι → R) (i : ι) : R :=
  (reduced d (h i) (order d (h i) (x i)) : R)

private theorem normalized_error {d h : Nat} {x s r : R} (hd : 1 ≤ d)
    (hh : 0 < h) (hx : 0 ≤ x) (xh : x ≤ (h : R)) (hs : 0 < s)
    (bounds : let w : R := (reduced d h (order d h x) : R)
              (w - 3) * s < r ∧ 2 * r < (2 * w + 1) * s) :
    -3 < (d : R) * (r / ((d : R) * s) - x) ∧
    (d : R) * (r / ((d : R) * s) - x) < 3 * (h : R) + 1 := by
  have hd' := pos_natCast_of_pos (R := R) _ hd
  have clear : r / ((d : R) * s) * ((d : R) * s) = r :=
    Field.div_mul_cancel (by have := mul_pos hd' hs; grind)
  obtain ⟨lo, hi⟩ := rounding_error hd hh hx xh
  have lo' := mul_nonneg lo (le_of_lt hs)
  have hi' := mul_lt_mul_of_pos_right hi hs
  have nn := mul_nonneg hx (le_of_lt hs)
  obtain ⟨left, right⟩ := bounds
  constructor <;> apply (mul_lt_mul_iff_of_pos_right hs).mp <;> grind

/-- Theorem 2 from the log estimates at a fixed output. The conclusion holds
for every allowed normalization s of the same data. The product loss is
independent of the number of forms and the error is scaled by d. -/
theorem binary_form_bounds {rows : List ι} {h : ι → Nat} {x r E : ι → R}
    {d : Nat} {u C b : R} (hd : 1 ≤ d) (hx : Admissible rows h x)
    (hC : 0 ≤ C) (hE : ∀ i ∈ rows, 0 ≤ E i)
    (lower : (4 * total rows (weights d h x) - 9) * u ≤ 4 * (total rows r + C))
    (upper : ∀ i ∈ rows, r i ≤ weights d h x i * u + E i) :
    ∀ s : R, 0 < s → u ≤ s + b → s ≤ u + b → errorCost rows (weights d h x) E C b < 2 * s →
      4 * total rows (fun i => loss (weights d h x i * s) (r i)) < 11 * s ∧
      ∀ i ∈ rows, (weights d h x i - 3) * s < r i ∧
        2 * r i < (2 * weights d h x i + 1) * s ∧
        -3 < (d : R) * (r i / ((d : R) * s) - x i) ∧
        (d : R) * (r i / ((d : R) * s) - x i) < 3 * (h i : R) + 1 := by
  intro s hs near far large
  have hw : ∀ i ∈ rows, 0 ≤ weights d h x i := fun _ _ => natCast_nonneg
  obtain ⟨joint, bands⟩ := radical_bands hw hC hE lower upper hs ⟨near, far⟩ large
  refine ⟨joint, ?_⟩
  intro i hi
  obtain ⟨hh, nn, le⟩ := hx.1 i hi
  have band := bands i hi
  exact ⟨band.1, band.2, normalized_error hd hh nn le hs band⟩

end Bounds

/-! ## Uniformity over the closed target region -/

/-- The degree and order of each form suffice to index the construction. -/
abbrev Plan := List (Nat × Nat)

private def allPlans (d : Nat) : List Nat → List Plan
  | [] => [[]]
  | h :: hs => (List.range d).flatMap fun k => (allPlans d hs).map ((h, k) :: ·)

/-- Filter before choosing constants. A map is needed only for lists
satisfying the interpolation budget. -/
def feasiblePlans (d : Nat) (hs : List Nat) : List Plan :=
  (allPlans d hs).filter fun p => (rootOrders p).sum ≤ 2 * (d - 1)

/-- The degree of the full reduced product for a plan. -/
def productDegree (d : Nat) (p : Plan) : Nat :=
  (p.map fun hk => reduced d hk.1 hk.2).sum

section Uniform
variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
  [DecidableLE R]

/-- The finite enumeration covers every target, including the boundary. -/
theorem plan_mem {d : Nat} {rows : List ι} {h : ι → Nat} {x : ι → R}
    (hd : 1 ≤ d) (hx : Admissible rows h x) :
    plan d rows h x ∈ feasiblePlans d (rows.map h) := by
  apply List.mem_filter.mpr
  refine ⟨?_, decide_eq_true (multiplicity_budget (d := d) hx).2⟩
  have valid := hx.1
  clear hx
  induction rows with
  | nil => simp [plan, allPlans]
  | cons i is ih =>
    obtain ⟨hp, nn, le⟩ := valid i (by simp)
    have cap := (order_spec (d := d) hp nn le).1
    rw [List.map_cons, allPlans]
    exact List.mem_flatMap.mpr ⟨order d (h i) (x i), List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨plan d is h x, ih (fun j hj => valid j (by simp [hj])), rfl⟩⟩

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- The total in the product estimate factors through the finite plan. -/
theorem total_weights (d : Nat) (rows : List ι) (h : ι → Nat) (x : ι → R) :
    total rows (weights d h x) = (productDegree d (plan d rows h x) : R) := by
  induction rows with
  | nil => simp [productDegree, plan, Semiring.natCast_zero]
  | cons i is ih =>
    rw [total_cons, ih]
    simp [productDegree, plan, weights, Semiring.natCast_add]

omit [DecidableLE R] [Field R] [LT R] [LawfulOrderLT R] [OrderedRing R] in
private theorem common_upper (x y : R) : ∃ a, x ≤ a ∧ y ≤ a := by
  rcases (le_total : x ≤ y ∨ y ≤ x) with h | h
  · exact ⟨y, h, le_refl _⟩
  · exact ⟨x, le_refl _, h⟩

omit [DecidableLE R] in
private theorem common_bounds (ps : List Plan) (height width cost count : Plan → R)
    (pos : ∀ p ∈ ps, 0 < count p) :
    ∃ U c : R, 0 < U ∧ 0 < c ∧ ∀ p ∈ ps,
      height p ≤ U ∧ width p ≤ U ∧ cost p ≤ U ∧ c ≤ count p := by
  induction ps with
  | nil => exact ⟨1, 1, by grind, by grind, by simp⟩
  | cons p ps ih =>
    obtain ⟨U, c, hu, hc, ok⟩ := ih (fun q hq => pos q (by simp [hq]))
    have hp := pos p (by simp)
    obtain ⟨a, ha, ha'⟩ := common_upper U (height p)
    obtain ⟨b, hb, hb'⟩ := common_upper a (width p)
    obtain ⟨t, ht, ht'⟩ := common_upper b (cost p)
    obtain ⟨l, hl, hl', hl''⟩ : ∃ l, 0 < l ∧ l ≤ c ∧ l ≤ count p := by
      rcases (le_total : c ≤ count p ∨ count p ≤ c) with h | h
      · exact ⟨c, hc, le_refl _, h⟩
      · exact ⟨count p, hp, h, le_refl _⟩
    refine ⟨t, l, by grind, hl, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h
    · grind
    · have := ok q h
      grind

/-- Choose height and width thresholds, a positive count coefficient and
a bound for the entire absorption cost before seeing the real target.
The functions supply data for each fixed map. Infeasible plans are ignored. -/
theorem uniform_constants (rows : List ι) (h : ι → Nat) {d : Nat} (hd : 1 ≤ d)
    (height width count C b : Plan → R) (E : Plan → ι → R)
    (pos : ∀ p ∈ feasiblePlans d (rows.map h), 0 < count p) :
    ∃ U c : R, 0 < U ∧ 0 < c ∧ ∀ x : ι → R, Admissible rows h x →
      let p := plan d rows h x
      height p ≤ U ∧ width p ≤ U ∧
      errorCost rows (weights d h x) (E p) (C p) (b p) ≤ U ∧ c ≤ count p := by
  let cost := fun p => 4 * (C p + total rows (E p)) +
    (4 * (productDegree d p : R) + 9) * b p
  obtain ⟨U, c, hu, hc, ok⟩ := common_bounds _ height width cost count pos
  refine ⟨U, c, hu, hc, ?_⟩
  intro x hx
  unfold errorCost
  rw [total_weights]
  exact ok _ (plan_mem hd hx)

end Uniform

/-! ## The three linear forms in Theorem 1 -/

section Triples
variable [Field R]

/-- Move the requested proportion into the interior, even at an endpoint. -/
def shifted (θ δ : R) : R := (1 - δ / 2) * θ + δ / 4

/-- Coordinates of the center used with L = δ T / 16. -/
def center (θ δ : R) : R × R :=
  ((1 + δ / 2) * shifted θ δ, (1 + δ / 2) * (1 - shifted θ δ))

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- The deficit condition for X, Y, X+Y is exactly the closed heptahedron. -/
theorem three_targets (x : Fin 3 → R) :
    Admissible [0, 1, 2] (fun _ => 1) x ↔
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ 1 ≤ x 0 + x 1 + x 2 := by
  have cases3 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  simp only [Admissible, total_cons, total_nil, Semiring.natCast_one]
  constructor
  · rintro ⟨range, deficit⟩
    constructor
    · intro i
      have hi : i ∈ [0, 1, 2] := by simpa using cases3 i
      exact (range i hi).2
    · grind
  · rintro ⟨range, sum⟩
    exact ⟨fun i _ => ⟨by decide, range i⟩, by grind⟩

private theorem shift_bounds {θ δ : R} (hd : 0 < δ) (hd' : δ ≤ 1)
    (ht : 0 ≤ θ) (ht' : θ ≤ 1) :
    δ ≤ 4 * shifted θ δ ∧ δ ≤ 4 * (1 - shifted θ δ) ∧
    -δ ≤ 4 * (shifted θ δ - θ) ∧ 4 * (shifted θ δ - θ) ≤ δ := by
  have h₂ : δ / 2 * 2 = δ := Field.div_mul_cancel (by grind)
  have h₄ : δ / 4 * 4 = δ := Field.div_mul_cancel (by grind)
  have hp : 0 ≤ δ / 2 := by grind
  have hq : 0 ≤ 1 - δ / 2 := by grind
  have := mul_nonneg hp ht
  have := mul_le_mul_of_nonneg_left ht' hp
  have := mul_nonneg hq ht
  have := mul_le_mul_of_nonneg_left ht' hq
  unfold shifted
  grind

/-- The center is in the allowed annulus. Both coordinates are at least
δ/4 and their sum is 1 + δ/2. -/
theorem center_bounds {θ δ : R} (hd : 0 < δ) (hd' : δ ≤ 1)
    (ht : 0 ≤ θ) (ht' : θ ≤ 1) :
    let ξ := center θ δ
    δ ≤ 4 * ξ.1 ∧ δ ≤ 4 * ξ.2 ∧ 2 * (ξ.1 + ξ.2) = 2 + δ ∧
      (1 ≤ 2 * ξ.1 ∨ 1 ≤ 2 * ξ.2) ∧ ξ.1 ≤ 2 ∧ ξ.2 ≤ 2 := by
  obtain ⟨left, right, _⟩ := shift_bounds hd hd' ht ht'
  have h₂ : δ / 2 * 2 = δ := Field.div_mul_cancel (by grind)
  have hp : 0 ≤ δ / 2 := by grind
  have := mul_nonneg hp (show 0 ≤ shifted θ δ by grind)
  have := mul_nonneg hp (show 0 ≤ 1 - shifted θ δ by grind)
  dsimp only [center]
  grind

/-- An open box with error δ H / 16 in each coordinate. -/
def InBox (θ δ H a b : R) : Prop :=
  let ξ := center θ δ
  (-(δ * H) < 16 * (a - H * ξ.1)) ∧ 16 * (a - H * ξ.1) < δ * H ∧
  -(δ * H) < 16 * (b - H * ξ.2) ∧ 16 * (b - H * ξ.2) < δ * H

private theorem weighted_offset {t e f s : R} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (he : -s < e) (he' : e < s) (hf : -s < f) (hf' : f < s) :
    -s < (1 - t) * e - t * f ∧ (1 - t) * e - t * f < s := by
  have h : 0 ≤ 1 - t := by grind
  have := mul_le_mul_of_nonneg_left (le_of_lt he) h
  have := mul_le_mul_of_nonneg_left (le_of_lt he') h
  have := mul_le_mul_of_nonneg_left (le_of_lt hf) ht
  have := mul_le_mul_of_nonneg_left (le_of_lt hf') ht
  by_cases hz : t = 0
  · subst t
    grind
  · have hp : 0 < t := by grind
    have := mul_lt_mul_of_pos_left hf hp
    have := mul_lt_mul_of_pos_left hf' hp
    grind

/-- From (4) to the height and ratio windows of (1), with the sharper
ratio error 5δ/16. The two endpoint ratios are allowed. -/
theorem triple_window {θ δ H a b : R} (hd : 0 < δ) (hd' : δ ≤ 1)
    (ht : 0 ≤ θ) (ht' : θ ≤ 1) (hh : 0 < H) (box : InBox θ δ H a b) :
    0 < a ∧ 0 < b ∧ H < a + b ∧ a + b < H * (1 + δ) ∧
    -(5 * δ) < 16 * (a / (a + b) - θ) ∧ 16 * (a / (a + b) - θ) < 5 * δ := by
  obtain ⟨ca, cb, cs, _⟩ := center_bounds hd hd' ht ht'
  obtain ⟨ea, ea', eb, eb'⟩ := box
  have size : 0 < a ∧ 0 < b ∧ H < a + b ∧ a + b < H * (1 + δ) := by
    have := mul_le_mul_of_nonneg_left ca (le_of_lt hh)
    have := mul_le_mul_of_nonneg_left cb (le_of_lt hh)
    have := congrArg (fun y => H * y) cs
    have := mul_pos hd hh
    grind
  obtain ⟨pa, pb, lo, hi⟩ := size
  refine ⟨pa, pb, lo, hi, ?_⟩
  obtain ⟨lt, rt, move, move'⟩ := shift_bounds hd hd' ht ht'
  have diff : -(δ * H) < 16 * (a - shifted θ δ * (a + b)) ∧
      16 * (a - shifted θ δ * (a + b)) < δ * H := by
    have both := weighted_offset (t := shifted θ δ) (by grind) (by grind) ea ea' eb eb'
    dsimp only [center] at both
    grind
  have hc : 0 < a + b := by grind
  have move₁ := mul_le_mul_of_nonneg_right move (le_of_lt hc)
  have move₂ := mul_le_mul_of_nonneg_right move' (le_of_lt hc)
  have grow := mul_lt_mul_of_pos_left lo hd
  have cancel : a / (a + b) * (a + b) = a := Field.div_mul_cancel (by grind)
  constructor <;> apply (mul_lt_mul_iff_of_pos_right hc).mp <;> grind

/-- Scale both short box constants. The lower bound on δT uses 16C and
the count coefficient is divided by 256. The variable g represents
log T / log log T. -/
theorem triple_scale {C c g T δ L N : R} (hδ : δ ≤ 1) (hT : 0 < T)
    (width : 16 * C * g ≤ δ * T) (scale : 16 * L = δ * T) (count : c * L * L ≤ N) :
    C * g ≤ L ∧ 16 * L ≤ T ∧ c * δ * δ * T * T ≤ 256 * N := by
  have := mul_le_mul_of_nonneg_right hδ (le_of_lt hT)
  have := congrArg (fun v => c * v * v) scale
  grind

/-- The effective converse of Theorem 1 in logarithms. The variables z,
k and r stand for log c, log K(ε/2) and the sum of the three log radicals. -/
theorem triple_converse {ε z k r : R} (he : 0 < ε)
    (abc : 2 * z ≤ 2 * k + (2 + ε) * r) (outside : r ≤ (1 - ε) * z) :
    0 < ε * (1 + ε) ∧ ε * (1 + ε) * z ≤ 2 * k := by
  have hp : 0 < 1 + ε := by grind
  have := mul_le_mul_of_nonneg_left outside (show 0 ≤ 2 + ε by grind)
  exact ⟨mul_pos he hp, by grind⟩

end Triples

/-! ## A finite progression box for Lemma 5

Use n consecutive choices in each progression. The small-divisor bound
telescopes over all integers from 2 through n. On a nonzero row the
remaining nontrivial gcds are pairwise coprime, so their product divides
the row coordinate. This gives a height test involving integer powers.
-/

section Counting

private def tally {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  (xs.map f).sum

private theorem tally_mono {α : Type} {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) : tally xs f ≤ tally xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

private theorem tally_add {α : Type} (xs : List α) (f g : α → Nat) :
    tally xs (fun x => f x + g x) = tally xs f + tally xs g := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    unfold tally at *
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem tally_count {α : Type} (xs : List α) (p : α → Bool) (c : Nat) :
    tally xs (fun x => if p x then c else 0) = xs.countP p * c := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    change (if p x then c else 0) + tally xs _ = _
    rw [List.countP_cons, ih]
    split <;> simp [Nat.add_mul, Nat.add_comm]

private theorem tally_const {α : Type} (xs : List α) (c : Nat) :
    tally xs (fun _ => c) = xs.length * c := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    change c + tally xs (fun _ => c) = _
    rw [ih, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem cover_count {α κ : Type} (xs : List α) (ks : List κ)
    (ok rest : α → Bool) (hit : κ → α → Bool)
    (cover : ∀ x ∈ xs, ok x ∨ rest x ∨ ∃ k ∈ ks, hit k x) :
    xs.length ≤ xs.countP ok + xs.countP rest + tally ks (fun k => xs.countP (hit k)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (fun y hy => cover y (by simp [hy]))
    have splitSum : tally ks (fun k => (x :: xs).countP (hit k)) =
        tally ks (fun k => xs.countP (hit k)) + ks.countP (fun k => hit k x) := by
      simp only [List.countP_cons, tally_add]
      rw [tally_count ks (fun k => hit k x) 1, Nat.mul_one]
    rw [splitSum, List.length_cons, List.countP_cons, List.countP_cons]
    rcases cover x (by simp) with h | h | h
    · rw [ite_eq_left h]
      omega
    · rw [ite_eq_left h]
      omega
    · have hp : 0 < ks.countP (fun k => hit k x) := List.countP_pos_iff.mpr h
      omega

/-- The integers used for the small-divisor deletion. -/
private def small (n : Nat) := List.range' 2 (n - 1)

private theorem mem_small {n k : Nat} : k ∈ small n ↔ 2 ≤ k ∧ k ≤ n := by
  rw [small, List.mem_range']
  simp only [Nat.one_mul]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro h
    exact ⟨k - 2, by omega, by omega⟩

private theorem telescope (n k : Nat) (hk : 2 ≤ k) :
    (n / k) * (n / k) + (n * n) / k ≤ (n * n) / (k - 1) := by
  have hd := Nat.div_mul_le_self n k
  have t := Nat.mul_le_mul hd hd
  have f := Nat.mul_le_mul_right (k - 1) (Nat.div_mul_le_self (n * n) k)
  have q := Nat.mul_le_mul_left ((n / k) * (n / k)) (Nat.mul_le_mul_right k (Nat.sub_le k 1))
  have hnk : (k - 1) + 1 = k := by omega
  have e := congrArg (fun m => n * n * m) hnk
  apply (Nat.le_div_iff_mul_le (by omega : 0 < k - 1)).mpr
  apply Nat.le_of_mul_le_mul_right (c := k) _ (by omega)
  grind

private theorem square_sum (n j : Nat) :
    4 * (tally (List.range' 2 (j+1)) (fun k => (n/k) * (n/k)) + (n*n)/(j+2)) ≤
      3 * n * n := by
  induction j with
  | zero =>
    have hd := Nat.div_mul_le_self n 2
    have := Nat.mul_le_mul hd hd
    have := Nat.div_mul_le_self (n*n) 2
    simp only [tally, List.range'_succ, List.range'_zero, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    grind
  | succ j ih =>
    have step := telescope n (j+3) (by omega)
    rw [show j + 3 - 1 = j + 2 by omega] at step
    unfold tally at *
    rw [List.range'_1_concat, List.map_append, List.sum_append,
      show 2 + (j + 1) = j + 3 by omega, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, show j + 1 + 2 = j + 3 by omega]
    omega

private theorem square_slack (q : Nat) : 32 * ((q+1) * (q+1)) ≤ 33 * (q*q) + 1056 := by
  by_cases h : q ≤ 32
  · have := Nat.zero_le ((32 - q) * (32 - q))
    have := congrArg (fun x => x * x) (show 32 - q + q = 32 by omega)
    have := congrArg (fun x => x * q) (show 32 - q + q = 32 by omega)
    grind
  · have := congrArg (fun x => x * x) (show q - 32 + 32 = q by omega)
    grind

private theorem deletion_sum (n : Nat) (hn : 2 ≤ n) :
    128 * tally (small n) (fun k => (n/k + 1) * (n/k + 1)) ≤ 99*n*n + 4224*n := by
  have slack (ks : List Nat) :
      32 * tally ks (fun k => (n/k + 1) * (n/k + 1)) ≤
      33 * tally ks (fun k => (n/k) * (n/k)) + 1056 * ks.length := by
    induction ks with
    | nil => simp [tally]
    | cons k ks ih =>
      have := square_slack (n/k)
      unfold tally at *
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have hs := square_sum n (n - 2)
  rw [show n - 2 + 1 = n - 1 by omega] at hs
  have hs' := Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.le_add_right _ _)) hs
  have st := slack (small n)
  have len : (small n).length = n - 1 := by simp [small]
  rw [len] at st
  unfold small at *
  rw [show 99*n*n = 33 * (3*n*n) by grind]
  omega



/-- Signed arithmetic progression used on either axis. -/
def entry (a R : Int) (i : Nat) : Int := a + R * i

/-- All pairs in the two progressions. Each row has n entries. -/
def grid (a b R : Int) (n : Nat) : List (Int × Int) :=
  (List.range n).flatMap fun j =>
    (List.range n).map fun i => (entry a R i, entry b R j)

private theorem grid_tally (a b R : Int) (n : Nat) (f : Int × Int → Bool) :
    (grid a b R n).countP f =
      tally (List.range n) (fun j => (List.range n).countP fun i =>
        f (entry a R i, entry b R j)) := by
  simp [grid, tally, List.countP_flatMap, Function.comp_def, List.countP_map]

private theorem grid_length (a b R : Int) (n : Nat) : (grid a b R n).length = n * n := by
  rw [grid, List.length_flatMap]
  simp only [List.length_map, List.length_range]
  exact (tally_const (List.range n) n).trans (by rw [List.length_range])

private theorem entry_inj {a R : Int} {i j : Nat} (hR : R ≠ 0)
    (he : entry a R i = entry a R j) : i = j := by
  unfold entry at he
  have h := Int.eq_of_mul_eq_mul_left hR (show R * i = R * j by omega)
  omega

private theorem grid_nodup {a b R : Int} {n : Nat} (hR : R ≠ 0) :
    (grid a b R n).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro j _
    apply List.pairwise_map.mpr
    refine List.pairwise_lt_range.imp ?_
    intro s t hst eq
    have h := entry_inj hR (congrArg Prod.fst eq)
    omega
  · refine List.pairwise_lt_range.imp ?_
    intro s t hst x hx y hy eq
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    have h := entry_inj hR (congrArg Prod.snd eq)
    omega

private theorem divisor_unit {v R : Int} {k : Nat} (hv : Int.gcd v R = 1)
    (hk : (k : Int) ∣ v) : Int.gcd (k : Int) R = 1 := by
  have h := Int.gcd_dvd_gcd_of_dvd_left R hk
  rw [hv] at h
  exact Nat.eq_one_of_dvd_one h

private theorem common_unit {a b R : Int} {i j k : Nat}
    (hc : Int.gcd (Int.gcd a b : Int) R = 1)
    (hu : (k : Int) ∣ entry a R i) (hv : (k : Int) ∣ entry b R j) :
    Int.gcd (k : Int) R = 1 := by
  let g := Int.gcd (k : Int) R
  have gR : (g : Int) ∣ R := Int.gcd_dvd_right ..
  have pull {x : Int} {t : Nat} (ht : (k : Int) ∣ entry x R t) : (g : Int) ∣ x := by
    have gx : (g : Int) ∣ entry x R t := Int.dvd_trans (Int.gcd_dvd_left ..) ht
    have hd := Int.dvd_sub gx (Int.dvd_mul_of_dvd_left (c := (t : Int)) gR)
    rwa [show entry x R t - R * t = x by unfold entry; omega] at hd
  have gg := Int.dvd_gcd (Int.dvd_coe_gcd (pull hu) (pull hv)) gR
  rw [hc] at gg
  exact Nat.eq_one_of_dvd_one gg

private theorem spacing {a R : Int} {k i j : Nat} (hk : Int.gcd (k : Int) R = 1)
    (hij : i < j) (hi : (k : Int) ∣ entry a R i) (hj : (k : Int) ∣ entry a R j) :
    k ≤ j - i := by
  have diff := Int.dvd_sub hj hi
  rw [show entry a R j - entry a R i = R * ((j - i : Nat) : Int) by
        rw [Int.ofNat_sub (by omega)]
        unfold entry
        grind] at diff
  have h := Int.dvd_gcd_mul_iff_dvd_mul.mpr diff
  rw [hk, Int.natCast_one, Int.one_mul] at h
  exact Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp h)

private theorem packed {xs : List Nat} {n k : Nat} (hk : 0 < k)
    (sep : xs.Pairwise fun i j => i + k ≤ j)
    (bound : ∀ i ∈ xs, i < n) : xs.length ≤ n/k + 1 := by
  have span (ys : List Nat) (s : Nat) (hy : ys.Pairwise fun i j => i + k ≤ j)
      (by' : ∀ i ∈ ys, i < n) (lo : ∀ i ∈ ys, s ≤ i) (hs : s ≤ n + k) :
      s + ys.length * k ≤ n + k := by
    induction ys generalizing s with
    | nil => simpa using hs
    | cons y ys ih =>
      obtain ⟨head, tail⟩ := List.pairwise_cons.mp hy
      have left := lo y (by simp)
      have right := by' y (by simp)
      have t := ih (y+k) tail (fun i hi => by' i (by simp [hi])) head (by omega)
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  have h := span xs 0 sep bound (fun _ _ => Nat.zero_le _) (by omega)
  have le : xs.length - 1 ≤ n / k := by
    apply (Nat.le_div_iff_mul_le hk).mpr
    rw [Nat.sub_mul, Nat.one_mul]
    omega
  omega

private theorem multiple_count {a R : Int} {k n : Nat} (hk : Int.gcd (k : Int) R = 1)
    (hp : 0 < k) :
    (List.range n).countP (fun i => decide ((k : Int) ∣ entry a R i)) ≤ n/k + 1 := by
  rw [List.countP_eq_length_filter]
  apply packed hp
  · apply List.pairwise_filter.mpr
    refine List.pairwise_lt_range.imp ?_
    intro i j hij hi hj
    have h := spacing hk hij (of_decide_eq_true hi) (of_decide_eq_true hj)
    omega
  · intro i hi
    exact List.mem_range.mp (List.mem_filter.mp hi).1

private def hit (k : Nat) (p : Int × Int) : Bool :=
  decide (k ∣ Int.gcd p.1 p.2)

private theorem hit_bound {a b R : Int} {n k : Nat} (hc : Int.gcd (Int.gcd a b : Int) R = 1)
    (hk : 2 ≤ k) :
    (grid a b R n).countP (hit k) ≤ (n/k + 1) * (n/k + 1) := by
  by_cases unit : Int.gcd (k : Int) R = 1
  · rw [grid_tally]
    let test := fun j => decide ((k : Int) ∣ entry b R j)
    refine Nat.le_trans (tally_mono (g := fun j => if test j then n/k+1 else 0) ?_) ?_
    · intro j _
      split
      next hj =>
        have hj' := _root_.of_decide_eq_true hj
        rw [List.countP_congr (q := fun i => decide ((k : Int) ∣ entry a R i))
          (by intro i _; simp [hit, Int.dvd_gcd_iff, hj'])]
        exact multiple_count unit (by omega)
      next hj =>
        apply Nat.le_of_eq
        apply List.countP_eq_zero.mpr
        intro i _ hi
        exact hj (decide_eq_true (Int.dvd_gcd_iff.mp (of_decide_eq_true hi)).2)
    · rw [tally_count]
      exact Nat.mul_le_mul_right _ (multiple_count unit (by omega))
  · have empty : (grid a b R n).countP (hit k) = 0 := by
      apply List.countP_eq_zero.mpr
      intro p hp h
      obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hp
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hj
      have both := Int.dvd_gcd_iff.mp (show k ∣ Int.gcd (entry a R i) (entry b R j) from
        of_decide_eq_true h)
      exact unit (common_unit hc both.1 both.2)
    omega



private def primitive (p : Int × Int) := decide (Int.gcd p.1 p.2 = 1)

private def remaining (n : Nat) (p : Int × Int) :=
  !primitive p && !(small n).any (fun k => hit k p)

private theorem remaining_spec {n : Nat} {p : Int × Int} (hn : 2 ≤ n)
    (hr : remaining n p) :
    n < Int.gcd p.1 p.2 ∧ ∀ k, k ∣ Int.gcd p.1 p.2 → k ≤ n → k = 1 := by
  simp only [remaining, primitive, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.any_eq_false, hit] at hr
  have noSmall (k : Nat) (hk : k ∣ Int.gcd p.1 p.2) (le : k ≤ n) : k = 1 := by
    have large : k < 2 := by
      by_cases h : 2 ≤ k
      · exact False.elim (hr.2 k (mem_small.mpr ⟨h, le⟩) (decide_eq_true hk))
      · omega
    by_cases hz : k = 0
    · subst k
      exact False.elim (hr.2 2 (mem_small.mpr ⟨by decide, hn⟩)
        (decide_eq_true (Nat.dvd_trans (Nat.dvd_zero _) hk)))
    · omega
  exact ⟨Nat.lt_of_not_ge (fun h => hr.1 (noSmall _ (Nat.dvd_refl _) h)), noSmall⟩

private theorem prod_coprime {d : Nat} {gs : List Nat}
    (h : ∀ g ∈ gs, Nat.gcd d g = 1) : Nat.gcd d gs.prod = 1 := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.prod_cons, Nat.gcd_mul_right_right_of_gcd_eq_one (h g (by simp))]
    exact ih fun k hk => h k (by simp [hk])

private theorem prod_divides {v : Nat} {gs : List Nat}
    (h : ∀ g ∈ gs, g ∣ v) (pair : gs.Pairwise fun j k => Nat.gcd j k = 1) : gs.prod ∣ v := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp pair
    have dv := ih (fun k hk => h k (by simp [hk])) tail
    have cop := prod_coprime head
    obtain ⟨t, ht⟩ := dv
    have dg := h g (by simp)
    rw [ht] at dg
    have dd := Nat.dvd_gcd_mul_iff_dvd_mul.mpr dg
    rw [cop, Nat.one_mul] at dd
    rw [List.prod_cons, ht, Nat.mul_comm g]
    exact Nat.mul_dvd_mul_left _ dd

private theorem prod_lower {n : Nat} {gs : List Nat} (h : ∀ g ∈ gs, n < g) :
    n ^ gs.length ≤ gs.prod := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.prod_cons, List.length_cons, Nat.pow_succ, Nat.mul_comm _ n]
    exact Nat.mul_le_mul (Nat.le_of_lt (h g (by simp))) (ih fun k hk => h k (by simp [hk]))

private theorem remaining_row {n : Nat} {a v R : Int} (hn : 2 ≤ n)
    (unit : ∀ i k : Nat, (k : Int) ∣ entry a R i → (k : Int) ∣ v → Int.gcd (k : Int) R = 1)
    (nz : v ≠ 0) (size : v.natAbs ≤ n ^ (n/16)) :
    (List.range n).countP (fun i => remaining n (entry a R i, v)) ≤ n/16 := by
  let xs := (List.range n).filter fun i => remaining n (entry a R i, v)
  let g := fun i => Int.gcd (entry a R i) v
  have good (i : Nat) (hi : i ∈ xs) :
      n < g i ∧ ∀ k, k ∣ g i → k ≤ n → k = 1 :=
    remaining_spec hn (List.mem_filter.mp hi).2
  have pair : (xs.map g).Pairwise fun j k => Nat.gcd j k = 1 := by
    rw [List.pairwise_map]
    refine (List.pairwise_lt_range.filter _).imp_of_mem ?_
    intro i j hi hj hij
    let k := Nat.gcd (g i) (g j)
    have ki : k ∣ g i := Nat.gcd_dvd_left ..
    have kj : k ∣ g j := Nat.gcd_dvd_right ..
    have i' := Int.dvd_gcd_iff.mp ki
    have j' := Int.dvd_gcd_iff.mp kj
    have sep := spacing (unit i k i'.1 i'.2) hij i'.1 j'.1
    have jn := List.mem_range.mp (List.mem_filter.mp hj).1
    exact (good i hi).2 k ki (by omega)
  have dv : (xs.map g).prod ∣ v.natAbs := by
    apply prod_divides _ pair
    intro d hd
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd
    exact Int.gcd_dvd_natAbs_right ..
  have lo : n ^ (xs.map g).length ≤ (xs.map g).prod := by
    apply prod_lower
    intro d hd
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
    exact (good i hi).1
  rw [List.length_map] at lo
  rw [List.countP_eq_length_filter]
  exact (Nat.pow_le_pow_iff_right hn).mp (Nat.le_trans lo
    (Nat.le_trans (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) dv) size))

private theorem zero_count {b R : Int} {n : Nat} (hR : R ≠ 0) :
    (List.range n).countP (fun j => decide (entry b R j = 0)) ≤ 1 := by
  rw [List.countP_eq_length_filter]
  have emptyPairs : ((List.range n).filter (fun j => decide (entry b R j = 0))).Pairwise
      (fun _ _ => False) := by
    rw [List.pairwise_filter]
    refine List.pairwise_lt_range.imp ?_
    intro i j hij hi hj
    exact Nat.ne_of_lt hij (entry_inj hR ((_root_.of_decide_eq_true hi).trans
      (_root_.of_decide_eq_true hj).symm))
  generalize (List.range n).filter _ = l at *
  cases l with
  | nil => simp
  | cons j l =>
    cases l with
    | nil => simp
    | cons i l => exact False.elim ((List.pairwise_cons.mp emptyPairs).1 i (by simp))

private theorem remaining_bound {n : Nat} {a b R : Int} (hn : 2 ≤ n) (hR : R ≠ 0)
    (hc : Int.gcd (Int.gcd a b : Int) R = 1) (size : ∀ j < n, (entry b R j).natAbs ≤ n ^ (n/16)) :
    (grid a b R n).countP (remaining n) ≤ n * (n/16) + n := by
  rw [grid_tally]
  let zero := fun j => decide (entry b R j = 0)
  refine Nat.le_trans (tally_mono (g := fun j => n/16 + if zero j then n else 0) ?_) ?_
  · intro j hj
    split
    · have h := List.countP_le_length (l := List.range n)
        (p := fun i => remaining n (entry a R i, entry b R j))
      rw [List.length_range] at h
      omega
    next hz =>
      exact remaining_row hn (fun _ _ => common_unit hc) (fun he => hz (decide_eq_true he))
        (size j (List.mem_range.mp hj))
  · rw [tally_add, tally_const, tally_count, List.length_range]
    have h := Nat.mul_le_mul_right n (zero_count (n := n) (b := b) hR)
    rw [Nat.one_mul] at h
    exact Nat.add_le_add_left h _

/-- Actual primitive integral pairs in a progression box. -/
def primitiveBox (a b R : Int) (n : Nat) := (grid a b R n).filter primitive

/-- No duplicate pairs are counted. -/
theorem primitiveBox_nodup {a b R : Int} {n : Nat} (hR : R ≠ 0) :
    (primitiveBox a b R n).Nodup :=
  List.Pairwise.filter _ (grid_nodup hR)

/-- Each counted pair has gcd one and lies in the indicated progressions. -/
theorem primitiveBox_spec {a b R : Int} {n : Nat} {p : Int × Int}
    (hp : p ∈ primitiveBox a b R n) :
    Int.gcd p.1 p.2 = 1 ∧ ∃ i < n, ∃ j < n, p = (entry a R i, entry b R j) := by
  obtain ⟨h, prim⟩ := List.mem_filter.mp hp
  obtain ⟨j, hj, h⟩ := List.mem_flatMap.mp h
  obtain ⟨i, hi, eq⟩ := List.mem_map.mp h
  exact ⟨of_decide_eq_true prim, i, List.mem_range.mp hi, j, List.mem_range.mp hj, eq.symm⟩

/-- Finite version of the short box count. There are at least n²/8 distinct
primitive pairs for any admissible residue class, with signed starts.
The height condition is on the second progression only. -/
theorem primitive_count {a b R : Int} {n : Nat} (hn : 1024 ≤ n) (hR : R ≠ 0)
    (hc : Int.gcd (Int.gcd a b : Int) R = 1) (size : ∀ j < n, (entry b R j).natAbs ≤ n ^ (n/16)) :
    n * n ≤ 8 * (primitiveBox a b R n).length := by
  have h₂ : 2 ≤ n := by omega
  have cover := cover_count (grid a b R n) (small n) primitive (remaining n) hit (by
    intro p _
    by_cases hp : primitive p
    · exact .inl hp
    · by_cases hh : (small n).any (fun k => hit k p)
      · exact .inr (.inr (List.any_eq_true.mp hh))
      · exact .inr (.inl (by simp [remaining, hp, hh])))
  rw [grid_length] at cover
  have sm := Nat.le_trans (Nat.mul_le_mul_left 128
    (tally_mono fun k hk => hit_bound (a := a) (n := n) hc (mem_small.mp hk).1)) (deletion_sum n h₂)
  have large := remaining_bound (a := a) h₂ hR hc size
  have cut := Nat.mul_le_mul_left n (Nat.div_mul_le_self n 16)
  have big := Nat.mul_le_mul_right n hn
  rw [primitiveBox, ← List.countP_eq_length_filter]
  grind

end Counting



/-! ## The fiber bound in §4 -/

section Fibers

/-- Closure under homogeneous operations, used to construct a quotient
of degree one less without dividing integer coefficients. -/
private inductive Homogeneous : Nat → (Int → Int → Int) → Prop
  | const (c : Int) : Homogeneous 0 (fun _ _ => c)
  | plus {d f g} : Homogeneous d f → Homogeneous d g →
      Homogeneous d (fun x y => f x y + g x y)
  | scale {d f} (c : Int) : Homogeneous d f → Homogeneous d (fun x y => c * f x y)
  | timesX {d f} : Homogeneous d f → Homogeneous (d+1) (fun x y => x * f x y)
  | timesY {d f} : Homogeneous d f → Homogeneous (d+1) (fun x y => y * f x y)

private theorem pureY (c : Int) (d : Nat) : Homogeneous d (fun _ y => c * y ^ d) := by
  induction d with
  | zero => simpa using Homogeneous.const c
  | succ d ih =>
    have e : (fun (_ : Int) (y : Int) => c * y ^ (d+1)) = (fun _ y => y * (c * y ^ d)) := by
      funext x y
      rw [Int.pow_succ]
      grind
    rw [e]
    exact ih.timesY

private theorem form_degree {P : List Int} {d : Nat} (hp : P.length = d+1) :
    Homogeneous d (fun x y => form x y P) := by
  induction d generalizing P with
  | zero =>
    match P with
    | [c] => simpa [form] using Homogeneous.const c
    | [] | _ :: _ :: _ => simp at hp
  | succ d ih =>
    cases P with
    | nil => simp at hp
    | cons c cs =>
      have hl : cs.length = d+1 := by simpa using hp
      simp only [form, hl]
      exact (pureY c (d+1)).plus (ih hl).timesX

private theorem zero_degree {f : Int → Int → Int} (h : Homogeneous 0 f) (x y u v : Int) :
    f x y = f u v := by
  generalize he : 0 = d at h
  induction h with
  | const => rfl
  | plus _ _ ih jh => simp only [ih he, jh he]
  | scale _ _ ih => simp only [ih he]
  | timesX | timesY => omega

/-- Projective divided difference with denominators cleared.
A finite root (u,v) gives a quotient vanishing at all other directions. -/
private theorem difference {d : Nat} {f : Int → Int → Int} (h : Homogeneous d f)
    (u v : Int) :
    ∃ g, Homogeneous (d-1) g ∧ ∀ x y,
      v ^ d * f x y - y ^ d * f u v = (v*x - u*y) * g x y := by
  induction h with
  | const c => exact ⟨_, .const 0, by simp⟩
  | plus _ _ ih jh =>
    obtain ⟨g, hg, eg⟩ := ih
    obtain ⟨k, hk, ek⟩ := jh
    refine ⟨_, hg.plus hk, ?_⟩
    intro x y
    have := eg x y
    have := ek x y
    grind
  | scale c _ ih =>
    obtain ⟨g, hg, eg⟩ := ih
    refine ⟨_, hg.scale c, ?_⟩
    intro x y
    have := eg x y
    grind
  | @timesX d f hf ih =>
    cases d with
    | zero =>
      refine ⟨_, hf, ?_⟩
      intro x y
      have := zero_degree hf x y u v
      grind
    | succ d =>
      obtain ⟨g, hg, eg⟩ := ih
      refine ⟨_, (hf.scale (v ^ (d+1))).plus (hg.timesY.scale u), ?_⟩
      intro x y
      have := congrArg (fun a => u*y*a) (eg x y)
      rw [Int.pow_succ v (d+1), Int.pow_succ y (d+1)]
      grind
  | @timesY d f hf ih =>
    cases d with
    | zero =>
      refine ⟨_, .const 0, ?_⟩
      intro x y
      have := zero_degree hf x y u v
      grind
    | succ d =>
      obtain ⟨g, hg, eg⟩ := ih
      refine ⟨_, hg.timesY.scale v, ?_⟩
      intro x y
      have := congrArg (fun a => v*y*a) (eg x y)
      rw [Int.pow_succ v (d+1), Int.pow_succ y (d+1)]
      grind

private theorem same_line {x y u v : Int} (hp : Int.gcd x y = 1) (hq : Int.gcd u v = 1)
    (parallel : v*x = u*y) : (x, y) = (u, v) ∨ (x, y) = (-u, -v) := by
  have absx : x.natAbs = u.natAbs := by
    have h : Int.gcd (u*x) (v*x) = Int.gcd (u*x) (u*y) := by rw [parallel]
    rwa [Int.gcd_mul_right, Int.gcd_mul_left, hp, hq, Nat.one_mul, Nat.mul_one] at h
  by_cases hu : u = 0
  · subst u
    have hx : x = 0 := by omega
    subst x
    simp only [Int.gcd_zero_left] at hp hq
    rcases Int.natAbs_eq_natAbs_iff.mp (hp.trans hq.symm) with eq | eq
    · exact Or.inl (by rw [eq])
    · exact Or.inr (by simp [eq])
  · rcases Int.natAbs_eq_natAbs_iff.mp absx with h | h
    · have : y = v := Int.eq_of_mul_eq_mul_left hu (by grind)
      grind
    · have : y = -v := Int.eq_of_mul_eq_mul_left hu (by grind)
      grind

private theorem at_most_two {xs : List (Int × Int)} (nd : xs.Nodup)
    {u v : Int} (prim : Int.gcd u v = 1)
    (line : ∀ p ∈ xs, Int.gcd p.1 p.2 = 1 ∧ v*p.1 = u*p.2) : xs.length ≤ 2 := by
  have either (p : Int × Int) (hp : p ∈ xs) : p = (u,v) ∨ p = (-u,-v) :=
    same_line (line p hp).1 prim (line p hp).2
  match xs with
  | [] | [_] | [_, _] => simp
  | a :: b :: c :: t =>
    have := either a (by simp)
    have := either b (by simp)
    have := either c (by simp)
    simp only [List.nodup_cons, List.mem_cons] at nd
    grind

private theorem root_count {d : Nat} {f : Int → Int → Int} (hf : Homogeneous d f)
    {X Y : Int} (nz : f X Y ≠ 0) {xs : List (Int × Int)} (nd : xs.Nodup)
    (roots : ∀ p ∈ xs, Int.gcd p.1 p.2 = 1 ∧ f p.1 p.2 = 0) :
    xs.length ≤ 2 * d := by
  induction d generalizing f xs with
  | zero =>
    cases xs with
    | nil => simp
    | cons p ps => exact False.elim (nz ((zero_degree hf X Y p.1 p.2).trans
        (roots p (by simp)).2))
  | succ d ih =>
    by_cases finite : ∃ p ∈ xs, p.2 ≠ 0
    · obtain ⟨⟨u,v⟩, mem, hv⟩ := finite
      obtain ⟨prim, zero⟩ := roots (u,v) mem
      obtain ⟨g, hg, diff⟩ := difference hf u v
      have factor (x y : Int) : v ^ (d+1) * f x y = (v*x - u*y) * g x y := by
        simpa only [zero, Int.mul_zero, Int.sub_zero] using diff x y
      have ng : g X Y ≠ 0 := by
        intro he
        exact Int.mul_ne_zero (Int.pow_ne_zero hv) nz
          ((factor X Y).trans (by rw [he, Int.mul_zero]))
      let test := fun p : Int × Int => decide (v*p.1 = u*p.2)
      have bound : (xs.filter test).length ≤ 2 := by
        apply at_most_two (List.Pairwise.filter _ nd) prim
        intro p hp
        obtain ⟨hm, h⟩ := List.mem_filter.mp hp
        exact ⟨(roots p hm).1, of_decide_eq_true h⟩
      have rest := ih hg ng (List.Pairwise.filter (fun p => !test p) nd) (by
        intro p hp
        obtain ⟨hm, h⟩ := List.mem_filter.mp hp
        obtain ⟨pr, z⟩ := roots p hm
        refine ⟨pr, ?_⟩
        have e := (factor p.1 p.2).symm
        rw [z, Int.mul_zero] at e
        rcases Int.mul_eq_zero.mp e with he | he
        · have eq : v*p.1 = u*p.2 := by omega
          simp [test, eq] at h
        · exact he)
      have splitLen := (List.filter_append_perm test xs).length_eq
      rw [List.length_append] at splitLen
      omega
    · have bound : xs.length ≤ 2 := by
        apply at_most_two nd (u := 1) (v := 0) (by decide)
        intro p hp
        have zero : p.2 = 0 := by
          by_cases h : p.2 = 0
          · exact h
          · exact False.elim (finite ⟨p, hp, h⟩)
        exact ⟨(roots p hp).1, by simp [zero]⟩
      omega

/-- A nonzero integral binary form has at most 2d distinct primitive
zeros, with the direction at infinity included. -/
theorem primitive_zeros {d : Nat} {P : List Int} (hp : P.length = d+1)
    {X Y : Int} (nz : form X Y P ≠ 0) {xs : List (Int × Int)} (nd : xs.Nodup)
    (roots : ∀ p ∈ xs, Int.gcd p.1 p.2 = 1 ∧ form p.1 p.2 P = 0) :
    xs.length ≤ 2 * d :=
  root_count (form_degree hp) nz nd roots

end Fibers



/-! ## Counting the normalized image -/

section Output

/-- A single nonzero determinant certifies that the two forms are
independent. The witness need not lie inside the parameter box. -/
def Independent (P Q : List Int) : Prop :=
  ∃ x y u v : Int, form x y P * form u v Q ≠ form x y Q * form u v P

private theorem direction_witness {P Q : List Int} (hi : Independent P Q)
    {a b : Int} (prim : Int.gcd a b = 1) :
    ∃ x y, b * form x y P + (-a) * form x y Q ≠ 0 := by
  obtain ⟨x,y,u,v,det⟩ := hi
  by_cases h : b * form x y P + (-a) * form x y Q = 0
  · refine ⟨u,v, ?_⟩
    intro e
    have nd : form x y P * form u v Q - form x y Q * form u v P ≠ 0 := by omega
    have kill (t : Int) (ht : t * (form x y P * form u v Q - form x y Q * form u v P) = 0) :
        t = 0 := (Int.mul_eq_zero.mp ht).resolve_right nd
    have ha : a = 0 := kill a (by
      have := congrArg (fun t => t * form u v P) h
      have := congrArg (fun t => t * form x y P) e
      grind)
    have hb : b = 0 := kill b (by
      have := congrArg (fun t => t * form u v Q) h
      have := congrArg (fun t => t * form x y Q) e
      grind)
    simp [ha, hb] at prim
  · exact ⟨x,y,h⟩

/-- Each fixed primitive output has at most 2d distinct primitive inputs,
before clearing the common scale A. -/
theorem fiber_bound {d : Nat} {P Q : List Int} (hp : P.length = d+1) (hq : Q.length = d+1)
    (hi : Independent P Q) {a b : Int} (prim : Int.gcd a b = 1)
    {xs : List (Int × Int)} (nd : xs.Nodup)
    (fiber : ∀ p ∈ xs, Int.gcd p.1 p.2 = 1 ∧ b * form p.1 p.2 P = a * form p.1 p.2 Q) :
    xs.length ≤ 2 * d := by
  obtain ⟨x,y,nz⟩ := direction_witness hi prim
  apply root_count (((form_degree hp).scale b).plus ((form_degree hq).scale (-a))) nz nd
  intro p h
  obtain ⟨hp', hz⟩ := fiber p h
  exact ⟨hp', by grind⟩

private theorem support {α : Type} [DecidableEq α] (xs : List α) :
    ∃ ys : List α, ys.Nodup ∧ ∀ y, y ∈ ys ↔ y ∈ xs := by
  induction xs with
  | nil => exact ⟨[], by simp⟩
  | cons x xs ih =>
    obtain ⟨ys, nd, mem⟩ := ih
    by_cases h : x ∈ ys
    · refine ⟨ys, nd, ?_⟩
      intro y
      rw [List.mem_cons, ← mem]
      grind
    · exact ⟨x :: ys, List.nodup_cons.mpr ⟨h, nd⟩, by simp [mem]⟩

private theorem union_bound {α β : Type} (xs : List α) (ys : List β) (bad : β → α → Bool)
    (cover : ∀ x ∈ xs, ∃ y ∈ ys, bad y x) :
    xs.length ≤ tally ys (fun y => xs.countP (bad y)) := by
  have bound := cover_count xs ys (fun _ => false) (fun _ => false) bad
    (fun x hx => .inr (.inr (cover x hx)))
  have z : xs.countP (fun _ => false) = 0 := List.countP_eq_zero.mpr (by simp)
  rwa [z, Nat.zero_add] at bound

private theorem image_size {α β : Type} [DecidableEq β] {xs : List α} {ys : List β}
    {f : α → β} {k : Nat} (cover : ∀ x ∈ xs, f x ∈ ys)
    (fibers : ∀ y ∈ ys, (xs.filter fun x => decide (f x = y)).length ≤ k) :
    xs.length ≤ ys.length * k := by
  have bound := union_bound xs ys (fun y x => decide (f x = y))
    (fun x hx => ⟨f x, cover x hx, by simp⟩)
  rw [← tally_const]
  exact Nat.le_trans bound (tally_mono fun y hy => by
    rw [List.countP_eq_length_filter]
    exact fibers y hy)

/-- The anchor in §4 exists in every admissible class. A finite box
suffices even with a whole list of forbidden zero sets. One nonzero
evaluation per form certifies that its zero set is proper. -/
theorem primitive_anchor {a b M : Int} (hm : M ≠ 0)
    (hc : Int.gcd (Int.gcd a b : Int) M = 1) (forms : List (List Int))
    (nz : ∀ P ∈ forms, ∃ x y, form x y P ≠ 0) :
    ∃ u v : Int, Int.gcd u v = 1 ∧ M ∣ u - a ∧ M ∣ v - b ∧
      ∀ P ∈ forms, form u v P ≠ 0 := by
  let bound := fun P : List Int => 2 * (P.length - 1)
  let D := tally forms bound
  let n := 1024 + b.natAbs + M.natAbs + 8 * D
  let xs := primitiveBox a b M n
  have hn : 1024 ≤ n := by unfold n; omega
  have size (j : Nat) (hj : j < n) : (entry b M j).natAbs ≤ n ^ (n/16) := by
    have h := Int.natAbs_add_le b (M * j)
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h
    have hb := Nat.mul_le_mul_left b.natAbs (show 1 ≤ n by omega)
    have hM := Nat.mul_le_mul_left M.natAbs (Nat.le_of_lt hj)
    have enough := Nat.mul_le_mul_right n (show b.natAbs + M.natAbs ≤ n by unfold n; omega)
    rw [Nat.add_mul] at enough
    apply Nat.le_trans h
    apply Nat.le_trans _ (Nat.pow_le_pow_right (by omega : 0 < n) (by omega : 2 ≤ n/16))
    rw [Nat.pow_two]
    omega
  have many : n*n ≤ 8 * xs.length := primitive_count hn hm hc size
  let bad := fun (P : List Int) (p : Int × Int) => decide (form p.1 p.2 P = 0)
  have few (P : List Int) (hp : P ∈ forms) : xs.countP (bad P) ≤ bound P := by
    obtain ⟨x,y,hxy⟩ := nz P hp
    have len : P.length = P.length - 1 + 1 := by
      cases P with
      | nil => simp [form] at hxy
      | cons => simp
    rw [List.countP_eq_length_filter]
    apply primitive_zeros len hxy (List.Pairwise.filter _ (primitiveBox_nodup hm))
    intro p h
    obtain ⟨mem,zero⟩ := List.mem_filter.mp h
    exact ⟨(primitiveBox_spec mem).1, of_decide_eq_true zero⟩
  have avoid : ∃ p ∈ xs, ∀ P ∈ forms, form p.1 p.2 P ≠ 0 := by
    apply Classical.byContradiction
    intro no
    have cover : ∀ p ∈ xs, ∃ P ∈ forms, bad P p := by
      intro p hp
      apply Classical.byContradiction
      intro none
      exact no ⟨p,hp,fun P hP zero => none ⟨P,hP,decide_eq_true zero⟩⟩
    have smallBox : xs.length ≤ D :=
      Nat.le_trans (union_bound xs forms bad cover) (tally_mono few)
    have big := Nat.mul_le_mul_left n (show 1 ≤ n by omega)
    have excess : 8 * D < n := by unfold n; omega
    omega
  obtain ⟨p,hp,ok⟩ := avoid
  obtain ⟨prim,i,_,j,_,eq⟩ := primitiveBox_spec hp
  refine ⟨p.1,p.2,prim,?_,?_,ok⟩
  · rw [eq]
    exact ⟨i, by simp only [entry]; omega⟩
  · rw [eq]
    exact ⟨j, by simp only [entry]; omega⟩

/-- The primitive image of a progression box for Theorem 2. The fixed data
are the coefficient lists and two chart identities at the anchor and at
each primitive input. The bound counts distinct normalized outputs and
provides a preimage in the box for each of them. -/
theorem primitive_outputs {d n A B M : Nat} {P Q : List Int} {a₀ b₀ u₀ v₀ : Int}
    (hp : P.length = d+1) (hq : Q.length = d+1) (hi : Independent P Q)
    (ha : 0 < A) (base : Int.gcd a₀ b₀ = 1)
    (p₀ : form 0 1 P = (A : Int) * a₀) (q₀ : form 0 1 Q = (A : Int) * b₀)
    (anchor : ChartIdentities B 0 1 (form 0 1 P) (form 0 1 Q))
    (hn : 1024 ≤ n) (step : (B : Int) * M ≠ 0)
    (hu : (B : Int) * M ∣ u₀) (hv : (B : Int) * M ∣ v₀ - 1)
    (size : ∀ j < n, (entry v₀ ((B : Int) * M) j).natAbs ≤ n ^ (n/16))
    (ids : ∀ p ∈ primitiveBox u₀ v₀ ((B : Int) * M) n,
      ChartIdentities B p.1 p.2 (form p.1 p.2 P) (form p.1 p.2 Q)) :
    ∃ ys : List (Int × Int), ys.Nodup ∧ n*n ≤ 16*d*ys.length ∧
      ∀ y ∈ ys, Int.gcd y.1 y.2 = 1 ∧ (M : Int) ∣ y.1 - a₀ ∧ (M : Int) ∣ y.2 - b₀ ∧
        ∃ p ∈ primitiveBox u₀ v₀ ((B : Int) * M) n,
          form p.1 p.2 P = (A : Int) * y.1 ∧ form p.1 p.2 Q = (A : Int) * y.2 := by
  let R := (B : Int) * M
  let xs := primitiveBox u₀ v₀ R n
  let f := fun p : Int × Int => (form p.1 p.2 P / (A : Int), form p.1 p.2 Q / (A : Int))
  have unit : Int.gcd v₀ R = 1 := by
    obtain ⟨t, ht⟩ := hv
    rw [show v₀ = 1 + R * t by unfold R; omega, Int.gcd_add_mul_left_left, Int.gcd_one_left]
  have pre : n*n ≤ 8 * xs.length := primitive_count hn step
    (divisor_unit unit (Int.gcd_dvd_right u₀ v₀)) size
  have normalized (p : Int × Int) (h : p ∈ xs) :
      Int.gcd (f p).1 (f p).2 = 1 ∧ (M : Int) ∣ (f p).1 - a₀ ∧ (M : Int) ∣ (f p).2 - b₀ ∧
      form p.1 p.2 P = (A : Int) * (f p).1 ∧ form p.1 p.2 Q = (A : Int) * (f p).2 := by
    obtain ⟨pr,i,_,j,_,eq⟩ := primitiveBox_spec h
    have cu : R ∣ p.1 := by
      rw [eq]
      exact Int.dvd_add hu (Int.dvd_mul_right ..)
    have cv : R ∣ p.2 - 1 := by
      rw [eq]
      change R ∣ v₀ + R * j - 1
      rw [show v₀ + R * j - 1 = v₀ - 1 + R * j by omega]
      exact Int.dvd_add hv (Int.dvd_mul_right ..)
    obtain ⟨_,a,b,pa,qb,g,ca,cb⟩ :=
      primitive_values P Q ha base p₀ q₀ anchor (ids p h) pr cu cv
    have fe : f p = (a,b) := by
      dsimp only [f]
      rw [pa, qb, Int.mul_ediv_cancel_left _ (by omega), Int.mul_ediv_cancel_left _ (by omega)]
    rw [fe]
    exact ⟨g,ca,cb,pa,qb⟩
  obtain ⟨ys, nd, mem⟩ := support (xs.map f)
  have out (y : Int × Int) (hy : y ∈ ys) :
      Int.gcd y.1 y.2 = 1 ∧ (M : Int) ∣ y.1 - a₀ ∧ (M : Int) ∣ y.2 - b₀ ∧
      ∃ p ∈ xs, form p.1 p.2 P = (A : Int) * y.1 ∧ form p.1 p.2 Q = (A : Int) * y.2 := by
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp ((mem y).mp hy)
    obtain ⟨g,ca,cb,pq⟩ := normalized p hp'
    exact ⟨g,ca,cb,p,hp',pq⟩
  refine ⟨ys,nd,?_,out⟩
  have bound : xs.length ≤ ys.length * (2*d) := by
    apply image_size (f := f) (fun p h => (mem _).mpr (List.mem_map.mpr ⟨p,h,rfl⟩))
    intro y hy
    apply fiber_bound hp hq hi (out y hy).1 (List.Pairwise.filter _ (primitiveBox_nodup step))
    intro p h
    obtain ⟨hm, he⟩ := List.mem_filter.mp h
    have eq : f p = y := of_decide_eq_true he
    obtain ⟨_,_,_,pa,qb⟩ := normalized p hm
    rw [eq] at pa qb
    exact ⟨(primitiveBox_spec hm).1, by rw [pa,qb]; grind⟩
  exact Nat.le_trans pre (Nat.le_trans (Nat.mul_le_mul_left 8 bound) (Nat.le_of_eq (by grind)))

end Output



/-! ## Logarithmic thresholds and the reverse inclusions -/

section Thresholds
variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Last step of Lemma 3 in logarithms. Here m is the auxiliary degree,
w is the degree of G and the loss parameter is η = e m. The three
inequalities off the zero set give the height comparison, (A) and (9).
At a zero of the auxiliary product only the exceptional height is needed. -/
theorem radical_transfer {m w e u r a k b u₀ : R} {aux : Int}
    (hm : 0 ≤ m) (hw : 0 ≤ w) (he : 0 ≤ e) (hu : 0 ≤ u) (hr : 0 ≤ r)
    (ha : 0 ≤ a) (hk : 0 ≤ k) (hb : 0 ≤ b) (h₀ : 0 ≤ u₀)
    (exceptional : aux = 0 → u ≤ u₀)
    (ordinary : aux ≠ 0 → ∃ z t : R,
      m*u ≤ z+a ∧ z ≤ k + (1+e)*t ∧ t ≤ r + (m+2-w)*u + b) :
    (w - 2 - e*m)*u ≤ r + a + k + b + w*u₀ := by
  have em := mul_nonneg he hm
  have cost := mul_nonneg hw h₀
  by_cases hz : aux = 0
  · have := mul_le_mul_of_nonneg_left (exceptional hz) hw
    have := mul_nonneg em hu
    grind
  · obtain ⟨z,t,height,abc,comparison⟩ := ordinary hz
    have pos : 0 < 1 + e := by grind
    have bound := mul_le_mul_of_nonneg_left comparison (le_of_lt pos)
    have slack := mul_nonneg he (mul_nonneg em hu)
    have extra := mul_nonneg he (show 0 ≤ a + k + w*u₀ by grind)
    apply (mul_le_mul_iff_of_pos_left pos).mp
    grind

private theorem sum_deficit (rows : List ι) (h r : ι → R) {z : R} (hz : 0 < z) :
    total rows (fun i => h i - r i / z) * z = total rows h * z - total rows r := by
  induction rows with
  | nil => simp only [total_nil]; grind
  | cons i is ih =>
    have clear : r i / z * z = r i := Field.div_mul_cancel (by grind)
    simp only [total_cons]
    grind

/-- Outer inclusion in Theorem 2 at finite height. Apply (8) with η = ε/2
to the original product. The variable g is its log radical and z = log Z.
No disjointness of the evaluated prime sets is required. -/
theorem binary_outer {rows : List ι} {h r E : ι → R} {z ε C g : R}
    (hz : 0 < z) (hr : ∀ i ∈ rows, 0 ≤ r i)
    (product : g ≤ total rows r)
    (lower : (2 * total rows h - 4 - ε) * z ≤ 2 * (g + C))
    (upper : ∀ i ∈ rows, r i ≤ h i * z + E i)
    (large : 2 * C < ε * z) (each : ∀ i ∈ rows, E i < ε * z) :
    total rows (fun i => h i - r i / z) < 2 + ε ∧
      ∀ i ∈ rows, 0 ≤ r i / z ∧ r i / z < h i + ε := by
  constructor
  · apply (mul_lt_mul_iff_of_pos_right hz).mp
    rw [sum_deficit rows h r hz]
    grind
  · intro i hi
    have clear : r i / z * z = r i := Field.div_mul_cancel (by grind)
    have := hr i hi
    have := upper i hi
    have := each i hi
    constructor
    · apply (mul_le_mul_iff_of_pos_right hz).mp
      grind
    · apply (mul_lt_mul_iff_of_pos_right hz).mp
      grind

/-- Uniform passage from t = log T to s = (log Z)/d. The parameter
radius β bounds the change from t to log W, and ℓ may be log 4.
A single threshold suffices for all normalizations in this interval. -/
theorem normalization_window {D t u β ℓ cost : R}
    (hd : 0 < D) (near : u ≤ t + β ∧ t ≤ u + β)
    (hc : 0 ≤ cost) (large : D * cost + 2 * ℓ < 2 * (D * t)) :
    ∀ z : R, D * t - ℓ ≤ z → z ≤ D * t + ℓ →
      let s := z / D
      0 < s ∧ D * s = z ∧ u ≤ s + (β + ℓ/D) ∧ s ≤ u + (β + ℓ/D) ∧ cost < 2*s := by
  intro z lo hi
  have clear (x : R) : x / D * D = x := Field.div_mul_cancel (by grind)
  have := clear z
  have := clear ℓ
  have left := mul_le_mul_of_nonneg_left near.1 (le_of_lt hd)
  have right := mul_le_mul_of_nonneg_left near.2 (le_of_lt hd)
  have absorb : cost < 2 * (z / D) := by
    apply (mul_lt_mul_iff_of_pos_right hd).mp
    grind
  refine ⟨by grind, by grind, ?_, ?_, absorb⟩ <;>
    apply (mul_le_mul_iff_of_pos_right hd).mp <;> grind

/-- Apply Theorem 2 to the three degree-one forms and a common nonzero
logarithmic scale z, in particular z = log(a+b). This gives the strict
4/d error of (1) directly from (11). -/
theorem three_radicals [DecidableLE R] {x r E : Fin 3 → R}
    {d : Nat} {u C b s z : R} (hd : 1 ≤ d)
    (cube : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (sum : 1 ≤ x 0 + x 1 + x 2)
    (hC : 0 ≤ C) (hE : ∀ i, 0 ≤ E i)
    (lower : (4 * total [0,1,2] (weights d (fun _ => 1) x) - 9) * u ≤
      4 * (total [0,1,2] r + C))
    (upper : ∀ i, r i ≤ weights d (fun _ => 1) x i * u + E i)
    (hs : 0 < s) (scale : (d : R) * s = z) (close : u ≤ s + b ∧ s ≤ u + b)
    (large : errorCost [0,1,2] (weights d (fun _ => 1) x) E C b < 2 * s) :
    ∀ i, -4 < (d : R) * (r i / z - x i) ∧ (d : R) * (r i / z - x i) < 4 := by
  have valid := (three_targets x).mpr ⟨cube,sum⟩
  have bounds := binary_form_bounds hd valid hC (fun i _ => hE i) lower
    (fun i _ => upper i) s hs close.1 close.2 large
  intro i
  have mem : i ∈ [0,1,2] := by simp; omega
  have h := (bounds.2 i mem).2.2
  rw [Semiring.natCast_one, scale] at h
  grind

end Thresholds

end RadicalLimits
