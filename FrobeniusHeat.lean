import Init

/-!
# Finite heat estimates for joint Frobenius data

We sum over a list of finite characters and an initial segment of angular
degrees. The entries of `b` are coefficient magnitudes, with zero inserted at
the omitted constant pair. All scalar inequalities work in an ordered field.
The heat and logarithm laws below are on natural arguments only.

Sections 5 and 6 use the same pairing for orthogonal expansions and event
tests. The heat estimate keeps the damping on the known coefficients.
The sampling bound uses one window on the appropriate class per sample.
-/

set_option autoImplicit false

namespace FrobeniusHeat
open Std Lean.Grind
open Semiring CommSemiring OrderedAdd OrderedRing Field.IsOrdered
attribute [local instance] Semiring.natCast

universe u v w z
variable {R : Type u} {ι : Type v}
variable [Field R]

/-- Finite sum with multiplicity. -/
def total (xs : List ι) (f : ι → R) : R :=
  xs.foldr (fun x s => f x + s) 0

@[simp] private theorem total_nil (f : ι → R) : total [] f = 0 := rfl
@[simp] private theorem total_cons (x : ι) (xs : List ι) (f : ι → R) :
    total (x :: xs) f = f x + total xs f := rfl

private theorem total_scale (xs : List ι) (f : ι → R) (c : R) :
    total xs (fun i => f i * c) = total xs f * c := by
  induction xs with
  | nil => exact (zero_mul c).symm
  | cons i xs ih => rw [total_cons, ih, total_cons, right_distrib]

/-- The dimension factor, equal to the group order for the full dual. -/
def dimensionMass (ts : List ι) (d : ι → R) : R := total ts fun i => d i ^ 2

/-- Squared coefficient mass at angular degree `k`. -/
def modeMass (ts : List ι) (b : ι → Nat → R) (k : Nat) : R :=
  total ts fun i => b i k ^ 2

/-- The moment through degree `J`, including the nontrivial terms at degree zero. -/
def moment (ts : List ι) (b : ι → Nat → R) (J : Nat) : R :=
  total (List.range (J + 1)) (modeMass ts b)

/-- First `N` angular degrees of the squared heat norm, with `D n = exp (-t n)`. -/
def heatEnergy (ts : List ι) (b : ι → Nat → R) (D : Nat → R) (N : Nat) : R :=
  total (List.range N) fun k => D (2 * (k * (k + 2))) * modeMass ts b k

section Estimates
variable [LE R] [LT R] [IsLinearOrder R] [OrderedRing R]

private theorem total_mono {xs : List ι} {f g : ι → R}
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact le_refl _
  | cons x xs ih =>
    exact add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem total_nn {xs : List ι} {f : ι → R} (h : ∀ x ∈ xs, 0 ≤ f x) :
    0 ≤ total xs f := by
  induction xs with
  | nil => exact le_refl _
  | cons x xs ih =>
    have e := add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
    rwa [add_zero] at e

private theorem plus_nn {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x + y := by
  simpa only [add_zero] using add_le_add hx hy

variable [LawfulOrderLT R]

private theorem product_le {x y a b : R} (hx : 0 ≤ x) (hb : 0 ≤ b)
    (h : x ≤ a) (h' : y ≤ b) : x * y ≤ a * b :=
  le_trans (mul_le_mul_of_nonneg_left h' hx) (mul_le_mul_of_nonneg_right h hb)

private theorem square_le {x y : R} (hx : 0 ≤ x) (h : x ≤ y) : x ^ 2 ≤ y ^ 2 := by
  rw [pow_two, pow_two]
  exact product_le hx (le_trans hx h) h h

private theorem one_more_nn (k : Nat) : (0 : R) ≤ (k : R) + 1 :=
  plus_nn natCast_nonneg zero_le_one

omit [LawfulOrderLT R] in
private theorem count_bound {xs : List ι} {f : ι → R} {C : R}
    (h : ∀ x ∈ xs, f x ≤ C) : total xs f ≤ (xs.length : R) * C := by
  induction xs with
  | nil =>
    rw [total_nil, List.length_nil, natCast_zero, zero_mul]
    exact le_refl _
  | cons x xs ih =>
    rw [total_cons, List.length_cons, natCast_succ, right_distrib, one_mul, add_comm _ C]
    exact add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Pointwise input for one degree. Use the analytic factor up to the cutoff
and the elementary factor `1` beyond it. -/
def CoefficientBound (ts : List ι) (d : ι → R) (b : ι → Nat → R) (k : Nat) (e : R) : Prop :=
  ∀ i ∈ ts, 0 ≤ b i k ∧ b i k ≤ d i * ((k : R) + 1) * e

variable {ts : List ι} {d : ι → R} {b : ι → Nat → R}
variable {k J H : Nat} {c : R}

/-- Squaring costs the sum of squared dimensions, with no extra character count. -/
theorem modeMass_le {e : R} (h : CoefficientBound ts d b k e) :
    modeMass ts b k ≤ dimensionMass ts d * (((k : R) + 1) ^ 2 * e ^ 2) := by
  unfold modeMass dimensionMass
  rw [← total_scale]
  apply total_mono
  intro i hi
  exact le_trans (square_le (h i hi).1 (h i hi).2) (le_of_eq (by grind))

/-- The laws used for `L n = B + log n` on positive integers with `B ≥ 0`.
A constant nonnegative function also works. -/
structure Cost (L : Nat → R) : Prop where
  nonneg : ∀ n, 0 < n → 0 ≤ L n
  mono : ∀ {m n}, 0 < m → m ≤ n → L m ≤ L n
  subadd : ∀ m n, 0 < m → 0 < n → L (m * n) ≤ L m + L n

variable {L D : Nat → R}

/-- Undamped part of (5) from (17), or the moment estimate from (18) for
constant cost. The cutoff `J` is inclusive. -/
theorem moment_le (hL : Cost L) (hc : 0 ≤ c)
    (low : ∀ k ≤ J, CoefficientBound ts d b k (c * L (k + 2))) :
    moment ts b J ≤ dimensionMass ts d * ((J : R) + 1) ^ 3 * (c * L (J + 2)) ^ 2 := by
  have hmass : 0 ≤ dimensionMass ts d := total_nn fun _ _ => sq_nonneg
  let C := dimensionMass ts d * (((J : R) + 1) ^ 2 * (c * L (J + 2)) ^ 2)
  have h : ∀ k ∈ List.range (J + 1), modeMass ts b k ≤ C := by
    intro k hk
    have hj := Nat.le_of_lt_succ (List.mem_range.mp hk)
    have hcast := natCast_le_natCast_of_le (R := R) k J hj
    apply le_trans (modeMass_le (low k hj))
    apply mul_le_mul_of_nonneg_left _ hmass
    apply product_le sq_nonneg sq_nonneg
    · exact square_le (one_more_nn k) (add_le_add hcast (le_refl _))
    · exact square_le (mul_nonneg hc (hL.nonneg _ (by omega)))
        (mul_le_mul_of_nonneg_left (hL.mono (by omega) (by omega)) hc)
  apply le_trans (count_bound h)
  rw [List.length_range, natCast_succ]
  unfold C
  exact le_of_eq (by grind)

/-- Laws of the exponential multiplier on integer multiples of the time step. -/
structure Damping (D : Nat → R) : Prop where
  zero : D 0 = 1
  nonneg : ∀ n, 0 ≤ D n
  anti : ∀ {m n}, m ≤ n → D n ≤ D m
  split : ∀ a b, D (a + b) = D a * D b

/-! ## Summing blocks of angular degrees -/

omit [LawfulOrderLT R] in
private theorem cost_block (hL : Cost L) (hH : 0 < H) (j : Nat)
    (hk : k < (j + 1) * H) : L (k + 2) ≤ ((j : R) + 1) * L (2 * H) := by
  apply le_trans (hL.mono (by omega) (show k + 2 ≤ (j + 1) * H + 1 by omega))
  clear hk
  induction j with
  | zero =>
    rw [natCast_zero, add_comm (0 : R), add_zero, one_mul, Nat.one_mul]
    exact hL.mono (by omega) (by omega)
  | succ j ih =>
    have h : (j + 1 + 1) * H + 1 ≤ ((j + 1) * H + 1) * 2 := by
      simp only [Nat.succ_mul]
      omega
    apply le_trans (hL.mono (by omega) h)
    apply le_trans (hL.subadd _ _ (by omega) (by omega))
    rw [natCast_succ, right_distrib ((j : R) + 1) 1, one_mul (L (2 * H))]
    exact add_le_add ih (hL.mono (m := 2) (n := 2 * H) (by omega) (by omega))

-- On jH ≤ k < (j+1)H use k(k+2) ≥ j H². The factors k+1 and L(k+2)
-- each cost at most one factor j+1 before squaring.
private def block (D : Nat → R) (H j : Nat) : R :=
  ((j : R) + 1) ^ 4 * D (j * H ^ 2)

private theorem block_nn (hD : Damping D) (H j : Nat) : 0 ≤ block D H j := by
  apply mul_nonneg _ (hD.nonneg _)
  rw [show ((j : R) + 1) ^ 4 = (((j : R) + 1) ^ 2) ^ 2 by grind]
  exact sq_nonneg

/-- Four powers of the block index cost at most a factor 16 per step. -/
private theorem block_halves (hD : Damping D) (hstep : 32 * D (H ^ 2) ≤ 1) (j : Nat) :
    2 * block D H (j + 1) ≤ block D H j := by
  have h : ((j : R) + 1 + 1) ≤ 2 * ((j : R) + 1) := by
    have hj : (0 : R) ≤ (j : R) := natCast_nonneg
    grind
  have h2 := square_le (plus_nn (one_more_nn j) zero_le_one) h
  have h4 := square_le sq_nonneg h2
  have a := mul_le_mul_of_nonneg_right h4 (mul_nonneg (hD.nonneg (j * H ^ 2)) (hD.nonneg (H ^ 2)))
  have hhalf := mul_le_mul_of_nonneg_left hstep (block_nn hD H j)
  unfold block at *
  rw [natCast_succ, Nat.succ_mul, hD.split]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem total_succ (f : Nat → R) (n : Nat) :
    total (List.range (n + 1)) f = total (List.range n) f + f n := by
  rw [List.range_succ]
  induction List.range n with
  | nil => simp only [List.nil_append, total_cons, total_nil, add_comm (0 : R)]
  | cons x xs ih => rw [List.cons_append, total_cons, ih, total_cons, add_assoc]

omit [LawfulOrderLT R] in
private theorem range_mono {f : Nat → R} (hf : ∀ k, 0 ≤ f k) {m n : Nat} (hle : m ≤ n) :
    total (List.range m) f ≤ total (List.range n) f := by
  induction hle with
  | refl => exact le_refl _
  | @step n _ ih =>
    rw [total_succ]
    simpa only [add_zero] using add_le_add ih (hf n)

omit [LawfulOrderLT R] in
private theorem range_block {f : Nat → R} {A : R} {m n : Nat}
    (h : ∀ k, m ≤ k → k < m + n → f k ≤ A) :
    total (List.range (m + n)) f ≤ total (List.range m) f + (n : R) * A := by
  induction n with
  | zero =>
    rw [Nat.add_zero, natCast_zero, zero_mul, add_zero]
    exact le_refl _
  | succ n ih =>
    rw [← Nat.add_assoc, total_succ, natCast_succ, right_distrib, one_mul, ← add_assoc]
    exact add_le_add (ih fun k hk he => h k hk (by omega)) (h _ (by omega) (by omega))

/-- Bound each partial sum together with the geometric remainder at its endpoint. -/
private theorem sum_blocks {f : Nat → R} {K : R} (hK : 0 ≤ K) (hH : 0 < H)
    (hD : Damping D) (hstep : 32 * D (H ^ 2) ≤ 1) (hf : ∀ k, 0 ≤ f k)
    (bound : ∀ j k, j * H ≤ k → k < (j + 1) * H → f k ≤ block D H j * K) (N : Nat) :
    total (List.range N) f ≤ 2 * (H : R) * K := by
  have budget (n : Nat) :
      total (List.range (n * H)) f + 2 * block D H n * ((H : R) * K) ≤ 2 * (H : R) * K := by
    induction n with
    | zero =>
      simp only [Nat.zero_mul, List.range_zero, total_nil, block, natCast_zero, hD.zero]
      exact le_of_eq (by grind)
    | succ j ih =>
      have h := range_block (m := j * H) (n := H)
        (fun k hk he => bound j k hk (by rwa [Nat.succ_mul]))
      have hh := mul_le_mul_of_nonneg_right (block_halves hD hstep j)
        (mul_nonneg (natCast_nonneg (a := H)) hK)
      rw [Nat.succ_mul]
      apply le_trans (add_le_add h hh)
      exact le_trans (le_of_eq (by grind)) ih
  have hn : N ≤ N * H := Nat.le_mul_of_pos_right _ hH
  have hpos := mul_nonneg (mul_nonneg (show (0 : R) ≤ 2 by grind) (block_nn hD H N))
    (mul_nonneg (natCast_nonneg (a := H)) hK)
  have h := add_le_add (range_mono hf hn) hpos
  rw [add_zero] at h
  exact le_trans h (budget N)

private theorem block_frequency (j H k : Nat) (lo : j * H ≤ k) :
    j * H ^ 2 ≤ k * (k + 2) := by
  have h : j * H ^ 2 ≤ (j * H) ^ 2 := by
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.mul_pow]
      apply Nat.mul_le_mul_right
      rw [Nat.pow_two]
      exact Nat.le_mul_of_pos_right _ (by omega)
  rw [Nat.pow_two (j * H)] at h
  exact Nat.le_trans h (Nat.mul_le_mul lo (by omega))

private theorem block_mass (hD : Damping D) (hL : Cost L) (hH : 0 < H) (hc : 0 ≤ c)
    (low : ∀ k ≤ J, CoefficientBound ts d b k (c * L (k + 2)))
    (high : ∀ k, J < k → CoefficientBound ts d b k 1)
    (j k : Nat) (lo : j * H ≤ k) (hi : k < (j + 1) * H) :
    D (2 * (k * (k + 2))) * modeMass ts b k ≤
      block D H j * (dimensionMass ts d * (H : R) ^ 2 *
        ((c * L (2 * H)) ^ 2 + D ((J + 1) ^ 2))) := by
  let T := D ((J + 1) ^ 2)
  let A := c * L (2 * H)
  let u := (j : R) + 1
  have hmass : 0 ≤ dimensionMass ts d := total_nn fun _ _ => sq_nonneg
  have hu : 1 ≤ u := by
    have : (0 : R) ≤ (j : R) := natCast_nonneg
    unfold u
    grind
  have hk : (k : R) + 1 ≤ u * (H : R) := by
    have h := natCast_le_natCast_of_le (R := R) (k + 1) ((j + 1) * H) hi
    rwa [natCast_succ, Semiring.natCast_mul, natCast_succ] at h
  have hd := block_frequency j H k lo
  have combine (e : R) (he : CoefficientBound ts d b k e)
      (hw : D (2 * (k * (k + 2))) * e ^ 2 ≤ D (j * H ^ 2) * (u ^ 2 * (A ^ 2 + T))) :
      D (2 * (k * (k + 2))) * modeMass ts b k ≤
        block D H j * (dimensionMass ts d * (H : R) ^ 2 * (A ^ 2 + T)) := by
    have hm := mul_le_mul_of_nonneg_left (modeMass_le he) (hD.nonneg (2 * (k * (k + 2))))
    have hh := product_le (sq_nonneg (a := (k : R) + 1))
      (mul_nonneg (hD.nonneg _) (mul_nonneg sq_nonneg (plus_nn sq_nonneg (hD.nonneg _))))
      (square_le (one_more_nn k) hk) hw
    have h := mul_le_mul_of_nonneg_left hh hmass
    apply le_trans hm
    unfold block
    unfold u at *
    grind
  -- Below the cutoff use the log cost. Above it split off the tail exponential.
  by_cases h : k ≤ J
  · apply combine _ (low k h)
    have h1 := hD.anti (Nat.le_trans hd (show k * (k + 2) ≤ 2 * (k * (k + 2)) by omega))
    apply product_le (hD.nonneg _) (mul_nonneg sq_nonneg (plus_nn sq_nonneg (hD.nonneg _))) h1
    have he : c * L (k + 2) ≤ u * A := by
      apply le_trans (mul_le_mul_of_nonneg_left (cost_block hL hH j hi) hc)
      unfold A
      exact le_of_eq (by grind)
    have ht : 0 ≤ T := hD.nonneg _
    have h2 := square_le (mul_nonneg hc (hL.nonneg _ (by omega))) he
    have h3 := mul_nonneg (sq_nonneg (a := u)) ht
    grind
  · have hj : J + 1 ≤ k := by omega
    apply combine _ (high k hj)
    have htail : (J + 1) ^ 2 ≤ k * (k + 2) := by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul hj (by omega)
    have h1 := hD.anti (Nat.add_le_add hd htail)
    rw [← Nat.two_mul, hD.split (j * H ^ 2)] at h1
    have h2 : 1 ≤ u ^ 2 := by
      have e := square_le zero_le_one hu
      grind
    have h3 : T ≤ u ^ 2 * (A ^ 2 + T) := by
      have ht : 0 ≤ T := hD.nonneg _
      have ha : 0 ≤ A ^ 2 := sq_nonneg
      have hh := mul_le_mul_of_nonneg_right h2 (plus_nn ha ht)
      grind
    have h4 := mul_le_mul_of_nonneg_left h3 (hD.nonneg (j * H ^ 2))
    unfold T at *
    exact le_trans (le_of_eq (by grind)) (le_trans h1 h4)

/-- Uniform finite version of the heat bound in (5). The block length may be
any positive integer with `32 * D (H²) ≤ 1`. No relation between the number
of terms `N` and the last controlled degree `J` is needed. -/
theorem heatEnergy_le (hD : Damping D) (hL : Cost L) (hH : 0 < H)
    (hstep : 32 * D (H ^ 2) ≤ 1) (hc : 0 ≤ c)
    (low : ∀ k ≤ J, CoefficientBound ts d b k (c * L (k + 2)))
    (high : ∀ k, J < k → CoefficientBound ts d b k 1) (N : Nat) :
    heatEnergy ts b D N ≤ 2 * dimensionMass ts d * (H : R) ^ 3 *
      ((c * L (2 * H)) ^ 2 + D ((J + 1) ^ 2)) := by
  have hm : 0 ≤ dimensionMass ts d := total_nn fun _ _ => sq_nonneg
  have hb (k : Nat) : 0 ≤ modeMass ts b k := total_nn fun _ _ => sq_nonneg
  have h := sum_blocks
    (mul_nonneg (mul_nonneg hm sq_nonneg) (plus_nn sq_nonneg (hD.nonneg _))) hH hD hstep
    (fun k => mul_nonneg (hD.nonneg _) (hb k)) (block_mass hD hL hH hc low high) N
  exact le_trans h (le_of_eq (by grind))

/-- The finite tail in (20). There is no prime-sum input at any degree. -/
theorem heatTail_le (hD : Damping D) (hH : 0 < H) (hstep : 32 * D (H ^ 2) ≤ 1)
    (high : ∀ k, J < k → CoefficientBound ts d b k 1) (N : Nat) :
    heatEnergy ts (fun i k => if J < k then b i k else 0) D N ≤
      2 * dimensionMass ts d * (H : R) ^ 3 * D ((J + 1) ^ 2) := by
  have hL : Cost (fun _ => (0 : R)) := by
    constructor
    · intros
      exact le_refl _
    · intros
      exact le_refl _
    · intros
      rw [add_zero]
      exact le_refl _
  apply le_trans (heatEnergy_le (ts := ts) (d := d) (J := J)
    hD hL hH hstep (le_refl (0 : R)) _ _ N)
  · exact le_of_eq (by grind)
  · intro k hk i hi
    simp only [ite_eq_right (Nat.not_lt.mpr hk), mul_zero, le_refl, and_self]
  · intro k hk i hi
    simp only [ite_eq_left hk]
    exact high k hk i hi

end Estimates

/-! ## Finite orthogonal expansions -/

variable {V : Type w} [Zero V] [Add V] [SMul R V]

/-- A symmetric bilinear pairing, for example the real part of a complex
inner product. Only its values on finite linear combinations are used. -/
structure Pairing (R : Type u) (V : Type w) [Field R] [Zero V] [Add V] [SMul R V] where
  eval : V → V → R
  symm : ∀ x y, eval x y = eval y x
  zero : ∀ y, eval 0 y = 0
  add : ∀ x y z, eval (x + y) z = eval x z + eval y z
  scale : ∀ (a : R) x y, eval (a • x) y = a * eval x y

private def vectors (xs : List ι) (f : ι → V) : V :=
  xs.foldr (fun i s => f i + s) 0

private theorem vectors_eval (P : Pairing R V) (xs : List ι) (f : ι → V) (y : V) :
    P.eval (vectors xs f) y = total xs (fun i => P.eval (f i) y) := by
  unfold vectors
  induction xs with
  | nil => exact P.zero y
  | cons i xs ih => rw [List.foldr_cons, P.add, ih, total_cons]

private theorem total_eq {xs : List ι} {f g : ι → R} (h : ∀ i ∈ xs, f i = g i) :
    total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [total_cons, total_cons, h i List.mem_cons_self, ih fun j hj => h j (List.mem_cons_of_mem _ hj)]

private theorem total_vanish {xs : List ι} {f : ι → R} (h : ∀ i ∈ xs, f i = 0) :
    total xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [total_cons, h i List.mem_cons_self, ih (fun j hj => h j (List.mem_cons_of_mem _ hj)), add_zero]

private theorem total_single {xs : List ι} {f : ι → R} (hn : xs.Nodup) {i : ι} (hi : i ∈ xs)
    (h : ∀ j ∈ xs, j ≠ i → f j = 0) : total xs f = f i := by
  induction xs with
  | nil => cases hi
  | cons j xs ih =>
    obtain ⟨hj, ht⟩ := List.nodup_cons.mp hn
    rw [total_cons]
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [total_vanish (xs := xs) (f := f) (fun a ha =>
        h a (List.mem_cons_of_mem _ ha) (fun e => hj (e ▸ ha))), add_zero]
    · have hne : j ≠ i := fun e => hj (e.symm ▸ hi)
      rw [h j List.mem_cons_self hne, ih ht hi (fun a ha => h a (List.mem_cons_of_mem _ ha)),
        add_comm, add_zero]

/-- Synthesis in a real vector space. For complex characters absorb each
coefficient's phase into the corresponding unit vector. -/
def expansion (ts : List ι) (a : ι → Nat → R) (v : ι → Nat → V) (N : Nat) : V :=
  vectors (List.range N) fun k => vectors ts fun i => a i k • v i k

/-- Unit norms and pairwise orthogonality on the truncated product of indices. -/
structure Orthonormal (P : Pairing R V) (ts : List ι) (v : ι → Nat → V) (N : Nat) : Prop where
  unit : ∀ i ∈ ts, ∀ k < N, P.eval (v i k) (v i k) = 1
  orth : ∀ i ∈ ts, ∀ k < N, ∀ j ∈ ts, ∀ l < N,
    (i ≠ j ∨ k ≠ l) → P.eval (v i k) (v j l) = 0

variable {P : Pairing R V} {ts : List ι} {v : ι → Nat → V} {N : Nat}

private theorem expansion_eval (P : Pairing R V) (ts : List ι) (a : ι → Nat → R)
    (v : ι → Nat → V) (N : Nat) (y : V) :
    P.eval (expansion ts a v N) y =
      total (List.range N) (fun k => total ts fun i => a i k * P.eval (v i k) y) := by
  simp only [expansion, vectors_eval, P.scale]

/-- Testing an expansion on a retained mode recovers its coefficient. -/
theorem expansion_coefficient (hn : ts.Nodup) (hv : Orthonormal P ts v N)
    (a : ι → Nat → R) {i : ι} (hi : i ∈ ts) {k : Nat} (hk : k < N) :
    P.eval (expansion ts a v N) (v i k) = a i k := by
  rw [expansion_eval]
  apply Eq.trans (total_single List.nodup_range (List.mem_range.mpr hk) _)
  · apply Eq.trans (total_single hn hi _)
    · rw [hv.unit i hi k hk, mul_one]
    · intro j hj hne
      rw [hv.orth j hj k hk i hi k hk (.inl hne), mul_zero]
  · intro l hl hne
    apply total_vanish
    intro j hj
    rw [hv.orth j hj l (List.mem_range.mp hl) i hi k hk (.inr hne), mul_zero]

/-- The finite identity in (19), with the multiplier squared inside the proof.
Neither a complete basis nor any infinite series is required. -/
theorem heatParseval [LE R] [LT R] [IsLinearOrder R] [OrderedRing R]
    {D : Nat → R} (hD : Damping D) (hn : ts.Nodup) (hv : Orthonormal P ts v N)
    (b : ι → Nat → R) :
    let x := expansion ts (fun i k => D (k * (k + 2)) * b i k) v N
    P.eval x x = heatEnergy ts b D N := by
  let a := fun i k => D (k * (k + 2)) * b i k
  change P.eval (expansion ts a v N) (expansion ts a v N) = _
  rw [expansion_eval, heatEnergy]
  apply total_eq
  intro k hk
  rw [modeMass, mul_comm, ← total_scale]
  apply total_eq
  intro i hi
  rw [P.symm, expansion_coefficient hn hv a hi (List.mem_range.mp hk),
    Nat.two_mul, hD.split]
  unfold a
  grind

/-- Squared norm of the difference of two vectors. -/
def Pairing.distanceSq (P : Pairing R V) (x y : V) : R :=
  P.eval (x + (-1 : R) • y) (x + (-1 : R) • y)

/-- Squared distance of a density from the constant function `one`. -/
def chiSquare (P : Pairing R V) (f one : V) : R := P.distanceSq f one

private theorem distance_eq (P : Pairing R V) (x y : V) :
    P.distanceSq x y = P.eval x x - 2 * P.eval x y + P.eval y y := by
  unfold Pairing.distanceSq
  rw [P.add, P.scale, P.symm x, P.symm y, P.add, P.add, P.scale, P.scale, P.symm y x]
  grind

/-- Comparison with any expansion on the retained modes. The squared error
for a trial expansion differs from the residual by a nonnegative quadratic
term when the pairing is positive semidefinite. -/
theorem projectionIdentity (hn : ts.Nodup) (hv : Orthonormal P ts v N)
    (x : V) (a trial : ι → Nat → R)
    (coeff : ∀ i ∈ ts, ∀ k < N, P.eval x (v i k) = a i k) :
    let p := expansion ts a v N
    let y := expansion ts trial v N
    P.eval x x + P.distanceSq p y = P.eval p p + P.distanceSq x y := by
  have test : P.eval (expansion ts trial v N) x =
      P.eval (expansion ts trial v N) (expansion ts a v N) := by
    rw [expansion_eval, expansion_eval P ts trial]
    apply total_eq
    intro k hk
    apply total_eq
    intro i hi
    rw [P.symm (v i k) x, P.symm (v i k) (expansion ts a v N),
      coeff i hi k (List.mem_range.mp hk), expansion_coefficient hn hv a hi (List.mem_range.mp hk)]
  dsimp only
  rw [distance_eq, distance_eq, P.symm x (expansion ts trial v N),
    P.symm (expansion ts a v N) (expansion ts trial v N), test]
  grind

/-! ## Passing from all finite bounds to the density norm -/

variable [LE R] [LT R] [IsLinearOrder R] [OrderedRing R] [LawfulOrderLT R]

/-- Approximation of one vector by unrestricted finite linear combinations.
The approximants need not use its Fourier coefficients. -/
def InClosedSpan (P : Pairing R V) (ts : List ι) (v : ι → Nat → V) (x : V) : Prop :=
  ∀ δ : R, 0 < δ → ∃ N, ∃ trial : ι → Nat → R, P.distanceSq x (expansion ts trial v N) ≤ δ

/-- The heat bound in (5) for a density. It needs the individual heated
coefficients and mean-square approximability of the centered density.
The infinite Parseval identity is not an assumption. -/
theorem chiSquare_le {D L : Nat → R} {H J : Nat} {c : R} {d : ι → R} {b : ι → Nat → R}
    (hD : Damping D) (hL : Cost L) (hH : 0 < H) (hstep : 32 * D (H ^ 2) ≤ 1) (hc : 0 ≤ c)
    (low : ∀ k ≤ J, CoefficientBound ts d b k (c * L (k + 2)))
    (high : ∀ k, J < k → CoefficientBound ts d b k 1)
    (positive : ∀ z, 0 ≤ P.eval z z) (hn : ts.Nodup) (hv : ∀ N, Orthonormal P ts v N)
    (f one : V)
    (coeff : ∀ i ∈ ts, ∀ k, P.eval (f + (-1 : R) • one) (v i k) = D (k * (k + 2)) * b i k)
    (approx : InClosedSpan P ts v (f + (-1 : R) • one)) :
    chiSquare P f one ≤ 2 * dimensionMass ts d * (H : R) ^ 3 *
      ((c * L (2 * H)) ^ 2 + D ((J + 1) ^ 2)) := by
  let x := f + (-1 : R) • one
  let C := 2 * dimensionMass ts d * (H : R) ^ 3 * ((c * L (2 * H)) ^ 2 + D ((J + 1) ^ 2))
  change P.eval x x ≤ C
  have h (δ : R) (hδ : 0 < δ) : P.eval x x ≤ C + δ := by
    obtain ⟨n, trial, ht⟩ := approx δ hδ
    let a := fun i k => D (k * (k + 2)) * b i k
    have e := projectionIdentity hn (hv n) x a trial (fun i hi k _ => coeff i hi k)
    have hnorm : P.eval (expansion ts a v n) (expansion ts a v n) ≤ C := by
      unfold a
      rw [heatParseval hD hn (hv n) b]
      exact heatEnergy_le hD hL hH hstep hc low high n
    have hr : 0 ≤ P.distanceSq (expansion ts a v n) (expansion ts trial v n) := positive _
    have hh := add_le_add (le_refl (P.eval x x)) hr
    rw [add_zero, e] at hh
    exact le_trans hh (add_le_add hnorm ht)
  by_cases hgt : P.eval x x ≤ C
  · exact hgt
  let δ := (P.eval x x - C) / 2
  have he : δ * 2 = P.eval x x - C := Field.div_mul_cancel (by grind)
  have := h δ (by grind)
  grind

/-! ## Event discrepancies and the sampling obstruction -/

omit [LE R] [LT R] [IsLinearOrder R] [OrderedRing R] [LawfulOrderLT R] in
private theorem pair_quadratic (P : Pairing R V) (x y : V) (r s : R) :
    P.eval (r • x + s • y) (r • x + s • y) =
      r ^ 2 * P.eval x x + 2 * r * s * P.eval x y + s ^ 2 * P.eval y y := by
  rw [P.add, P.scale, P.scale, P.symm x, P.symm y, P.add, P.add,
    P.scale, P.scale, P.scale, P.scale, P.symm y x]
  grind

/-- Cauchy–Schwarz for a positive semidefinite pairing, including null events. -/
theorem Pairing.cauchy (P : Pairing R V) (positive : ∀ z, 0 ≤ P.eval z z) (x y : V) :
    P.eval x y ^ 2 ≤ P.eval x x * P.eval y y := by
  have h (r s : R) := positive (r • x + s • y)
  simp only [pair_quadratic] at h
  by_cases hp : 0 < P.eval y y
  · rw [← mul_le_mul_iff_of_pos_right hp]
    have := h (P.eval y y) (-P.eval x y)
    grind
  · -- When y is null, this quadratic test forces the cross term to vanish.
    have hy : P.eval y y = 0 := by
      have := positive y
      grind
    have hq := h (2 * P.eval x y) (-(P.eval x x + 1))
    rw [hy] at hq ⊢
    grind

omit [LE R] [LT R] [IsLinearOrder R] [OrderedRing R] [LawfulOrderLT R] in
private theorem norm_density {f one : V} (hf : P.eval f one = 1) (hu : P.eval one one = 1) :
    P.eval f f = 1 + chiSquare P f one := by
  rw [chiSquare, distance_eq, hf, hu]
  grind

/-- Bound the discrepancy of an event of mass `q`, retaining the extra factor `1 - q`
from centering its indicator. In particular a single class is allowed. -/
theorem eventDiscrepancy (positive : ∀ z, 0 ≤ P.eval z z) {f one a : V}
    (hf : P.eval f one = 1) (hu : P.eval one one = 1)
    (ha : P.eval a one = P.eval a a) :
    let q := P.eval a a
    (P.eval f a - q) ^ 2 ≤ chiSquare P f one * (q * (1 - q)) := by
  let q := P.eval a a
  have h := P.cauchy positive (f + (-1 : R) • one) (a + (-q) • one)
  have h1 : P.eval (f + (-1 : R) • one) (a + (-q) • one) = P.eval f a - q := by
    rw [P.add, P.scale, P.symm f, P.symm one, P.add, P.add, P.scale, P.scale,
      P.symm one f, P.symm a f, hf, hu, ha]
    unfold q
    grind
  have h2 : P.eval (a + (-q) • one) (a + (-q) • one) = q * (1 - q) := by
    rw [P.add, P.scale, P.symm a, P.symm one, P.add, P.add, P.scale, P.scale,
      P.symm one a, ha, hu]
    unfold q
    grind
  rw [h1, h2] at h
  exact h

/-- The squared discrepancy of every event is at most one quarter of the
chi-square divergence, giving the total variation bound on taking a supremum. -/
theorem eventVariation (positive : ∀ z, 0 ≤ P.eval z z) {f one a : V}
    (hf : P.eval f one = 1) (hu : P.eval one one = 1)
    (ha : P.eval a one = P.eval a a) :
    4 * (P.eval f a - P.eval a a) ^ 2 ≤ chiSquare P f one := by
  have h := eventDiscrepancy positive hf hu ha
  have hχ : 0 ≤ chiSquare P f one := positive _
  have hs := mul_nonneg hχ (sq_nonneg (a := 2 * P.eval a a - 1))
  grind

/-! ## Restriction to a single class -/

/-- The product-space chi-square integral as a sum over the finite factor.
Here `f i` is the joint density restricted to class `i`, before normalizing. -/
def componentEnergy (P : Pairing R V) (cs : List ι) (q : ι → R) (f : ι → V) (one : V) : R :=
  total cs fun i => q i * chiSquare P (f i) one

omit [LawfulOrderLT R] in
private theorem term_le {cs : List ι} {g : ι → R} (hg : ∀ i ∈ cs, 0 ≤ g i)
    {i : ι} (hi : i ∈ cs) : g i ≤ total cs g := by
  induction cs with
  | nil => cases hi
  | cons j cs ih =>
    rw [total_cons]
    have ht := fun k hk => hg k (List.mem_cons_of_mem j hk)
    rcases List.mem_cons.mp hi with rfl | hi
    · simpa only [add_zero] using add_le_add (le_refl (g i)) (total_nn ht)
    · have hh := add_le_add (hg j List.mem_cons_self) (ih ht hi)
      rwa [add_comm (0 : R), add_zero] at hh

/-- Both estimates in (21) follow by splitting the single component into
its mean error and its fluctuation about the mean. -/
theorem componentSplit (positive : ∀ z, 0 ≤ P.eval z z) {one : V} (hu : P.eval one one = 1)
    {cs : List ι} {q : ι → R} (hq : ∀ j ∈ cs, 0 ≤ q j) (f : ι → V) {i : ι} (hi : i ∈ cs) :
    let m := P.eval (f i) one
    q i * (P.distanceSq (f i) (m • one) + (m - 1) ^ 2) ≤ componentEnergy P cs q f one := by
  have h := term_le (g := fun j => q j * chiSquare P (f j) one)
    (fun j hj => mul_nonneg (hq j hj) (positive _)) hi
  apply le_trans _ h
  rw [chiSquare, distance_eq, distance_eq, P.symm (f i) (_ • one), P.scale, P.scale,
    P.symm one (_ • one), P.scale, P.symm one (f i), hu]
  exact le_of_eq (by grind)

private theorem mean_positive {m a q u : R} (ha : 0 ≤ a) (hq : 0 ≤ q)
    (h : q * (a + (m - 1) ^ 2) ≤ u) (hu : u < q) : 0 < m := by
  by_cases hm : 0 < m
  · exact hm
  have hs : 1 ≤ a + (m - 1) ^ 2 := by
    have hsq : 0 ≤ m ^ 2 := sq_nonneg
    grind
  have := mul_le_mul_of_nonneg_left hs hq
  grind

omit [LE R] [LT R] [IsLinearOrder R] [OrderedRing R] [LawfulOrderLT R] in
private theorem scale_distance {x one : V} (hu : P.eval one one = 1) {m : R}
    (hm : m ≠ 0) :
    m ^ 2 * chiSquare P ((1 / m) • x) one = P.distanceSq x (m • one) := by
  have hc : (1 / m) * m = 1 := Field.div_mul_cancel hm
  rw [chiSquare, distance_eq, distance_eq, P.scale, P.scale, P.symm x ((1 / m) • x),
    P.scale, P.symm x (m • one), P.scale, P.scale, P.symm one (m • one), P.scale,
    P.symm one x, hu]
  grind

/-- If the joint energy `u` is below the mass of this class, the class occurs.
The conditional chi-square is at most `u / (q i - u)`. -/
theorem conditionalComponent (positive : ∀ z, 0 ≤ P.eval z z) {one : V} (hu : P.eval one one = 1)
    {cs : List ι} {q : ι → R} (hq : ∀ j ∈ cs, 0 ≤ q j) (f : ι → V) {i : ι} (hi : i ∈ cs)
    (small : componentEnergy P cs q f one < q i) :
    let m := P.eval (f i) one
    let u := componentEnergy P cs q f one
    0 < m ∧ (q i - u) * chiSquare P ((1 / m) • f i) one ≤ u := by
  let m := P.eval (f i) one
  let u := componentEnergy P cs q f one
  have h := componentSplit positive hu hq f hi
  have hm : 0 < m := mean_positive (positive _) (hq i hi) h small
  refine ⟨hm, ?_⟩
  have hn : m ≠ 0 := by grind
  have he : 0 ≤ u := total_nn fun j hj => mul_nonneg (hq j hj) (positive _)
  have hp : 0 < q i := lt_of_le_of_lt he small
  have hgap : 0 ≤ q i - u := by grind
  -- Completing this square avoids estimating the mean and variance separately.
  have hs : 0 ≤ (q i * m - (q i - u)) ^ 2 := sq_nonneg
  have ht : q i * (P.distanceSq (f i) (m • one) + (m - 1) ^ 2) ≤ u := h
  rw [← scale_distance hu hn] at ht
  have hh := mul_le_mul_of_nonneg_left ht hgap
  rw [← mul_le_mul_iff_of_pos_right (mul_pos hp (sq_pos hn))]
  grind

/-! ## Covering the sample by windows -/

variable {E : Type z} [EmptyCollection E] [Union E]

/-- The finite union properties of a measure. Events may be measurable sets
on a continuous space. No countable operations are needed. -/
structure EventMass (E : Type z) (R : Type u) [EmptyCollection E] [Union E]
    [Field R] [LE R] where
  mass : E → R
  empty : mass ∅ = 0
  left : ∀ A B, mass A ≤ mass (A ∪ B)
  right : ∀ A B, mass B ≤ mass (A ∪ B)
  subadd : ∀ A B, mass (A ∪ B) ≤ mass A + mass B

/-- Union of one window per sample, with each window on its own class. -/
def cover (xs : List ι) (B : ι → E) : E := xs.foldr (fun i A => B i ∪ A) ∅

/-- Mass assigned to an event by the mixture of heat transitions. -/
def mixture (xs : List ι) (w : ι → R) (K : ι → EventMass E R) (A : E) : R :=
  total xs fun i => w i * (K i).mass A

variable {xs : List ι} {w q : ι → R} {K : ι → EventMass E R} {B : ι → E}
variable {Q : EventMass E R} {ε width M I : R}

omit [LawfulOrderLT R] [LT R] [OrderedRing R] in
private theorem cover_contains (μ : EventMass E R) {i : ι} (hi : i ∈ xs) :
    μ.mass (B i) ≤ μ.mass (cover xs B) := by
  induction xs with
  | nil => cases hi
  | cons j xs ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · exact μ.left _ _
    · exact le_trans (ih hi) (μ.right _ _)

omit [LawfulOrderLT R] in
private theorem cover_subadd (μ : EventMass E R) (xs : List ι) (B : ι → E) :
    μ.mass (cover xs B) ≤ total xs (fun i => μ.mass (B i)) := by
  induction xs with
  | nil => exact le_of_eq μ.empty
  | cons i xs ih => exact le_trans (μ.subadd _ _) (add_le_add (le_refl _) ih)

/-- The two estimates for the union in §6. Only the reference measure pays
for the number of samples. Repeated samples and arbitrary weights are allowed. -/
theorem samplingCover (hw : ∀ i ∈ xs, 0 ≤ w i) (hn : total xs w = 1)
    (hit : ∀ i ∈ xs, 1 - ε ≤ (K i).mass (B i))
    (hwidth : 0 ≤ width) (thin : ∀ i ∈ xs, Q.mass (B i) ≤ q i * width)
    (cap : ∀ i ∈ xs, q i * M ^ 2 ≤ 4 * I) :
    1 - ε ≤ mixture xs w K (cover xs B) ∧
    Q.mass (cover xs B) * M ^ 2 ≤ (xs.length : R) * (4 * I * width) := by
  constructor
  · have h : total xs (fun i => w i * (1 - ε)) ≤ mixture xs w K (cover xs B) := by
      apply total_mono
      intro i hi
      exact mul_le_mul_of_nonneg_left (le_trans (hit i hi) (cover_contains (K i) hi)) (hw i hi)
    rwa [total_scale, hn, one_mul] at h
  · apply le_trans (mul_le_mul_of_nonneg_right (cover_subadd Q xs B) sq_nonneg)
    rw [← total_scale]
    apply count_bound
    intro i hi
    have h := mul_le_mul_of_nonneg_right (thin i hi) (sq_nonneg (a := M))
    have h' := mul_le_mul_of_nonneg_right (cap i hi) hwidth
    grind

/-- Quantitative sampling obstruction. Here `f` represents the heated mixture
relative to `Q`. The first inequality exhibits a total variation witness.
The second is the lower bound on the second moment with denominators cleared. -/
theorem samplingObstruction (hw : ∀ i ∈ xs, 0 ≤ w i) (hn : total xs w = 1)
    (hit : ∀ i ∈ xs, 1 - ε ≤ (K i).mass (B i)) (he : ε ≤ 1)
    (hwidth : 0 ≤ width) (thin : ∀ i ∈ xs, Q.mass (B i) ≤ q i * width)
    (cap : ∀ i ∈ xs, q i * M ^ 2 ≤ 4 * I)
    (positive : ∀ z, 0 ≤ P.eval z z) {f one : V}
    (hf : P.eval f one = 1) (hu : P.eval one one = 1)
    (ind : E → V) (ref : ∀ A, P.eval (ind A) (ind A) = Q.mass A)
    (density : ∀ A, P.eval f (ind A) = mixture xs w K A) :
    let A := cover xs B
    let cost := (xs.length : R) * (4 * I * width)
    (1 - ε) * M ^ 2 - cost ≤ (mixture xs w K A - Q.mass A) * M ^ 2 ∧
    (1 - ε) ^ 2 * M ^ 2 ≤ (1 + chiSquare P f one) * cost := by
  obtain ⟨hlo, hhi⟩ := samplingCover hw hn hit hwidth thin cap
  constructor
  · have := mul_le_mul_of_nonneg_right hlo (sq_nonneg (a := M))
    grind
  · have hcs := P.cauchy positive f (ind (cover xs B))
    rw [ref, density] at hcs
    have hs := square_le (show 0 ≤ 1 - ε by grind) hlo
    apply le_trans (mul_le_mul_of_nonneg_right (le_trans hs hcs) sq_nonneg)
    rw [mul_assoc, ← norm_density hf hu]
    exact mul_le_mul_of_nonneg_left hhi (positive f)

end FrobeniusHeat
