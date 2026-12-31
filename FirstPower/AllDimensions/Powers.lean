import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Bounds for the first exceptional self-power

Selected implications of the written proof in Powers.md. The representation,
its matrix blocks and the arithmetic realization are inputs to the mathematics
of that paper and are not formalized here.
-/

open Finset
namespace Powers

/-- The rank gain in (5) after multiplying the mean-square estimate by d. -/
theorem rankGain (q k r d : ℝ) (hq : 0 ≤ q) (hk : 0 ≤ k)
    (h : 2*q*(k+q) ≤ d*(4*r)) : q^2 ≤ 2*d*r := by
  nlinarith [mul_nonneg hq hk]

/-- A list of successive ranks encoded by its total b and its cost the product of r^r. -/
inductive Batches (d : ℕ) : ℕ → ℕ → Prop
  | nil : Batches d 0 1
  | add (q r c : ℕ) (rest : Batches d q c) (gain : (q+r)^2 ≤ 2*d*r) :
      Batches d (q+r) (c*r^r)

theorem factorialStep (q r : ℕ) :
    Nat.factorial (q+r) ≤ Nat.factorial q * (q+r)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ, pow_succ, mul_comm (q+r+1), ← mul_assoc]
    exact Nat.mul_le_mul_right _ (ih.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.le_succ _) _)))

/-- Factorial estimate controlling the multinomial loss in (6). -/
theorem batchCost {d b c : ℕ} (h : Batches d b c) :
    (Nat.factorial b)^2 ≤ (2*d)^b * c := by
  induction h with
  | nil => simp
  | add q r c _ gain ih =>
    calc
      _ ≤ (Nat.factorial q * (q+r)^r)^2 :=
        Nat.pow_le_pow_left (factorialStep q r) _
      _ = (Nat.factorial q)^2 * ((q+r)^2)^r := by
        rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm r]
      _ ≤ (2*d)^q*c * (2*d*r)^r :=
        Nat.mul_le_mul ih (Nat.pow_le_pow_left gain _)
      _ = _ := by rw [pow_add, mul_pow (2*d) r]; ring

section Descent
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [IsDomain R]

/-- Descent through a uniformizer. Permute the rows to align the distinguished
entry of the kernel vector with the diagonal before applying this lemma. -/
theorem liftDivisibility (π : R) (hπ : π ≠ 0) (A : ι → ι → R)
    (hA : ∀ i j, π ∣ A i j - (if i = j then 1 else 0))
    (r : ℕ) (k : ι → R)
    (h : ∀ i, π^r ∣ ∑ j, A i j * k j) : ∀ j, π^r ∣ k j := by
  induction r generalizing k with
  | zero => simp
  | succ r ih =>
    have div : ∀ i, π ∣ k i := by
      intro i
      have diff : π ∣ ∑ j, (A i j - (if i = j then 1 else 0)) * k j :=
        dvd_sum (fun j _ => dvd_mul_of_dvd_left (hA i j) _)
      simp only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul,
        sum_ite_eq, mem_univ, ite_true] at diff
      exact (dvd_sub_right (dvd_trans (by rw [pow_succ']; exact dvd_mul_right _ _) (h i))).mp diff
    choose b hb using div
    have aux : ∀ i, π^r ∣ ∑ j, A i j * b j := by
      intro i
      have e := h i
      rw [pow_succ', show (∑ j, A i j * k j) = π * ∑ j, A i j * b j by
        rw [mul_sum]
        exact sum_congr rfl (fun j _ => by rw [hb j]; ring)] at e
      exact (mul_dvd_mul_iff_left hπ).mp e
    intro j
    rw [pow_succ', hb j]
    exact mul_dvd_mul_left π (ih b aux j)

end Descent

/-- The prime-three obstruction in (18). -/
theorem ternary (a b c : ℤ) (hs : a+b+c = 0) (hm : 3 ∣ b+2*c)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  rw [abs_le] at ha hb hc
  omega

def seed (a b i : Fin 5) : ℤ :=
  (if i = 0 then 1 else 0) + (if i = a+b then 1 else 0) -
  (if i = a then 1 else 0) - (if i = b then 1 else 0)

def delta (f : Fin 5 → ℤ) (i : Fin 5) := f i - f (i-2)

def weight (f : Fin 5 → ℤ) := |f 0| + |f 1| + |f 2| + |f 3| + |f 4|

def height (f : Fin 5 → ℤ) := max |f 0| (max |f 1| (max |f 2| (max |f 3| |f 4|)))

def summary (f : Fin 5 → ℤ) := (height f, weight f, weight (delta f), weight (delta (delta f)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
/-- All sixteen ordered inputs of (21) give just the three rows of §6.3. -/
theorem fiveTypes : ∀ a b : Fin 5, a ≠ 0 → b ≠ 0 →
    summary (seed a b) = (2,4,6,8) ∨
    summary (seed a b) = (1,4,6,12) ∨
    summary (seed a b) = (2,4,8,16) := by decide +kernel

/-- The first row actually occurs. -/
theorem firstType : summary (seed 1 1) = (2,4,6,8) := by decide +kernel

/-- Multiply all costs by n^3/A. Even allowing the full tail bound on
the first row and zero tail on both competitors, the first row wins. -/
theorem separation (n : ℝ) (hn : 3125 ≤ n) :
    let cost := 4*n^3 + 6*n^2 + 8*n + 16/(1-2/5) + 32
    cost < 4*n^3 + 6*n^2 + 12*n ∧ cost < 4*n^3 + 8*n^2 + 16*n := by
  dsimp
  constructor <;> nlinarith [sq_nonneg n]

end Powers
