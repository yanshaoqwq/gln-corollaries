import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Integer estimates for the first exceptional self-power

This file treats the descent from an integral matrix to its signed
coefficients, the two norm lower bounds, and the amplification along
the nonzero field elements. See FirstPower.md for the arithmetic input,
the representation theory and the sign construction.
-/

open Finset
namespace FirstPower

section Integral

variable {ι : Type*} [Fintype ι]

/-- If the matrix is the identity modulo two, divisibility of its
output by a power of two implies divisibility of the input. -/
theorem liftDivisibility [DecidableEq ι] (A : ι → ι → ℤ)
    (hA : ∀ i j, (2:ℤ) ∣ A i j - (if i = j then 1 else 0))
    (r : ℕ) (k : ι → ℤ)
    (h : ∀ i, (2:ℤ)^r ∣ ∑ j, A i j * k j) :
    ∀ j, (2:ℤ)^r ∣ k j := by
  induction r generalizing k with
  | zero => simp
  | succ r ih =>
    have even : ∀ j, (2:ℤ) ∣ k j := by
      intro i
      have diff : (2:ℤ) ∣ ∑ j, (A i j - (if i = j then 1 else 0)) * k j :=
        dvd_sum (fun j _ => dvd_mul_of_dvd_left (hA i j) _)
      simp only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul,
        sum_ite_eq, mem_univ, ite_true] at diff
      exact (dvd_sub_right (dvd_trans (by rw [pow_succ]; exact dvd_mul_left _ _) (h i))).mp diff
    choose b hb using even
    have aux : ∀ i, (2:ℤ)^r ∣ ∑ j, A i j * b j := by
      intro i
      have e := h i
      rw [pow_succ', show (∑ j, A i j * k j) = 2 * ∑ j, A i j * b j by
        rw [mul_sum]
        exact sum_congr rfl (fun j _ => by rw [hb j]; ring)] at e
      exact (mul_dvd_mul_iff_left (by norm_num : (2:ℤ) ≠ 0)).mp e
    intro j
    rw [pow_succ', hb j]
    exact mul_dvd_mul_left 2 (ih b aux j)

/-- If row i survives, summing absolute coefficients for a fixed
translation controls the corresponding entry, after descent. -/
theorem oneShift (q : ℕ) (c z : ι → ℤ) (u t : ℤ)
    (hu : u ≠ 0) (hz : ∀ b, |z b| = 1)
    (he : ∑ b, z b * c b = (2:ℤ)^q * u * t) :
    (2:ℤ)^q * |t| ≤ ∑ b, |c b| := by
  have hu1 : 1 ≤ |u| := by
    have := abs_pos.mpr hu
    omega
  calc
    _ ≤ (2:ℤ)^q * |u| * |t| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hu1
        (by positivity : (0:ℤ) ≤ 2^q)
    _ = |∑ b, z b * c b| := by rw [he, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ 2^q)]
    _ ≤ ∑ b, |z b * c b| := abs_sum_le_sum_abs _ _
    _ = _ := sum_congr rfl (fun b _ => by rw [abs_mul, hz, one_mul])

/-- A single surviving row gives the lower bound for total degree. -/
theorem weightBound (q : ℕ) (c z : ι → ι → ℤ) (u : ℤ)
    (v : ι → ℤ) (e : ι ≃ ι)
    (hu : u ≠ 0) (hz : ∀ a b, |z a b| = 1)
    (he : ∀ a, ∑ b, z a b * c a b = (2:ℤ)^q * u * v (e a)) :
    (2:ℤ)^q * ∑ x, |v x| ≤ ∑ a, ∑ b, |c a b| := by
  rw [← Equiv.sum_comp e (fun x => |v x|), mul_sum]
  exact sum_le_sum (fun a _ => oneShift q (c a) (z a) u (v (e a)) hu (hz a) (he a))

/-- The same row gives the bound for the number of copies. -/
theorem heightBound (q : ℕ) (c z : ι → ℤ) (u t H : ℤ)
    (hc : ∀ b, |c b| ≤ H) (hn : (Fintype.card ι : ℤ) = 2^q)
    (hu : u ≠ 0) (hz : ∀ b, |z b| = 1)
    (he : ∑ b, z b * c b = (2:ℤ)^q * u * t) : |t| ≤ H := by
  have hd := (oneShift q c z u t hu hz he).trans
    (sum_le_sum (s := univ) (fun b _ => hc b))
  rw [sum_const, card_univ, nsmul_eq_mul, hn] at hd
  exact le_of_mul_le_mul_left hd (by positivity)

/-- The integer Walsh inversion identity, with orthogonality as input. -/
theorem inversion [DecidableEq ι] (A : ι → ι → ℤ) (c : ι → ℤ) (n : ℤ)
    (h : ∀ i j, ∑ x, A x i * A x j = if i = j then n else 0) (i : ι) :
    ∑ x, A x i * (∑ j, A x j * c j) = n * c i := by
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, h, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

omit [Fintype ι] in
/-- A collection of signs that takes both values cannot cancel a
Walsh coefficient of magnitude at least twice the size of the collection. -/
theorem noSecondZero (s : Finset ι) (a : ι → ℤ) (w : ℤ)
    (h : ∀ i ∈ s, |a i| = 1) (hw : 2 * (s.card : ℤ) ≤ |w|)
    (hp : ∃ i ∈ s, a i = 1) (hm : ∃ i ∈ s, a i = -1) :
    w - 2 * ∑ i ∈ s, a i ≠ 0 := by
  obtain ⟨i, hi, ei⟩ := hp
  obtain ⟨j, hj, ej⟩ := hm
  have h₁ : ∑ k ∈ s, a k < ∑ _k ∈ s, (1:ℤ) := by
    apply sum_lt_sum (fun k hk => (le_abs_self (a k)).trans (h k hk).le)
    exact ⟨j, hj, by simp [ej]⟩
  have h₂ : ∑ _k ∈ s, (-1:ℤ) < ∑ k ∈ s, a k := by
    apply sum_lt_sum
    · intro k hk
      have := neg_le_abs (a k)
      rw [h k hk] at this
      omega
    exact ⟨i, hi, by simp [ei]⟩
  rw [sum_const, nsmul_eq_mul, mul_one] at h₁
  rw [sum_const, nsmul_eq_mul, mul_neg_one] at h₂
  rw [abs_eq_max_neg] at hw
  omega

/-- Once a term is odd, any successor in the reverse recurrence would
contradict the strict diagonal bound, for a power-of-two denominator. -/
theorem evenEarlier (r : ℕ) (d x y : ℤ)
    (hd : |d| < 2^r) (hne : d ≠ 0) (h : d * x = (2:ℤ)^r * y) :
    (2:ℤ) ∣ x := by
  by_contra hn
  have hu : ∀ r : ℕ, ∃ a b : ℤ, a*x+b*2^r=1 := by
    intro k
    induction k with
    | zero => exact ⟨0, 1, by simp⟩
    | succ k ih =>
      obtain ⟨a,b,hab⟩ := ih
      have hodd : x = 2 * (x/2) + 1 := by omega
      refine ⟨a+b*2^k, -b*(x/2), ?_⟩
      calc
        _ = a*x + b*2^k*(x-2*(x/2)) := by ring
        _ = 1 := by rw [show x-2*(x/2)=1 by omega, mul_one, hab]
  have hdv : (2:ℤ)^r ∣ d := by
    obtain ⟨a,b,hab⟩ := hu r
    refine ⟨a*y+b*d, ?_⟩
    calc
      d = (a*x+b*2^r)*d := by rw [hab, one_mul]
      _ = a*(d*x)+2^r*(b*d) := by ring
      _ = _ := by rw [h]; ring
  have hle : 2^r ≤ |d| := by
    apply Int.le_of_dvd (abs_pos.mpr hne)
    rcases le_total 0 d with h₁ | h₁
    · rwa [abs_of_nonneg h₁]
    · rw [abs_of_nonpos h₁]; exact dvd_neg.mpr hdv
  exact (not_le_of_gt hd) hle

end Integral

/-- A stretch of the bidiagonal recurrence grows the leading entry
by at least the product of the separate gains. -/
theorem chainBound (x gain : ℕ → ℝ) (m : ℕ)
    (h : ∀ i < m, gain i * |x (i+1)| ≤ |x i|)
    (hp : ∀ i, 0 ≤ gain i) (ht : 1 ≤ |x m|) :
    ∏ i ∈ range m, gain i ≤ |x 0| := by
  have aux : ∀ k ≤ m, (∏ i ∈ range k, gain i) * |x k| ≤ |x 0| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [prod_range_succ, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (h k hk)
        (prod_nonneg (fun i _ => hp i))).trans (ih (by omega))
  have hn := prod_nonneg (s := range m) (fun i _ => hp i)
  exact le_trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht hn) (aux m le_rfl)

end FirstPower
