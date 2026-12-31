import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Finite estimates for the Poisson comparison

Theorems in this file apply to the shell expansion, removal of recent
history, low frequencies, and the parallel-strip count. The Fourier
identities, integration, prime estimates and limit laws are written proofs.
-/

open Finset
namespace RareRelations

section Exchange
variable {α β : Type*}

/-- A bounded test can be changed by at most two. -/
private theorem change (f : β → Finset α → ℝ) (hf : ∀ h x, |f h x| ≤ 1)
    (h : β) (s : Finset α) : |f h s - f h ∅| ≤ 2 := by
  exact (abs_sub _ _).trans (by linarith [hf h s, hf h ∅])

/-- Linearize one shell and use only the old history in its single-hit
increments. The loss is paid by pairs of hits or by hits with recent history. -/
theorem shellExpansion (f : β → Finset α → ℝ) (hf : ∀ h x, |f h x| ≤ 1)
    (h old : β) (s : Finset α) (b : ℕ) (agree : b = 0 → h = old) :
    |(f h s - f h ∅) - ∑ a ∈ s, (f old {a} - f old ∅)| ≤
      3 * (s.card : ℝ) * (s.card - 1 : ℝ) + 4 * s.card * b := by
  rcases s.eq_empty_or_nonempty with hs | hs
  · simp [hs]
  by_cases h1 : s.card = 1
  · obtain ⟨a, rfl⟩ := card_eq_one.mp h1
    rw [sum_singleton, card_singleton, Nat.cast_one]
    by_cases hb : b = 0
    · simp [agree hb, hb]
    have hb' : (1 : ℝ) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hb
    refine (abs_sub _ _).trans ?_
    linarith [change f hf h {a}, change f hf old {a}]
  have h2 : (2 : ℝ) ≤ s.card := by
    have : 2 ≤ s.card := by have := hs.card_pos; omega
    exact_mod_cast this
  have ha : |∑ a ∈ s, (f old {a} - f old ∅)| ≤ (s.card : ℝ) * 2 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa only [sum_const, nsmul_eq_mul] using
      (sum_le_sum (s := s) (fun a _ => change f hf old {a}))
  refine (abs_sub _ _).trans ?_
  nlinarith [change f hf h s, sq_nonneg ((s.card : ℝ) - 2),
    show 0 ≤ (s.card : ℝ) * b by positivity]

/-- Summing one-shell errors needs no factor for the number of possible histories. -/
theorem telescopeTests (F : ℕ → ℝ) (cost : ℕ → ℝ) (n : ℕ)
    (step : ∀ i < n, |F (i + 1) - F i| ≤ cost i) :
    |F n - F 0| ≤ ∑ i ∈ range n, cost i := by
  rw [← sum_range_sub F]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => step i (mem_range.mp hi))

end Exchange

/-- A nonzero signed multiple of g of absolute size at most T, with at
most g lifts per value, gives at most 2T candidates. In the application the
two labels are the sign and the position in the residue fiber. -/
theorem gridBound {α : Type*} (s : Finset α) (T g : ℕ) (pos : 0 < g)
    (tag : α → Bool × ℕ × ℕ) (inj : Set.InjOn tag ↑s)
    (bound : ∀ a ∈ s, ((tag a).2.1 + 1) * g ≤ T ∧ (tag a).2.2 < g) :
    s.card ≤ 2 * T := by
  have sub : s.image tag ⊆ univ ×ˢ (range (T / g) ×ˢ range g) := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    have h := bound a ha
    exact mem_product.mpr ⟨mem_univ _, mem_product.mpr
      ⟨mem_range.mpr (Nat.le_div_iff_mul_le pos |>.mpr h.1), mem_range.mpr h.2⟩⟩
  have h := card_le_card sub
  rw [card_image_of_injOn inj, card_product, card_product, card_range, card_range] at h
  have h2 : (univ : Finset Bool).card = 2 := by decide
  rw [h2] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))

/-- Bound the intersection after counting viable pairs of reduced residues. -/
theorem parallelMass {a b x y n m : ℝ} (hab : a ≤ b)
    (hx : y ≤ x) (hy : 0 ≤ y) (hb : 0 < b)
    (pairs : n ≤ 2 * (b * x + a * y)) (cover : m * b ≤ n * (2 * y)) :
    m ≤ 8 * x * y := by
  have h : a * y ≤ b * x := mul_le_mul hab hx hy hb.le
  have hn : n ≤ 4 * b * x := by linarith
  apply le_of_mul_le_mul_right _ hb
  nlinarith [mul_le_mul_of_nonneg_right hn hy]

/-- Finite low-frequency energy after grouping coefficients by their primitive
line. The number of lines, modes per line, and squared amplitude enter separately. -/
theorem lowEnergy {α β : Type*} (lines : Finset α) (modes : α → Finset β)
    (energy : α → β → ℝ) {l m c : ℝ}
    (hl : (lines.card : ℝ) ≤ l) (hm : ∀ i ∈ lines, ((modes i).card : ℝ) ≤ m)
    (hc : ∀ i ∈ lines, ∀ j ∈ modes i, energy i j ≤ c ^ 2) (hm0 : 0 ≤ m) :
    ∑ i ∈ lines, ∑ j ∈ modes i, energy i j ≤ l * (m * c ^ 2) := by
  calc
    _ ≤ ∑ _i ∈ lines, m * c ^ 2 := by
      apply sum_le_sum
      intro i hi
      refine (sum_le_sum (hc i hi)).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hm i hi) (sq_nonneg _)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hl (by positivity)

/-- At any sampled height, detection of a positive multiple forces
detection of the original pair if the first threshold is no larger. -/
theorem divideHit {x h H z k : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h)
    (leH : h ≤ H) (hk : 1 ≤ k) (hit : H * (k * x) ≤ z) :
    h * x ≤ z := by
  have h1 : x ≤ k * x := by simpa using mul_le_mul_of_nonneg_right hk hx
  exact (mul_le_mul leH h1 hx (hh.trans leH)).trans hit

/-- Passing from tail masses to capped cluster intensities costs at
most twice their l¹ error. Index 0 is the tail at 1, index n the final bin. -/
theorem cappedVariation (p q : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ range n, |(p k - p (k+1)) - (q k - q (k+1))|) +
      |p n - q n| ≤ 2 * ∑ k ∈ range (n+1), |p k - q k| := by
  induction n with
  | zero => simp; linarith [abs_nonneg (p 0 - q 0)]
  | succ n ih =>
    rw [sum_range_succ (fun k => |p k - q k|) (n+1), sum_range_succ _ n]
    have h := abs_sub (p n - q n) (p (n+1) - q (n+1))
    rw [show (p n - q n) - (p (n+1) - q (n+1)) =
        (p n - p (n+1)) - (q n - q (n+1)) by ring] at h
    linarith

/-- Finite sampling version of the layer sum. The two indices stand
for an exponent and a sampling interval at which it is already eligible. -/
theorem layerSum {α : Type*} (s : Finset α) (entry : α → ℕ) (weight : α → ℝ)
    (H : ℕ → ℝ) (n : ℕ) (he : ∀ a ∈ s, entry a ≤ n) :
    ∑ a ∈ s, weight a * H (entry a) =
      (∑ a ∈ s, weight a) * H n +
      ∑ i ∈ range n, (∑ a ∈ s with entry a ≤ i, weight a) * (H i - H (i+1)) := by
  induction n generalizing entry with
  | zero =>
    rw [sum_mul]
    simp only [range_zero, sum_empty, add_zero]
    exact sum_congr rfl (fun a ha => by rw [Nat.eq_zero_of_le_zero (he a ha)])
  | succ n ih =>
    have layer : ∑ a ∈ s, weight a * H (min (entry a) n) =
        (∑ a ∈ s, weight a) * H n +
        ∑ i ∈ range n, (∑ a ∈ s with entry a ≤ i, weight a) * (H i - H (i+1)) := by
      have aux := ih (entry := fun a => min (entry a) n) (fun _ _ => min_le_right _ _)
      rw [aux]
      congr 1
      apply sum_congr rfl
      intro i hi
      have h : ¬ n ≤ i := Nat.not_le.mpr (mem_range.mp hi)
      simp only [min_le_iff, h, or_false]
    rw [sum_range_succ]
    have comp : ∑ a ∈ s, weight a * H (min (entry a) n) =
        (∑ a ∈ s, weight a * H (entry a)) +
        (∑ a ∈ s, weight a) * (H n - H (n+1)) -
        (∑ a ∈ s with entry a ≤ n, weight a) * (H n - H (n+1)) := by
      rw [sum_filter, sum_mul, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro a ha
      by_cases p : entry a ≤ n
      · rw [min_eq_left p, ite_eq_left p]; ring
      · have eq : entry a = n+1 := by have := he a ha; omega
        rw [ite_eq_right p, min_eq_right (le_of_not_ge p), eq]; ring
    rw [comp] at layer
    linarith

end RareRelations
