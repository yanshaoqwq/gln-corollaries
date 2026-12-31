import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Finite arguments in SparsePicard.md

The positive roots of type B are indexed by a square. A diagonal entry
is a short root. The two orders of a pair give its sum and difference
roots. These lemmas concern finite products, estimates of finite sums,
and the comparison with arbitrary character majorants. Analytic and
representation-theoretic facts enter through explicit hypotheses.
-/

open Finset

namespace SparseWeyl

section Upper

variable {ι : Type*} [DecidableEq ι]

theorem rootBudget (r k : ℕ) (hk : k ≤ r) :
    r * r - (r - k) * (r - k) = k * (2 * r - k) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left, show 2 * (k + s) - k = k + 2 * s by omega]
  have e : (k + s) * (k + s) = k * (k + 2 * s) + s * s := by ring
  rw [e, Nat.add_sub_cancel]

/-- The inactive square can be deleted even when the active coordinates
are scattered. No ordering hypothesis on the coordinates is required. -/
theorem sparseProduct (u active : Finset ι) (ha : active ⊆ u)
    (F : ι × ι → ℝ) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hn : ∀ z ∈ u ×ˢ u, 0 ≤ F z)
    (hb : ∀ z ∈ u ×ˢ u, F z ≤ C * D)
    (hs : ∀ i ∈ u, ∀ j ∈ u, i ∉ active → j ∉ active → F (i,j) ≤ C) :
    ∏ z ∈ u ×ˢ u, F z ≤
      C ^ (u.card * u.card) * D ^ (active.card * (2 * u.card - active.card)) := by
  let v := u \ active
  let a := u ×ˢ u
  let b := v ×ˢ v
  have sub : b ⊆ a := by
    intro z hz
    obtain ⟨hi,hj⟩ := mem_product.mp hz
    exact mem_product.mpr ⟨(mem_sdiff.mp hi).1, (mem_sdiff.mp hj).1⟩
  have big : ∏ z ∈ a \ b, F z ≤ (C*D) ^ (a \ b).card := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun z hz => hn z (mem_sdiff.mp hz).1)
      (fun z hz => hb z (mem_sdiff.mp hz).1)
  have small : ∏ z ∈ b, F z ≤ C ^ b.card := by
    rw [← prod_const]
    refine prod_le_prod₀ (fun z hz => hn z (sub hz)) ?_
    rintro ⟨i,j⟩ hz
    obtain ⟨hi,hj⟩ := mem_product.mp hz
    exact hs i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1
      (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2
  have ha' : a.card = u.card * u.card := card_product _ _
  have hb' : b.card = (u.card - active.card) * (u.card - active.card) := by
    simp only [b,v,card_product,card_sdiff_of_subset ha]
  have size : (a \ b).card = active.card * (2 * u.card - active.card) := by
    rw [card_sdiff_of_subset sub, ha', hb', rootBudget _ _ (card_le_card ha)]
  have total : (a \ b).card + b.card = u.card * u.card := by
    rw [card_sdiff_of_subset sub, Nat.sub_add_cancel (card_le_card sub), ha']
  change ∏ z ∈ a, F z ≤ _
  rw [← prod_sdiff sub]
  refine (mul_le_mul big small (prod_nonneg fun z hz => hn z (sub hz))
    (by positivity)).trans ?_
  rw [mul_pow, mul_right_comm, ← pow_add, total, size]

omit [DecidableEq ι] in
/-- A Weyl coefficient transfer. Each column may contribute to several
characters, with cancellation permitted. The assumed column bounds are
in absolute value. -/
theorem transfer {κ : Type*} (m : Finset ι) (s : Finset κ)
    (a : ι → ℝ) (b n : κ → ℝ) (A : κ → ι → ℝ) (R : ℝ)
    (hn : ∀ j ∈ s, 0 ≤ n j)
    (hexp : ∀ j ∈ s, b j = ∑ i ∈ m, A j i * a i)
    (hcol : ∀ i ∈ m, ∑ j ∈ s, |A j i| * n j ≤ R) :
    ∑ j ∈ s, |b j| * n j ≤ (∑ i ∈ m, |a i|) * R := by
  calc
    _ ≤ ∑ j ∈ s, ∑ i ∈ m, |a i| * (|A j i| * n j) := by
      apply sum_le_sum
      intro j hj
      rw [hexp j hj]
      refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (hn j hj)).trans ?_
      rw [sum_mul]
      apply sum_le_sum
      intro i _
      rw [abs_mul, mul_comm |A j i|, mul_assoc]
    _ ≤ _ := by
      rw [sum_comm, sum_mul]
      apply sum_le_sum
      intro i hi
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hcol i hi) (abs_nonneg _)

end Upper

section Gaps

/-- Upgrade one factor in an ordered product, without dividing. -/
theorem oneFactor {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f g : ι → ℝ) (a : ι) (ha : a ∈ s)
    (A B : ℝ) (hA : 0 ≤ A)
    (hn : ∀ i ∈ s, 0 ≤ g i) (hh : ∀ i ∈ s, g i ≤ f i)
    (he : g a * B ≤ f a * A) :
    (∏ i ∈ s, g i) * B ≤ (∏ i ∈ s, f i) * A := by
  have hn' : ∀ i ∈ s.erase a, 0 ≤ g i := fun i hi => hn i (mem_of_mem_erase hi)
  have hh' : ∀ i ∈ s.erase a, g i ≤ f i := fun i hi => hh i (mem_of_mem_erase hi)
  rw [← mul_prod_erase s g ha, ← mul_prod_erase s f ha, mul_right_comm,
    mul_right_comm (f a)]
  exact mul_le_mul he (prod_le_prod₀ hn' hh') (prod_nonneg hn')
    (mul_nonneg ((hn a ha).trans (hh a ha)) hA)

/-- Row i contains the one-body factor on its diagonal, the sums to
its right and the differences to its left. The exponent m is 2(r-k). -/
def factor {ι : Type*} [LinearOrder ι] (m : ℕ) (z : ι → ℝ) (i j : ι) : ℝ :=
  if i = j then (1 + z i) ^ (m+1)
  else if i < j then 1 + z i + z j else 1 + z i - z j

def baseline {ι : Type*} [DecidableEq ι] (m : ℕ) (h : ι → ℝ) (i j : ι) : ℝ :=
  (if i = j then h i ^ m else 1) * h i

/-- The strengthened gap bound (10). It holds for any pair a,b,
hence for a minimum and a maximum in either order. -/
theorem gapRatio {ι : Type*} [LinearOrder ι] [Fintype ι] (m : ℕ)
    (z h : ι → ℝ) (hz : ∀ i, 0 ≤ z i) (hs : Monotone z)
    (hn : ∀ i, 0 ≤ h i) (hu : ∀ i, h i ≤ 1 + z i)
    (hg : ∀ i j, i < j → h j ≤ 1 + z j - z i) (a b : ι) :
    (∏ i, h i) ^ (m + Fintype.card ι) * h b ≤
      (∏ i, ∏ j, factor m z i j) * h a := by
  have nn (i j : ι) : 0 ≤ baseline m h i j := by
    unfold baseline
    refine mul_nonneg ?_ (hn i)
    split
    · exact pow_nonneg (hn i) _
    · exact zero_le_one
  have lower (i j : ι) : baseline m h i j ≤ factor m z i j := by
    by_cases e : i = j
    · simp only [factor,baseline,ite_eq_left e,← pow_succ]
      exact pow_le_pow_left₀ (hn i) (hu i) _
    · simp only [factor,baseline,ite_eq_right e, one_mul]
      split
      · exact le_trans (hu i) (le_add_of_nonneg_right (hz j))
      · rename_i hij
        exact hg j i (lt_of_le_of_ne (le_of_not_gt hij) (Ne.symm e))
  have upgraded : (∏ j, baseline m h a j) * h b ≤
      (∏ j, factor m z a j) * h a := by
    by_cases e : a < b
    · refine oneFactor univ (factor m z a) (baseline m h a) b (mem_univ _)
        _ _ (hn a) (fun j _ => nn a j) (fun j _ => lower a j) ?_
      simp only [baseline,factor,ite_eq_right (ne_of_lt e),ite_eq_left e,one_mul]
      rw [mul_comm (h a)]
      exact mul_le_mul_of_nonneg_right (by linarith [hz a, hu b]) (hn a)
    · refine oneFactor univ (factor m z a) (baseline m h a) a (mem_univ _)
        _ _ (hn a) (fun j _ => nn a j) (fun j _ => lower a j) ?_
      simp only [baseline,factor,ite_true,pow_succ]
      rw [mul_right_comm (h a ^ m)]
      have t : h b ≤ 1 + z a := (hu b).trans (by linarith [hs (le_of_not_gt e)])
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ (hn a) (hu a) m) t (hn b)
          (pow_nonneg (by linarith [hz a]) _)) (hn a)
  have result := oneFactor univ (fun i => ∏ j, factor m z i j)
    (fun i => ∏ j, baseline m h i j) a (mem_univ _) (h a) (h b) (hn a)
    (fun i _ => prod_nonneg fun j _ => nn i j)
    (fun i _ => prod_le_prod₀ (fun j _ => nn i j) (fun j _ => lower i j))
    upgraded
  have row (i : ι) : ∏ j, baseline m h i j = h i ^ (m + Fintype.card ι) := by
    unfold baseline
    rw [prod_mul_distrib]
    simp [pow_add]
  simp_rw [row] at result
  rw [prod_pow] at result
  exact result

end Gaps

section Counting

/- A quantitative form of (9). The bound is for any finite set of gap
vectors, so the argument does not rely on a convergence lemma or on a
prior truncation in the coordinates. -/

private theorem existsLevel (n : ℕ) : ∃ j : ℕ, n < 2 ^ (j+1) :=
  ⟨n, Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))⟩

private noncomputable def level (n : ℕ) := Nat.find (existsLevel n)

private theorem levelUpper (n : ℕ) : n < 2 ^ (level n + 1) :=
  Nat.find_spec (existsLevel n)

private theorem levelLower {n : ℕ} (hn : 0 < n) : 2 ^ level n ≤ n := by
  by_cases h : level n = 0
  · rw [h, pow_zero]
    exact hn
  by_contra! bad
  have t : n < 2 ^ (level n - 1 + 1) := by
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)]
    exact bad
  have e : level n ≤ level n - 1 := Nat.find_min' (existsLevel n) t
  omega

private theorem geometricCap (q : ℝ) (h : 0 ≤ q) (h' : q < 1) (n : ℕ) :
    (∑ i ∈ range n, q ^ i) ≤ 1 / (1 - q) := by
  have iden : (∑ i ∈ range n, q ^ i) * (1 - q) = 1 - q ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, add_mul, ih, pow_succ]
      ring
  rw [le_div_iff₀ (by linarith : 0 < 1 - q), iden]
  exact sub_le_self _ (pow_nonneg h _)

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

private theorem boxCard (m : ι → ℕ) :
    (Fintype.piFinset (fun i => range (m i))).card = ∏ i, m i := by
  have e := prod_univ_sum (κ := fun _ : ι => ℕ)
    (fun i => range (m i)) (fun _ _ => (1 : ℕ))
  simpa using e.symm

private theorem profileSum (s : Finset (ι → ℕ)) (q : ℝ) (h : 0 ≤ q) (h' : q < 1) :
    ∑ t ∈ s, ∏ i, q ^ t i ≤ (1 / (1-q)) ^ Fintype.card ι := by
  let n := s.sup (fun t => univ.sup t) + 1
  have sub : s ⊆ Fintype.piFinset (fun _ : ι => range n) := by
    intro t ht
    refine Fintype.mem_piFinset.mpr (fun i => mem_range.mpr ?_)
    exact Nat.lt_succ_of_le ((le_sup (f := t) (mem_univ i)).trans
      (le_sup (f := fun z => univ.sup z) ht))
  refine (sum_le_sum_of_subset_of_nonneg sub
    (fun t _ _ => prod_nonneg fun i _ => pow_nonneg h (t i))).trans ?_
  rw [sum_prod_piFinset (range n) (fun (_ : ι) j => q ^ j), prod_const, card_univ]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => pow_nonneg h _) (geometricCap q h h' n) _

variable [Nonempty ι]

private noncomputable def baseLevel (v : ι → ℕ) : ℕ :=
  univ.inf' univ_nonempty (fun i => level (v i))

private noncomputable def profile (v : ι → ℕ) (i : ι) : ℕ :=
  level (v i) - baseLevel v

omit [DecidableEq ι] in
private theorem levelEq (v : ι → ℕ) (i : ι) :
    baseLevel v + profile v i = level (v i) := by
  unfold profile
  exact Nat.add_sub_of_le (inf'_le (fun j => level (v j)) (mem_univ i))

omit [DecidableEq ι] in
private theorem profileCost (v : ι → ℕ) (hv : ∀ i, 0 < v i)
    (p : ℕ) (hp : 0 < p) (X q : ℝ) (hX : 0 ≤ X) (hq : 0 ≤ q) (hq' : q < 1)
    (chooseQ : 1 ≤ 2 * q ^ (Fintype.card ι * p))
    (bound : ∀ a b, (∏ i, (v i : ℝ)) ^ p * v b ≤ X^p * v a) :
    (∏ i, (v i : ℝ)) ≤ 2 * X * ∏ i, q ^ profile v i := by
  obtain ⟨a, _, ha⟩ := exists_mem_eq_inf' (univ_nonempty : (univ : Finset ι).Nonempty)
    (fun i => level (v i))
  change baseLevel v = level (v a) at ha
  obtain ⟨b, _, hb⟩ := exists_max_image univ (profile v) univ_nonempty
  let w := profile v b
  let H := ∏ i, (v i : ℝ)
  have hH : 0 ≤ H := prod_nonneg fun _ _ => Nat.cast_nonneg _
  have small : (v a : ℝ) ≤ (2:ℝ) ^ baseLevel v * 2 := by
    rw [ha, ← pow_succ]
    exact_mod_cast (levelUpper (v a)).le
  have big : (2:ℝ) ^ baseLevel v * 2 ^ w ≤ v b := by
    rw [← pow_add, levelEq]
    exact_mod_cast levelLower (hv b)
  have ratio : H ^ p * 2 ^ w ≤ X ^ p * 2 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 ^ baseLevel v by positivity)
    calc
      _ = H ^ p * (2 ^ baseLevel v * 2 ^ w) := by ring
      _ ≤ H ^ p * v b := mul_le_mul_of_nonneg_left big (pow_nonneg hH _)
      _ ≤ X ^ p * v a := bound a b
      _ ≤ X ^ p * (2 ^ baseLevel v * 2) := mul_le_mul_of_nonneg_left small (pow_nonneg hX _)
      _ = _ := by ring
  have lower : 1 ≤ (2:ℝ) ^ w * (∏ i, q ^ profile v i) ^ p := by
    have step : (q ^ w) ^ Fintype.card ι ≤ ∏ i, q ^ profile v i := by
      rw [← card_univ, ← prod_const]
      exact prod_le_prod₀ (fun _ _ => pow_nonneg hq _)
        (fun i hi => pow_le_pow_of_le_one hq hq'.le (hb i hi))
    calc
      _ ≤ (2 * q ^ (Fintype.card ι * p)) ^ w := one_le_pow₀ chooseQ
      _ = 2 ^ w * ((q ^ w) ^ Fintype.card ι) ^ p := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm (Fintype.card ι * p), pow_mul, pow_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) step p) (by positivity)
  have nonneg : 0 ≤ ∏ i, q ^ profile v i := prod_nonneg fun _ _ => pow_nonneg hq _
  apply (pow_le_pow_iff_left₀ hH (by positivity : 0 ≤ 2 * X * ∏ i, q ^ profile v i)
    hp.ne').mp
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 ^ w by positivity)
  rw [mul_comm _ (H ^ p)]
  refine ratio.trans ?_
  calc
    _ ≤ X ^ p * 2 ^ p := mul_le_mul_of_nonneg_left
      (by simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hp)
      (pow_nonneg hX _)
    _ ≤ X ^ p * 2 ^ p * (2 ^ w * (∏ i, q ^ profile v i) ^ p) :=
      le_mul_of_one_le_right (by positivity) lower
    _ = _ := by rw [mul_pow, mul_pow]; ring

/-- Finite sublevel bound. Set X^p = T and choose q with 2*q^(k*p) = 1.
Each profile is covered by a single box at the largest occurring scale.
Summation over profiles costs a constant independent of T. -/
theorem gapSublevel (s : Finset (ι → ℕ))
    (p : ℕ) (hp : 0 < p) (X q : ℝ) (hX : 0 ≤ X) (hq : 0 ≤ q) (hq' : q < 1)
    (chooseQ : 1 ≤ 2 * q ^ (Fintype.card ι * p))
    (hv : ∀ v ∈ s, ∀ i, 0 < v i)
    (bound : ∀ v ∈ s, ∀ a b, (∏ i, (v i : ℝ)) ^ p * v b ≤ X^p * v a) :
    (s.card : ℝ) ≤ (2 ^ Fintype.card ι * (2 * X)) * (1 / (1-q)) ^ Fintype.card ι := by
  have count (t : ι → ℕ) (ht : t ∈ s.image profile) :
      ((s.filter fun v => profile v = t).card : ℝ) ≤
        2 ^ Fintype.card ι * (2 * X) * ∏ i, q ^ t i := by
    let S := s.filter fun v => profile v = t
    obtain ⟨u, hu, he⟩ := mem_image.mp ht
    obtain ⟨v, hvS, hmax⟩ := exists_max_image S baseLevel ⟨u,mem_filter.mpr ⟨hu,he⟩⟩
    obtain ⟨hvs,hvt⟩ := mem_filter.mp hvS
    have sub : S ⊆ Fintype.piFinset (fun i => range (2 * v i)) := by
      intro z hz
      have hzt := (mem_filter.mp hz).2
      refine Fintype.mem_piFinset.mpr (fun i => mem_range.mpr ?_)
      have lev : level (z i) ≤ level (v i) := by
        rw [← levelEq z, ← levelEq v, hzt, hvt]
        exact Nat.add_le_add_right (hmax z hz) _
      have h := (Nat.pow_le_pow_right (by decide : 0 < 2) lev).trans (levelLower (hv v hvs i))
      apply (levelUpper _).trans_le
      rw [pow_succ, Nat.mul_comm]
      exact Nat.mul_le_mul_left 2 h
    calc
      _ ≤ ((Fintype.piFinset (fun i => range (2 * v i))).card : ℝ) :=
        Nat.cast_le.mpr (card_le_card sub)
      _ = 2 ^ Fintype.card ι * ∏ i, (v i : ℝ) := by
        rw [boxCard]
        simp only [Nat.cast_prod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, prod_mul_distrib,
          prod_const, card_univ]
      _ ≤ _ := by
        rw [← hvt, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (profileCost v (hv v hvs) p hp X q hX hq hq' chooseQ (bound v hvs))
          (by positivity)
  rw [card_eq_sum_card_image profile s, Nat.cast_sum]
  refine (sum_le_sum count).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (profileSum (s.image profile) q hq hq') (by positivity)

private theorem powerLower (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    1 - (n : ℝ) * (1 - x) ≤ x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih hx)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (1-x))]

/-- The counting bound with an explicit constant. The hypotheses on z
are the same gap comparisons as in gapRatio. Take m = 2(r-k) and let
each v range over the successive positive integer gaps of the sorted
absolute coordinates. The product is the polynomial P of §5. -/
theorem factorSublevel {α : Type*} [LinearOrder α] [Fintype α] [Nonempty α]
    (s : Finset (α → ℕ)) (m : ℕ) (z : (α → ℕ) → α → ℝ) (X : ℝ)
    (hX : 0 ≤ X) (hv : ∀ v ∈ s, ∀ i, 0 < v i)
    (hz : ∀ v ∈ s, ∀ i, 0 ≤ z v i) (hs : ∀ v ∈ s, Monotone (z v))
    (hu : ∀ v ∈ s, ∀ i, (v i : ℝ) ≤ 1 + z v i)
    (hg : ∀ v ∈ s, ∀ i j, i < j → (v j : ℝ) ≤ 1 + z v j - z v i)
    (hP : ∀ v ∈ s, (∏ i, ∏ j, factor m (z v) i j) ≤ X ^ (m + Fintype.card α)) :
    (s.card : ℝ) ≤ (2 ^ Fintype.card α * (2 * X)) *
      (2 * ((Fintype.card α * (m + Fintype.card α) : ℕ) : ℝ)) ^ Fintype.card α := by
  let p := m + Fintype.card α
  let n := Fintype.card α * p
  have hcard : 0 < Fintype.card α := Fintype.card_pos
  have hp : 0 < p := Nat.add_pos_right _ hcard
  have hn : 0 < n := Nat.mul_pos hcard hp
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have d : (0:ℝ) < 2 * n := by linarith
  let q : ℝ := 1 - 1 / (2 * n)
  have hq : 0 ≤ q := sub_nonneg.mpr ((div_le_iff₀ d).mpr (by linarith))
  have hq' : q < 1 := sub_lt_self 1 (one_div_pos.mpr d)
  have inv : 1 / (1-q) = 2 * n := by simp only [q, sub_sub_cancel, one_div, inv_inv]
  have chooseQ : 1 ≤ 2 * q ^ n := by
    have e : 2 * n * (1 - q) = 1 := by
      rw [show 1 - q = 1 / (2 * n) by unfold q; ring, mul_one_div, div_self d.ne']
    linarith [powerLower q hq n]
  change (s.card : ℝ) ≤ (2 ^ Fintype.card α * (2 * X)) * (2 * n) ^ Fintype.card α
  rw [← inv]
  refine gapSublevel s p hp X q hX hq hq' chooseQ hv ?_
  intro v hvs a b
  exact (gapRatio m (z v) (fun i => (v i : ℝ)) (hz v hvs) (hs v hvs)
    (fun i => Nat.cast_nonneg _) (hu v hvs) (hg v hvs) a b).trans
      (mul_le_mul_of_nonneg_right (hP v hvs) (Nat.cast_nonneg _))

end Counting

section Converse

variable {ι κ : Type*} [DecidableEq ι]

/-- Low frequencies use the positivity bound for the *full* marginal.
On high frequencies each nonzero matrix entry forces its column weight
to be large. A column may have zero cost if supported on low modes only,
so the constant coefficient can be left in the sum. -/
theorem splitCost (freq low : Finset ι) (chars : Finset κ)
    (hsub : low ⊆ freq) (b : ι → ℝ) (c n : κ → ℝ) (A : ι → κ → ℝ)
    (M T R : ℝ) (hT : 0 ≤ T)
    (hn : ∀ j ∈ chars, 0 ≤ n j)
    (hcoef : ∀ i ∈ low, |b i| ≤ M)
    (hexp : ∀ i ∈ freq, b i = ∑ j ∈ chars, A i j * c j)
    (hcol : ∀ j ∈ chars, ∑ i ∈ freq, |A i j| ≤ R)
    (hsupp : ∀ i ∈ freq, i ∉ low → ∀ j ∈ chars, A i j ≠ 0 → T ≤ n j) :
    T * (∑ i ∈ freq, |b i|) ≤
      T * (low.card * M) + R * (∑ j ∈ chars, |c j| * n j) := by
  have hlow : (∑ i ∈ low, |b i|) ≤ low.card * M := by
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hcoef
  have hhigh (j : κ) (hj : j ∈ chars) :
      (∑ i ∈ freq \ low, |A i j| * T) ≤ R * n j := by
    calc
      _ ≤ ∑ i ∈ freq \ low, |A i j| * n j := by
        apply sum_le_sum
        intro i hi
        by_cases h : A i j = 0
        · simp [h]
        exact mul_le_mul_of_nonneg_left
          (hsupp i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2 j hj h) (abs_nonneg _)
      _ ≤ R * n j := by
        rw [← sum_mul]
        apply mul_le_mul_of_nonneg_right _ (hn j hj)
        exact (sum_le_sum_of_subset_of_nonneg sdiff_subset
          (fun i _ _ => abs_nonneg (A i j))).trans (hcol j hj)
  rw [← sum_sdiff hsub, mul_add, add_comm (T * (∑ i ∈ freq \ low, |b i|))]
  refine add_le_add (mul_le_mul_of_nonneg_left hlow hT) ?_
  calc
    _ ≤ ∑ i ∈ freq \ low, ∑ j ∈ chars, (|A i j| * T) * |c j| := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      rw [hexp i (mem_sdiff.mp hi).1]
      refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hT).trans ?_
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      rw [abs_mul, ← mul_assoc, mul_comm T]
    _ ≤ _ := by
      rw [sum_comm, mul_sum]
      apply sum_le_sum
      intro j hj
      rw [← sum_mul, mul_comm |c j|, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hhigh j hj) (abs_nonneg _)

/-- If the low and high contributions after scaling have costs U and
U * ε, respectively, any majorant incurs a cost at least mass / U.
The threshold and costs can be chosen separately for the two cases in §5. -/
theorem majorantCost (mass M C U ε a b : ℝ)
    (hU : 0 < U) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hs : mass ≤ a * M + b * C) (hl : a ≤ U) (hh : b ≤ U * ε) :
    mass / U ≤ M + ε * C := by
  rw [div_le_iff₀ hU, mul_comm, mul_add, ← mul_assoc]
  exact hs.trans (add_le_add (mul_le_mul_of_nonneg_right hl hM)
    (mul_le_mul_of_nonneg_right hh hC))

end Converse

end SparseWeyl
