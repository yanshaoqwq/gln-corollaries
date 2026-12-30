import QuinticSpectrum

set_option autoImplicit false

namespace QuinticSpectrum

/-!
# Finite ray models and the Section 6 bridge

The number-field congruence calculation is represented here by explicit finite
models. Its arithmetic input is a `Norms.Factors` witness. The file proves
the finite quotient relation, the size of a sampled ray-character coset, and
the reduction to the existing polynomial cubature theorem.
-/

namespace Ray

open Lean.Grind

variable {n M : Nat} {K : Type} {A : Scalars K} {m : Monomial}

abbrev RayDigits (n : Nat) := Fin n → Fin 7

def zeroDigits (n : Nat) : RayDigits n := fun _ => 0

def rayCharacterValue (j : Fin n) (x : RayDigits n) : Fin 7 := x j

def survivesLayer (x : RayDigits n) : Prop :=
  ∀ j, rayCharacterValue j x = 0

theorem survivesLayer_iff_zero (x : RayDigits n) :
    survivesLayer x ↔ x = zeroDigits n := by
  constructor
  · intro h
    funext j
    exact h j
  · intro h j
    rw [h]
    rfl

abbrev RayQuotient (M n : Nat) := Fin M × RayDigits n

def rayPower {M n : Nat} (hM : 0 < M) (x : RayQuotient M n) : RayQuotient M n :=
  (⟨(M * x.1.val) % M, Nat.mod_lt _ hM⟩,
    fun j => ⟨(M * (x.2 j).val) % 7, by omega⟩)

def zeroQuotient {M n : Nat} (hM : 0 < M) : RayQuotient M n :=
  (⟨0, hM⟩, zeroDigits n)

theorem rayPower_killed {M n : Nat} (hM : 0 < M)
    (x : RayQuotient M n) (h : survivesLayer x.2) :
    rayPower hM x = zeroQuotient hM := by
  apply Prod.ext
  · apply Fin.ext
    simp [rayPower, zeroQuotient, Nat.mul_mod_right]
  · funext j
    apply Fin.ext
    have hj : (x.2 j).val = 0 := by
      exact congrArg Fin.val (h j)
    simp [rayPower, zeroQuotient, zeroDigits, hj]

def cycle5 (i : Fin 5) : Fin 5 :=
  dite (i.val < 4)
    (fun h => ⟨i.val + 1, Nat.succ_lt_succ h⟩)
    (fun _ => 0)

def inverseCycle5 (i : Fin 5) : Fin 5 :=
  dite (i.val = 0)
    (fun _ => 4)
    (fun _ => ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩)

theorem inverseCycle5_left (i : Fin 5) : inverseCycle5 (cycle5 i) = i := by
  apply Fin.ext
  by_cases h : i.val < 4
  · simp [cycle5, inverseCycle5, h]
  · have hi : i.val = 4 := by omega
    simp [cycle5, inverseCycle5, hi]
    omega

theorem inverseCycle5_right (i : Fin 5) : cycle5 (inverseCycle5 i) = i := by
  apply Fin.ext
  by_cases h : i.val = 0
  · simp [cycle5, inverseCycle5, h]
    omega
  · have hi : 1 ≤ i.val := by omega
    by_cases h4 : i.val = 4
    · have hiFin : i = 4 := Fin.ext h4
      subst i
      decide
    · have hlt : i.val < 4 := by omega
      have hprevlt : i.val - 1 < 4 := by omega
      simp [cycle5, inverseCycle5, h, hprevlt]
      omega

theorem cycle5_bijective : Function.Injective cycle5 ∧ Function.Surjective cycle5 := by
  refine ⟨?_, ?_⟩
  · intro a b hab
    have h := congrArg inverseCycle5 hab
    simpa [inverseCycle5_left] using h
  · intro b
    exact ⟨inverseCycle5 b, inverseCycle5_right b⟩

theorem cycle5_orbit :
    [cycle5 0, cycle5 (cycle5 0), cycle5 (cycle5 (cycle5 0)),
      cycle5 (cycle5 (cycle5 (cycle5 0))),
      cycle5 (cycle5 (cycle5 (cycle5 (cycle5 0))))] =
      ([1, 2, 3, 4, 0] : List (Fin 5)) := by
  decide

def rayRestriction (i : Fin 5) (t : Fin 7) : Fin 7 :=
  LastLayer.coefficient i * t

theorem rayRestrictions_pairwise {i j : Fin 5}
    (h : rayRestriction i = rayRestriction j) : i = j := by
  apply LastLayer.distinct
  intro t
  exact congrFun h t

theorem labels_card_of_one_exponent (cs : Axes A 7 M)
    (hone : ∀ c ∈ cs, c.e = 1) :
    (labels cs).length = 7 ^ cs.length := by
  induction cs with
  | nil => simp [labels]
  | cons c cs ih =>
    have hc : c.e = 1 := hone c (by simp)
    have hcs : ∀ a ∈ cs, a.e = 1 := by
      intro a ha
      exact hone a (by simp [ha])
    rw [label_count, List.map_cons, List.prod_cons, Axis.size, hc]
    rw [show (List.map Axis.size cs).prod = (labels cs).length from
      (label_count cs).symm, ih hcs]
    simp [Nat.pow_succ, Nat.mul_comm]

theorem allowed_coset_size (b r B : Nat) (cs : Axes A 7 M)
    (_hr : 2 ≤ r) (hB : B = 7 ^ b)
    (hlen : cs.length = b + 4 * (r - 2))
    (hone : ∀ c ∈ cs, c.e = 1) :
    (labels cs).length = B * 7 ^ (4 * (r - 2)) := by
  rw [labels_card_of_one_exponent cs hone, hlen, Nat.pow_add, hB]

def spehBlocks (l : List Nat) : Prop :=
  0 < l.length ∧ (∀ a ∈ l, 0 < a) ∧ l.sum = 25

def properSpehLevi (l : List Nat) : Prop :=
  spehBlocks l ∧ 2 ≤ l.length

theorem mem_le_sum {l : List Nat} {a : Nat} (ha : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [List.mem_cons] at ha
    cases ha with
    | inl h => subst a; simp
    | inr h =>
      have hi := ih h
      simp only [List.sum_cons]
      omega

theorem speh_block_lt25 {l : List Nat} (h : properSpehLevi l)
    {a : Nat} (ha : a ∈ l) : a < 25 := by
  rcases h with ⟨⟨hnil, hpos, hsum⟩, hlen⟩
  cases l with
  | nil => simp at hnil
  | cons b l =>
    have hb : 0 < b := hpos b (by simp)
    cases l with
    | nil => simp at hlen
    | cons c l =>
      have hc : 0 < c := hpos c (by simp)
      have hsum' : b + c + l.sum = 25 := by
        simpa [List.sum_cons, Nat.add_assoc] using hsum
      cases List.mem_cons.mp ha with
      | inl hba =>
        subst a
        have hlt : b < b + c + l.sum := by omega
        rw [← hsum']
        exact hlt
      | inr hal =>
        have hle : a ≤ (c :: l).sum := mem_le_sum hal
        have hle' : a ≤ c + l.sum := by
          simpa [List.sum_cons] using hle
        have hlt : a < b + c + l.sum := by omega
        rw [← hsum']
        exact hlt

theorem speh_proper_levi_has_non25_block {l : List Nat}
    (h : properSpehLevi l) : ∃ a ∈ l, ¬ 25 ∣ a := by
  rcases h with ⟨⟨hnil, hpos, hsum⟩, hlen⟩
  cases l with
  | nil => simp at hnil
  | cons a l =>
    refine ⟨a, List.mem_cons_self, ?_⟩
    intro hdiv
    obtain ⟨k, hk⟩ := hdiv
    have ha_pos : 0 < a := hpos a List.mem_cons_self
    have hlt : a < 25 := by
      apply speh_block_lt25
      exact ⟨⟨hnil, hpos, hsum⟩, hlen⟩
      exact List.mem_cons_self
    omega

theorem speh_transfer_sign : ((-1 : Int) ^ 24) = 1 := by
  decide

theorem ray_factors_force_diagonal
    {K : Type} [CommRing K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]
    {level M : Nat} {m : Monomial} (hM : 0 < M)
    (v : Valid 5 m) (s : Short 5 7 level M m)
    (f : Norms.Factors K 5 7 level M m) : Diagonal m := by
  exact principal_diagonal (by decide) hM v s (Norms.principalOfFactors f)

theorem ray_cubature
    {K : Type} [CommRing K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]
    {A : Scalars K} {d p level M : Nat}
    (hd : 0 < d) (hM : 0 < M) (t : Axes A p M) (P : Polynomial K)
    (ok : ∀ a ∈ P,
      Valid d a.1 ∧ Short d p level M a.1 ∧
        ((∀ c ∈ t, c.u * c.size ∣ M * c.coord a.1) →
          Nonempty (Norms.Factors K d p level M a.1))) :
    A.total (labels t) (polynomialAt t P) =
      A.total (labels t) (fun _ => constantTerm A P) := by
  apply cubature hd hM t P
  intro a ha
  obtain ⟨hv, hs, hf⟩ := ok a ha
  exact ⟨hv, hs, Norms.realized_of_factors hf⟩

end Ray

end QuinticSpectrum
