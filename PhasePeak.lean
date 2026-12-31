import Init

/-!
Selected finite parts of the proof of PhasePeak.md. The real exponent
estimates and limiting operations belong to the written proof.
-/
namespace PhasePeak

/-- If the first selected integer has offset at least g and every
successive step is at least g, the nth offset is at least n*g. -/
theorem offsets (f : Nat → Nat) (g : Nat) (start : g ≤ f 0)
    (step : ∀ i, f i + g ≤ f (i+1)) (n : Nat) : (n+1)*g ≤ f n := by
  induction n with
  | zero => simpa using start
  | succ n ih =>
    rw [Nat.succ_mul]
    exact Nat.le_trans (Nat.add_le_add_right ih g) (step n)

/-- For multiples spaced p apart with initial gap g ≤ p, an
interval of length V can hold n of them only when n*g ≤ V. -/
theorem multiple_count (L V g p n : Nat) (hg : g ≤ p)
    (within : ∀ i, i < n → L + g + i*p ≤ L + V) :
    n*g ≤ V := by
  cases n with
  | zero => simp
  | succ n =>
    have h := within n (by omega)
    have hh := Nat.mul_le_mul_left n hg
    rw [Nat.succ_mul]
    omega

/-- Trading a factor 5 for a factor 3 can only lower the product. -/
theorem exchange (c j r : Nat) :
    3^(c+j) * 5^r ≤ 3^c * 5^(j+r) := by
  rw [Nat.pow_add, Nat.pow_add, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 3 ≤ 5) j))

/-- Upper bound on the number of factors when at most b are 3.
The other factors are at least 5. In the manuscript b is the
cutoff exponent minus one. -/
theorem count_factors (c b n h U : Nat) (hc : c ≤ b)
    (small : 3^c * 5^n < U) (boundary : U ≤ 3^b * 5^(h+1)) :
    c+n ≤ b+h := by
  apply Classical.byContradiction
  intro hn
  have h₁ : (b-c)+(h+1) ≤ n := by omega
  have h₂ := exchange c (b-c) (h+1)
  rw [Nat.add_sub_of_le hc] at h₂
  have h₃ := Nat.mul_le_mul_left (3^c)
    (Nat.pow_le_pow_right (by decide : 0 < 5) h₁)
  omega

/-- The far dyadic estimate from 3^12 > 2^19. -/
theorem far_exponent (k e : Nat) (h : 3^k < 2^(e+1)) :
    k ≤ 12*(e+1)/19 := by
  have h₁ := Nat.pow_le_pow_left (by decide : 2^19 ≤ 3^12) k
  have h₂ := Nat.pow_le_pow_left (Nat.le_of_lt h) 12
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm 12 k] at h₁
  rw [← Nat.pow_mul, ← Nat.pow_mul] at h₂
  have h₃ := Nat.le_trans h₁ h₂
  have hx : 19*k ≤ (e+1)*12 := by
    apply Classical.byContradiction
    intro hn
    have ht := Nat.pow_lt_pow_right (by decide : 1 < 2)
      (show (e+1)*12 < 19*k by omega)
    omega
  omega

theorem geometric_step (e : Nat) :
    e+19+1-12*(e+19+1)/19 = e+1-12*(e+1)/19+7 := by omega

theorem constants :
    7^5 > (2:Nat)^14 ∧ 3^12 > (2:Nat)^19 ∧ 2^19 < (7:Nat)^7 ∧
    3*(300977771921649794+5685165445406880) < (10:Nat)^18 ∧
    100*2341568803 < 17*(7:Nat)^12 ∧
    80*1551348330 < 9*(7:Nat)^12 := by decide

section Ordered
open Lean.Grind Std
variable {R : Type} [CommRing R] [LE R] [LT R]
  [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Estimate on the negative side. Inputs p and f are P(0)
and P(v), with the tail and the finite jumps supplied. -/
theorem lower (p f d t : R) (hp : 39 ≤ 50*p)
    (hd : 10*d ≤ 9) (ht : 3*t ≤ 1) (hf : p-f ≤ d+t) :
    -p < f := by grind

/-- Lower bound on P(0) using the odd initial mass. -/
theorem initial (p a t : R) (ha : 100*a ≤ 17) (ht : 24*t ≤ 1)
    (hp : 1-a-t ≤ p) : 39 < 50*p := by grind

/-- With u and t the two parts of the upward jumps, the
polynomial bound beats the growth of the denominator.
Here g is (1+v)^q. -/
theorem upper (p f g v u t : R) (hp : 39 ≤ 50*p)
    (hv : 0 < v) (ht : 3*t ≤ v) (hf : f ≤ p+u+t)
    (finitePart : 3750*u+1250*v < 117*(70*v+63*v^2))
    (growth : 70*v+63*v^2 ≤ 25*(g-1)) :
    f < p*g := by
  have hv0 : 0 ≤ v := by grind
  have hvv := OrderedRing.mul_nonneg hv0 hv0
  have hg : 0 ≤ g-1 := by grind
  have := OrderedRing.mul_le_mul_of_nonneg_right hp hg
  grind

end Ordered

end PhasePeak
