import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Integer identities and obstructions used in Dimension27.md.
Coordinates (a,b) denote a + bω with ω² + ω + 1 = 0. -/
namespace Dimension27

abbrev E := ℤ × ℤ

def plus (u v : E) : E := (u.1 + v.1, u.2 + v.2)
def mul (u v : E) : E := (u.1*v.1 - u.2*v.2, u.1*v.2 + u.2*v.1 - u.2*v.2)
def rot (u : E) : E := (-u.2, u.1-u.2)
def norm (u : E) : ℤ := u.1^2 - u.1*u.2 + u.2^2
def ft (x y z : E) : E := plus (plus x y) z

theorem normMul (u v : E) : norm (mul u v) = norm u * norm v := by
  simp only [mul, norm]
  ring

theorem fibreIdentity (a b c : ℤ) :
    2 * norm (a-c, b-c) + (a+b+c)^2 = 3*(a^2+b^2+c^2) := by
  simp only [norm]
  ring

theorem fibreBound (a b c : ℤ)
    (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) (hc : -1 ≤ c ∧ c ≤ 1) :
    norm (a-c, b-c) ≤ 4 := by
  obtain ⟨ha₁,ha₂⟩ := ha
  obtain ⟨hb₁,hb₂⟩ := hb
  obtain ⟨hc₁,hc₂⟩ := hc
  interval_cases a <;> interval_cases b <;> interval_cases c <;> decide

theorem parseval (x y z : E) :
    norm (ft x y z) + norm (ft x (rot y) (rot (rot z))) +
    norm (ft x (rot (rot y)) (rot z)) = 3 * (norm x + norm y + norm z) := by
  simp only [norm, ft, rot, plus]
  ring

/-- Two nonzero frequencies cannot give three outputs of constant modulus. -/
theorem twoTerms (x y : E)
    (h : norm (plus x y) = norm (plus x (rot y)))
    (k : norm (plus x y) = norm (plus x (rot (rot y)))) :
    norm x = 0 ∨ norm y = 0 := by
  let a := norm (plus x y)
  let b := norm (plus x (rot y))
  let c := norm (plus x (rot (rot y)))
  have hId : (a-b)^2 + (b-c)^2 + (c-a)^2 = 18 * (norm x * norm y) := by
    simp only [a,b,c,norm,plus,rot]
    ring
  have hab : a = b := h
  have hac : a = c := k
  rw [← hab, ← hac] at hId
  apply mul_eq_zero.mp
  linarith

/-- Small nonzero norms and a canonical representative of each unit orbit. -/
def orbit (x v : E) : Prop :=
  x = v ∨ x = rot v ∨ x = rot (rot v) ∨
  x = -v ∨ x = -rot v ∨ x = -rot (rot v)

instance (x v : E) : Decidable (orbit x v) := by unfold orbit; infer_instance

theorem smallNorm (a b : ℤ) (hp : 0 < norm (a,b)) (h : norm (a,b) < 7) :
    (norm (a,b) = 1 ∧ orbit (a,b) (1,0)) ∨
    (norm (a,b) = 3 ∧ orbit (a,b) (1,-1)) ∨
    (norm (a,b) = 4 ∧ orbit (a,b) (2,0)) := by
  simp only [norm] at hp h
  have ha : a^2 ≤ 8 := by nlinarith [sq_nonneg (2*b-a)]
  have hb : b^2 ≤ 8 := by nlinarith [sq_nonneg (2*a-b)]
  have hal : -2 ≤ a := by nlinarith
  have hau : a ≤ 2 := by nlinarith
  have hbl : -2 ≤ b := by nlinarith
  have hbu : b ≤ 2 := by nlinarith
  interval_cases a <;> interval_cases b <;> (first | decide | (exfalso; omega))

/-- Ordered norms of three nonassociate entries. The three-unit option
forces their sum to be a multiple of three at most nine. -/
theorem threeTerms (a b c : ℤ)
    (ha : a = 1 ∨ a = 3 ∨ a = 4 ∨ 7 ≤ a)
    (hb : b = 1 ∨ b = 3 ∨ b = 4 ∨ 7 ≤ b)
    (hc : c = 1 ∨ c = 3 ∨ c = 4 ∨ 7 ≤ c)
    (hab : a < b ∨ (7 ≤ a ∧ a ≤ b))
    (hbc : b < c ∨ (7 ≤ b ∧ b ≤ c)) :
    8 ≤ a+b+c ∧ (a+b+c ≤ 9 → ¬ 3 ∣ a+b+c) := by
  omega

theorem coordinateBox (a b : ℤ) (h : norm (a,b) ≤ 36) :
    -7 ≤ a ∧ a ≤ 7 ∧ -7 ≤ b ∧ b ≤ 7 := by
  simp only [norm] at h
  have ha : a^2 ≤ 48 := by nlinarith [sq_nonneg (2*b-a)]
  have hb : b^2 ≤ 48 := by nlinarith [sq_nonneg (2*a-b)]
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem heightBound (H Q : ℤ) (hH : 0 < H) (hQ : 2 ≤ Q)
    (h : H*Q ≤ 36) : H ≤ 18 := by
  nlinarith

end Dimension27
