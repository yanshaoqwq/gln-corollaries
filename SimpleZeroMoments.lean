import Init

/-!
# Finite arguments for *Real moments of the derivative of the Riemann
zeta function at simple zeros on the critical line*

Numbering refers to SimpleZeroMoments.md. The variable k is a scalar,
including zero and negative values. Polynomial identities also work for
independent complex shifts. Inequalities use a linearly ordered ring.
No construction of the reals, complex analysis or limit law is imported.
All analytic estimates needed by the transfer are hypotheses.

In Lean, ^ is a natural power. Later, E.f is an abstract increasing
exponential, so that E.f (a * ell) represents L to the real power a.
A sum over a list counts occurrences. The zero lists used for packing are
required to have no repetitions.

The main finite-height implications are theoremOne and theoremTwo.
The declaration momentOrders keeps the parameters fixed across heights.
See Sampling and Energies for the hypotheses used in the final transfer,
and simpleEvent for the conditional calculation in the limiting law.
-/

namespace SimpleZeroMoments

open Std Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R] {X Y : Type}

/-! ## §1. Exponents and the quotient -/

theorem momentExponent (k : R) :
    1 + k^2 - 2*k = (1-k)^2 := by grind

theorem countExponent (k : R) :
    (1-k)^2 + 2*k*(1-k) = 1-k^2 := by grind

theorem quotientExponent (k : R) :
    (1-k)^2 = (k-1)^2 := by grind

theorem quotientLog (k logNum logDer : R) :
    2*k*logNum + (-2*k)*logDer = 2*k*(logNum-logDer) := by grind

theorem atZero : (1-(0:R))^2 = 1 ∧ 1-(0:R)^2 = 1 := by grind
theorem atOne : (1-(1:R))^2 = 0 := by grind

/-! ## §2. The diagonal and reflection in (11)–(16) -/

/-- Uniqueness of the free index on the reduced diagonal. -/
theorem reducedDiagonal {h₀ l₀ m n : Nat} (hl : 0 < l₀)
    (cop : Nat.Coprime h₀ l₀) :
    h₀*m = l₀*n ↔ ∃ a, m = l₀*a ∧ n = h₀*a ∧
      ∀ b, m = l₀*b → a = b := by
  constructor
  · intro e
    have hd : l₀ ∣ h₀*m := e ▸ Nat.dvd_mul_right _ _
    obtain ⟨a, ha⟩ := cop.symm.dvd_of_dvd_mul_left hd
    refine ⟨a, ha, Nat.mul_left_cancel hl ?_, ?_⟩
    · rw [← e, ha, Nat.mul_left_comm]
    · intro b hb
      exact Nat.mul_left_cancel hl (ha.symm.trans hb)
  · rintro ⟨a, rfl, rfl, _⟩
    exact Nat.mul_left_comm _ _ _

theorem twistedDiagonal {h l m n : Nat} (hh : 0 < h) (hl : 0 < l) :
    h*m = l*n ↔ ∃ a, m = (l / h.gcd l)*a ∧ n = (h / h.gcd l)*a ∧
      ∀ b, m = (l / h.gcd l)*b → a = b := by
  have hg := Nat.gcd_pos_of_pos_left l hh
  have h₁ := Nat.gcd_dvd_left h l
  have h₂ := Nat.gcd_dvd_right h l
  have pl := Nat.div_pos (Nat.le_of_dvd hl h₂) hg
  rw [← reducedDiagonal pl (Nat.coprime_div_gcd_div_gcd hg)]
  constructor
  · intro e
    apply Nat.mul_left_cancel hg
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_div_cancel' h₁,
      Nat.mul_div_cancel' h₂, e]
  · intro e
    have t := congrArg (fun x => h.gcd l * x) e
    simpa only [← Nat.mul_assoc, Nat.mul_div_cancel' h₁, Nat.mul_div_cancel' h₂] using t

/-- The twist weights turn the factor g / sqrt(hl) into 1 / [h,l],
expressed after clearing denominators. -/
theorem diagonalWeight (h l : Nat) : h.gcd l * h.lcm l = h*l :=
  Nat.gcd_mul_lcm h l

/-- Twice the two l₀,h₀ exponents at the opposite poles, and twice the
increments of the two gamma arguments. X is still exact at this stage. -/
theorem reflectedPoles (α β : R) :
    let Δ := α + β
    (-2*α + Δ, -2*β + Δ) = (β-α, α-β) ∧
    (2*β - Δ, 2*α - Δ) = (β-α, α-β) ∧
    (2*α - Δ, 2*β - Δ) = (α-β, β-α) ∧
    (-2*β + Δ, -2*α + Δ) = (α-β, β-α) ∧
    (-Δ)^2 = Δ^2 := by
  dsimp
  simp only [Prod.mk.injEq]
  grind

/-- With the same numerator, the two 1/u residues cancel. -/
theorem cancelPoles (common invΔ : R) :
    common * (-invΔ) + common * invΔ = 0 := by grind

/-- Constant coefficient of the two Laurent expansions at y = -z.
The terms in parentheses are the first derivatives of the prefactors
after the common (h₀/l₀)^α has been removed. -/
theorem diagonalConstant (γE meanLog logH logL : R) :
    (γE + (-logH)) + (γE - (logL - meanLog)) =
      2*γE + meanLog - (logH+logL) := by grind

/-! ## Finite sums

We use an explicit weighted sum, also for indices carrying no algebraic
structure. This keeps every change of order a finite operation.
-/

def total (f : X → R) : List X → R
  | [] => 0
  | x :: xs => f x + total f xs

theorem total_congr {f g : X → R} {xs : List X}
    (h : ∀ x ∈ xs, f x = g x) : total f xs = total g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [total, total, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem total_zero (xs : List X) : total (fun _ => (0:R)) xs = 0 := by
  induction xs <;> simp_all only [total] <;> grind

theorem total_add (xs : List X) (f g : X → R) :
    total (fun x => f x + g x) xs = total f xs + total g xs := by
  induction xs with
  | nil => simp only [total]; grind
  | cons x xs ih => simp only [total, ih]; grind

theorem total_mul (xs : List X) (c : R) (f : X → R) :
    total (fun x => c * f x) xs = c * total f xs := by
  induction xs with
  | nil => simp [total, Semiring.mul_zero]
  | cons x xs ih => simp only [total, ih]; grind

theorem total_swap (xs : List X) (ys : List Y) (f : X → Y → R) :
    total (fun x => total (f x) ys) xs =
    total (fun y => total (fun x => f x y) xs) ys := by
  induction xs with
  | nil => exact (total_zero ys).symm
  | cons x xs ih =>
    simp only [total, ih, total_add]

/-! ## §3. The two Euler series, the residual factor and the kernel -/

/-- R,S,U,V,A,B here stand for the six local powers p^(-shift),
in the order R,S,U,V,α,β of (22). -/
theorem primeSecond (k r s u v a b : R) :
    (-r-k*u)*b + (-s-k*v)*a + (-r-k*u)*(-s-k*v) =
      r*s - r*b - s*a + k^2*u*v + k*(r*v + s*u - u*b - v*a) := by grind

theorem primeFirst (k r u v a : R) :
    (a-r-k*u)*(-k*v) = k^2*u*v + k*r*v - k*a*v := by grind

theorem netZetaExponent (k : R) :
    1-1-1 + k^2 + k+k-k-k = k^2-1 := by grind

/-- Prefix sum over 0,...,n-1. -/
def partialSum (f : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => partialSum f n + f n

theorem partialSum_add (f g : Nat → R) (n : Nat) :
    partialSum (fun i => f i + g i) n = partialSum f n + partialSum g n := by
  induction n with
  | zero => simp only [partialSum]; grind
  | succ n ih => simp only [partialSum, ih]; grind

theorem partialSum_mul (f : Nat → R) (c : R) (n : Nat) :
    partialSum (fun i => f i*c) n = partialSum f n * c := by
  induction n with
  | zero => simp [partialSum, Semiring.zero_mul]
  | succ n ih => simp only [partialSum, ih]; grind

/-- Mobius convolution at one prime, including the boundary at degree zero. -/
def mobiusStep (a : Nat → R) : Nat → R
  | 0 => a 0
  | i+1 => a (i+1) - a i

theorem recoverCoeff (a : Nat → R) (n : Nat) :
    partialSum (mobiusStep a) (n+1) = a n := by
  induction n with
  | zero => simp only [partialSum, mobiusStep]; grind
  | succ n ih => rw [partialSum, ih, mobiusStep]; grind

def maxSum (b c w : Nat → R) (n : Nat) : R :=
  partialSum (fun i => partialSum (fun j => b i * c j * w (max i j)) n) n

private theorem partialSum_step (f : Nat → R) (n : Nat) :
    partialSum f (n+1) = partialSum f n + f n := rfl

private theorem edge (b c w : Nat → R) (n : Nat) :
    partialSum (fun i => b i * c (n+1) * w (max i (n+1))) (n+1) =
      partialSum b (n+1) * c (n+1) * w (n+1) := by
  generalize n+1 = N
  suffices ∀ m, m ≤ N → partialSum (fun i => b i * c N * w (max i N)) m =
      partialSum b m * c N * w N from this N (Nat.le_refl _)
  intro m
  induction m with
  | zero => intro; simp [partialSum, Semiring.zero_mul]
  | succ m ih =>
    intro h
    rw [partialSum, ih (by omega), Nat.max_eq_right (by omega), partialSum]
    grind

private theorem row (b c w : Nat → R) (n m : Nat) (h : m ≤ n+1) :
    partialSum (fun j => b n * c j * w (max n j)) m = b n * partialSum c m * w n := by
  induction m with
  | zero => simp [partialSum, Semiring.zero_mul, Semiring.mul_zero]
  | succ m ih =>
    rw [partialSum, ih (by omega), Nat.max_eq_left (by omega), partialSum]
    grind

/-- Removing the last row and column counts the corner just once. -/
theorem maxSum_step (b c w : Nat → R) (n : Nat) :
    maxSum b c w (n+1) = maxSum b c w n +
      (partialSum b (n+1)*partialSum c (n+1) - partialSum b n*partialSum c n)*w n := by
  unfold maxSum
  rw [partialSum, row b c w n (n+1) (by omega)]
  simp only [partialSum_step (fun j => _ * c j * w _) n]
  rw [partialSum_add]
  cases n with
  | zero => simp only [partialSum]; grind
  | succ n =>
    rw [edge b c w n, partialSum_step b (n+1), partialSum_step c (n+1)]
    grind

/-- Finite bilateral version of the identity after (23). The terminal
term is essential before passing to the infinite local sum. -/
theorem maxKernel (a d w : Nat → R) (n : Nat) :
    maxSum (mobiusStep a) (mobiusStep d) w (n+1) =
      partialSum (fun i => a i*d i*(w i - w (i+1))) n + a n*d n*w n := by
  induction n with
  | zero =>
    simp only [maxSum, partialSum, mobiusStep, Nat.max_self]; grind
  | succ n ih =>
    rw [maxSum_step, ih, recoverCoeff, recoverCoeff, recoverCoeff, recoverCoeff, partialSum]
    grind

theorem localResidual (a : Nat → R) (q : R) (n : Nat) :
    maxSum (mobiusStep a) (mobiusStep a) (fun i => q^i) (n+1) =
    partialSum (fun i => a i^2 * q^i) n * (1-q) + a n^2*q^n := by
  rw [maxKernel, ← partialSum_mul]
  have e : (fun i : Nat => a i * a i * (q^i-q^(i+1))) =
      (fun i => a i^2 * q^i * (1-q)) := by
    funext i
    rw [Semiring.pow_succ]
    grind
  rw [e]
  grind

/-- Pointwise integrand difference in §3.3. F,G denote f_w,f_v,
and F₁,G₁ their x derivatives. -/
theorem kernelDifference (z y F G F₁ G₁ : R) :
    (F₁-y*F)*(G₁-z*G) - (F₁+z*F)*(G₁+y*G) =
      -(z+y)*(F₁*G+F*G₁) := by grind

/-- After integration by parts, with xi * I = 1 - e^(-xi).
No division is performed at xi = 0. -/
theorem kernelAssembly {D₁ D₂ ξ e I : R}
    (boundary : D₁-D₂ = ξ) (integral : ξ*I = 1-e) :
    D₁ - e*D₂ = ξ*(1 + I*D₂) := by
  rw [show e = 1-ξ*I by grind]
  grind

theorem partialJ (u z w f df : R) :
    (df+(z-w)*f) + (-u*(df+(z-w)*f)+f) =
      (1-u)*(df+(z-w)*f)+f := by grind

theorem rampIntegrand (u P dP : R) :
    ((1-u)*(dP-P)+P)^2 =
      (1-u)^2*dP^2 + u*(1-u)*(2*dP*P) + u^2*P^2 := by grind

/-! ## Order and finite sums -/

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem total_le {xs : List X} {f g : X → R} (h : ∀ x ∈ xs, f x ≤ g x) :
    total f xs ≤ total g xs := by
  induction xs with
  | nil => exact le_refl _
  | cons x xs ih =>
    have hh := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    rw [total, total]
    grind

theorem total_nonneg {xs : List X} {f : X → R} (h : ∀ x ∈ xs, 0 ≤ f x) :
    0 ≤ total f xs := by
  simpa only [total_zero] using (total_le (f := fun _ => (0:R)) (g := f) h)

theorem term_le_total {xs : List X} {x : X} {f : X → R}
    (h : ∀ y ∈ xs, 0 ≤ f y) (hx : x ∈ xs) : f x ≤ total f xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    have hy := h y (by simp)
    have ht : ∀ z ∈ ys, 0 ≤ f z := fun z hz => h z (by simp [hz])
    rw [total]
    rcases List.mem_cons.mp hx with e | e
    · have := total_nonneg ht
      grind
    · have := ih ht e
      grind

theorem cancelLeft {a x y : R} (ha : 0 < a) (h : a*x ≤ a*y) : x ≤ y := by
  by_cases rev : y < x
  · have := OrderedRing.mul_lt_mul_of_pos_left rev ha
    grind
  grind

theorem mulBounds {x y u v : R} (hx : 0 ≤ x) (hu : 0 ≤ u)
    (h : x ≤ y) (g : u ≤ v) : x*u ≤ y*v :=
  le_trans (OrderedRing.mul_le_mul_of_nonneg_right h hu)
    (OrderedRing.mul_le_mul_of_nonneg_left g (le_trans hx h))

theorem squareMono {x y : R} (hx : 0 ≤ x) (h : x ≤ y) : x^2 ≤ y^2 := by
  have := mulBounds hx hx h h
  grind

/-- Algebraic interface for exp on real log coordinates. No existence or
analytic properties are inferred by Lean. -/
structure Exponential (R : Type) [CommRing R] [LE R] [LT R] where
  f : R → R
  atZero : f 0 = 1
  add : ∀ x y, f (x+y) = f x * f y
  pos : ∀ x, 0 < f x
  compare : ∀ x y, f x ≤ f y ↔ x ≤ y

section
omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem Exponential.mono (E : Exponential R) {x y : R} (h : x ≤ y) :
    E.f x ≤ E.f y := (E.compare _ _).mpr h

theorem Exponential.square (E : Exponential R) (x : R) :
    E.f (2*x) = E.f x ^ 2 := by
  rw [show 2*x = x+x by grind, E.add]
  grind

theorem Exponential.inv (E : Exponential R) (x : R) :
    E.f x * E.f (-x) = 1 := by
  rw [← E.add, show x + -x = 0 by grind, E.atZero]

end

/-! ### Additional finite details of §§2–3 -/

def onMultiples (w : Nat → R) (g n : Nat) : R := if g ∣ n then w n else 0

/-- Enlarge the pairs with gcd g to all pairs of multiples of g.
With w n = 1/n this is the finite grouping at the end of §2.4. -/
theorem gcdGrouping (xs : List Nat) (w : Nat → R)
    (closed : ∀ h ∈ xs, ∀ l ∈ xs, h.gcd l ∈ xs)
    (pos : ∀ n ∈ xs, 0 ≤ w n) :
    total (fun h => total (fun l => (h.gcd l:R)*w h*w l) xs) xs ≤
      total (fun g : Nat => (g:R)*(total (onMultiples w g) xs)^2) xs := by
  let term := fun (g h l : Nat) => (g:R)*onMultiples w g h*onMultiples w g l
  have nonneg : ∀ g n, n ∈ xs → 0 ≤ onMultiples w g n := by
    intro g n mem
    unfold onMultiples
    split
    · exact pos n mem
    · exact le_refl _
  have bound : ∀ h ∈ xs, ∀ l ∈ xs, (h.gcd l:R)*w h*w l ≤
      total (fun g => term g h l) xs := by
    intro h mh l ml
    have nn : ∀ g ∈ xs, 0 ≤ term g h l := fun g _ =>
      OrderedRing.mul_nonneg
        (OrderedRing.mul_nonneg OrderedRing.natCast_nonneg (nonneg g h mh)) (nonneg g l ml)
    have hit : term (h.gcd l) h l = (h.gcd l:R)*w h*w l := by
      simp [term,onMultiples,Nat.gcd_dvd_left,Nat.gcd_dvd_right]
    rw [← hit]
    exact term_le_total nn (closed h mh l ml)
  calc
    _ ≤ total (fun h => total (fun l => total (fun g => term g h l) xs) xs) xs :=
      total_le (fun h mh => total_le (bound h mh))
    _ = total (fun h => total (fun g => total (term g h) xs) xs) xs := by
      apply total_congr
      intro h _
      exact total_swap xs xs (fun l g => term g h l)
    _ = _ := by
      rw [total_swap xs xs (fun h g => total (term g h) xs)]
      apply total_congr
      intro g _
      have rowSum : (fun h => total (term g h) xs) =
          (fun h => ((g:R)*total (onMultiples w g) xs) * onMultiples w g h) := by
        funext h
        unfold term
        rw [total_mul]
        grind
      rw [rowSum,total_mul]
      grind

/-- A common harmonic upper bound H gives H³. The harmonic estimates
at the two scales remain inputs. -/
theorem gcdCubic (xs : List Nat) (w : Nat → R) (H : R)
    (closed : ∀ h ∈ xs, ∀ l ∈ xs, h.gcd l ∈ xs)
    (pos : ∀ n ∈ xs, 0 ≤ w n) (inv : ∀ n ∈ xs, w n*(n:R) = 1)
    (harmonic : total w xs ≤ H)
    (multiples : ∀ g ∈ xs, (g:R)*total (onMultiples w g) xs ≤ H) :
    total (fun h => total (fun l => (h.gcd l:R)*w h*w l) xs) xs ≤ H^3 := by
  refine le_trans (gcdGrouping xs w closed pos) ?_
  calc
    _ ≤ total (fun g => H^2*w g) xs := by
      apply total_le
      intro g mg
      let a := total (onMultiples w g) xs
      have pa : 0 ≤ a := by
        apply total_nonneg
        intro n mn
        unfold onMultiples
        split
        · exact pos n mn
        · exact le_refl _
      have sq := squareMono (OrderedRing.mul_nonneg OrderedRing.natCast_nonneg pa)
        (multiples g mg)
      have eq : (g:R)*a^2 = w g*((g:R)*a)^2 := by
        calc
          _ = (w g*(g:R))*((g:R)*a^2) := by rw [inv g mg, Semiring.one_mul]
          _ = _ := by grind
      change (g:R)*a^2 ≤ _
      rw [eq,show H^2*w g = w g*H^2 by grind]
      exact OrderedRing.mul_le_mul_of_nonneg_left sq (pos g mg)
    _ ≤ H^3 := by
      rw [total_mul]
      have := OrderedRing.mul_le_mul_of_nonneg_left harmonic
        (OrderedRing.sq_nonneg (a:=H))
      grind

/-- Characterizing recurrence for a j = d_r(p^j) at one prime. -/
def PrimeCoefficients (r : R) (a : Nat → R) : Prop :=
  a 0 = 1 ∧ ∀ j : Nat, ((j:R)+1)*a (j+1) = (r+(j:R))*a j

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem mobiusRecurrence {r : R} {a : Nat → R} (ha : PrimeCoefficients r a) :
    PrimeCoefficients (r-1) (mobiusStep a) := by
  refine ⟨ha.1, fun j => ?_⟩
  have top := ha.2 j
  cases j with
  | zero =>
    simp only [mobiusStep, Semiring.natCast_zero] at *
    grind
  | succ j =>
    have prev := ha.2 j
    simp only [mobiusStep, Semiring.natCast_succ] at *
    grind

theorem coefficientsUnique {r : R} {a b : Nat → R}
    (ha : PrimeCoefficients r a) (hb : PrimeCoefficients r b) : a = b := by
  funext n
  induction n with
  | zero => exact ha.1.trans hb.1.symm
  | succ n ih =>
    have := OrderedRing.natCast_nonneg (R:=R) (a:=n)
    have pos : 0 < (n:R)+1 := by grind
    have eq : ((n:R)+1)*a (n+1) = ((n:R)+1)*b (n+1) := by
      rw [ha.2 n,hb.2 n,ih]
    exact le_antisymm (cancelLeft pos (le_of_eq eq)) (cancelLeft pos (le_of_eq eq.symm))

/-- The same coefficient sequence survives in both residual factors.
The first equality is the finite first-moment cancellation after (25).
The second keeps the terminal correction in the local sum after (23). -/
theorem residualPair {k : R} {a b : Nat → R} (q : R) (n : Nat)
    (ha : PrimeCoefficients (-k) a) (hb : PrimeCoefficients (-k-1) b) :
    partialSum b (n+1) = a n ∧
    maxSum b b (fun i => q^i) (n+1) =
      partialSum (fun i => a i^2*q^i) n * (1-q) + a n^2*q^n := by
  rw [coefficientsUnique hb (mobiusRecurrence ha)]
  exact ⟨recoverCoeff a n,localResidual a q n⟩

/-! ## Ordered differences and admissible integrals -/

def Within (x y r : R) : Prop := -r ≤ x-y ∧ x-y ≤ r

open Classical in
noncomputable def magnitude (x : R) : R := if 0 ≤ x then x else -x

theorem magnitude_nonneg (x : R) : 0 ≤ magnitude x := by
  unfold magnitude
  split <;> grind

theorem Within.enlarge {x y r s : R} (h : Within x y r) (rs : r ≤ s) :
    Within x y s := by unfold Within at *; grind

theorem Within.scale {x y r : R} (h : Within x y r) (a : R) :
    Within (a*x) (a*y) (magnitude a*r) := by
  unfold Within at *
  unfold magnitude
  split
  next ha =>
    have := OrderedRing.mul_le_mul_of_nonneg_left h.1 ha
    have := OrderedRing.mul_le_mul_of_nonneg_left h.2 ha
    grind
  next ha =>
    have n : 0 ≤ -a := by grind
    have := OrderedRing.mul_le_mul_of_nonneg_left h.1 n
    have := OrderedRing.mul_le_mul_of_nonneg_left h.2 n
    grind

theorem Within.exp (E : Exponential R) {x y r : R} (h : Within x y r) :
    E.f y ≤ E.f r * E.f x ∧ E.f x ≤ E.f r * E.f y := by
  rw [← E.add, ← E.add]
  unfold Within at h
  exact ⟨E.mono (by grind), E.mono (by grind)⟩

theorem magnitude_twice (x : R) :
    magnitude (2*x) = 2*magnitude x ∧ magnitude (-2*x) = 2*magnitude x := by
  unfold magnitude
  split <;> split <;> split <;> grind

theorem magnitude_zero : magnitude (0:R) = 0 := by
  unfold magnitude
  split <;> grind

/-! ### Finite operations on integrals

An integral comes with rules for admissible integrands. Applications
include W(t/T) dt, ordinary dt restricted to [T-1,2T+1], and an
expectation in §4. Each use requires admissibility for the functions
being integrated.
-/

structure Integral (X R : Type) [CommRing R] [LE R] where
  eval : (X → R) → R
  ok : (X → R) → Prop
  zero : ok (fun _ => 0) ∧ eval (fun _ => 0) = 0
  add : ∀ {f g}, ok f → ok g → ok (fun x => f x + g x) ∧
    eval (fun x => f x + g x) = eval f + eval g
  mul : ∀ (a : R) {f}, ok f → ok (fun x => a * f x) ∧
    eval (fun x => a * f x) = a * eval f
  mono : ∀ {f g}, ok f → ok g → (∀ x, f x ≤ g x) → eval f ≤ eval g

open Classical in
noncomputable def restrictTo (A : X → Prop) (f : X → R) (x : X) : R :=
  if A x then f x else 0

noncomputable def indicator (A : X → Prop) : X → R := restrictTo A (fun _ => 1)

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem Integral.sum (I : Integral X R) (ys : List Y) (f : Y → X → R)
    (ok : ∀ y ∈ ys, I.ok (f y)) :
    I.ok (fun x => total (fun y => f y x) ys) ∧
    I.eval (fun x => total (fun y => f y x) ys) =
      total (fun y => I.eval (f y)) ys := by
  induction ys with
  | nil => exact I.zero
  | cons y ys ih =>
    obtain ⟨v,eq⟩ := ih (fun z hz => ok z (by simp [hz]))
    obtain ⟨ad,ev⟩ := I.add (ok y (by simp)) v
    exact ⟨ad,ev.trans (congrArg (fun a => I.eval (f y)+a) eq)⟩

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- Squared loss from a failed test, integrated before normalization.
For (53), use f=|C_k|², g=N², a=D₃² and b=1. This also applies
to (46) and to one bad block at a time in (47). -/
theorem integratedLoss (I : Integral X R) (bad : X → Prop) (f g : X → R)
    (a b : R) (vf : I.ok (restrictTo bad f)) (vg : I.ok g)
    (pos : ∀ x, 0 ≤ b*g x) (loss : ∀ x, bad x → a*f x ≤ b*g x) :
    a * I.eval (restrictTo bad f) ≤ b * I.eval g := by
  obtain ⟨u,e⟩ := I.mul a vf
  obtain ⟨v,d⟩ := I.mul b vg
  rw [← e, ← d]
  apply I.mono u v
  intro x
  unfold restrictTo
  split
  · exact loss _ (by assumption)
  · rw [Semiring.mul_zero]
    exact pos x

variable (E : Exponential R)

/-! ## §4. The one-sided test

The analytic phase identity, the exchange with expectation, convexity and the
subsequence argument are analytic inputs. We check the sign bookkeeping,
the numerical margins and the implication between the slope bounds.
-/

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- A common increment of the first expected logarithm follows by
holding the second coordinate fixed in the stationary sum. -/
theorem separateIncrement {A D : X → R} {shift : X → X} {C : R}
    (stationary : ∀ z w, A (shift z) + D (shift w) - C = A z + D w - C)
    (w z : X) : A (shift z) - A z = D w - D (shift w) := by
  have := stationary z w
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem iterateDrift (A : X → R) (s : X → X) (q : R)
    (h : ∀ z, A (s z) - A z = q) (z : X) (n : Nat) :
    A (Nat.repeat s n z) - A z = (n:R)*q := by
  induction n with
  | zero => simp only [Nat.repeat, Semiring.natCast_zero]; grind
  | succ n ih =>
    rw [Nat.repeat, Semiring.natCast_succ]
    have := h (Nat.repeat s n z)
    grind

/-- The logarithmic growth estimate supplies the displayed sublinear
bound for some positive n at every positive tolerance. -/
theorem zeroDrift {q : R}
    (small : ∀ ε : R, 0 < ε → ∃ n : Nat, 0 < n ∧
      -((n:R)*ε) < (n:R)*q ∧ (n:R)*q < (n:R)*ε) : q = 0 := by
  by_cases h : q = 0
  · exact h
  -- Use a strict comparison at tolerance |q|.
  by_cases hp : 0 < q
  · obtain ⟨n, hn, _, hu⟩ := small q hp
    grind
  · obtain ⟨n, hn, hl, _⟩ := small (-q) (by grind)
    grind

/-- In units of pi the piece endpoint jump contributes +1, and the
left detour at an order-m zero contributes -(m-1). -/
def phase (R : Type) [CommRing R] (m : Nat) : R := 2 - (m:R)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem leftVariation (m : Nat) :
    (1:R) - ((m:R)-1) = phase R m := by unfold phase; grind

theorem phaseSigns :
    phase R 1 = 1 ∧ phase R 2 = 0 ∧ phase R 3 = -1 := by
  unfold phase
  simp only [Semiring.natCast_eq_ofNat]
  grind

theorem phaseBound (orders : List Nat) (positive : ∀ m ∈ orders, 0 < m) :
    total (phase R) orders ≤ total (fun m => if m = 1 then (1:R) else 0) orders := by
  apply total_le
  intro m hm
  have h := positive m hm
  by_cases e : m = 1
  · subst m
    simp [(phaseSigns (R:=R)).1]
  · have ht := OrderedRing.natCast_le_natCast_of_le (R:=R) 2 m (by omega)
    simp only [phase, Semiring.natCast_eq_ofNat] at *
    grind

theorem noSimpleVariation {π endpoint : R} (orders : List Nat)
    (positive : ∀ m ∈ orders, 0 < m) (none : 1 ∉ orders)
    (p : 0 ≤ π) (endpoints : endpoint ≤ π) :
    endpoint + π * total (phase R) orders ≤ π := by
  have e : total (fun m => if m = 1 then (1:R) else 0) orders = 0 := by
    refine Eq.trans ?_ (total_zero (R:=R) orders)
    apply total_congr
    intro m hm
    simp [show m ≠ 1 by grind]
  have h := phaseBound (R:=R) orders positive
  rw [e] at h
  have := OrderedRing.mul_le_mul_of_nonneg_left h p
  grind

/-- In units of 1/720, the tail starting at degree six has first term
1 and successive ratios at most 1/7. This bounds every finite tail. -/
theorem taylorTail (a : Nat → R) (n : Nat) (first : a 0 = 1)
    (ratio : ∀ i, 7 * a (i+1) ≤ a i) (pos : ∀ i, 0 ≤ a i) :
    6 * partialSum a n ≤ 7 := by
  have h : 6 * partialSum a n + 7*a n ≤ 7 := by
    induction n with
    | zero => rw [partialSum, first]; grind
    | succ n ih =>
      rw [partialSum]
      have := ratio n
      grind
  have := pos n
  grind

/-- 5! times the Taylor polynomial at 1, through degree five. -/
theorem taylorFive :
    (120 + 120 + 60 + 20 + 5 + 1 : Nat) = 326 := by decide

/-- The input is the series comparison after passing to the limit,
with 120*e = 326 + tail/6 and 6*tail ≤ 7. -/
theorem eBounds {e tail : R} (series : 720*e = 6*326 + tail)
    (lo : 0 ≤ tail) (hi : 6*tail ≤ 7) :
    5 < 2*e ∧ 25*e < 68 ∧ 5*e^2 < 37 := by
  have u : 25*e ≤ 68 := by grind
  have h := squareMono (by grind : 0 ≤ 25*e) u
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- At theta = 2/5 the integrals in (34) give
1 + 5(e²-5)/8 - 1/2 + (e²-1)/30. Clear denominators by 120. -/
theorem rampValue (e : R) :
    120 + 75*(e^2-5) - 60 + 4*(e^2-1) = 79*e^2-319 := by grind

theorem rampGap {e ramp smooth : R} (he : 5*e^2 < 37)
    (value : 120*ramp = 79*e^2-319) (approx : 25*(smooth-ramp) ≤ 2) :
    150*ramp < 332 ∧ 50*ramp < 111 ∧ 10*smooth < 23 := by grind

theorem supportMargin {δ θ : R} (h : 20*δ < 1) (hθ : 5*θ = 2) :
    20*(θ+δ) < 9 := by grind

/-- m₁ denotes m_H₀(-1), m₀ denotes m_H₀(0). The secant inequality
uses the LEFT derivatives a' and d'. The smooth estimate can be an
upper bound after Fatou. No equality of limiting second moments is used. -/
theorem positiveSlope (E : Exponential R) {a' d' m₁ m₀ smooth : R}
    (expLo : 5 < 2*E.f 1) (gap : 10*smooth < 23)
    (jensen : E.f (2*m₁) ≤ smooth)
    (convex : m₀-m₁ ≤ a'+d') (d : d' ≤ 0) (base : 0 ≤ m₀) :
    0 < 1 + 2*a' := by
  by_cases h : 1 ≤ 2*m₁
  · have := E.mono h
    grind
  grind

omit [OrderedRing R] in
/-- If there were no simple axis zero, the expected endpoint bound
from (31) would hold at every positive integer V. The first argument
is the Archimedean input used to choose a single such V. -/
theorem forceSimple {a' π : R} {hasSimple : Prop}
    (large : ∀ x : R, 0 < x → ∃ V : Nat, 0 < V ∧ 2*π < (V:R)*x)
    (slope : 0 < 1+2*a')
    (variation : ¬hasSimple → ∀ V : Nat, 0 < V → (V:R)*(1+2*a') ≤ 2*π) :
    hasSimple := by
  obtain ⟨V, hV, h⟩ := large _ slope
  exact Classical.byContradiction fun no => (Std.not_le.mpr h) (variation no V hV)

/-- Uniqueness on a reflection-invariant disk forces the zero onto
the axis. Coordinates are (real part, imaginary part). -/
theorem reflectedSingleton (inside : R → R → Prop) (x y : R)
    (hit : inside x y) (symm : ∀ u v, inside u v → inside (-u) v)
    (unique : ∀ u v, inside u v → u = x ∧ v = y) : x = 0 := by
  have := (unique _ _ (symm _ _ hit)).1
  grind

/-! ### The rational factors in (34) -/

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- I_j denotes the integral of exp(2u) u^j from zero to one.
Use the three integration-by-parts equations as inputs. The ramp
integrals of P'², 2P'P and P² are d, -1 and b, respectively. -/
theorem rampEvaluation {e I₀ I₁ I₂ d b ramp : R}
    (base : 2*I₀ = e^2-1) (linear : 2*I₁ = e^2-I₀)
    (quadratic : 2*I₂ = e^2-2*I₁)
    (slope : 2*d = 5) (area : 15*b = 2)
    (value : ramp = 1+d*(I₀-2*I₁+I₂) - (I₁-I₂) + b*I₂) :
    4*(I₀-2*I₁+I₂) = e^2-5 ∧ 2*(I₁-I₂) = 1 ∧ 4*I₂ = e^2-1 ∧
    120*ramp = 120 + 75*(e^2-5) - 60 + 4*(e^2-1) := by
  have s : 4*(I₀-2*I₁+I₂) = e^2-5 := by grind
  have t : 2*(I₁-I₂) = 1 := by grind
  have u : 4*I₂ = e^2-1 := by grind
  have der := congrArg (fun a => a*(I₀-2*I₁+I₂)) slope
  have sq := congrArg (fun a => a*I₂) area
  exact ⟨s,t,u,by grind⟩

/-! ### From the one-sided identity to the numerical contradiction

The sample set X here can be the full-measure set where the pathwise
claims hold under the assumption of no simple zero almost surely.
I is expectation on that set. The formula for the mean already
requires the domination and exchange of §4.5.
-/

def variation (π : R) (endpoint : X → R) (orders : X → List Nat) (x : X) : R :=
  endpoint x + π * total (phase R) (orders x)

structure VariationData (X R : Type) [CommRing R] [LE R] (π a' : R) (V : Nat) where
  I : Integral X R
  endpoint : X → R
  orders : X → List Nat
  endpoints : ∀ x, endpoint x ≤ π
  positive : ∀ x, ∀ m ∈ orders x, 0 < m
  absent : ∀ x, 1 ∉ orders x
  unit : I.ok (fun _ => 1) ∧ I.eval (fun _ => 1) = 1
  ok : I.ok (variation π endpoint orders)
  mean : 2*I.eval (variation π endpoint orders) = (V:R)*(1+2*a')

theorem expectedVariation {π a' : R} {V : Nat} (p : 0 ≤ π)
    (d : VariationData X R π a' V) :
    (V:R)*(1+2*a') ≤ 2*π := by
  obtain ⟨ok,eq⟩ := d.I.mul π d.unit.1
  have cmp := d.I.mono d.ok ok (fun x => by
    rw [Semiring.mul_one]
    exact noSimpleVariation (d.orders x) (d.positive x) (d.absent x) p (d.endpoints x))
  rw [eq,d.unit.2] at cmp
  rw [← d.mean]
  grind

/-- Combine (28)–(34) at the level of inequalities. The smooth
second-moment upper bound and the left secant inequality are inputs.
The variable positiveEvent stands for positive probability of a
simple axis zero in the limiting field. -/
theorem simpleEvent (X : Type) {a' d' m₁ m₀ smooth ramp π tail : R}
    {positiveEvent : Prop}
    (series : 720*E.f 1 = 6*326 + tail) (lo : 0 ≤ tail) (hi : 6*tail ≤ 7)
    (integrals : 120*ramp = 120 + 75*((E.f 1)^2-5) - 60 + 4*((E.f 1)^2-1))
    (smoothing : 25*(smooth-ramp) ≤ 2) (jensen : E.f (2*m₁) ≤ smooth)
    (convex : m₀-m₁ ≤ a'+d') (d : d' ≤ 0) (base : 0 ≤ m₀)
    (p : 0 ≤ π)
    (large : ∀ x : R, 0 < x → ∃ V : Nat, 0 < V ∧ 2*π < (V:R)*x)
    (underNull : ¬positiveEvent → ∀ V : Nat, 0 < V →
      Nonempty (VariationData X R π a' V)) : positiveEvent := by
  have exp := eBounds series lo hi
  have value := integrals.trans (rampValue (E.f 1))
  have gap := (rampGap exp.2.2 value smoothing).2.2
  have slope := positiveSlope E exp.1 gap jensen convex d base
  apply forceSimple large slope
  intro no V hV
  obtain ⟨data⟩ := underNull no V hV
  exact expectedVariation p data

/-- Stationarity and sublinear growth eliminate the common drift.
The growth condition is needed only on the orbit of one base point. -/
theorem separateStationary {A D : X → R} {shift : X → X} {c : R}
    (stationary : ∀ z w, A (shift z) + D (shift w) - c = A z + D w - c)
    (o : X) (growth : ∀ ε : R, 0 < ε → ∃ n : Nat, 0 < n ∧
      -((n:R)*ε) < A (Nat.repeat shift n o)-A o ∧
      A (Nat.repeat shift n o)-A o < (n:R)*ε) :
    (∀ z, A (shift z) = A z) ∧ ∀ w, D (shift w) = D w := by
  let q := D o-D (shift o)
  have inc : ∀ z, A (shift z)-A z = q := separateIncrement stationary o
  have van : q = 0 := by
    apply zeroDrift
    intro ε he
    obtain ⟨n,hn,l,u⟩ := growth ε he
    rw [iterateDrift A shift q inc o n] at l u
    exact ⟨n,hn,l,u⟩
  constructor
  · intro z
    have := inc z
    grind
  · intro w
    have := inc o
    have := separateIncrement stationary w o
    grind

/-! ## §§5–6. Blocks, errors, and the two comparison exponents -/

section
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Finite dyadic sum with its exact unused length budget. -/
theorem blockLength {half : R} (two : 2*half = 1) (m : R) (n : Nat) :
    partialSum (fun j => (m+(j:R))*half^j) n +
        (2*(m+(n:R))+2)*half^n = 2*m + 2 := by
  induction n with
  | zero => rw [partialSum, Semiring.natCast_zero, Semiring.pow_zero]; grind
  | succ n ih =>
    rw [partialSum, Semiring.natCast_succ, Semiring.pow_succ]
    have step : (m+(n:R))*half^n + (2*(m+((n:R)+1))+2)*(half^n*half) =
        (2*(m+(n:R))+2)*half^n := by
      calc
        _ = (m+(n:R) + (m+(n:R)+2)*(2*half))*half^n := by grind
        _ = _ := by rw [two]; grind
    grind

/-- The finite geometric sum used to add the q^(-m-j) errors. -/
theorem geometricErrors (x r : R) (n : Nat) :
    (1-r) * partialSum (fun j => x*r^j) n = x*(1-r^n) := by
  induction n with
  | zero => rw [partialSum, Semiring.pow_zero]; grind
  | succ n ih =>
    rw [partialSum, Semiring.pow_succ]
    grind

/-- First degree in (41). The outside pole contributes one further
power. Both the negative terms must be kept before taking a bound. -/
theorem primeComparison (r damp a b : R) :
    (-r*damp)*b + (-r*damp)*a + (-r*damp)*(-r*damp) =
      r^2*damp^2 - r*damp*(a+b) := by grind

theorem zetaComparisonExponent (k : R) :
    1 + ((k+1)^2 - 2*(k+1)) = k^2 := by grind

theorem mollifierComparisonExponent (k : R) :
    ((k-1)+1)^2 = k^2 := by grind

theorem tiltLinear (k xSq : R) :
    -(1 * (-k)) * xSq = k*xSq := by grind

/-- At r = 0, the coefficient recurrence multiplied by j+1.
Here the scalar factor is assumed cancellable for all positive j+1. -/
theorem zeroCoefficients (a : Nat → R) (recurrence :
    ∀ j : Nat, ((j:R)+1)*a (j+1) = (j:R)*a j)
    (cancel : ∀ (j : Nat) (x : R), ((j:R)+1)*x = 0 → x = 0) :
    ∀ n, a (n+1) = 0 := by
  intro n
  induction n with
  | zero =>
    apply cancel 0
    rw [recurrence, Semiring.natCast_zero, Semiring.zero_mul]
  | succ n ih =>
    apply cancel (n+1)
    rw [recurrence, ih, Semiring.mul_zero]

def product (f : X → R) : List X → R
  | [] => 1
  | x :: xs => f x * product f xs

theorem product_zero_of_factor {xs : List X} {f : X → R}
    (h : ∃ x ∈ xs, f x = 0) : product f xs = 0 := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    obtain ⟨x,hx,z⟩ := h
    rcases List.mem_cons.mp hx with rfl | mem
    · rw [product,z,Semiring.zero_mul]
    · rw [product,ih ⟨x,mem,z⟩,Semiring.mul_zero]

theorem product_one (xs : List X) :
    product (fun _ => (1:R)) xs = 1 := by
  induction xs <;> simp_all [product, Semiring.one_mul]

end

/-- All positive prime degrees disappear at exponent zero. -/
theorem zeroDegree {a : Nat → R} (ha : PrimeCoefficients 0 a) (n : Nat) :
    a (n+1) = 0 := by
  apply zeroCoefficients a _ _ n
  · intro j
    rw [ha.2]; grind
  · intro j y hy
    have := OrderedRing.natCast_nonneg (R:=R) (a:=j)
    have p : 0 < (j:R)+1 := by grind
    exact le_antisymm (cancelLeft p (by grind)) (cancelLeft p (by grind))

/-- The constant coefficient is separated off. Each remaining monomial
has a prime with positive degree. Arbitrary truncations and scalar
weights are allowed, as in A and C₀. The expansions are supplied. -/
theorem zeroExpansion (terms : List X) (primes : X → List Y)
    (degree : X → Y → Nat) (a : Y → Nat → R) (weight : X → R)
    (coeff : ∀ p, PrimeCoefficients 0 (a p))
    (nonconstant : ∀ x ∈ terms, ∃ p ∈ primes x, 0 < degree x p) :
    1 + total (fun x => weight x *
      product (fun p => a p (degree x p)) (primes x)) terms = 1 := by
  have vanish : total (fun x => weight x *
      product (fun p => a p (degree x p)) (primes x)) terms = 0 := by
    refine Eq.trans ?_ (total_zero (R:=R) terms)
    apply total_congr
    intro x hx
    obtain ⟨p,hp,d⟩ := nonconstant x hx
    have z : a p (degree x p) = 0 := by
      cases e : degree x p with
      | zero => omega
      | succ n => exact zeroDegree (coeff p) n
    have hit : ∃ q ∈ primes x, a q (degree x q) = 0 := ⟨p,hp,z⟩
    rw [product_zero_of_factor (f:=fun q => a q (degree x q)) hit,Semiring.mul_zero]
  rw [vanish]
  grind

/-- At exponent zero, any cut through the constant coefficient gives 1. -/
theorem zeroTaylor {a : Nat → R} (ha : PrimeCoefficients 0 a) (x : R) (n : Nat) :
    partialSum (fun j => a j*x^j) (n+1) = 1 := by
  have vanish := zeroDegree ha
  induction n with
  | zero => rw [partialSum,partialSum,ha.1,Semiring.pow_zero]; grind
  | succ n ih => rw [partialSum,ih,vanish]; grind

theorem powNonneg {x : R} (h : 0 ≤ x) (n : Nat) : 0 ≤ x^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; grind
  | succ n ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih h

theorem blockLengthBound {half m : R} (two : 2*half = 1) (hm : 0 ≤ m) (n : Nat) :
    partialSum (fun j => (m+(j:R))*half^j) n ≤ 2*m + 2 := by
  have := OrderedRing.natCast_nonneg (R:=R) (a:=n)
  have a : 0 ≤ 2*(m+(n:R))+2 := by grind
  have := OrderedRing.mul_nonneg a (powNonneg (show 0 ≤ half by grind) n)
  have := blockLength two m n
  grind

theorem markRadius {q : R} (hq : 5*q = 6) : 1 < q ∧ 5*q^2 < 8 := by
  have h : 25*q^2 = 36 := by
    calc
      _ = (5*q)^2 := by grind
      _ = _ := by rw [hq]; grind
  grind

/-- Omitted monomials can violate either side of a block cutoff.
The degree counts marked occurrences, with repetitions. -/
theorem markedTail (terms : List X) (mass : X → R) (degree : X → Nat)
    (drop : X → Bool) {q : R} (m : Nat) (hq : 1 ≤ q)
    (nonneg : ∀ x ∈ terms, 0 ≤ mass x)
    (cut : ∀ x ∈ terms, drop x = true → m < degree x) :
    q^m * total (fun x => if drop x then mass x else 0) terms ≤
      total (fun x => q^(degree x) * mass x) terms := by
  rw [← total_mul]
  apply total_le
  intro x hx
  have p := nonneg x hx
  have hq₀ : 0 ≤ q := by grind
  split
  next e =>
    have ht : ∀ j : Nat, m ≤ j → q^m ≤ q^j := by
      intro j h
      induction h with
      | refl => exact le_refl _
      | @step j h ih =>
        have := OrderedRing.mul_le_mul_of_nonneg_left hq (powNonneg hq₀ j)
        rw [Semiring.pow_succ]
        grind
    exact OrderedRing.mul_le_mul_of_nonneg_right (ht _ (Nat.le_of_lt (cut x hx e))) p
  next =>
    rw [Semiring.mul_zero]
    exact OrderedRing.mul_nonneg (powNonneg hq₀ _) p

theorem product_nonneg {xs : List X} {f : X → R}
    (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ product f xs := by
  induction xs with
  | nil => rw [product]; grind
  | cons x xs ih =>
    rw [product]
    exact OrderedRing.mul_nonneg (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

/-- From summable relative errors to a two-sided comparison in (39).
No assumptions on the number of blocks or independence within one. -/
theorem productComparison (xs : List X) (r e : X → R)
    (pos : ∀ i ∈ xs, 0 ≤ e i)
    (acc : ∀ i ∈ xs, 1-e i ≤ r i ∧ r i ≤ 1+e i)
    (small : 2 * total e xs ≤ 1) :
    1-total e xs ≤ product r xs ∧ (1-total e xs)*product r xs ≤ 1 := by
  induction xs with
  | nil => simp only [total, product]; grind
  | cons x xs ih =>
    have ex := pos x (by simp)
    have hx := acc x (by simp)
    have tail : ∀ i ∈ xs, 0 ≤ e i := fun i hi => pos i (by simp [hi])
    have et := total_nonneg tail
    rw [total] at small
    obtain ⟨hl, hu⟩ := ih tail (fun i hi => acc i (by simp [hi])) (by grind)
    have pt : 0 ≤ product r xs := by grind
    have prod := OrderedRing.mul_nonneg ex et
    have l := mulBounds (by grind : 0 ≤ 1-e x) (by grind : 0 ≤ 1-total e xs) hx.1 hl
    have h := OrderedRing.mul_le_mul_of_nonneg_left hx.2
      (show 0 ≤ 1-(e x + total e xs) by grind)
    have s := OrderedRing.sq_nonneg (a:=e x)
    have u : (1-(e x + total e xs))*r x ≤ 1-total e xs := by grind
    have := OrderedRing.mul_le_mul_of_nonneg_right u pt
    rw [total, product]
    grind

theorem productFactorTwo (xs : List X) (r e : X → R)
    (pos : ∀ i ∈ xs, 0 ≤ e i)
    (acc : ∀ i ∈ xs, 1-e i ≤ r i ∧ r i ≤ 1+e i)
    (small : 2 * total e xs ≤ 1) :
    1 ≤ 2*product r xs ∧ product r xs ≤ 2 := by
  obtain ⟨l,u⟩ := productComparison xs r e pos acc small
  have := OrderedRing.mul_le_mul_of_nonneg_right small
    (show 0 ≤ product r xs by grind)
  grind

/-- The positive reference factors in (42) also apply when an
uncut block sum vanishes. -/
theorem cutProduct (xs : List X) (cut major r : X → R)
    (h : ∀ i ∈ xs, 0 ≤ cut i ∧ cut i ≤ major i * r i) :
    product cut xs ≤ product major xs * product r xs := by
  induction xs with
  | nil => rw [product, product, product]; grind
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ i ∈ xs, 0 ≤ cut i ∧ cut i ≤ major i*r i :=
      fun i hi => h i (by simp [hi])
    have t := product_nonneg (f:=cut) (xs:=xs) (fun i hi => (ht i hi).1)
    have := mulBounds hx.1 t hx.2 (ih ht)
    simp only [product]
    grind

/-! ### Finite square-mean inequalities -/

theorem twiceProduct (x y : R) : 2*x*y ≤ x^2 + y^2 := by
  have := OrderedRing.sq_nonneg (a:=x-y)
  grind

theorem squareSum (x y : R) : (x+y)^2 ≤ 2*(x^2+y^2) := by
  have := twiceProduct x y
  grind

/-- Cauchy–Schwarz on real vectors, for example on coefficient moduli.
The induction uses nonnegativity of a sum of two-by-two minors squared. -/
theorem finiteCS (xs : List X) (a b : X → R) :
    (total (fun i => a i*b i) xs)^2 ≤
      total (fun i => a i^2) xs * total (fun i => b i^2) xs := by
  induction xs with
  | nil => simp only [total]; grind
  | cons x xs ih =>
    have h : total (fun i => (2*a x*b x)*(a i*b i)) xs ≤
        total (fun i => a x^2*b i^2 + b x^2*a i^2) xs := by
      apply total_le
      intro i _
      have := OrderedRing.sq_nonneg (a:=a x*b i-b x*a i)
      grind
    rw [total_mul, total_add, total_mul, total_mul] at h
    simp only [total]
    grind

/-- Difference of the masses of normalized vectors on any event.
The arguments are already weighted moduli (including square roots of
atom weights). In (38) the analytic norm comparison supplies delta. -/
theorem eventDistance (xs : List X) (a b : X → R) (event : X → Bool) {δ : R}
    (normA : total (fun i => a i^2) xs = 1)
    (normB : total (fun i => b i^2) xs = 1)
    (dist : total (fun i => (a i-b i)^2) xs ≤ δ^2) :
    (total (fun i => if event i then a i^2-b i^2 else 0) xs)^2 ≤ 4*δ^2 := by
  let v := fun i => if event i then a i+b i else 0
  have e : (fun i => if event i then a i^2-b i^2 else 0) =
      (fun i => (a i-b i)*v i) := by
    funext i
    unfold v
    split <;> grind
  have u : total (fun i => v i^2) xs ≤
      total (fun i => 2*(a i^2+b i^2)) xs := by
    apply total_le
    intro i _
    unfold v
    split
    · exact squareSum _ _
    · have := OrderedRing.sq_nonneg (a:=a i)
      have := OrderedRing.sq_nonneg (a:=b i)
      grind
  rw [total_mul, total_add, normA, normB] at u
  rw [e]
  have l : 0 ≤ total (fun i => (a i-b i)^2) xs :=
    total_nonneg (fun i _ => OrderedRing.sq_nonneg)
  have r : 0 ≤ total (fun i => v i^2) xs :=
    total_nonneg (fun i _ => OrderedRing.sq_nonneg)
  have t := mulBounds l r dist u
  exact le_trans (finiteCS xs (fun i => a i-b i) v) (by grind)

/-- Failure of (45) forces the loss in (46) before averaging. -/
theorem stabilityFailure {a b diff : R} (ha : 0 ≤ a) (left : a-b ≤ diff)
    (right : b-a ≤ diff) (failure : ¬(a ≤ 2*b ∧ b ≤ 2*a)) :
    a^2 ≤ 4*diff^2 := by
  have h := squareMono ha (show a ≤ 2*diff by grind)
  grind

theorem blockFailure {a shifted test cutoff sup : R}
    (ha : 0 ≤ a) (hc : 0 ≤ cutoff) (stable : a ≤ 2*shifted)
    (fails : cutoff < test) (prod : shifted*test ≤ sup) :
    cutoff^2*a^2 ≤ 4*sup^2 := by
  have h := mulBounds ha hc stable (le_of_lt fails)
  have s := squareMono (OrderedRing.mul_nonneg ha hc) (show a*cutoff ≤ 2*sup by grind)
  grind

/-- Upper bound 2/m for every finite partial sum in (47). u j stands
for the reciprocal of m+j, so u j - u (j+1) = u j * u (j+1). -/
theorem blockLoss (u : Nat → R) (n : Nat) (pos : ∀ j, 0 ≤ u j)
    (step : ∀ j, u j-u (j+1) = u j*u (j+1))
    (ratio : ∀ j, u j ≤ 2*u (j+1)) :
    partialSum (fun j => (u j)^2) n ≤ 2*u 0 := by
  have h : partialSum (fun j => (u j)^2) n ≤ 2*(u 0-u n) := by
    induction n with
    | zero => rw [partialSum]; grind
    | succ n ih =>
      rw [partialSum]
      have := step n
      have := OrderedRing.mul_le_mul_of_nonneg_left (ratio n) (pos n)
      grind
  have := pos n
  grind

/-! ### The exponents of lengths, (35)–(52)

Write μ for 9/20, x for 1/10 and τ for b(2m+2). Products must
be formed before using the length restrictions. The two factors at
frequency n² each contribute 2x. The long remainder of zeta in (52)
is treated separately in the paper.
-/

theorem lengthBudget {b m μ x : R} (hb : 0 < b) (hm : 0 ≤ m)
    (hmoll : 20*μ = 9) (hx : 10*x = 1)
    (cut : 100*(b*(2*m+4)) < 1) :
    let τ := b*(2*m+2)
    0 < τ ∧ 100*b < 1 ∧ 100*(μ+b) < 46 ∧ 100*(μ+τ) < 46 ∧
    100*(τ+b) < 1 ∧ 100*(τ+2*b) < 1 ∧ 2*(τ+2*x) < 1 ∧ 2*(4*x) < 1 ∧
    τ < x := by
  have := OrderedRing.mul_nonneg (le_of_lt hb) hm
  dsimp
  grind

theorem twistMargin {lam κ : R} (short : 2*lam < 1)
    (halfGap : 2*κ = 1-2*lam) :
    0 < κ ∧ κ < 1-2*lam ∧ 0 < 1-2*lam-κ ∧ -1+2*lam < 0 := by grind

/-- A subpower loss T^(2ξ) is allowed in the squared supremum used
to pass the errors in (52) to ω. The other logarithms still have room. -/
theorem numeratorSaving {τ x ξ : R} (short : 100*τ < 1)
    (hx : 10*x = 1) (small : 100*ξ ≤ 1) :
    2*(τ+2*ξ-x) < -x ∧ 2*(τ+2*ξ-1) < -x := by grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- The orthogonal projection onto retained coefficients. -/
theorem discardedSquares (xs : List X) (a : X → R) (keep : X → Bool) :
    let b := fun i => if keep i then a i else 0
    total (fun i => (a i-b i)^2) xs + total (fun i => b i^2) xs =
      total (fun i => a i^2) xs := by
  dsimp
  rw [← total_add]
  apply total_congr
  intro i _
  split <;> grind

/-- The finite normalization estimate preceding (38). The quantities
u, v, h, d are the two norms, the normalized distance and the original
distance. The inputs are the triangle and reverse triangle inequalities. -/
theorem normalizationBound [DecidableLE R] {u v h d : R}
    (triangle : u*h ≤ d + (if u ≤ v then v-u else u-v))
    (rev₁ : u-v ≤ d) (rev₂ : v-u ≤ d) :
    u*(2*h) ≤ 4*d := by
  split at triangle <;> grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- Cross terms of independent centered blocks vanish. The finite
version also applies to complex variables viewed as real pairs. -/
theorem centeredBlockVariance (xs : List X) (weight : X → R)
    (d : Y → X → R) (blocks : List Y) (distinct : blocks.Nodup)
    (orth : ∀ i ∈ blocks, ∀ j ∈ blocks, i ≠ j →
      total (fun x => weight x * (d i x*d j x)) xs = 0) :
    total (fun x => weight x * (total (fun j => d j x) blocks)^2) xs =
    total (fun j => total (fun x => weight x * (d j x)^2) xs) blocks := by
  induction blocks with
  | nil =>
    simp only [total]
    refine Eq.trans ?_ (total_zero (R:=R) xs)
    apply total_congr
    intro x _
    grind
  | cons i js ih =>
    obtain ⟨hi, nd⟩ := List.nodup_cons.mp distinct
    have cross : total (fun x =>
        (2*weight x*d i x) * total (fun j => d j x) js) xs = 0 := by
      simp only [← total_mul]
      rw [total_swap]
      refine Eq.trans ?_ (total_zero (R:=R) js)
      apply total_congr
      intro j hj
      have z := orth i (by simp) j (by simp [hj]) (by grind)
      calc
        _ = 2 * total (fun x => weight x * (d i x*d j x)) xs := by
          rw [← total_mul]
          apply total_congr
          intro x _
          grind
        _ = 0 := by rw [z]; grind
    have tail := ih nd (fun j hj k hk => orth j (by simp [hj]) k (by simp [hk]))
    rw [total, ← tail]
    have eq : (fun x => weight x * (total (fun j => d j x) (i::js))^2) =
        (fun x => weight x * d i x ^ 2 +
          weight x * (total (fun j => d j x) js)^2 +
          (2*weight x*d i x) * total (fun j => d j x) js) := by
      funext x
      rw [total]
      grind
    rw [eq, total_add, total_add, cross]
    grind

/-- A bounded bias changes a centered second moment by a controlled
amount. This is a finite weighted version of the step leading to (48). -/
theorem shiftCenter (xs : List X) (p a : X → R) (μ c : R)
    (pos : ∀ x ∈ xs, 0 ≤ p x) (unit : total p xs = 1) :
    total (fun x => p x * (a x-c)^2) xs ≤
      2*(total (fun x => p x * (a x-μ)^2) xs + (μ-c)^2) := by
  have h : total (fun x => p x * (a x-c)^2) xs ≤
      total (fun x => 2 * (p x * (a x-μ)^2 + (μ-c)^2 * p x)) xs := by
    apply total_le
    intro x hx
    have h := OrderedRing.mul_le_mul_of_nonneg_left
      (squareSum (a x-μ) (μ-c)) (pos x hx)
    grind
  rw [total_mul, total_add, total_mul, unit] at h
  grind

/-- From |UB-1| ≤ 1/2 and the two polynomial bounds to (50).
U,B,Z denote moduli at the same translated height. The error δ
bounds |ζ-U|. All inequalities are written without reciprocals. -/
theorem numeratorTest {K U B Z δ : R}
    (large : 1 ≤ K) (u : 0 ≤ U) (up : U ≤ K) (bp : B ≤ K)
    (approxInv : 1 ≤ 2*(U*B)) (small : 4*K*δ ≤ 1)
    (lo : U-Z ≤ δ) (hi : Z-U ≤ δ) :
    1 ≤ 2*K*U ∧ 1 ≤ 4*K*Z ∧ Z ≤ 4*K ∧ 1 < 4*K := by
  have t := OrderedRing.mul_le_mul_of_nonneg_left bp u
  have h := OrderedRing.mul_le_mul_of_nonneg_left lo (show 0 ≤ K by grind)
  have z : δ ≤ 1 := by
    by_cases e : 0 ≤ δ
    · have := OrderedRing.mul_le_mul_of_nonneg_right large e
      grind
    grind
  grind

/-! ### Further estimates for §§5–6 -/

/-- Real nonnegative matrix majorant in the long-polynomial part
of (52). The coefficients a are moduli. A common row and column
bound suffices, without an assumption of symmetry. -/
theorem rowColumnBound (xs : List X) (K : X → X → R) (a : X → R) (B : R)
    (nn : ∀ x ∈ xs, ∀ y ∈ xs, 0 ≤ K x y)
    (rows : ∀ x ∈ xs, total (K x) xs ≤ B)
    (cols : ∀ y ∈ xs, total (fun x => K x y) xs ≤ B) :
    total (fun x => total (fun y => K x y * (a x * a y)) xs) xs ≤
      B * total (fun x => a x ^ 2) xs := by
  let r := fun x y => a x ^ 2 * K x y
  let c := fun x y => a y ^ 2 * K x y
  have first : total (fun x => total (r x) xs) xs ≤ B * total (fun x => a x ^ 2) xs := by
    rw [← total_mul]
    apply total_le
    intro x hx
    unfold r
    rw [total_mul]
    have := OrderedRing.mul_le_mul_of_nonneg_left (rows x hx) (OrderedRing.sq_nonneg (a:=a x))
    grind
  have second : total (fun x => total (c x) xs) xs ≤ B * total (fun x => a x ^ 2) xs := by
    rw [← total_mul,total_swap]
    apply total_le
    intro y hy
    unfold c
    rw [total_mul]
    have := OrderedRing.mul_le_mul_of_nonneg_left (cols y hy) (OrderedRing.sq_nonneg (a:=a y))
    grind
  have both : total (fun x => 2 * total (fun y => K x y * (a x * a y)) xs) xs ≤
      total (fun x => total (r x) xs + total (c x) xs) xs := by
    apply total_le
    intro x hx
    rw [← total_mul, ← total_add]
    apply total_le
    intro y hy
    have := OrderedRing.mul_le_mul_of_nonneg_left (twiceProduct (a x) (a y)) (nn x hx y hy)
    unfold r c
    grind
  rw [total_mul,total_add] at both
  grind

/-- One may take u j = 1/(m+j) in blockLoss, with m ≥ 1.
Only the reciprocal equations are needed for the telescoping bound. -/
theorem reciprocalLoss (m : R) (hm : 1 ≤ m) (u : Nat → R)
    (inv : ∀ j : Nat, (m+(j:R))*u j = 1) (n : Nat) :
    m * partialSum (fun j => u j ^ 2) n ≤ 2 := by
  have pos : ∀ j, 0 ≤ u j := by
    intro j
    have := OrderedRing.natCast_nonneg (R:=R) (a:=j)
    apply cancelLeft (by grind : 0 < m+(j:R))
    rw [inv,Semiring.mul_zero]
    grind
  have pair : ∀ j, u j-u (j+1) = u j*u (j+1) ∧ u j ≤ 2*u (j+1) := by
    intro j
    have a := inv j
    have b := inv (j+1)
    rw [Semiring.natCast_succ] at b
    have e : u j-u (j+1) = u j*u (j+1) := by
      have l := congrArg (fun x => x*u (j+1)) a
      have r := congrArg (fun x => x*u j) b
      grind
    have jp := OrderedRing.natCast_nonneg (R:=R) (a:=j)
    have one := OrderedRing.mul_le_mul_of_nonneg_right
      (show 1 ≤ m+(j:R) by grind) (pos j)
    have := OrderedRing.mul_le_mul_of_nonneg_right (by grind : u j ≤ 1) (pos (j+1))
    exact ⟨e,by grind⟩
  have bound := blockLoss u n pos (fun j => (pair j).1) (fun j => (pair j).2)
  have base := inv 0
  rw [Semiring.natCast_zero] at base
  have := OrderedRing.mul_le_mul_of_nonneg_left bound (by grind : 0 ≤ m)
  grind

/-- After estimating a relative error by x r^j, with r=q^(-1/2),
one condition independent of the number of blocks suffices in (39).
Empty blocks can be represented by ratio one. -/
theorem blockComparison (n : Nat) (ratio : Nat → R) {x r : R}
    (hx : 0 ≤ x) (hr : 0 ≤ r) (contract : r < 1) (small : 2*x ≤ 1-r)
    (accurate : ∀ j < n, Within (ratio j) 1 (x*r^j)) :
    1 ≤ 2*product ratio (List.range n) ∧ product ratio (List.range n) ≤ 2 := by
  let err := fun j : Nat => x*r^j
  have sumRange : ∀ j, total err (List.range j) = partialSum err j := by
    have append : ∀ ys : List Nat, ∀ a, total err (ys ++ [a]) = total err ys + err a := by
      intro ys
      induction ys with
      | nil => intro a; simp only [List.nil_append,total]; grind
      | cons y ys ih =>
        intro a
        rw [List.cons_append,total,ih,total]
        grind
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [List.range_succ,append,ih,partialSum]
  apply productFactorTwo _ _ err
  · exact fun j _ => OrderedRing.mul_nonneg hx (powNonneg hr j)
  · intro j hj
    have h := accurate j (List.mem_range.mp hj)
    unfold Within at h
    unfold err
    grind
  · rw [sumRange]
    apply cancelLeft (by grind : 0 < 1-r)
    have e : (1-r)*partialSum err n = x*(1-r^n) := geometricErrors x r n
    have := OrderedRing.mul_nonneg hx (powNonneg hr n)
    grind

/-! ## §§4.6 and 7.1. Quantifiers and probability losses -/

def Late (P : R → Prop) : Prop := ∃ t, ∀ T, t < T → P T
def Small (P : R → Prop) : Prop :=
  ∃ δ : R, 0 < δ ∧ ∀ b, 0 < b → b < δ → P b

omit [OrderedRing R] [CommRing R] in
theorem Late.both {P Q : R → Prop} (p : Late P) (q : Late Q) :
    Late (fun T => P T ∧ Q T) := by
  obtain ⟨x, px⟩ := p
  obtain ⟨y, qy⟩ := q
  rcases le_total (a:=x) (b:=y) with h | h
  · exact ⟨y, fun t ht => ⟨px t (by grind), qy t ht⟩⟩
  · exact ⟨x, fun t ht => ⟨px t ht, qy t (by grind)⟩⟩

omit [OrderedRing R] in
theorem Small.both {P Q : R → Prop} (p : Small P) (q : Small Q) :
    Small (fun b => P b ∧ Q b) := by
  obtain ⟨x, hx, px⟩ := p
  obtain ⟨y, hy, qy⟩ := q
  rcases le_total (a:=x) (b:=y) with h | h
  · exact ⟨x, hx, fun b hb h' => ⟨px b hb h', qy b hb (by grind)⟩⟩
  · exact ⟨y, hy, fun b hb h' => ⟨px b hb (by grind), qy b hb h'⟩⟩

omit [LE R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- The diagonal choice in §4.6. At j ≥ 2 let detect represent the
probability assertion with H=j and η=p₀=1/j. The predicates fit and
close encode the small-b and large-T approximation requirements on
disk j, including the extra bounds on b, T and translation errors.
The last hypothesis is where the analytic contradiction is needed.
No uniform convergence over F is assumed. -/
theorem uniformDetection
    (detect close : Nat → X → R → R → Prop) (fit : Nat → X → R → Prop)
    (approx : ∀ j, 2 ≤ j → ∀ F,
      Small (fun b => fit j F b ∧ Late (close j F b)))
    (exclude : (∀ j, 2 ≤ j → ∃ F b T, 0 < b ∧ fit j F b ∧
      close j F b T ∧ ¬ detect j F b T) → False) :
    ∃ j, 2 ≤ j ∧ ∀ F, Small (fun b => Late (detect j F b)) := by
  apply Classical.byContradiction
  intro no
  apply exclude
  intro j hj
  apply Classical.byContradiction
  intro bad
  apply no
  refine ⟨j, hj, fun F => ?_⟩
  obtain ⟨δ, hδ, step⟩ := approx j hj F
  refine ⟨δ, hδ, fun b hb h => ?_⟩
  obtain ⟨fitB, t, ht⟩ := step b hb h
  exact ⟨t, fun T hT => Classical.byContradiction fun miss =>
    bad ⟨F, b, T, hb, fitB, ht T hT, miss⟩⟩

/-- One small positive b satisfies both numerical constraints in §7.1
and any previously imposed strict upper bound δ. The hypothesis tiny
expresses availability of arbitrarily small positive scalars. -/
theorem chooseBandwidth {m p H δ : R} (hm : 0 ≤ m) (hp : 0 < p) (hd : 0 < δ)
    (tiny : ∀ a ε : R, 0 < a → 0 < ε → ∃ b, 0 < b ∧ a*b < ε) :
    ∃ b : R, 0 < b ∧ b < δ ∧ 100*(b*(2*m+4)) < 1 ∧
      24*(8*H^2*(b*(2*m+2))^2) < p := by
  let A := 192*(H*(2*m+2))^2
  have ha : 0 ≤ A := by
    have := OrderedRing.sq_nonneg (a:=H*(2*m+2))
    unfold A
    grind
  let B := 100*(2*m+4)
  have hb : 1 ≤ B := by unfold B; grind
  have a : 0 < A+B := by grind
  have pick : ∃ b, 0 < b ∧ (A+B)*b < δ ∧ (A+B)*b < 1 ∧ (A+B)*b < p := by
    rcases le_total (a:=δ) (b:=p) with h | h
    · rcases le_total (a:=δ) (b:=1) with r | r
      · obtain ⟨b,l,u⟩ := tiny _ _ a hd
        exact ⟨b,l,u,by grind,by grind⟩
      · obtain ⟨b,l,u⟩ := tiny _ 1 a (by grind)
        exact ⟨b,l,by grind,u,by grind⟩
    · rcases le_total (a:=p) (b:=1) with r | r
      · obtain ⟨b,l,u⟩ := tiny _ _ a hp
        exact ⟨b,l,by grind,by grind,u⟩
      · obtain ⟨b,l,u⟩ := tiny _ 1 a (by grind)
        exact ⟨b,l,by grind,u,by grind⟩
  obtain ⟨b,l,u,s,t⟩ := pick
  have ab := OrderedRing.mul_nonneg ha (le_of_lt l)
  have bb := OrderedRing.mul_le_mul_of_nonneg_right hb (le_of_lt l)
  have small : b ≤ 1 := by grind
  have := OrderedRing.mul_le_mul_of_nonneg_left small ab
  refine ⟨b,l,by grind,?_,?_⟩
  · unfold B at *
    grind
  · have z : A*b*b < p := by grind
    unfold A at z
    grind

/-- c fixes F. Transfer (38) is required for every sufficiently large
m, and the block estimates may require an independent lower threshold
on m. The later bounds, including the three D's, may depend on b. -/
theorem simultaneousChoices {H p : R} (hp : 0 < p)
    (tiny : ∀ a ε : R, 0 < a → 0 < ε → ∃ b, 0 < b ∧ a*b < ε)
    (detect : R → R → R → Prop) (transfer : R → Nat → R → R → Prop)
    (block : Nat → Prop) (later : R → Nat → R → Y → R → Prop)
    (five : ∀ c, 1 ≤ c → Small (fun b => Late (detect c b)))
    (change : ∃ c, 1 ≤ c ∧ ∃ n, ∀ m, n ≤ m →
      Small (fun b => Late (transfer c m b)))
    (blocks : ∃ n, ∀ m, n ≤ m → block m)
    (estimates : ∀ c, 1 ≤ c → ∀ m, 1 ≤ m → block m → ∀ b, 0 < b →
      100*(b*(2*(m:R)+4)) < 1 → ∃ D, Late (later c m b D)) :
    ∃ c m b D, 1 ≤ c ∧ 1 ≤ m ∧ block m ∧ 0 < b ∧
      100*(b*(2*(m:R)+4)) < 1 ∧ 24*(8*H^2*(b*(2*(m:R)+2))^2) < p ∧
      Late (fun T => (detect c b T ∧ transfer c m b T) ∧ later c m b D T) := by
  obtain ⟨c, hc, n, tr⟩ := change
  obtain ⟨j, bl⟩ := blocks
  let m := n+j+1
  have hm : 1 ≤ m := by unfold m; omega
  have bm := bl m (by unfold m; omega)
  obtain ⟨δ, hd, ok⟩ := (five c hc).both (tr m (by unfold m; omega))
  obtain ⟨b, hb, ub, short, cost⟩ := chooseBandwidth (H:=H)
    (OrderedRing.natCast_nonneg (a:=m)) hp hd tiny
  obtain ⟨D, e⟩ := estimates c hc m hm bm b hb short
  obtain ⟨l,r⟩ := ok b hb ub
  exact ⟨c,m,b,D,hc,hm,bm,hb,short,cost,(l.both r).both e⟩

/-- Only the union bound is needed. One can use outer probability
for this interface. No independence of tests is assumed. -/
structure Mass (X R : Type) [CommRing R] [LE R] where
  prob : (X → Prop) → R
  cover : ∀ A B C, (∀ t, A t → B t ∨ C t) → prob A ≤ prob B + prob C

def Good (detect stable blocks band numerator last : X → Prop) (t : X) : Prop :=
  detect t ∧ stable t ∧ blocks t ∧ band t ∧ numerator t ∧ last t

/-- In (47) and (50) only failures on the stable event are charged.
The transfer bound is used once, on the detection event alone. -/
theorem probabilityBudget (ω : Mass X R)
    (detect stable blocks band numerator last : X → Prop) {p ν : R}
    (positive : 0 < p) (five : p ≤ ν)
    (change : 10*(ν - ω.prob detect) ≤ p)
    (st : 12*ω.prob (fun t => ¬stable t) ≤ p)
    (bl : 12*ω.prob (fun t => stable t ∧ ¬blocks t) ≤ p)
    (ba : 12*ω.prob (fun t => ¬band t) ≤ p)
    (num : 12*ω.prob (fun t => stable t ∧ ¬numerator t) ≤ p)
    (fin : 4*ω.prob (fun t => ¬last t) ≤ p) :
    9*p ≤ 10*ω.prob detect ∧
    p ≤ 2*ω.prob (fun t => detect t ∧ stable t ∧ blocks t ∧ band t ∧ numerator t) ∧
    p ≤ 4*ω.prob (Good detect stable blocks band numerator last) := by
  let A := fun t => detect t ∧ stable t
  let B := fun t => detect t ∧ stable t ∧ blocks t
  let C := fun t => detect t ∧ stable t ∧ blocks t ∧ band t
  let D := fun t => detect t ∧ stable t ∧ blocks t ∧ band t ∧ numerator t
  have s := ω.cover detect A (fun t => ¬stable t) (by unfold A; grind)
  have b := ω.cover A B (fun t => stable t ∧ ¬blocks t) (by unfold A B; grind)
  have c := ω.cover B C (fun t => ¬band t) (by unfold B C; grind)
  have d := ω.cover C D (fun t => stable t ∧ ¬numerator t) (by unfold C D; grind)
  have g := ω.cover D (Good detect stable blocks band numerator last)
    (fun t => ¬last t) (by unfold D Good; grind)
  grind

/-! ### Integrating the last failure in §7.1 -/

/-- A sufficient mean-square criterion for the last field of Losses.
The functions u,v are the two summands in (53), c=|C_k|. The
normalization is specified only on the exceptional event. This
argument involves no pointwise division by c, which can vanish. -/
theorem lastProbability (I : Integral X R) (ω : Mass X R) (c u v : X → R)
    {D p : R} (large : 0 < D) (pc : ∀ t, 0 ≤ c t)
    (norm : 0 < I.eval (fun t => c t ^ 2))
    (vu : I.ok (fun t => u t ^ 2)) (vv : I.ok (fun t => v t ^ 2))
    (ok : I.ok (restrictTo (fun t => ¬ u t+v t ≤ D*c t) (fun t => c t ^ 2)))
    (density : ω.prob (fun t => ¬ u t+v t ≤ D*c t) * I.eval (fun t => c t ^ 2) =
      I.eval (restrictTo (fun t => ¬ u t+v t ≤ D*c t) (fun t => c t ^ 2)))
    (budget : 8*(I.eval (fun t => u t ^ 2) + I.eval (fun t => v t ^ 2)) ≤
      p*D^2*I.eval (fun t => c t ^ 2)) :
    4*ω.prob (fun t => ¬ u t+v t ≤ D*c t) ≤ p := by
  obtain ⟨vg,eq⟩ := I.add vu vv
  have h := integratedLoss I _ _ _ (D^2) 2 ok vg (by
    intro t
    have := OrderedRing.sq_nonneg (a:=u t)
    have := OrderedRing.sq_nonneg (a:=v t)
    grind) (by
    intro t ht
    have s := squareMono (OrderedRing.mul_nonneg (le_of_lt large) (pc t))
      (le_of_lt (Std.not_le.mp ht))
    have := squareSum (u t) (v t)
    grind)
  rw [eq,← density] at h
  have sq : 0 < D^2 := by
    have := OrderedRing.mul_pos large large
    grind
  apply cancelLeft (OrderedRing.mul_pos sq norm)
  grind

/-! ## §7.2. From the sample to a witness

Use log coordinates for the nonzero moduli at a successful sample.
The polynomial modulus at a general ordinate stays in the original scale since
it may vanish away from the witnesses. No division by k is used.
-/

/-- A common log error A in (39) and (45), B = log D₃, h = -log η.
The inputs called upper and moll come from the two nonnegative terms
of (53). The same logM = log |M_t(0)| occurs in lower and moll.
z is the log of the *unscaled* derivative at the detected zero. -/
structure Sample (k ell z ct cg logV logM cp cm A B h : R) : Prop where
  next : Within cp ((k+1)*logV) A
  prev : Within cm ((k-1)*logV) A
  main : Within ct (k*logV) A
  stable : Within cg ct A
  upper : cp+(z-ell) ≤ B+ct
  moll : logM+cm ≤ B+ct
  lower : -h ≤ (z-ell)+logM

/-- The unlogged form of a comparison at a successful sample.
The comparison constant is exp A. -/
def Comparable (E : Exponential R) (x y A : R) : Prop :=
  E.f y ≤ E.f A * E.f x ∧ E.f x ≤ E.f A * E.f y

theorem Comparable.logs {E : Exponential R} {x y A : R}
    (h : Comparable E x y A) : Within x y A := by
  unfold Comparable at h
  rw [← E.add, ← E.add, E.compare, E.compare] at h
  unfold Within
  grind

/-- The two summands on the left in cost are nonnegative. The
supremum in (53) has been evaluated at the zero in the first one.
The product bound in detect uses precisely the same mollifier. -/
structure SampleBounds (E : Exponential R)
    (k ell z ct cg logV logM cp cm A B h : R) : Prop where
  next : Comparable E cp ((k+1)*logV) A
  prev : Comparable E cm ((k-1)*logV) A
  main : Comparable E ct (k*logV) A
  stable : E.f ct ≤ 2*E.f cg ∧ E.f cg ≤ 2*E.f ct
  cost : E.f cp * E.f (z-ell) + E.f logM * E.f cm ≤ E.f B * E.f ct
  detect : E.f (-h) < E.f (z-ell) * E.f logM

theorem SampleBounds.logs {E : Exponential R}
    {k ell z ct cg logV logM cp cm A B h : R}
    (s : SampleBounds E k ell z ct cg logV logM cp cm A B h)
    (two : 2 ≤ E.f A) : Sample k ell z ct cg logV logM cp cm A B h := by
  have stable : Comparable E cg ct A :=
    ⟨le_trans s.stable.1 (OrderedRing.mul_le_mul_of_nonneg_right two (le_of_lt (E.pos _))),
     le_trans s.stable.2 (OrderedRing.mul_le_mul_of_nonneg_right two (le_of_lt (E.pos _)))⟩
  have u := OrderedRing.mul_pos (E.pos cp) (E.pos (z-ell))
  have m := OrderedRing.mul_pos (E.pos logM) (E.pos cm)
  have cost := s.cost
  have det := s.detect
  refine ⟨s.next.logs,s.prev.logs,s.main.logs,stable.logs,?_,?_,?_⟩
  · rw [← E.compare, E.add, E.add]
    grind
  · rw [← E.compare, E.add, E.add]
    grind
  · rw [← E.compare, E.add]
    exact le_of_lt det

section
variable {k ell z ct cg logV logM cp cm A B h : R}

theorem derivativeAtWitness (s : Sample k ell z ct cg logV logM cp cm A B h)
    (hh : 0 ≤ h) :
    Within (z-ell) (-logV) (h+B+2*A) ∧ logM ≤ logV+B+2*A := by
  rcases s with ⟨p,m,c,_,u,v,l⟩
  unfold Within at *
  grind

theorem witnessBand {D D₁ root : R}
    (s : Sample k ell z ct cg logV logM cp cm A B h)
    (hh : 0 ≤ h) (band : Within logV (k*ell) (D₁*root))
    (large : 1 ≤ root) (err : 0 ≤ h+B+2*A) (choice : D₁+(h+B+2*A) ≤ D) :
    Within z ((1-k)*ell) (D*root) := by
  have w := (derivativeAtWitness s hh).1
  have := OrderedRing.mul_le_mul_of_nonneg_left large err
  have := OrderedRing.mul_le_mul_of_nonneg_right choice (show 0 ≤ root by grind)
  unfold Within at *
  grind

/-- Log form of the last comparison in (55), valid for either sign
of the real parameter. q can be any larger log comparison constant. -/
theorem witnessComparison {q : R}
    (s : Sample k ell z ct cg logV logM cp cm A B h)
    (hh : 0 ≤ h) (choice : 2*magnitude k*(h+B+2*A)+4*A ≤ q) :
    Within (-2*k*z) (-2*k*ell + 2*cg) q := by
  have w := (derivativeAtWitness s hh).1.scale (-2*k)
  rw [(magnitude_twice k).2] at w
  have t := s.main
  have g := s.stable
  unfold Within at *
  grind

end

/-- The horizontal offset x means a zero at real part
1/2+x. The ordinate y is an actual height. The inequality therefore
tests the full complex disk, including off-line zeros. -/
def Isolated (zero : R → R → Prop) (L d γ : R) : Prop :=
  ∀ x y, zero x y → (x ≠ 0 ∨ y ≠ γ) →
    d^2 ≤ (L*x)^2 + (L*(y-γ))^2

def Near (L H γ t : R) : Prop := Within (L*t) (L*γ) H

/-- The closed-disk exclusion in (27) is strict. Here d = η/2. -/
theorem diskTransfer {zero : R → R → Prop} {L η d γ : R}
    (exclude : ∀ x y, zero x y → (x ≠ 0 ∨ y ≠ γ) →
      η^2 < (L*x)^2 + (L*(y-γ))^2)
    (small : 0 < η ∧ η < 1) (half : 2*d = η) :
    0 < d ∧ d < 1 ∧ Isolated zero L d γ := by
  have h := squareMono (by grind : 0 ≤ d) (by grind : d ≤ η)
  exact ⟨by grind, by grind, fun x y hit ne => le_trans h (le_of_lt (exclude x y hit ne))⟩

theorem interiorWitness {L H T t γ : R} (pos : 0 < L)
    (left : L*T+H < L*t) (right : L*t+H < L*(2*T)) (near : Near L H γ t) :
    T < γ ∧ γ < 2*T := by
  unfold Near Within at near
  constructor
  · apply Std.not_le.mp
    intro r
    have := OrderedRing.mul_le_mul_of_nonneg_left r (le_of_lt pos)
    grind
  · apply Std.not_le.mp
    intro r
    have := OrderedRing.mul_le_mul_of_nonneg_left r (le_of_lt pos)
    grind

/-- Closed intervals of radius d/(3L) around distinct selected
ordinates cannot meet. Only the zero on the line at δ is used. -/
theorem disjointIntervals {zero : R → R → Prop} {L d γ δ i t : R}
    (sep : Isolated zero L d γ) (hit : zero 0 δ) (ne : δ ≠ γ)
    (positive : 0 < d) (third : 3*i = d) (a : Near L i γ t) (b : Near L i δ t) :
    False := by
  have far := sep 0 δ hit (.inr ne)
  unfold Near Within at a b
  have l : 0 < d-L*(δ-γ) := by grind
  have r : 0 < d+L*(δ-γ) := by grind
  have := OrderedRing.mul_pos l r
  grind

/-! ### The two families at a single height

The caller supplies the zero predicate and the moduli der = |ζ'|,
num = |ζ(2ρ)| and c = |C_k|. A simple zero on the line is specified
by zero 0 γ and der γ > 0. The functions z and n are logarithms
where the corresponding modulus is positive. Membership explicitly
requires positivity, so values assigned to logs at zero are immaterial.
The two tests are independent of the numerator exponent v.
-/

structure Parameters (R : Type) where
  k : R
  H : R
  η : R
  h : R
  A : R
  B : R
  D₁ : R
  logD₂ : R
  logD : R
  q : R
  d : R
  i : R

structure Height (R : Type) where
  T : R
  L : R
  ell : R
  root : R
  zero : R → R → Prop
  der : R → R
  num : R → R
  z : R → R
  n : R → R
  c : R → R

variable (P : Parameters R) (F : Height R)

/-- D = exp(logD), Q = exp(q). These are fixed before the numerator
power v is chosen. The parameter i is the scaled packing radius. -/
structure Parameters.Valid : Prop where
  Hpos : 1 < P.H
  eta : 0 < P.η ∧ P.η < 1
  logEta : E.f (-P.h) = P.η
  half : 2*P.d = P.η
  third : 3*P.i = P.d
  two : 2 ≤ E.f P.A
  allowance : 0 ≤ P.h + P.B + 2*P.A
  largeD : 0 < P.logD
  numerator : P.logD₂ ≤ P.logD
  band : P.D₁ + (P.h+P.B+2*P.A) ≤ E.f P.logD
  test : 0 < P.q
  comparison : 2*magnitude P.k*(P.h+P.B+2*P.A)+4*P.A ≤ P.q

structure Height.Valid : Prop where
  positive : 0 < F.T
  logT : E.f F.L = F.T
  scale : F.L = E.f F.ell
  logDer : ∀ γ, 0 < F.der γ → E.f (F.z γ) = F.der γ
  logNum : ∀ γ, 0 < F.num γ → E.f (F.n γ) = F.num γ
  rootSq : F.root^2 = F.ell
  large : 1 ≤ F.root

def Basic (γ : R) : Prop :=
  F.T < γ ∧ γ < 2*F.T ∧ F.zero 0 γ ∧ 0 < F.der γ ∧
  Isolated F.zero F.L P.d γ ∧ (0 < F.num γ ∧ Within (F.n γ) 0 P.logD) ∧
  Within (F.z γ) ((1-P.k)*F.ell) (E.f P.logD * F.root)

def poly (γ : R) : R := F.c γ ^ 2
def derivative (γ : R) : R := E.f (-2*P.k*F.z γ)
def moment (v γ : R) : R := E.f (2*v*F.n γ) * derivative E P F γ

/-- Equation (4) after multiplying the lower bound by Q. -/
def Test (γ : R) : Prop :=
  E.f (-2*P.k*F.ell) * poly F γ ≤ E.f P.q * derivative E P F γ ∧
  derivative E P F γ ≤ E.f P.q * (E.f (-2*P.k*F.ell) * poly F γ)

structure Family (S : List R) : Prop where
  distinct : S.Nodup
  exactly : ∀ γ, γ ∈ S ↔ Basic E P F γ

/-- The lower numerator test excludes zero even before taking logs. -/
theorem numeratorLogTest (height : Height.Valid E F) (γ a : R) :
    (0 < F.num γ ∧ Within (F.n γ) 0 a) ↔
    (1 ≤ E.f a * F.num γ ∧ F.num γ ≤ E.f a) := by
  constructor
  · rintro ⟨p,h⟩
    have cmp := Within.exp E h
    rw [E.atZero, height.logNum γ p, Semiring.mul_one] at cmp
    exact cmp
  · rintro ⟨lo,hi⟩
    have pos : 0 < F.num γ := by
      apply Std.not_le.mp
      intro h
      have := OrderedRing.mul_le_mul_of_nonneg_left h (le_of_lt (E.pos a))
      grind
    rw [← height.logNum γ pos, ← E.atZero, ← E.add, E.compare] at lo
    rw [← height.logNum γ pos, E.compare] at hi
    exact ⟨pos,by unfold Within; grind⟩

/-- Membership using the actual moduli in (1). The first inequality
for the numerator is multiplied by the positive constant D. -/
theorem familyTests {S : List R} (height : Height.Valid E F) (family : Family E P F S)
    (γ : R) :
    γ ∈ S ↔ F.T < γ ∧ γ < 2*F.T ∧ F.zero 0 γ ∧ 0 < F.der γ ∧
      Isolated F.zero F.L P.d γ ∧ (1 ≤ E.f P.logD * F.num γ ∧ F.num γ ≤ E.f P.logD) ∧
      Within (F.z γ) ((1-P.k)*F.ell) (E.f P.logD * F.root) := by
  rw [family.exactly, ← numeratorLogTest E F height]
  rfl

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- Interpret a^s for positive a by exp(s log a). The membership
tests ensure that both bases are positive even when k or v is zero.
A left inverse of the exponential suffices for the identification. -/
theorem momentOfModuli {S : List R} (height : Height.Valid E F) (family : Family E P F S)
    (log : R → R) (inverse : ∀ x, log (E.f x) = x) (v : R) {γ : R} (mem : γ ∈ S) :
    0 < F.num γ ∧ 0 < F.der γ ∧
    moment E P F v γ = E.f (2*v*log (F.num γ)) * E.f (-2*P.k*log (F.der γ)) := by
  have h := (family.exactly γ).mp mem
  have d := h.2.2.2.1
  have n := h.2.2.2.2.2.1.1
  refine ⟨n,d,?_⟩
  rw [← height.logNum γ n, ← height.logDer γ d, inverse, inverse]
  rfl

open Classical in
noncomputable def selected (S : List R) : List R :=
  S.filter (fun γ => decide (Test E P F γ))

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem mem_selected {S : List R} {γ : R} :
    γ ∈ selected E P F S ↔ γ ∈ S ∧ Test E P F γ := by
  classical
  simp [selected]

theorem parameterRanges (valid : Parameters.Valid E P) :
    0 < P.d ∧ P.d < 1 ∧ 0 < P.i ∧ 1 < E.f P.logD ∧ 1 < E.f P.q ∧ 0 ≤ P.h := by
  have inc : ∀ x, 0 < x → 1 < E.f x := by
    intro x hx
    apply Std.not_le.mp
    rw [← E.atZero, E.compare]
    grind
  have h : -P.h ≤ 0 := (E.compare _ _).mp (by
    rw [valid.logEta, E.atZero]; exact le_of_lt valid.eta.2)
  have := valid.half
  have := valid.third
  have := valid.eta
  exact ⟨by grind,by grind,by grind,inc _ valid.largeD,inc _ valid.test,by grind⟩

/-- At k=0 the test drops out provided C₀ has modulus one on S. -/
theorem automaticTest {S : List R} (valid : Parameters.Valid E P)
    (zero : P.k = 0) (unit : ∀ γ ∈ S, F.c γ = 1) :
    selected E P F S = S := by
  classical
  apply List.filter_eq_self.mpr
  intro γ hγ
  apply _root_.decide_eq_true
  have := (parameterRanges E P valid).2.2.2.2.1
  unfold Test derivative poly
  rw [zero, unit γ hγ, show -2*(0:R)*F.ell = 0 by grind,
    show -2*(0:R)*F.z γ = 0 by grind, E.atZero]
  grind

/-- Input at one t on the good event, with the weight support
restriction included. The zero is at ordinate γ=t+u/L. The four
modulus comparisons in SampleBounds come from (39) and (45).
Only the nonzero moduli at t and γ are specified by their logs. -/
structure Witness (t γ : R) : Prop where
  left : F.L*F.T+P.H < F.L*t
  right : F.L*t+P.H < F.L*(2*F.T)
  close : Near F.L P.H γ t
  hit : F.zero 0 γ
  simple : 0 < F.der γ
  disk : ∀ x y, F.zero x y → (x ≠ 0 ∨ y ≠ γ) →
    P.η^2 < (F.L*x)^2 + (F.L*(y-γ))^2
  numerator : 1 ≤ E.f P.logD₂ * F.num γ ∧ F.num γ ≤ E.f P.logD₂
  logs : ∃ ct cg logV logM cp cm,
    F.c t = E.f ct ∧ F.c γ = E.f cg ∧
    Within logV (P.k*F.ell) (P.D₁*F.root) ∧
    SampleBounds E P.k F.ell (F.z γ) ct cg logV logM cp cm P.A P.B P.h

theorem selectWitness {S : List R} {t γ : R}
    (valid : Parameters.Valid E P) (scale : Height.Valid E F)
    (all : Family E P F S) (w : Witness E P F t γ) :
    γ ∈ selected E P F S ∧ Near F.L P.H γ t ∧ poly F t ≤ 4*poly F γ := by
  obtain ⟨ct,cg,v,m,p,r,ctEq,cgEq,band,bounds⟩ := w.logs
  have s := bounds.logs valid.two
  have hh := (parameterRanges E P valid).2.2.2.2.2
  have pos : 0 < F.L := scale.scale ▸ E.pos _
  obtain ⟨l,u⟩ := interiorWitness pos w.left w.right w.close
  have disk := (diskTransfer w.disk valid.eta valid.half).2.2
  have z := witnessBand s hh band scale.large valid.allowance valid.band
  obtain ⟨np,n⟩ := (numeratorLogTest E F scale γ P.logD₂).mpr w.numerator
  have hit := (all.exactly γ).mpr
    ⟨l,u,w.hit,w.simple,disk,⟨np,n.enlarge valid.numerator⟩,z⟩
  have test := Within.exp E (witnessComparison s hh valid.comparison)
  rw [E.add, E.square] at test
  refine ⟨(mem_selected E P F).mpr ⟨hit, ?_⟩, w.close, ?_⟩
  · unfold Test derivative poly
    rw [cgEq]
    exact test
  · unfold poly
    rw [ctEq,cgEq]
    have := squareMono (le_of_lt (E.pos ct)) bounds.stable.1
    grind

/-! ## §7.3. Covering and the upper estimate on the further selection -/

/-- The contribution of a single covering interval. -/
theorem coveringTerm {L H M : R} (I : Integral R R) (c : R → R) (γ : R)
    (ok : I.ok (indicator (Near L H γ)))
    (cap : L*I.eval (indicator (Near L H γ)) ≤ 2*H*M) :
    let f := fun t => c γ ^ 2 * indicator (Near L H γ) t
    I.ok f ∧ L*I.eval f ≤ (2*H*M)*c γ ^ 2 := by
  obtain ⟨v,e⟩ := I.mul (c γ ^ 2) ok
  refine ⟨v, ?_⟩
  rw [e]
  have := OrderedRing.mul_le_mul_of_nonneg_right cap (OrderedRing.sq_nonneg (a:=c γ))
  grind

/-- The one-witness inequality before (56). No measurable choice of
a witness or bound on the number of overlapping intervals is used. -/
theorem coverPointwise (ys : List R) (G : R → Prop) (c : R → R) (L H t : R)
    (hit : G t → ∃ γ ∈ ys, Near L H γ t ∧ c t ^ 2 ≤ 4*c γ ^ 2) :
    restrictTo G (fun x => c x ^ 2) t ≤
      4*total (fun γ => c γ ^ 2 * indicator (Near L H γ) t) ys := by
  have pos : ∀ γ ∈ ys, 0 ≤ c γ ^ 2 * indicator (Near L H γ) t := by
    intro γ _
    unfold indicator restrictTo
    have := OrderedRing.sq_nonneg (a:=c γ)
    split <;> grind
  unfold restrictTo
  split
  next gt =>
    obtain ⟨γ,mem,near,bound⟩ := hit gt
    have h := term_le_total pos mem
    have one : indicator (Near L H γ) t = (1:R) := by
      classical
      simp [indicator, restrictTo, near]
    rw [one] at h
    grind
  next =>
    have := total_nonneg pos
    grind

/-- (56) with both sides multiplied by L. The input cap is the
individual interval bound for W(t/T) dt with M = ‖W‖∞. -/
theorem covering (ys : List R) (G : R → Prop) (c : R → R) (L H M : R)
    (I : Integral R R) (pos : 0 < L)
    (vg : I.ok (restrictTo G (fun x => c x ^ 2)))
    (windows : ∀ γ ∈ ys, I.ok (indicator (Near L H γ)) ∧
      L * I.eval (indicator (Near L H γ)) ≤ 2*H*M)
    (hit : ∀ t, G t → ∃ γ ∈ ys, Near L H γ t ∧ c t ^ 2 ≤ 4*c γ ^ 2) :
    L * I.eval (restrictTo G (fun x => c x ^ 2)) ≤
      8*H*M * total (fun γ => c γ ^ 2) ys := by
  let f := fun γ t => c γ ^ 2 * indicator (Near L H γ) t
  have h : ∀ γ ∈ ys, I.ok (f γ) ∧ L*I.eval (f γ) ≤ (2*H*M)*c γ ^ 2 :=
    fun γ hy => coveringTerm I c γ (windows γ hy).1 (windows γ hy).2
  obtain ⟨ok,eq⟩ := I.sum ys f (fun γ hy => (h γ hy).1)
  obtain ⟨v,e⟩ := I.mul 4 ok
  have cmp := I.mono vg v (fun t => coverPointwise ys G c L H t (hit t))
  rw [e,eq] at cmp
  have bound : total (fun γ => L*I.eval (f γ)) ys ≤
      total (fun γ => (2*H*M)*c γ ^ 2) ys := total_le (fun γ hy => (h γ hy).2)
  rw [total_mul,total_mul] at bound
  have := OrderedRing.mul_le_mul_of_nonneg_left cmp (le_of_lt pos)
  grind

/-- Disjoint masks can be added without increasing a nonnegative
integrand. The distinctness requirement concerns the list of centers. -/
theorem packPointwise (ys : List Y) (A : Y → X → Prop) (f : X → R)
    (nd : ys.Nodup)
    (disjoint : ∀ i ∈ ys, ∀ j ∈ ys, j ≠ i → ∀ t, A i t → A j t → False)
    (t : X) (pos : 0 ≤ f t) :
    total (fun i => restrictTo (A i) f t) ys ≤ f t := by
  induction ys with
  | nil => exact pos
  | cons i ys ih =>
    obtain ⟨outside,tail⟩ := List.nodup_cons.mp nd
    have smaller := ih tail
      (fun j hj k hk => disjoint j (by simp [hj]) k (by simp [hk]))
    rw [total]
    by_cases hit : A i t
    · have none : total (fun j => restrictTo (A j) f t) ys = 0 := by
        refine Eq.trans ?_ (total_zero (R:=R) ys)
        apply total_congr
        intro j hj
        have miss := disjoint i (by simp) j (by simp [hj]) (by grind) t hit
        exact ite_eq_right miss
      rw [none, show restrictTo (A i) f t = f t from ite_eq_left hit]
      grind
    · rw [show restrictTo (A i) f t = 0 from ite_eq_right hit]
      grind

theorem packIntegral (ys : List Y) (A : Y → X → Prop)
    (I : Integral X R) (f : X → R)
    (nd : ys.Nodup)
    (disjoint : ∀ i ∈ ys, ∀ j ∈ ys, j ≠ i → ∀ t, A i t → A j t → False)
    (pos : ∀ t, 0 ≤ f t) (ok : I.ok f)
    (localOk : ∀ i ∈ ys, I.ok (restrictTo (A i) f)) :
    total (fun i => I.eval (restrictTo (A i) f)) ys ≤ I.eval f := by
  obtain ⟨v,e⟩ := I.sum ys (fun i => restrictTo (A i) f) localOk
  rw [← e]
  exact I.mono v ok (fun t => packPointwise ys A f nd disjoint t (pos t))

/-- Local input after the fundamental theorem of calculus and the
integral Cauchy–Schwarz bound. In applications a=|C_k(γ)|, f=|C_k|²,
g=|C_k'|² and w is the interval length. The variable b is |C_k(u)|
and e bounds the increment from u to γ. -/
structure LocalEnergy (I : Integral X R) (A : X → Prop) (f g : X → R)
    (w a : R) : Prop where
  window : I.ok (indicator A)
  length : I.eval (indicator A) = w
  value : I.ok (restrictTo A f)
  slope : I.ok (restrictTo A g)
  control : ∀ u, A u → ∃ b e, f u = b^2 ∧ a ≤ b+e ∧
    e^2 ≤ w * I.eval (restrictTo A g)

/-- Average the pointwise estimate over the interval.
This gives both factors of 2 in the estimate following (56). -/
theorem localAverage {I : Integral X R} {A : X → Prop} {f g : X → R}
    {w a : R} (ha : 0 ≤ a) (h : LocalEnergy I A f g w a) :
    w*a^2 ≤ 2*I.eval (restrictTo A f) + 2*w^2*I.eval (restrictTo A g) := by
  let D := I.eval (restrictTo A g)
  obtain ⟨l,leq⟩ := I.mul (a^2) h.window
  obtain ⟨r₁,e₁⟩ := I.mul 2 h.value
  obtain ⟨r₂,e₂⟩ := I.mul (2*w*D) h.window
  obtain ⟨r,req⟩ := I.add r₁ r₂
  have point : ∀ u, a^2 * indicator A u ≤
      2*restrictTo A f u + 2*w*D * indicator A u := by
    intro u
    by_cases mem : A u
    · obtain ⟨b,e,fb,bound,sq⟩ := h.control u mem
      have := squareMono ha bound
      have := squareSum b e
      simp only [indicator, restrictTo, ite_eq_left mem, fb]
      unfold D
      grind
    · simp only [indicator, restrictTo, ite_eq_right mem]; grind
  have avg := I.mono l r point
  rw [leq,req,e₁,e₂,h.length] at avg
  unfold D at avg
  grind

/-- Sum the local inequality over a disjoint list. I is now the
unweighted integral on an interval containing all the small windows. -/
theorem packing (ys : List Y) (A : Y → X → Prop) (I : Integral X R)
    (f g : X → R) (w : R) (c : Y → R) (nd : ys.Nodup)
    (disjoint : ∀ i ∈ ys, ∀ j ∈ ys, j ≠ i → ∀ t, A i t → A j t → False)
    (vf : I.ok f) (vg : I.ok g) (pf : ∀ t, 0 ≤ f t) (pg : ∀ t, 0 ≤ g t)
    (pc : ∀ i ∈ ys, 0 ≤ c i)
    (energy : ∀ i ∈ ys, LocalEnergy I (A i) f g w (c i)) :
    w * total (fun i => c i ^ 2) ys ≤ 2*I.eval f + 2*w^2*I.eval g := by
  have val := packIntegral ys A I f nd disjoint pf vf
    (fun i hi => (energy i hi).value)
  have der := packIntegral ys A I g nd disjoint pg vg
    (fun i hi => (energy i hi).slope)
  have d := OrderedRing.mul_le_mul_of_nonneg_left der (OrderedRing.sq_nonneg (a:=w))
  have sum : total (fun i => w*c i ^ 2) ys ≤ total (fun i =>
      2*I.eval (restrictTo (A i) f) + 2*w^2*I.eval (restrictTo (A i) g)) ys :=
    total_le (fun i hi => localAverage (pc i hi) (energy i hi))
  rw [total_mul,total_add,total_mul,total_mul] at sum
  grind

/-! ### The polynomial sum

The following constants and P can be fixed across heights. With
W(t/T) dt as the reference measure, norm is a lower constant in (38),
M bounds W, and energy is a common upper constant for the two
unweighted mean squares in §7.3 after removing L² on the derivative.
-/

structure Costs (R : Type) where
  p : R
  norm : R
  M : R
  energy : R

variable (C : Costs R)

structure Costs.Positive : Prop where
  probability : 0 < C.p
  normalizer : 0 < C.norm
  weight : 0 < C.M
  mean : 0 < C.energy

def model (a : R) : R := F.T * E.f (a * F.ell)
def lowerFactor : R := C.p * C.norm
def coverCost : R := 32 * P.H * C.M
def packCost : R := (1+4*P.i^2) * C.energy

/-- The six tests from §7.1, in their order of use. -/
structure Tests (X : Type) where
  detect : X → Prop
  stable : X → Prop
  blocks : X → Prop
  band : X → Prop
  numerator : X → Prop
  last : X → Prop

def Tests.good (a : Tests X) : X → Prop :=
  Good a.detect a.stable a.blocks a.band a.numerator a.last

/-- Finite-height probability inputs. ν records the probability of
(27) under the first tilt. The remaining costs are under ω. -/
structure Losses (ω : Mass X R) (a : Tests X) (ν p : R) : Prop where
  detection : p ≤ ν
  change : 10*(ν - ω.prob a.detect) ≤ p
  stability : 12*ω.prob (fun t => ¬a.stable t) ≤ p
  blocks : 12*ω.prob (fun t => a.stable t ∧ ¬a.blocks t) ≤ p
  band : 12*ω.prob (fun t => ¬a.band t) ≤ p
  numerator : 12*ω.prob (fun t => a.stable t ∧ ¬a.numerator t) ≤ p
  last : 4*ω.prob (fun t => ¬a.last t) ≤ p

theorem goodMass {ω : Mass X R} {a : Tests X} {ν p : R}
    (pos : 0 < p) (loss : Losses ω a ν p) : p ≤ 4*ω.prob a.good :=
  (probabilityBudget ω a.detect a.stable a.blocks a.band a.numerator a.last
    pos loss.detection loss.change loss.stability loss.blocks loss.band
    loss.numerator loss.last).2.2

/-- Lower-bound interface. There is no estimate for a sum over zeros
among the inputs. The weight restricts the witnesses to its support. -/
structure Sampling (S : List R) where
  W : Integral R R
  ω : Mass R R
  a : Tests R
  ν : R
  support : R → Prop
  loss : Losses ω a ν C.p
  mean : C.norm * model E F (P.k^2) ≤ W.eval (poly F)
  ok : W.ok (restrictTo (fun t => a.good t ∧ support t) (poly F))
  density : ω.prob a.good * W.eval (poly F) =
    W.eval (restrictTo (fun t => a.good t ∧ support t) (poly F))
  witness : ∀ t, a.good t → support t → ∃ γ, Witness E P F t γ
  windows : ∀ γ ∈ selected E P F S, W.ok (indicator (Near F.L P.H γ)) ∧
    F.L * W.eval (indicator (Near F.L P.H γ)) ≤ 2*P.H*C.M

/-- Upper-bound interface. I integrates over the enlarged height
interval. g represents |C_k'|², w = 2d/(3L). -/
structure Energies (S : List R) where
  I : Integral R R
  w : R
  g : R → R
  width : F.L*w = 2*P.i
  value : I.ok (poly F)
  slope : I.ok g
  nonneg : ∀ t, 0 ≤ g t
  modulus : ∀ γ ∈ selected E P F S, 0 ≤ F.c γ
  control : ∀ γ ∈ selected E P F S,
    LocalEnergy I (Near F.L P.i γ) (poly F) g w (F.c γ)
  first : I.eval (poly F) ≤ C.energy * model E F (P.k^2)
  second : I.eval g ≤ F.L^2 * (C.energy * model E F (P.k^2))

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem addLogPower {L : R} (ellPower : L = E.f F.ell) (a : R) :
    model E F (1+a) = L * model E F a := by
  unfold model
  rw [show (1+a)*F.ell = F.ell+a*F.ell by grind, E.add, ellPower]
  grind

/-- Lower estimate for the polynomial sum, including the factor L
from the cover and the factor 4 from the probability budget. -/
theorem polynomialLower {S : List R} (valid : Parameters.Valid E P)
    (height : Height.Valid E F) (pos : Costs.Positive C)
    (family : Family E P F S) (data : Sampling E P F C S) :
    lowerFactor C * model E F (1+P.k^2) ≤
      coverCost P C * total (poly F) (selected E P F S) := by
  have lpos : 0 < F.L := height.scale ▸ E.pos _
  have good := goodMass pos.probability data.loss
  have hit : ∀ t, (data.a.good t ∧ data.support t) →
      ∃ γ ∈ selected E P F S, Near F.L P.H γ t ∧ poly F t ≤ 4*poly F γ := by
    rintro t ⟨g,s⟩
    obtain ⟨γ,w⟩ := data.witness t g s
    exact ⟨γ,selectWitness E P F valid height family w⟩
  have cov := covering (selected E P F S) (fun t => data.a.good t ∧ data.support t)
    F.c F.L P.H C.M data.W lpos data.ok data.windows hit
  have mpos : 0 ≤ C.norm * model E F (P.k^2) :=
    le_of_lt (OrderedRing.mul_pos pos.normalizer (OrderedRing.mul_pos height.positive (E.pos _)))
  have mass := mulBounds (le_of_lt pos.probability) mpos good data.mean
  have shift := OrderedRing.mul_le_mul_of_nonneg_left mass (le_of_lt lpos)
  have eq := congrArg (fun x => 4*F.L*x) data.density
  rw [addLogPower E F height.scale]
  unfold lowerFactor coverCost poly at *
  grind

/-- The factor w² absorbs the L² loss on the derivative. -/
theorem energyScaling {L i w sum val der M : R} (pos : 0 < L)
    (width : L*w = 2*i) (packed : w*sum ≤ 2*val + 2*w^2*der)
    (v : val ≤ M) (d : der ≤ L^2*M) :
    i*sum ≤ (1+4*i^2)*L*M := by
  have s := OrderedRing.mul_le_mul_of_nonneg_left d (OrderedRing.sq_nonneg (a:=w))
  have eq : w^2*(L^2*M) = 4*i^2*M := by
    calc
      _ = (L*w)^2*M := by grind
      _ = _ := by rw [width]; grind
  rw [eq] at s
  have ub : w*sum ≤ 2*(1+4*i^2)*M := by grind
  have bound := OrderedRing.mul_le_mul_of_nonneg_left ub (le_of_lt pos)
  rw [← Semiring.mul_assoc, width] at bound
  grind

theorem polynomialUpper {S : List R} (valid : Parameters.Valid E P)
    (height : Height.Valid E F) (family : Family E P F S)
    (data : Energies E P F C S) :
    P.i * total (poly F) (selected E P F S) ≤
      packCost P C * model E F (1+P.k^2) := by
  have lpos : 0 < F.L := height.scale ▸ E.pos _
  have nd : (selected E P F S).Nodup := family.distinct.sublist List.filter_sublist
  have basic : ∀ γ ∈ selected E P F S, Basic E P F γ :=
    fun γ hγ => (family.exactly γ).mp ((mem_selected E P F).mp hγ).1
  have dis : ∀ γ ∈ selected E P F S, ∀ δ ∈ selected E P F S, δ ≠ γ →
      ∀ t, Near F.L P.i γ t → Near F.L P.i δ t → False := by
    intro γ hγ δ hδ ne t a b
    exact disjointIntervals (basic γ hγ).2.2.2.2.1 (basic δ hδ).2.2.1
      ne (parameterRanges E P valid).1 valid.third a b
  have packed := packing (selected E P F S) (Near F.L P.i) data.I (poly F) data.g
    data.w F.c nd dis data.value data.slope (fun _ => OrderedRing.sq_nonneg)
    data.nonneg data.modulus data.control
  have est := energyScaling lpos data.width packed data.first data.second
  rw [addLogPower E F height.scale]
  unfold packCost poly
  grind

/-! ### Conversion to moments, (1)–(5)

All constants are displayed multiplicatively. In particular there is
no need to invert an inequality with a signed exponent. The scale
model E F a is T L^a, with L = exp(ell).
-/

theorem total_filter (xs : List X) (f : X → R) (b : X → Bool)
    (pos : ∀ x ∈ xs, 0 ≤ f x) : total f (xs.filter b) ≤ total f xs := by
  induction xs with
  | nil => exact le_refl _
  | cons x xs ih =>
    have u := pos x (by simp)
    have h := ih (fun i hi => pos i (by simp [hi]))
    rw [List.filter_cons, total]
    split
    · rw [total]
      grind
    · grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_const (xs : List X) (c : R) :
    total (fun _ => c) xs = (xs.length:R)*c := by
  induction xs with
  | nil => simp only [total, List.length_nil, Semiring.natCast_zero]; grind
  | cons x xs ih =>
    rw [total,List.length_cons,Semiring.natCast_succ,ih]
    grind

noncomputable def price (v : R) : R := E.f P.q * E.f (2*magnitude v*P.logD)
def target : R := model E F ((1-P.k)^2)
noncomputable def countScale : R :=
  F.T * E.f ((1-P.k^2)*F.ell - 2*magnitude P.k*E.f P.logD*F.root)
noncomputable def bandWeight : R :=
  E.f (-2*P.k*(1-P.k)*F.ell + 2*magnitude P.k*E.f P.logD*F.root)

omit [LawfulOrderLT R] in
theorem pricePositive (v : R) : 0 < price E P v :=
  OrderedRing.mul_pos (E.pos _) (E.pos _)

omit [LawfulOrderLT R] in
theorem momentPositive (v γ : R) : 0 < moment E P F v γ :=
  OrderedRing.mul_pos (E.pos _) (E.pos _)

/-- Both sides of the numerator comparison for every real v. -/
theorem numeratorPower {γ : R} (b : Basic E P F γ) (v : R) :
    1 ≤ E.f (2*magnitude v*P.logD)*E.f (2*v*F.n γ) ∧
    E.f (2*v*F.n γ) ≤ E.f (2*magnitude v*P.logD) := by
  have h := b.2.2.2.2.2.1.2.scale (2*v)
  rw [(magnitude_twice v).1, Semiring.mul_zero] at h
  simpa only [E.atZero, Semiring.mul_one] using Within.exp E h

/-- The comparison constant is Q D^(2|v|). -/
theorem termComparison {γ : R} (b : Basic E P F γ) (test : Test E P F γ) (v : R) :
    E.f (-2*P.k*F.ell) * poly F γ ≤ price E P v * moment E P F v γ ∧
    moment E P F v γ ≤ price E P v * (E.f (-2*P.k*F.ell) * poly F γ) := by
  obtain ⟨low,up⟩ := numeratorPower E P F b v
  have pos : 0 ≤ derivative E P F γ := le_of_lt (E.pos _)
  have q := OrderedRing.mul_nonneg (le_of_lt (E.pos P.q)) pos
  have l := OrderedRing.mul_le_mul_of_nonneg_right low q
  have r := mulBounds (le_of_lt (E.pos _)) pos up test.2
  have x := test.1
  unfold price moment
  grind

theorem sumComparison {S : List R} (family : Family E P F S) (v : R) :
    let ys := selected E P F S
    E.f (-2*P.k*F.ell) * total (poly F) ys ≤
      price E P v * total (moment E P F v) ys ∧
    total (moment E P F v) ys ≤
      price E P v * (E.f (-2*P.k*F.ell) * total (poly F) ys) ∧
    total (moment E P F v) ys ≤ total (moment E P F v) S := by
  have cmp := fun γ (mem : γ ∈ selected E P F S) =>
    termComparison E P F ((family.exactly γ).mp ((mem_selected E P F).mp mem).1)
      ((mem_selected E P F).mp mem).2 v
  refine ⟨?_,?_,total_filter S _ _ (fun γ _ => le_of_lt (momentPositive E P F v γ))⟩
  · rw [← total_mul, ← total_mul]
    exact total_le (fun γ mem => (cmp γ mem).1)
  · rw [← total_mul, ← total_mul]
    exact total_le (fun γ mem => (cmp γ mem).2)

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem targetIdentity :
    E.f (-2*P.k*F.ell) * model E F (1+P.k^2) = target E P F := by
  unfold target model
  rw [show (1-P.k)^2 * F.ell = -2*P.k*F.ell+(1+P.k^2)*F.ell by grind, E.add]
  grind

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem countIdentity :
    bandWeight E P F * countScale E P F = target E P F := by
  unfold target model bandWeight countScale
  rw [show (1-P.k)^2 * F.ell =
    (-2*P.k*(1-P.k)*F.ell + 2*magnitude P.k*E.f P.logD*F.root) +
    ((1-P.k^2)*F.ell - 2*magnitude P.k*E.f P.logD*F.root) by grind]
  simp only [E.add]
  grind

/-- Each term of (2) with v=0 is bounded above using only the
derivative band, including when the power is positive. -/
theorem bandMajorant {S : List R} (family : Family E P F S) :
    total (moment E P F 0) S ≤ (S.length:R) * bandWeight E P F := by
  rw [← total_const]
  apply total_le
  intro γ hγ
  have h := ((family.exactly γ).mp hγ).2.2.2.2.2.2.scale (-2*P.k)
  rw [(magnitude_twice P.k).2] at h
  unfold moment derivative bandWeight
  rw [show 2*(0:R)*F.n γ = 0 by grind, E.atZero, Semiring.one_mul]
  apply E.mono
  unfold Within at h
  grind

theorem constantsPositive (valid : Parameters.Valid E P) (cost : Costs.Positive C) :
    0 < lowerFactor C ∧ 0 < coverCost P C ∧ 0 < P.i ∧ 0 < packCost P C := by
  have h := valid.Hpos
  have i := (parameterRanges E P valid).2.2.1
  have := OrderedRing.sq_nonneg (a:=P.i)
  exact ⟨OrderedRing.mul_pos cost.probability cost.normalizer,
    OrderedRing.mul_pos (by grind) cost.weight, i,
    OrderedRing.mul_pos (by grind) cost.mean⟩

/-- Lower bound on the filtered sum from the lower polynomial
estimate alone. In particular no packing input is used here. -/
theorem selectedLower {S : List R} (valid : Parameters.Valid E P)
    (height : Height.Valid E F) (pos : Costs.Positive C) (family : Family E P F S)
    (data : Sampling E P F C S) (v : R) :
    lowerFactor C * target E P F ≤ coverCost P C * price E P v *
      total (moment E P F v) (selected E P F S) := by
  have low := polynomialLower E P F C valid height pos family data
  have c := (constantsPositive E P C valid pos).2.1
  have a := OrderedRing.mul_le_mul_of_nonneg_left low
    (le_of_lt (E.pos (-2*P.k*F.ell)))
  have b := OrderedRing.mul_le_mul_of_nonneg_left
    (sumComparison E P F family v).1 (le_of_lt c)
  rw [← targetIdentity]
  grind

theorem selectedUpper {S : List R} (valid : Parameters.Valid E P)
    (height : Height.Valid E F) (family : Family E P F S)
    (data : Energies E P F C S) (v : R) :
    P.i * total (moment E P F v) (selected E P F S) ≤
      packCost P C * price E P v * target E P F := by
  have up := polynomialUpper E P F C valid height family data
  have i := (parameterRanges E P valid).2.2.1
  have a := OrderedRing.mul_le_mul_of_nonneg_left up
    (le_of_lt (OrderedRing.mul_pos (pricePositive E P v) (E.pos (-2*P.k*F.ell))))
  have b := OrderedRing.mul_le_mul_of_nonneg_left
    (sumComparison E P F family v).2.1 (le_of_lt i)
  rw [← targetIdentity]
  grind

theorem familyLower {S : List R} (valid : Parameters.Valid E P)
    (height : Height.Valid E F) (pos : Costs.Positive C) (family : Family E P F S)
    (data : Sampling E P F C S) (v : R) :
    lowerFactor C * target E P F ≤ coverCost P C * price E P v *
      total (moment E P F v) S := by
  have c := (constantsPositive E P C valid pos).2.1
  exact le_trans (selectedLower E P F C valid height pos family data v)
    (OrderedRing.mul_le_mul_of_nonneg_left (sumComparison E P F family v).2.2
      (le_of_lt (OrderedRing.mul_pos c (pricePositive E P v))))

/-- Equation (3) with loss exp(-2|k|D sqrt(ell)). Only the v=0
instance of the lower bound for S and the band are required. -/
theorem countLower {S : List R} (valid : Parameters.Valid E P)
    (height : Height.Valid E F) (pos : Costs.Positive C) (family : Family E P F S)
    (data : Sampling E P F C S) :
    lowerFactor C * countScale E P F ≤ coverCost P C * E.f P.q * (S.length:R) := by
  have h := familyLower E P F C valid height pos family data 0
  have q : price E P 0 = E.f P.q := by
    unfold price
    rw [magnitude_zero, show 2*(0:R)*P.logD = 0 by grind, E.atZero]
    grind
  rw [q, ← countIdentity] at h
  have c := (constantsPositive E P C valid pos).2.1
  have m := OrderedRing.mul_le_mul_of_nonneg_left (bandMajorant E P F family)
    (le_of_lt (OrderedRing.mul_pos c (E.pos P.q)))
  apply cancelLeft (show 0 < bandWeight E P F from E.pos _)
  grind

/-- Finite-height implication of Theorem 1. None of the assumptions
uses v or an upper bound for the polynomial sum over zeros. -/
theorem theoremOne {S : List R} (valid : Parameters.Valid E P)
    (height : Height.Valid E F) (pos : Costs.Positive C) (family : Family E P F S)
    (data : Sampling E P F C S) :
    (∀ v, lowerFactor C * target E P F ≤ coverCost P C * price E P v *
      total (moment E P F v) S) ∧
    lowerFactor C * countScale E P F ≤ coverCost P C * E.f P.q * (S.length:R) :=
  ⟨familyLower E P F C valid height pos family data,
    countLower E P F C valid height pos family data⟩

/-- Finite-height implication of Theorem 2. Both inequalities concern
the same list filtered by (4). -/
theorem theoremTwo {S : List R} (valid : Parameters.Valid E P)
    (height : Height.Valid E F) (pos : Costs.Positive C) (family : Family E P F S)
    (lower : Sampling E P F C S) (upper : Energies E P F C S) :
    ∀ v, let s := total (moment E P F v) (selected E P F S)
      lowerFactor C * target E P F ≤ coverCost P C * price E P v * s ∧
      P.i * s ≤ packCost P C * price E P v * target E P F :=
  fun v => ⟨selectedLower E P F C valid height pos family lower v,
    selectedUpper E P F C valid height family upper v⟩

/-- There is no loss at k=0. The extra test is automatic, and both
the moment with v=0 and the count reduce to the list length. -/
theorem zeroCase {S : List R} (valid : Parameters.Valid E P)
    (height : Height.Valid E F) (pos : Costs.Positive C) (family : Family E P F S)
    (lower : Sampling E P F C S) (upper : Energies E P F C S)
    (zero : P.k = 0) (unit : ∀ γ ∈ S, F.c γ = 1) :
    selected E P F S = S ∧ countScale E P F = F.T*F.L ∧
    total (moment E P F 0) S = (S.length:R) ∧
    lowerFactor C * (F.T*F.L) ≤ coverCost P C * E.f P.q * (S.length:R) ∧
    P.i * (S.length:R) ≤ packCost P C * E.f P.q * (F.T*F.L) := by
  have auto := automaticTest E P F valid zero unit
  have ts : target E P F = F.T*F.L := by
    unfold target model
    rw [zero, show (1-(0:R))^2*F.ell = F.ell by grind, height.scale]
  have cs : countScale E P F = F.T*F.L := by
    unfold countScale
    rw [zero,magnitude_zero,show (1-(0:R)^2)*F.ell -
      2*0*E.f P.logD*F.root = F.ell by grind, height.scale]
  have one : moment E P F 0 = fun _ => 1 := by
    funext γ
    unfold moment derivative
    rw [zero, show 2*(0:R)*F.n γ = 0 by grind,
      show -2*(0:R)*F.z γ = 0 by grind, E.atZero]
    grind
  have len : total (moment E P F 0) S = (S.length:R) := by
    rw [one,total_const,Semiring.mul_one]
  have pr : price E P 0 = E.f P.q := by
    unfold price
    rw [magnitude_zero,show 2*(0:R)*P.logD = 0 by grind,E.atZero,Semiring.mul_one]
  have low := countLower E P F C valid height pos family lower
  have hi := selectedUpper E P F C valid height family upper 0
  rw [cs] at low
  rw [auto,len,pr,ts] at hi
  exact ⟨auto, cs, len, low, hi⟩

/-! ### Fixed parameters as the height varies -/

/-- The height-indexed data satisfy the input interfaces eventually.
The assertion that such data exist in the zeta problem belongs to
the paper. T is a scalar height. -/
def InputsAt (heights : R → Height R) (lists : R → List R) (T : R) : Prop :=
  let F := heights T
  F.T = T ∧ Height.Valid E F ∧ Family E P F (lists T) ∧
    Nonempty (Sampling E P F C (lists T)) ∧ Nonempty (Energies E P F C (lists T))

/-- A single set of input constants suffices. All multipliers are
positive, and the numerator parameter occurs only in price and the
summands. No estimate uniform in a varying k is deduced. -/
theorem momentOrders (heights : R → Height R) (lists : R → List R)
    (valid : Parameters.Valid E P) (pos : Costs.Positive C)
    (inputs : Late (InputsAt E P C heights lists)) :
    (0 < lowerFactor C ∧ 0 < coverCost P C ∧ 0 < P.i ∧ 0 < packCost P C) ∧
    (∀ v, 0 < price E P v) ∧
    Late (fun T =>
      let F := heights T
      let S := lists T
      F.T = T ∧
      lowerFactor C * countScale E P F ≤ coverCost P C * E.f P.q * (S.length:R) ∧
      ∀ v, let s := total (moment E P F v) (selected E P F S)
        lowerFactor C * target E P F ≤ coverCost P C * price E P v * total (moment E P F v) S ∧
        lowerFactor C * target E P F ≤ coverCost P C * price E P v * s ∧
        P.i * s ≤ packCost P C * price E P v * target E P F) := by
  obtain ⟨t,step⟩ := inputs
  refine ⟨constantsPositive E P C valid pos,pricePositive E P,t,fun T ht => ?_⟩
  obtain ⟨id,height,family,⟨lo⟩,⟨hi⟩⟩ := step T ht
  obtain ⟨one,count⟩ := theoremOne E P _ C valid height pos family lo
  have two := theoremTwo E P _ C valid height pos family lo hi
  exact ⟨id,count,fun v => ⟨one v,two v⟩⟩

/-! ### §1.1. The quotient and extension by positivity -/

def quotient (γ : R) : R := E.f (2*P.k*(F.n γ - F.z γ))

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem asQuotient : moment E P F P.k = quotient E P F := by
  funext γ
  unfold moment derivative quotient
  rw [← E.add, quotientLog]

/-- Reordering a larger finite list is unnecessary when a sublist
has been specified. Distinctness may be imposed on the ambient list.
In the residue application the simple-zero residue formula is an
external input. No value of the quotient at a multiple zero is used. -/
theorem extendNonnegative {xs ys : List X} (sub : xs.Sublist ys)
    (f g : X → R) (agree : ∀ x ∈ xs, f x = g x)
    (pos : ∀ y ∈ ys, 0 ≤ g y) : total f xs ≤ total g ys := by
  rw [total_congr agree]
  induction sub with
  | slnil => exact le_refl _
  | @cons xs ys x h ih =>
    have p := pos x (by simp)
    have t := ih agree (fun y hy => pos y (by simp [hy]))
    rw [total]
    grind
  | @cons_cons xs ys x h ih =>
    have t := ih (fun y hy => agree y (by simp [hy])) (fun y hy => pos y (by simp [hy]))
    rw [total,total]
    grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_map (xs : List X) (lift : X → Y) (g : Y → R) :
    total g (xs.map lift) = total (fun x => g (lift x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,total,ih,total]

/-- The height in F is one third of the final height T. The bound
ellT - F.ell ≤ gap is supplied by the comparison of the logarithms.
Here the ambient sum may consist of the simple-zero quotient terms
or the distinct-zero residue terms with their own nonnegative values.
Use X for the ambient zeros, so equal ordinates need not identify
off-line zeros. In the latter application take lift γ = 1/2 + iγ. -/
theorem quotientLower {S : List R} {all : List X} (valid : Parameters.Valid E P)
    (height : Height.Valid E F) (pos : Costs.Positive C) (family : Family E P F S)
    (data : Sampling E P F C S) (lift : R → X) (sub : (S.map lift).Sublist all)
    (g : X → R) (agree : ∀ γ ∈ S, quotient E P F γ = g (lift γ))
    (nonneg : ∀ γ ∈ all, 0 ≤ g γ)
    {T ellT gap : R} (third : T = 3*F.T) (logs : ellT-F.ell ≤ gap) :
    (∀ γ ∈ S, 0 < γ ∧ γ < T) ∧
    lowerFactor C * (T*E.f ((P.k-1)^2*ellT)) ≤
      3*E.f ((P.k-1)^2*gap) * (coverCost P C * price E P P.k) * total g all := by
  have tp := height.positive
  constructor
  · intro γ mem
    have b := (family.exactly γ).mp mem
    have := b.1
    have := b.2.1
    grind
  have h := familyLower E P F C valid height pos family data P.k
  rw [asQuotient, total_congr agree, ← total_map] at h
  have cc := constantsPositive E P C valid pos
  have m := OrderedRing.mul_le_mul_of_nonneg_left
    (extendNonnegative sub g g (fun _ _ => rfl) nonneg)
    (le_of_lt (OrderedRing.mul_pos cc.2.1 (pricePositive E P P.k)))
  have k := OrderedRing.mul_le_mul_of_nonneg_left logs (OrderedRing.sq_nonneg (a:=P.k-1))
  have logBound : E.f ((P.k-1)^2*ellT) ≤
      E.f ((P.k-1)^2*gap) * E.f ((1-P.k)^2*F.ell) := by
    rw [← E.add]
    exact E.mono (by grind)
  have bound := OrderedRing.mul_le_mul_of_nonneg_left logBound
    (le_of_lt (OrderedRing.mul_pos cc.1 tp))
  have full := OrderedRing.mul_le_mul_of_nonneg_left (le_trans h m)
    (le_of_lt (E.pos ((P.k-1)^2*gap)))
  unfold target model at full
  rw [third]
  grind

end SimpleZeroMoments

/-!
# Finite consequences of the local growth estimate

All inequalities are division-free. R can be any decidably ordered
commutative ring of the indicated kind. Logarithms, analytic bounds and
multisets of scaled distances are supplied by the written argument.
Lists count occurrences. No dependence on the parent manuscript's Lean file.
-/

namespace SimpleZeroMoments.Extra
open Std Lean.Grind
open Semiring CommSemiring
local instance {A : Type} [CommRing A] : NatCast A := Semiring.natCast

variable {R : Type} [CommRing R]

private theorem regroup (a b c d : R) :
    a * b * (c * d) = a * c * (b * d) := by
  rw [mul_assoc, mul_left_comm b c, ← mul_assoc]

private theorem collect (a b c d : R) :
    a + b + (c + d) = a + c + (b + d) := by
  rw [add_assoc, ← add_assoc b c, add_comm b c, add_assoc c b, ← add_assoc]

private theorem splitPower (a b : R) (n : Nat) :
    (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, mul_one]
  | succ n ih => rw [pow_succ, pow_succ, pow_succ, ih, regroup]

private theorem undoSub (a b : R) : a - b + b = a := by
  rw [AddCommGroup.sub_eq_add_neg, add_assoc, AddCommGroup.neg_add_cancel, add_zero]

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
  [DecidableLE R]

/- Use order projections directly so the finite proofs need no classical axioms. -/
omit [DecidableLE R] [LawfulOrderLT R] in
private theorem plus {a b c d : R} (h : a ≤ b) (g : c ≤ d) :
    a + c ≤ b + d :=
  by
    have h' := OrderedAdd.add_le_left g b
    rw [add_comm c b, add_comm d b] at h'
    exact le_trans (OrderedAdd.add_le_left h c) h'

omit [DecidableLE R] [LawfulOrderLT R] in
private theorem plusNN {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := plus ha hb
  rw [add_zero] at h
  exact h

omit [DecidableLE R] [LawfulOrderLT R] in
private theorem pad {a b : R} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := plus (Refl.refl a) hb
  rw [add_zero] at h
  exact h

omit [DecidableLE R] in
private theorem castNN (n : Nat) : (0 : R) ≤ ↑n := by
  induction n with
  | zero => rw [natCast_zero]; exact Refl.refl _
  | succ n ih => rw [natCast_succ]; exact plusNN ih OrderedRing.zero_le_one

private theorem scaleRight {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  if hc' : c ≤ 0 then
    rw [le_antisymm hc' hc, mul_zero, mul_zero]
    exact Refl.refl _
  else if h' : b ≤ a then
    rw [le_antisymm h h']
    exact Refl.refl _
  else
    exact le_of_lt (OrderedRing.mul_lt_mul_of_pos_right
      (lt_iff_le_and_not_ge.mpr ⟨h, h'⟩) (lt_iff_le_and_not_ge.mpr ⟨hc, hc'⟩))

private theorem scaleLeft {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) :
    c * a ≤ c * b := by
  rw [mul_comm c a, mul_comm c b]
  exact scaleRight h hc

private theorem timesNN {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  have h := scaleRight ha hb
  rw [zero_mul] at h
  exact h

private theorem times {a b c d : R} (h : a ≤ b) (g : c ≤ d)
    (hc : 0 ≤ c) (hb : 0 ≤ b) : a * c ≤ b * d :=
  le_trans (scaleRight h hc) (scaleLeft g hb)

private theorem positiveCancel {a b c : R} (hc : 0 < c)
    (h : a * c ≤ b * c) : a ≤ b := by
  if hab : a ≤ b then exact hab else
    have hf : b < a := lt_iff_le_and_not_ge.mpr ⟨le_of_not_ge hab, hab⟩
    exact False.elim (not_lt_of_ge h (OrderedRing.mul_lt_mul_of_pos_right hf hc))

private theorem powerNN {a : R} (ha : 0 ≤ a) (n : Nat) : 0 ≤ a ^ n := by
  induction n with
  | zero => rw [pow_zero]; exact OrderedRing.zero_le_one
  | succ n ih => rw [pow_succ]; exact timesNN ih ha

private theorem powerLE {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) :
    a ^ n ≤ b ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact Refl.refl _
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact times ih hab ha (powerNN (le_trans ha hab) n)

/-- Translation by an imaginary witness in (57). Here z, h and w
are the sizes |z|, H and |z+iu|, respectively.
The exponential weight e stays fixed. -/
theorem translatedWeight {z h w e : R} (n : Nat) (hz : 0 ≤ z) (hh : 0 ≤ h)
    (hw : 0 ≤ w) (he : 0 ≤ e) (shift : w ≤ z + h) :
    (1 + w) ^ n * e ≤ (1 + h) ^ n * ((1 + z) ^ n * e) := by
  have hp : 1 + w ≤ (1 + h) * (1 + z) := by
    calc
      _ ≤ 1 + (z + h) := plus (Refl.refl _) shift
      _ ≤ 1 + (z + h) + h * z := pad (timesNN hh hz)
      _ = _ := by
        rw [right_distrib, one_mul, left_distrib h, mul_one,
          ← add_assoc, ← add_assoc]
  rw [← mul_assoc, ← splitPower]
  exact scaleRight (powerLE (plusNN OrderedRing.zero_le_one hw) hp n) he

/- For the next estimates, u is |Z'_t(iu₀)| and d is |ζ'(ρ)|.
p, c, m denote |C_{k+1}|, |C_k|, |C_{k-1}| at the sampled height.
K is the comparison loss for c² ≤ K p m supplied by (39). -/

/-- The new test controls the maximum relative to the scaled derivative.
The lower test is on the product with the mollifier at t. -/
theorem maximumAtWitness {p c m M u D K A B η : R}
    (hp : 0 < p) (hm : 0 < m) (hu : 0 ≤ u) (hD : 0 ≤ D)
    (hM : 0 ≤ M) (hc : 0 ≤ c) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (detected : η ≤ u * M) (comp : c * c ≤ K * (p * m))
    (old : M * m ≤ B * c) (extra : D * p ≤ A * c) :
    D * η ≤ (A * B * K) * u := by
  have hmul : D * M * (p * m) ≤ (A * B * K) * (p * m) := by
    calc
      _ = D * p * (M * m) := regroup _ _ _ _
      _ ≤ A * c * (B * c) :=
        times extra old (timesNN hM (le_of_lt hm)) (timesNN hA hc)
      _ = A * B * (c * c) := regroup _ _ _ _
      _ ≤ A * B * (K * (p * m)) := scaleLeft comp (timesNN hA hB)
      _ = _ := (mul_assoc _ _ _).symm
  have hDM := positiveCancel (OrderedRing.mul_pos hp hm) hmul
  calc
    _ ≤ D * (u * M) := scaleLeft detected hD
    _ = D * M * u := by rw [mul_comm u, ← mul_assoc]
    _ ≤ _ := scaleRight hDM hu

/-- Division-free version of (57) after the maximum estimate. The factor
η on the left is absorbed into the fixed constant in the paper. -/
theorem rectangleAtZero {L d η D K z w h e value u : R} (n : Nat)
    (hL : 0 ≤ L) (hη : 0 ≤ η) (hh : 0 ≤ h) (hz : 0 ≤ z)
    (hw : 0 ≤ w) (he : 0 ≤ e) (hD : 0 ≤ D)
    (scale : d = L * u) (move : w ≤ z + h)
    (bound : value ≤ D * (w + 1) ^ n * e) (control : D * η ≤ K * u) :
    L * value * η ≤ K * (1 + h) ^ n * d * ((1 + z) ^ n * e) := by
  have aux := translatedWeight n hz hh hw he move
  have norm : value ≤ D * ((1 + h) ^ n * ((1 + z) ^ n * e)) := by
    rw [add_comm w, mul_assoc] at bound
    exact le_trans bound (scaleLeft aux hD)
  have hprod := scaleRight (scaleLeft norm hL) hη
  have hnn := timesNN (powerNN (plusNN OrderedRing.zero_le_one hh) n)
    (timesNN (powerNN (plusNN OrderedRing.zero_le_one hz) n) he)
  refine le_trans hprod ?_
  rw [mul_assoc L, mul_comm _ η, ← mul_assoc η, mul_comm η D]
  refine le_trans (scaleLeft (scaleRight control hnn) hL) ?_
  rw [scale, mul_assoc K u, mul_left_comm L K, ← mul_assoc L u,
      mul_left_comm (L * u), mul_assoc K, mul_assoc K, mul_assoc ((1 + h) ^ n)]
  exact Refl.refl _

omit [DecidableLE R] [LawfulOrderLT R] in
/-- Integer numerator form of the safety margin in the height shift.
s = TL/40. The small box has height 4s, the larger one 5s. -/
theorem verticalMargin {y u s y' : R} (hy : y ≤ (s+s)+(s+s))
    (hu : u ≤ s) (ht : y' ≤ y + u) : y' ≤ (s+s)+(s+s)+s :=
  le_trans ht (plus hy hu)

/-- Both powers lost when passing from the pointwise estimate to a disk
supremum. The disk in the weighted submean estimate costs (e · 2^n)². -/
theorem diskWeight {a b f g E : R} (n : Nat) (hb : 0 ≤ b)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hE : 0 ≤ E)
    (disk : b ≤ (1 + 1) * a) (expMove : f ≤ E * g) :
    (f * b ^ n) ^ 2 ≤ (E * (1 + 1) ^ n) ^ 2 * (g * a ^ n) ^ 2 := by
  have aux := times expMove (powerLE hb disk n) (powerNN hb n) (timesNN hE hg)
  rw [splitPower, regroup E g] at aux
  rw [← splitPower]
  exact powerLE (timesNN hf (powerNN hb n)) aux 2

/-- A list of scaled distances, repeated according to multiplicity.
The center itself is omitted. -/
def disk (u : R) : List R → List R
  | [] => []
  | x :: xs => if x ≤ u then x :: disk u xs else disk u xs

/-- Sum of the Jensen charges in a closed disk. Boundary charges vanish. -/
def logMass {A : Type} [LE A] [DecidableLE A] [Sub A] [Add A] [Zero A]
    (f : A → A) (u : A) (xs : List A) : A :=
  ((disk u xs).map (fun x => f u - f x)).sum

omit [DecidableLE R] [LawfulOrderLT R] in
private theorem charge {a b c : R} (h : a + b ≤ c) : b ≤ c - a := by
  apply (OrderedAdd.add_le_left_iff a).mpr
  rw [undoSub, add_comm b a]
  exact h

omit [LawfulOrderLT R] in
/-- General inner and outer radii. Specialize v = u+u, c = log 2
for the counting step after (58). -/
theorem jensenCount (xs : List R) (f : R → R) {u v c budget : R}
    (pos : ∀ x ∈ xs, 0 < x) (uv : u ≤ v)
    (inc : ∀ a b, 0 < a → a ≤ b → f a ≤ f b)
    (gap : f u + c ≤ f v) (J : logMass f v xs ≤ budget) :
    (↑(disk u xs).length : R) * c ≤ budget := by
  refine le_trans ?_ J
  clear J
  unfold logMass
  induction xs with
  | nil =>
    rw [disk, disk, List.map_nil, List.sum_nil, List.length_nil, natCast_zero, zero_mul]
    exact Refl.refl _
  | cons x xs ih =>
    have hx := pos x List.mem_cons_self
    have tail := ih (fun y hy => pos y (List.mem_cons_of_mem x hy))
    rw [disk, disk]
    if h : x ≤ u then
      rw [ite_eq_left h, ite_eq_left (le_trans h uv), List.length_cons,
          natCast_succ, right_distrib, one_mul, add_comm _ c,
          List.map_cons, List.sum_cons]
      have hgap := le_trans (OrderedAdd.add_le_left (inc x u hx h) c) gap
      exact plus (charge hgap) tail
    else
      rw [ite_eq_right h]
      if g : x ≤ v then
        rw [ite_eq_left g, List.map_cons, List.sum_cons, add_comm]
        have hgap := inc x v hx g
        have hn : 0 ≤ f v - f x := charge (by rw [add_zero]; exact hgap)
        exact le_trans tail (pad hn)
      else
        rw [ite_eq_right g]
        exact tail

omit [DecidableLE R] [LawfulOrderLT R] in
private theorem listCap (xs : List R) (w : R → R) (b : R)
    (hw : ∀ x ∈ xs, w x ≤ b) :
    (xs.map w).sum ≤ (↑xs.length : R) * b := by
  induction xs with
  | nil =>
    rw [List.map_nil, List.sum_nil, List.length_nil, natCast_zero, zero_mul]
    exact Refl.refl _
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, natCast_succ,
        right_distrib, one_mul, add_comm _ b]
    exact plus (hw x List.mem_cons_self)
      (ih (fun y hy => hw y (List.mem_cons_of_mem x hy)))

/-- Restrict the disk contribution to the half-open shell (l,u].
No assumption that the last shell is a complete dyadic shell. -/
def shell {A : Type} [LE A] [DecidableLE A] [Add A] [Zero A]
    (w : A → A) (l u : A) (xs : List A) : A :=
  ((disk u xs).map (fun x => if x ≤ l then 0 else w x)).sum

omit [CommRing R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem diskMem (u : R) (xs : List R) (y : R) (hy : y ∈ disk u xs) :
    y ∈ xs ∧ y ≤ u := by
  induction xs with
  | nil => rw [disk] at hy; cases hy
  | cons x xs ih =>
    rw [disk] at hy
    if h : x ≤ u then
      rw [ite_eq_left h] at hy
      cases hy with
      | head => exact ⟨List.mem_cons_self, h⟩
      | tail _ h' =>
        exact ⟨List.mem_cons_of_mem x (ih h').1, (ih h').2⟩
    else
      rw [ite_eq_right h] at hy
      exact ⟨List.mem_cons_of_mem x (ih hy).1, (ih hy).2⟩

omit [LawfulOrderLT R] in
private theorem shellCap (xs : List R) (w : R → R) {l u b : R}
    (hb : 0 ≤ b) (cap : ∀ x ∈ xs, x ≤ u → ¬x ≤ l → w x ≤ b) :
    shell w l u xs ≤ (↑(disk u xs).length : R) * b := by
  unfold shell
  apply listCap
  intro x hx
  have h := diskMem u xs x hx
  if hxl : x ≤ l then
    rw [ite_eq_left hxl]
    exact hb
  else
    rw [ite_eq_right hxl]
    exact cap x h.1 h.2 hxl

/-- Jensen data imply a weighted shell estimate. The real input for J
can be taken from (58) at v = 2u. -/
theorem jensenShell (xs : List R) (w f : R → R) {l u v c C b : R}
    (pos : ∀ x ∈ xs, 0 < x) (uv : u ≤ v)
    (inc : ∀ a d, 0 < a → a ≤ d → f a ≤ f d)
    (gap : f u + c ≤ f v) (hc : 0 < c) (J : logMass f v xs ≤ C * c)
    (hb : 0 ≤ b) (cap : ∀ x ∈ xs, x ≤ u → ¬x ≤ l → w x ≤ b) :
    shell w l u xs ≤ C * b :=
  le_trans (shellCap xs w hb cap)
    (scaleRight (positiveCancel hc (jensenCount xs f pos uv inc gap J)) hb)

/-- Sum over j = 0,...,n-1, including the empty range. -/
def layers {A : Type} [Add A] [Zero A] (w : Nat → A) : Nat → A
  | 0 => 0
  | n+1 => layers w n + w n

omit [DecidableLE R] [LawfulOrderLT R] in
private theorem telescope (w P : Nat → R) (d : R) (n : Nat)
    (step : ∀ j, j < n → w j * d + P (j+1) ≤ P j) :
    layers w n * d + P n ≤ P 0 := by
  induction n with
  | zero =>
    rw [layers, zero_mul, add_comm, add_zero]
    exact Refl.refl _
  | succ n ih =>
    rw [layers, right_distrib, add_assoc]
    exact le_trans (plus (Refl.refl _) (step n (Nat.lt_succ_self n)))
      (ih fun j hj => step j (Nat.lt_succ_of_lt hj))

omit [DecidableLE R] [LawfulOrderLT R] in
private theorem forgetTail {a b c : R} (hb : 0 ≤ b) (h : a + b ≤ c) : a ≤ c :=
  le_trans (pad hb) h

/-- Geometric bound for every finite prefix. In applications, q = 2^(1-s)
and d = 1-q. Retain the endpoint in order to check the indexing. -/
theorem geometricPrefix (w : Nat → R) (n : Nat) {q d A : R}
    (hd : 0 ≤ d) (split : d + q = 1)
    (bound : ∀ j, j < n → w j ≤ A * q ^ j) :
    layers w n * d + A * q ^ n ≤ A := by
  have h := telescope w (fun j => A * q ^ j) d n (by
    intro j hj
    refine le_trans (plus (scaleRight (bound j hj) hd) (Refl.refl _)) ?_
    rw [pow_succ, ← mul_assoc A (q ^ j), ← left_distrib, split, mul_one]
    exact Refl.refl _)
  rw [pow_zero, mul_one] at h
  exact h

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    [DecidableLE R] in
private theorem affineStep (a b q d : R) (split : d + q = 1) :
    (a + b) * (d * d) + ((a + b) * d + b) * q = a * d + b := by
  rw [← mul_assoc, right_distrib ((a + b) * d), ← add_assoc,
      ← left_distrib, split, mul_one, right_distrib, add_assoc,
      ← left_distrib b, split, mul_one]

/-- Finite arithmetico-geometric estimate with its exact endpoint.
Here a + (j+1)b models the distant zero count after scaling. -/
theorem linearPrefix (w : Nat → R) (n : Nat) {q d a b : R}
    (hd : 0 ≤ d) (split : d + q = 1)
    (bound : ∀ j, j < n → w j ≤ (a + ↑j * b + b) * q ^ j) :
    layers w n * (d*d) + ((a + ↑n * b) * d + b) * q ^ n ≤ a * d + b := by
  have h := telescope w (fun j => ((a + ↑j * b) * d + b) * q ^ j) (d*d) n (by
    intro j hj
    refine le_trans (plus (scaleRight (bound j hj) (timesNN hd hd)) (Refl.refl _)) ?_
    rw [natCast_succ, right_distrib (↑j : R) 1, one_mul, ← add_assoc a,
        pow_succ, mul_comm (q ^ j) q, ← mul_assoc _ q, mul_assoc _ (q ^ j),
        mul_comm (q ^ j) (d*d), ← mul_assoc _ (d*d), ← right_distrib, affineStep _ _ q d split]
    exact Refl.refl _)
  rw [natCast_zero, zero_mul, add_zero, pow_zero, mul_one] at h
  exact h

/-- Weighted sum inside the closed disk. -/
def inside (w : R → R) (u : R) (xs : List R) : R :=
  ((disk u xs).map w).sum

omit [LT R] [LawfulOrderLT R] [OrderedRing R] in
private theorem cutDisk (xs : List R) (w : R → R) {l u : R} (h : l ≤ u) :
    inside w l xs + shell w l u xs = inside w u xs := by
  unfold inside shell
  induction xs with
  | nil =>
    rw [disk, disk, List.map_nil, List.map_nil, List.sum_nil, add_zero]
  | cons x xs ih =>
    rw [disk, disk]
    if hxl : x ≤ l then
      rw [ite_eq_left hxl, ite_eq_left (le_trans hxl h), List.map_cons, List.map_cons,
          List.map_cons, List.sum_cons, List.sum_cons, List.sum_cons, ite_eq_left hxl,
          add_comm 0, add_zero, add_assoc, ih]
    else
      rw [ite_eq_right hxl]
      if hxu : x ≤ u then
        rw [ite_eq_left hxu, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
            ite_eq_right hxl, ← add_assoc, add_comm _ (w x), add_assoc, ih]
      else
        rw [ite_eq_right hxu]
        exact ih

def rings (xs : List R) (w : R → R) (r : Nat → R) (j : Nat) : R :=
  shell w (r j) (r (j+1)) xs

omit [LT R] [LawfulOrderLT R] [OrderedRing R] in
/-- Half-open shells partition the outer disk minus the initial disk.
Radii may coincide, so a clipped terminal layer needs no special case. -/
theorem partitionDisk (xs : List R) (w : R → R) (r : Nat → R) (n : Nat)
    (order : ∀ j, j < n → r j ≤ r (j+1)) :
    inside w (r 0) xs + layers (rings xs w r) n = inside w (r n) xs := by
  induction n with
  | zero => rw [layers, add_zero]
  | succ n ih =>
    rw [layers, ← add_assoc, ih (fun j hj => order j (Nat.lt_succ_of_lt hj))]
    exact cutDisk xs w (order n (Nat.lt_succ_self n))

/-- The near-range data use Jensen at twice the upper radius.
v is 2^(-s) in the paper. The individual comparison on each shell
only involves its lower endpoint. -/
theorem nearLayers (xs : List R) (w f : R → R) (r : Nat → R) (n : Nat)
    {B C c v d : R} (pos : ∀ x ∈ xs, 0 < x)
    (inc : ∀ a b, 0 < a → a ≤ b → f a ≤ f b)
    (gap : ∀ u, 0 < u → f u + c ≤ f (u+u)) (hc : 0 < c)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hv : 0 ≤ v) (hd : 0 ≤ d)
    (split : d + (1+1)*v = 1) (rad : ∀ j, j < n → 0 < r (j+1))
    (J : ∀ j, j < n → logMass f (r (j+1) + r (j+1)) xs ≤ C * (1+1)^j * c)
    (cap : ∀ j, j < n → ∀ x ∈ xs, x ≤ r (j+1) → ¬x ≤ r j → w x ≤ B * v^j) :
    layers (rings xs w r) n * d ≤ C * B := by
  have hq : 0 ≤ (1+1)*v := timesNN (plusNN OrderedRing.zero_le_one OrderedRing.zero_le_one) hv
  refine forgetTail (timesNN (timesNN hC hB) (powerNN hq n))
    (geometricPrefix _ _ hd split ?_)
  intro j hj
  rw [splitPower, regroup C B]
  exact jensenShell xs w f pos (pad (le_of_lt (rad j hj))) inc
    (gap _ (rad j hj)) hc (J j hj) (timesNN hB (powerNN hv j)) (cap j hj)

/-- Distant layers have a growing logarithmic factor. For scaled distances
use B = (L/4)^(-s), and C from the unit-window count.
The resulting estimate is C B (L d + 1) / d², with d = 1-2v. -/
theorem farLayers (xs : List R) (w : R → R) (r : Nat → R) (n : Nat)
    {B C L v d : R} (hB : 0 ≤ B) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hv : 0 ≤ v) (hd : 0 ≤ d) (split : d + (1+1)*v = 1)
    (count : ∀ j, j < n →
      (↑(disk (r (j+1)) xs).length : R) ≤ C * (L + ↑j + 1) * (1+1)^j)
    (cap : ∀ j, j < n → ∀ x ∈ xs, x ≤ r (j+1) → ¬x ≤ r j → w x ≤ B * v^j) :
    layers (rings xs w r) n * (d*d) ≤ C * B * (L*d + 1) := by
  have hq : 0 ≤ (1+1)*v := timesNN (plusNN OrderedRing.zero_le_one OrderedRing.zero_le_one) hv
  have hb := timesNN hC hB
  have ha := timesNN hb hL
  have htail := timesNN (plusNN (timesNN (plusNN ha (timesNN (castNN n) hb)) hd) hb)
    (powerNN hq n)
  rw [left_distrib, mul_one, ← mul_assoc (C * B) L d]
  refine forgetTail htail (linearPrefix _ _ hd split ?_)
  intro j hj
  have hbj := timesNN hB (powerNN hv j)
  refine le_trans (shellCap xs w hbj (cap j hj)) (le_trans (scaleRight (count j hj) hbj) ?_)
  rw [regroup, splitPower, mul_comm (↑j : R) (C * B), ← left_distrib,
      mul_assoc C (L + ↑j + 1), mul_comm (L + ↑j + 1) B, ← mul_assoc C B,
      left_distrib (C * B), mul_one]
  exact Refl.refl _

/-- Jensen on the core disk, with the individual bound from separation. -/
theorem coreDisk (xs : List R) (w f : R → R) {u B C c : R}
    (pos : ∀ x ∈ xs, 0 < x)
    (inc : ∀ a b, 0 < a → a ≤ b → f a ≤ f b)
    (gap : f u + c ≤ f (u+u)) (hc : 0 < c) (hu : 0 < u)
    (J : logMass f (u+u) xs ≤ C * c)
    (hB : 0 ≤ B) (cap : ∀ x ∈ xs, x ≤ u → w x ≤ B) :
    inside w u xs ≤ C * B := by
  have cnt := jensenCount xs f pos (pad (le_of_lt hu)) inc gap J
  refine le_trans (listCap _ w B ?_) (scaleRight (positiveCancel hc cnt) hB)
  intro x hx
  have h := diskMem u xs x hx
  exact cap x h.1 h.2

omit [DecidableLE R] [CommRing R] [OrderedRing R] in
private theorem strictThenWeak {a b c : R} (h : a < b) (g : b ≤ c) : a < c :=
  lt_iff_le_and_not_ge.mpr ⟨le_trans (le_of_lt h) g,
    fun h' => (lt_iff_le_and_not_ge.mp h).2 (le_trans g h')⟩

omit [DecidableLE R] in
/-- Decay from the lower radius only. The upper edge can be clipped.
For inverse real powers use w(2x) = v w(x) with v = 2^(-s). -/
theorem dyadicDecay (w : R → R) {a v x : R} (j : Nat)
    (ha : 0 < a)
    (decr : ∀ y z, 0 < y → y ≤ z → w z ≤ w y)
    (doubling : ∀ y, 0 < y → w (y+y) = w y * v)
    (h : a * (1+1)^j ≤ x) : w x ≤ w a * v^j := by
  have step (i : Nat) : a * (1+1)^(i+1) = a * (1+1)^i + a * (1+1)^i := by
    rw [pow_succ, ← mul_assoc, left_distrib, mul_one]
  have hp (i : Nat) : 0 < a * (1+1)^i := by
    induction i with
    | zero => rw [pow_zero, mul_one]; exact ha
    | succ i ih =>
      rw [step]
      exact strictThenWeak ih (pad (le_of_lt ih))
  have he (i : Nat) : w (a * (1+1)^i) = w a * v^i := by
    induction i with
    | zero => rw [pow_zero, pow_zero, mul_one, mul_one]
    | succ i ih => rw [step, doubling _ (hp i), ih, pow_succ v, mul_assoc]
  rw [← he]
  exact decr _ _ (hp j) h

/-- The finite estimate behind (59). The near radii go from 1 to L/4
and the far radii start at the *same* L/4 in scaled coordinates.
δ is the separation radius. The bounds for individual terms are
derived here from monotonicity, doubling and the lower radii. -/
theorem finiteInverseMoment (xs : List R) (w f : R → R)
    (r t : Nat → R) (n m : Nat) {δ C K L c v d : R}
    (hδ : 0 < δ) (hC : 0 ≤ C)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hv : 0 ≤ v) (hd' : 0 < d)
    (split : d + (1+1)*v = 1)
    (separated : ∀ x ∈ xs, δ ≤ x)
    (nn : ∀ x, 0 < x → 0 ≤ w x)
    (decr : ∀ y z, 0 < y → y ≤ z → w z ≤ w y)
    (doubling : ∀ y, 0 < y → w (y+y) = w y * v)
    (inc : ∀ a b, 0 < a → a ≤ b → f a ≤ f b)
    (gap : ∀ u, 0 < u → f u + c ≤ f (u+u)) (hc : 0 < c)
    (hr : ∀ j, j ≤ n → 0 < r j)
    (hr' : ∀ j, j < n → r j ≤ r (j+1))
    (ht' : ∀ j, j < m → t j ≤ t (j+1)) (join : r n = t 0)
    (J0 : logMass f (r 0 + r 0) xs ≤ C * c)
    (J : ∀ j, j < n → logMass f (r (j+1) + r (j+1)) xs ≤ C * (1+1)^j * c)
    (count : ∀ j, j < m →
      (↑(disk (t (j+1)) xs).length : R) ≤ K * (L + ↑j + 1) * (1+1)^j)
    (near : ∀ j, j < n → r 0 * (1+1)^j ≤ r j)
    (far : ∀ j, j < m → t 0 * (1+1)^j ≤ t j) :
    inside w (t m) xs * (d*d) ≤
      C * w δ * (d*d) + C * w (r 0) * d + K * w (t 0) * (L*d + 1) := by
  have hd := le_of_lt hd'
  have pos (x : R) (hx : x ∈ xs) := strictThenWeak hδ (separated x hx)
  have h0 := hr 0 (Nat.zero_le _)
  have ht : 0 < t 0 := by rw [← join]; exact hr n (Nat.le_refl n)
  have coreEst := coreDisk xs w f pos inc (gap _ h0) hc h0 J0 (nn _ hδ)
    (fun x hx _ => decr _ x hδ (separated x hx))
  have nearEst := nearLayers xs w f r n pos inc gap hc (nn _ h0) hC hv hd split
    (fun j hj => hr (j+1) hj) J (fun j hj _ _ _ hx =>
      dyadicDecay w j h0 decr doubling (le_trans (near j hj) (le_of_not_ge hx)))
  have farEst := farLayers xs w t m (nn _ ht) hK hL hv hd split count
    (fun j hj _ _ _ hx =>
      dyadicDecay w j ht decr doubling (le_trans (far j hj) (le_of_not_ge hx)))
  rw [← partitionDisk xs w t m ht', show inside w (t 0) xs = inside w (r n) xs from
        congrArg (fun a => inside w a xs) join.symm, ← partitionDisk xs w r n hr',
      right_distrib, right_distrib, ← mul_assoc (layers (rings xs w r) n)]
  exact plus (plus (scaleRight coreEst (timesNN hd hd)) (scaleRight nearEst hd)) farEst

/- Finite unfolded sums and the local-repulsion product. Each entry
represents one occurrence of a noncentral zero. -/

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    [DecidableLE R] in
private theorem reciprocalScale {a x y w b : R} (n : Nat) (units : x = b * y)
    (hx : w * x ^ n = 1) (hy : a * y ^ n = 1) :
    a = b ^ n * w := by
  rw [units, splitPower, ← mul_assoc, mul_comm w] at hx
  calc
    _ = a * (b ^ n * w * y ^ n) := by rw [hx, mul_one]
    _ = b ^ n * w * (a * y ^ n) := mul_left_comm _ _ _
    _ = b ^ n * w := by rw [hy, mul_one]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    [DecidableLE R] in
/-- The power n here is a natural number. For n = 2 this changes
L|ρ-ρ'| to |u| with b = 2πL/L_T, once RH supplies the distance identity. -/
theorem unfoldedSum (xs : List R) (w u a : R → R) (b : R) (n : Nat)
    (units : ∀ x ∈ xs, x = b * u x)
    (old : ∀ x ∈ xs, w x * x ^ n = 1)
    (new : ∀ x ∈ xs, a x * u x ^ n = 1) :
    (xs.map a).sum = b ^ n * (xs.map w).sum := by
  induction xs with
  | nil => rw [List.map_nil, List.map_nil, List.sum_nil, mul_zero]
  | cons x xs ih =>
    have h := reciprocalScale n (units x List.mem_cons_self)
      (old x List.mem_cons_self) (new x List.mem_cons_self)
    have tail := ih (fun y hy => units y (List.mem_cons_of_mem x hy))
      (fun y hy => old y (List.mem_cons_of_mem x hy))
      (fun y hy => new y (List.mem_cons_of_mem x hy))
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, h, tail, left_distrib]

/-- Product bound using only scalar exponential laws. A residual budget
is allowed. This avoids any logarithm of an infinite product. -/
theorem productBudget (xs : List R) (a E : R → R) {M : R}
    (expAdd : ∀ s t, E (s + t) = E s * E t)
    (tangent : ∀ y, 0 ≤ y → 1 + y ≤ E y)
    (nonneg : ∀ x ∈ xs, 0 ≤ a x) (bound : (xs.map a).sum ≤ M) :
    (xs.map (fun x => 1 + a x)).prod ≤ E M := by
  induction xs generalizing M with
  | nil =>
    rw [List.map_nil, List.sum_nil] at bound
    rw [List.map_nil, List.prod_nil]
    exact le_trans (pad bound) (tangent M bound)
  | cons x xs ih =>
    have hx := nonneg x List.mem_cons_self
    rw [List.map_cons, List.sum_cons] at bound
    have tail := ih (fun y hy => nonneg y (List.mem_cons_of_mem x hy)) (charge bound)
    have h1 := plusNN OrderedRing.zero_le_one hx
    rw [List.map_cons, List.prod_cons]
    refine le_trans (scaleLeft tail h1) ?_
    have sumNN : 0 ≤ (xs.map a).sum := by
      clear ih tail bound
      have hn := fun y (hy : y ∈ xs) => nonneg y (List.mem_cons_of_mem x hy)
      clear nonneg
      induction xs with
      | nil => rw [List.map_nil, List.sum_nil]; exact Refl.refl _
      | cons y ys hys =>
        rw [List.map_cons, List.sum_cons]
        exact plusNN (hn y List.mem_cons_self)
          (hys (fun z hz => hn z (List.mem_cons_of_mem y hz)))
    have hn := le_trans sumNN (charge bound)
    have hE := le_trans (plusNN OrderedRing.zero_le_one hn) (tangent _ hn)
    refine le_trans (scaleRight (tangent _ hx) hE) ?_
    rw [← expAdd, add_comm, undoSub]
    exact Refl.refl _

/-- Both readings at q = 1, with deliberately different thresholds.
Only an upper bound K for the original sum is needed. -/
theorem repulsionProduct (xs : List R) (w u a E : R → R) {b K : R}
    (hb : 0 ≤ b) (units : ∀ x ∈ xs, x = b * u x)
    (old : ∀ x ∈ xs, w x * x ^ 2 = 1)
    (new : ∀ x ∈ xs, a x * u x ^ 2 = 1)
    (nonneg : ∀ x ∈ xs, 0 ≤ a x) (bound : (xs.map w).sum ≤ K)
    (expAdd : ∀ s t, E (s + t) = E s * E t)
    (tangent : ∀ y, 0 ≤ y → 1 + y ≤ E y) :
    (xs.map a).sum ≤ b ^ 2 * K ∧
      (xs.map (fun x => 1 + a x)).prod ≤ E (b ^ 2 * K) := by
  have h := scaleLeft bound (powerNN hb 2)
  rw [← unfoldedSum xs w u a b 2 units old new] at h
  exact ⟨h, productBudget xs a E expAdd tangent nonneg h⟩

/- Finite analogue of adding just one test to the old good event.
mass x represents |C_k|² times the quadrature weight; cost x represents
|C_{k+1} D_loc|² times that same weight. No division by the density. -/

variable {X : Type}

def retained {A : Type} [LE A] [DecidableLE A] [Mul A] [Zero A]
    (good : X → Bool) (mass cost : X → A) (D : A) (x : X) : A :=
  if good x then (if cost x ≤ D * mass x then mass x else 0) else 0

omit [LawfulOrderLT R] in
private theorem payForDiscard (xs : List X) (good : X → Bool) (mass cost : X → R)
    (D : R) (hc : ∀ x ∈ xs, 0 ≤ cost x) :
    (xs.map (fun x => if good x then mass x else 0)).sum * D ≤
      (xs.map cost).sum + (xs.map (retained good mass cost D)).sum * D := by
  induction xs with
  | nil =>
    rw [List.map_nil, List.map_nil, List.map_nil, List.sum_nil, zero_mul, add_zero]
    exact Refl.refl _
  | cons x xs ih =>
    have h := hc x List.mem_cons_self
    have one : (if good x then mass x else 0) * D ≤
        cost x + retained good mass cost D x * D := by
      unfold retained
      if g : good x then
        rw [ite_eq_left g, ite_eq_left g]
        if ok : cost x ≤ D * mass x then
          rw [ite_eq_left ok, add_comm]
          exact pad h
        else
          rw [ite_eq_right ok, zero_mul, add_zero, mul_comm]
          exact le_of_not_ge ok
      else
        rw [ite_eq_right g, ite_eq_right g, zero_mul, add_zero]
        exact h
    have tail := ih (fun y hy => hc y (List.mem_cons_of_mem x hy))
    rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
        List.sum_cons, right_distrib, right_distrib, collect (cost x)]
    exact plus one tail

/-- Keep at least half a certified mass after adding the new test.
In the audit D = D₅² and target is the unnormalized p₀/8 mass. -/
theorem retainSelection (xs : List X) (good : X → Bool) (mass cost : X → R)
    {D target : R} (hD : 0 < D) (hc : ∀ x ∈ xs, 0 ≤ cost x)
    (old : target + target ≤ (xs.map (fun x => if good x then mass x else 0)).sum)
    (budget : (xs.map cost).sum ≤ target * D) :
    target ≤ (xs.map (retained good mass cost D)).sum := by
  have h := le_trans (scaleRight old (le_of_lt hD)) (payForDiscard xs good mass cost D hc)
  rw [right_distrib] at h
  have step := le_trans h (plus budget (Refl.refl _))
  rw [add_comm (target * D) ((xs.map (retained good mass cost D)).sum * D)] at step
  exact positiveCancel hD ((OrderedAdd.add_le_left_iff _).mpr step)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    [DecidableLE R] in
/-- Rotation of the three first-order terms in (41). Take A = -r p^(-σ),
a = p^(-α), b = p^(-β), e = p^(ih/L), g = p^(-ih/L).
In particular the (1,1) term changes by exactly zero. -/
theorem rotatedLinear (A a b e g : R) (conjugate : e * g = 1) :
    A * e * b + A * g * a + A * e * (A * g) =
    (A * b + A * a + A * A) + (A * b * (e - 1) + A * a * (g - 1)) := by
  have delta (x y : R) : x * y = x + x * (y - 1) := by
    calc
      _ = x * (y - 1 + 1) := by rw [undoSub]
      _ = _ := by rw [left_distrib, mul_one, add_comm]
  rw [regroup A e, conjugate, mul_one, mul_assoc A e, mul_comm e b, ← mul_assoc,
      mul_assoc A g, mul_comm g a, ← mul_assoc A a, delta (A * b) e, delta (A * a) g,
      collect, add_assoc, add_comm (A * b * (e - 1) + _), ← add_assoc]

/-- Finite prime splitting at Y in §2.3 of the audit. With t = |h|/L
and w p = 1/p, use the arc bound below Y and the chord bound above Y.
This formulation also covers empty low or high parts. -/
theorem phaseSplit (xs : List R) (w logp drift : R → R) (Y t : R)
    (wt : ∀ p ∈ xs, 0 ≤ w p)
    (arc : ∀ p ∈ xs, p ≤ Y → drift p ≤ t * logp p)
    (chord : ∀ p ∈ xs, ¬p ≤ Y → drift p ≤ 1 + 1) :
    (xs.map (fun p => drift p * w p)).sum + (1+1) * inside w Y xs ≤
      t * inside (fun p => logp p * w p) Y xs + (1+1) * (xs.map w).sum := by
  unfold inside
  induction xs with
  | nil =>
    rw [disk, List.map_nil, List.map_nil, List.map_nil, List.sum_nil, mul_zero, mul_zero]
    exact Refl.refl _
  | cons p xs ih =>
    have tail := ih (fun q h => wt q (List.mem_cons_of_mem p h))
      (fun q h => arc q (List.mem_cons_of_mem p h))
      (fun q h => chord q (List.mem_cons_of_mem p h))
    have hp := wt p List.mem_cons_self
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, disk]
    if h : p ≤ Y then
      rw [ite_eq_left h, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
          left_distrib, left_distrib, left_distrib, collect, collect (t * _),
          ← mul_assoc t (logp p)]
      exact plus (plus (scaleRight (arc p List.mem_cons_self h) hp) (Refl.refl _)) tail
    else
      rw [ite_eq_right h, left_distrib (1+1), add_assoc, ← add_assoc (t * _),
          add_comm (t * _) ((1+1) * w p), add_assoc ((1+1) * w p)]
      exact plus (scaleRight (chord p List.mem_cons_self h) hp) tail

/- Exact small checks on the definitions, using the identity in place of
a logarithm to isolate the combinatorics of endpoint charges. -/
private theorem endpointChecks :
    disk (3 : Int) [1, 2, 2, 3, 4] = [1, 2, 2, 3] ∧
    logMass id (4 : Int) [1, 2, 2, 3, 4, 5] = 8 ∧
    shell id (1 : Int) 3 [1, 2, 2, 3, 4] = 7 ∧
    shell id (3 : Int) 3 [1, 2, 2, 3, 4] = 0 ∧
    layers (fun _ => (7 : Int)) 0 = 0 ∧
    retained (fun _ => true) id (fun _ => (6 : Int)) 2 3 = 3 ∧
    retained (fun _ => true) id (fun _ => (7 : Int)) 2 3 = 0 ∧
    retained (fun _ => true) id (fun _ => (1 : Int)) 2 0 = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end SimpleZeroMoments.Extra
