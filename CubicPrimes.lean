import Init

/-!
Exact parts of "Exceptional primes and rigidity for binary cubic forms".
The count of a type is bounded by coding its elements injectively into a finite
interval. The types need not come with enumerations, or even be known finite.
External estimates are hypotheses of theorems, never declarations of axioms.
-/

namespace CubicPrimes
open Lean.Grind

/-- An upper bound on the number of objects, including the empty case. -/
def Fits (α : Type) (n : Nat) : Prop :=
  ∃ f : α → Fin n, ∀ x y, f x = f y → x = y

namespace Fits
variable {α β : Type} {m n : Nat}

theorem fin (n : Nat) : Fits (Fin n) n := ⟨id, fun _ _ h => h⟩

theorem pull (h : Fits β n) (f : α → β) (inj : ∀ x y, f x = f y → x = y) :
    Fits α n := by
  obtain ⟨g, hg⟩ := h
  exact ⟨fun x => g (f x), fun x y e => inj x y (hg _ _ e)⟩

theorem enlarge (h : Fits α m) (hm : m ≤ n) : Fits α n := by
  obtain ⟨f, hf⟩ := h
  exact ⟨fun x => ⟨(f x).val, Nat.lt_of_lt_of_le (f x).isLt hm⟩,
    fun x y e => hf x y (Fin.ext (congrArg (@Fin.val n) e))⟩

theorem one (h : ∀ x y : α, x = y) : Fits α 1 := ⟨fun _ => 0, fun x y _ => h x y⟩

-- The first coordinate chooses a block of n consecutive positions.
private theorem grid (m n : Nat) : Fits (Fin m × Fin n) (m*n) := by
  have stop (i : Fin m) (j : Fin n) : i.val*n+j.val < (i.val+1)*n := by
    rw [Nat.succ_mul]
    omega
  have inc {i k : Fin m} (h : i.val < k.val) (j l : Fin n) :
      i.val*n+j.val < k.val*n+l.val :=
    Nat.lt_of_lt_of_le (stop i j)
      (Nat.le_trans (Nat.mul_le_mul_right n h) (Nat.le_add_right _ _))
  refine ⟨fun p => ⟨p.1.val*n+p.2.val, Nat.lt_of_lt_of_le (stop p.1 p.2)
    (Nat.mul_le_mul_right n p.1.isLt)⟩, ?_⟩
  rintro ⟨i,j⟩ ⟨k,l⟩ e
  have eq : i.val*n+j.val = k.val*n+l.val := congrArg Fin.val e
  have ik : i = k := by
    rcases Nat.lt_trichotomy i.val k.val with h|h|h
    · exact False.elim ((Nat.ne_of_lt (inc h j l)) eq)
    · exact Fin.ext h
    · exact False.elim ((Nat.ne_of_lt (inc h l j)) eq.symm)
  subst k
  exact congrArg (Prod.mk i) (Fin.ext (Nat.add_left_cancel eq))

theorem prod (ha : Fits α m) (hb : Fits β n) : Fits (α × β) (m*n) := by
  obtain ⟨f,hf⟩ := ha
  obtain ⟨g,hg⟩ := hb
  exact (grid m n).pull (fun p => (f p.1, g p.2)) fun _ _ e =>
    Prod.ext (hf _ _ (congrArg Prod.fst e)) (hg _ _ (congrArg Prod.snd e))

/-- Choose a separate code within each fiber. There is no independence
assumption about the objects counted by the two bounds. -/
theorem fibers (f : α → β) (h : Fits β m)
    (hf : ∀ b, Fits {x // f x = b} n) : Fits α (m*n) := by
  let g := fun b => Classical.choose (hf b)
  refine (h.prod (fin n)).pull (fun x => (f x, g (f x) ⟨x,rfl⟩)) ?_
  intro x y eq
  have ex : f x = f y := congrArg Prod.fst eq
  have eg : g (f x) ⟨x,rfl⟩ = g (f y) ⟨y,rfl⟩ := congrArg Prod.snd eq
  have aux (b c : β) (p : f x = b) (q : f y = c) (e : b = c)
      (k : g b ⟨x,p⟩ = g c ⟨y,q⟩) : x = y := by
    cases e
    exact congrArg Subtype.val (Classical.choose_spec (hf b) ⟨x,p⟩ ⟨y,q⟩ k)
  exact aux _ _ rfl rfl ex eg

theorem split (P : α → Prop) (hp : Fits {x // P x} m)
    (hn : Fits {x // ¬ P x} n) : Fits α (m+n) := by
  classical
  obtain ⟨f,hf⟩ := hp
  obtain ⟨g,hg⟩ := hn
  let code : α → Fin (m+n) := fun x =>
    if h : P x then ⟨(f ⟨x,h⟩).val, by omega⟩
    else ⟨m + (g ⟨x,h⟩).val, by omega⟩
  refine ⟨code, fun x y e => ?_⟩
  have t := congrArg Fin.val e
  unfold code at t
  split at t <;> split at t <;> simp only at t
  · exact congrArg Subtype.val (hf _ _ (Fin.ext t))
  · omega
  · omega
  · exact congrArg Subtype.val (hg _ _ (Fin.ext (Nat.add_left_cancel t)))

end Fits

/-! ## The local obstruction in Section 2 -/

-- In Smith coordinates the first two terms can be read from F at
-- (q^a s,t), the last two from G at (s,q^b t). This avoids subtracting
-- valuations of zero coefficients or zero coordinates.
theorem square_divides_mixed {R : Type} [CommRing R] (q A B C D s t : R)
    (a b : Nat) :
    ∃ k, A * (q^(a+1)*s)^3 + B * (q^(a+1)*s)^2*t +
         C * s*(q^(b+1)*t)^2 + D*(q^(b+1)*t)^3 = q^2*k := by
  refine ⟨A*q*(q^a*s)^3 + B*(q^a*s)^2*t + C*s*(q^b*t)^2 + D*q*(q^b*t)^3, ?_⟩
  rw [Semiring.pow_succ, Semiring.pow_succ q b]
  grind

theorem equal_discriminant_exponents (i j : Int) (sum : i+j = 0)
    (noMixed : ¬ (i < 0 ∧ 0 < j) ∧ ¬ (j < 0 ∧ 0 < i)) : i = 0 ∧ j = 0 := by
  omega

/-! ## Linear factors, content and discriminants -/

section Polynomials
variable {R : Type} [CommRing R]

def cubic (a b c d x y : R) := a*x^3 + b*x^2*y + c*x*y^2 + d*y^3
def disc (a b c d : R) := b^2*c^2 - 4*a*c^3 - 4*b^3*d - 27*a^2*d^2 + 18*a*b*c*d
def det (a b c d : R) := a*d - b*c

theorem product_rows (a b c d e f x y : R) :
    (a*x+b*y)*(c*x+d*y)*(e*x+f*y) =
    cubic (a*c*e) (a*c*f+a*d*e+b*c*e) (a*d*f+b*c*f+b*d*e) (b*d*f) x y := by
  unfold cubic
  grind

-- The identity is polynomial, so singular reductions need no exception.
theorem product_disc (a b c d e f : R) :
    disc (a*c*e) (a*c*f+a*d*e+b*c*e) (a*d*f+b*c*f+b*d*e) (b*d*f) =
      (det a b c d * det c d e f * det e f a b)^2 := by
  unfold disc det
  grind

theorem minors_on_plane {a b c d e f : R} (x : a+c+e = 0) (y : b+d+f = 0) :
    det c d e f = det a b c d ∧ det e f a b = det a b c d ∧
    disc (a*c*e) (a*c*f+a*d*e+b*c*e) (a*d*f+b*c*f+b*d*e) (b*d*f) =
      (det a b c d)^6 := by
  rw [product_disc]
  unfold det
  have h : c*f-d*e = a*d-b*c := by grind
  have k : e*b-f*a = a*d-b*c := by grind
  rw [h,k]
  grind

theorem minor_substitution (a b c d u v w z : R) :
    det (a*u+b*w) (a*v+b*z) (c*u+d*w) (c*v+d*z) = det a b c d * det u v w z := by
  unfold det
  grind

theorem sixth_power (a b c d e f u v w z : R) :
    (det (a*u+b*w) (a*v+b*z) (c*u+d*w) (c*v+d*z) *
     det (c*u+d*w) (c*v+d*z) (e*u+f*w) (e*v+f*z) *
     det (e*u+f*w) (e*v+f*z) (a*u+b*w) (a*v+b*z))^2 =
    (det u v w z)^6 * (det a b c d * det c d e f * det e f a b)^2 := by
  rw [minor_substitution,minor_substitution,minor_substitution]
  grind

-- At a point with both images integral the first coordinate is q^(a+1)s.
-- Only the two indicated coefficient comparisons from the substitution
-- are needed. The proof does not divide by q or by any coefficient.
theorem smith_obstruction (q A B C D c d s t : R) (a b : Nat)
    (third : C*q^(a+1) = c*(q^(b+1))^2) (last : D = d*(q^(b+1))^3) :
    ∃ k, cubic A B C D (q^(a+1)*s) t = q^2*k := by
  obtain ⟨k,e⟩ := square_divides_mixed q A B c d s t a b
  refine ⟨k,?_⟩
  rw [← e]
  unfold cubic
  rw [← Semiring.mul_assoc C,third,last]
  grind

end Polynomials

-- In the composition series over the algebraic closure of the residue
-- field each linear factor is nonzero. It is the coefficients of the
-- product that matter, even when every residue-field value is zero.
theorem coefficient_content {K : Type} [Field K] (a b c d e f : K)
    (x : a ≠ 0 ∨ b ≠ 0) (y : c ≠ 0 ∨ d ≠ 0) (z : e ≠ 0 ∨ f ≠ 0) :
    a*c*e ≠ 0 ∨ a*c*f+a*d*e+b*c*e ≠ 0 ∨
    a*d*f+b*c*f+b*d*e ≠ 0 ∨ b*d*f ≠ 0 := by
  by_cases ha : a = 0 <;> by_cases hc : c = 0 <;> by_cases he : e = 0 <;> grind

/-! ## Trace equations and the six directed edges (Sections 2 and 4) -/

-- Only the indicated operations of the cyclic action are needed. In the
-- application K is the given cyclic cubic field and s acts by a generator.
structure Rotation (K : Type) [Field K] where
  s : K → K
  add : ∀ a b, s (a+b) = s a + s b
  mul : ∀ a b, s (a*b) = s a * s b
  cycle : ∀ a, s (s (s a)) = a

namespace Rotation
variable {K : Type} [Field K] (r : Rotation K)

def tr (x : K) := x + r.s x + r.s (r.s x)
def norm (x : K) := x * r.s x * r.s (r.s x)
def fwd (u v : K) := u * r.s v
def rev (u v : K) := u * r.s (r.s v)
def orbit (a x : K) := x = a ∨ x = r.s a ∨ x = r.s (r.s a)

theorem zero : r.s 0 = 0 := by have := r.add 0 0; grind

theorem nonzero {x : K} (h : x ≠ 0) : r.s x ≠ 0 := by
  intro e
  have := r.cycle x
  rw [e, r.zero, r.zero] at this
  exact h this.symm

theorem tr_add (x y : K) : r.tr (x+y) = r.tr x + r.tr y := by
  simp only [tr, r.add]
  grind

theorem tr_shift (x : K) : r.tr (r.s x) = r.tr x := by
  unfold tr
  rw [r.cycle]
  grind

theorem orbit_trace {a x : K} (h : r.orbit a x) : r.tr x = r.tr a := by
  rcases h with h|h|h <;> rw [h] <;> simp only [r.tr_shift]

theorem norm_mul (x y : K) : r.norm (x*y) = r.norm x * r.norm y := by
  simp only [norm, r.mul]
  grind

theorem norm_shift (x : K) : r.norm (r.s x) = r.norm x := by
  unfold norm
  rw [r.cycle]
  grind

theorem norm_ne {x : K} (h : x ≠ 0) : r.norm x ≠ 0 := by
  have h1 := r.nonzero h
  have h2 := r.nonzero h1
  unfold norm
  grind

-- Eliminating the third coordinate from both rows leaves a single
-- nontrivial equation on the trace plane. Two possible columns therefore
-- have proportional first and second coordinates.
theorem trace_line {u z w : K} (hu : r.s u ≠ u)
    (hz : r.tr z = 0) (huz : r.tr (u*z) = 0)
    (hw : r.tr w = 0) (huw : r.tr (u*w) = 0) :
    z*r.s w = w*r.s z := by
  simp only [tr, r.mul] at hz huz hw huw
  have h : (r.s u - u) * (z*r.s w - w*r.s z) = 0 := by grind
  grind

theorem fixed_ratio {z w : K} (hw : w ≠ 0) (h : z*r.s w = w*r.s z) :
    r.s (z/w) = z/w := by
  have hs := r.nonzero hw
  have e : z/w*w = z := by grind
  have t := congrArg r.s e
  rw [r.mul] at t
  grind

-- The determinant identity is proved with its signs before doing any
-- division. The first entry of the common null column is nonzero.
theorem determinant {u v z : K} (nz : z ≠ 0)
    (hz : r.tr z = 0) (hu : r.tr (u*z) = 0) (hv : r.tr (v*z) = 0) :
    r.tr (r.fwd u v) = r.tr (r.rev u v) := by
  simp only [tr, fwd, rev, r.mul, r.cycle] at hz hu hv ⊢
  grind

-- The last inequality is the cleared version of saying that u/v is
-- not fixed. These are precisely the three exclusions used for the edges.
structure Unrelated (u v : K) : Prop where
  nu : u ≠ 0
  nv : v ≠ 0
  left : r.s u ≠ u
  right : r.s v ≠ v
  mixed : u*r.s v ≠ v*r.s u

theorem distinct_edges {u v : K} (h : r.Unrelated u v) {x y : K}
    (hx : r.orbit (r.fwd u v) x) (hy : r.orbit (r.rev u v) y) : x ≠ y := by
  have nu := h.nu
  have nv := h.nv
  have sv := r.nonzero nv
  have left := h.left
  have right := h.right
  have mix := h.mixed
  have du : r.s (r.s u) ≠ u := by
    intro e
    have t := congrArg r.s e
    rw [r.cycle] at t
    exact left t.symm
  have dv : r.s v ≠ r.s (r.s v) := by
    intro e
    have t := congrArg (fun a => r.s (r.s a)) e
    simp only [r.cycle] at t
    exact right t.symm
  -- Check the three edges opposite the first, then rotate both sides.
  have base : ¬ r.orbit (r.rev u v) (r.fwd u v) := by
    simp only [orbit, fwd, rev, r.mul, r.cycle]
    grind
  have shift {a b : K} (e : r.orbit a b) : r.orbit a (r.s b) := by
    rcases e with e|e|e <;> simp only [orbit, e, r.cycle] <;> grind
  intro eq
  subst y
  rcases hx with e|e|e
  · exact base (e ▸ hy)
  · have s := shift (shift hy)
    rw [e, r.cycle] at s
    exact base s
  · have s := shift hy
    rw [e, r.cycle] at s
    exact base s

variable [IsCharP K 0]

-- Each of the six products has the same nonzero norm. In odd degree
-- negation changes that norm, ruling out opposite products even when
-- their traces vanish.
theorem not_opposite {u v x y : K} (h : r.Unrelated u v)
    (hx : r.orbit (r.fwd u v) x ∨ r.orbit (r.rev u v) x)
    (hy : r.orbit (r.fwd u v) y ∨ r.orbit (r.rev u v) y) : x + y ≠ 0 := by
  have common (w : K) (hw : r.orbit (r.fwd u v) w ∨ r.orbit (r.rev u v) w) :
      r.norm w = r.norm u * r.norm v := by
    rcases hw with (e|e|e)|(e|e|e) <;>
      simp only [e, fwd, rev, r.norm_shift, r.norm_mul]
  have nz := r.norm_ne h.nu
  have mz := r.norm_ne h.nv
  intro e
  have e1 := congrArg r.s e
  rw [r.add, r.zero] at e1
  have e2 := congrArg r.s e1
  rw [r.add, r.zero] at e2
  have neg : r.norm x + r.norm y = 0 := by unfold norm; grind
  rw [common x hx, common y hy] at neg
  grind

/-- The five entries are the first three positive products and the
first two products on the other side, all divided by the sixth product.
The two minus signs are in the equation, not in the entries. -/
structure Five (L : Type) where
  a : L
  b : L
  c : L
  d : L
  e : L

def pick (i : Bool) (a : K) : K := if i then a else 0

def Regular (w : Five K) : Prop :=
  w.a + w.b + w.c - w.d - w.e = 1 ∧
  ∀ i j k l m : Bool,
    pick i w.a + pick j w.b + pick k w.c = pick l w.d + pick m w.e →
    i = false ∧ j = false ∧ k = false ∧ l = false ∧ m = false

def normalized (a b : K) : Five K :=
  let t := r.s (r.s b)
  ⟨a/t, r.s a/t, r.s (r.s a)/t, b/t, r.s b/t⟩

-- A selection of three conjugates is empty, a singleton, the complement
-- of a singleton, or full. Record its trace as well as its sum.
omit [IsCharP K 0] in
private theorem choose_three (a : K) (i j k : Bool) :
    let w := pick i a + pick j (r.s a) + pick k (r.s (r.s a))
    let t := r.tr a
    (w = 0 ∧ r.tr w = 0 ∧ i = false ∧ j = false ∧ k = false) ∨
    (r.orbit a w ∧ r.tr w = t) ∨
    (r.orbit a (t-w) ∧ r.tr w = t+t) ∨
    (w = t ∧ r.tr w = t+t+t ∧ k = true) := by
  have z : r.tr 0 = 0 := by simp only [tr, r.zero]; grind
  cases i <;> cases j <;> cases k <;>
    simp only [pick, ↓reduceIte, Bool.false_eq_true,
      r.tr_add, r.tr_shift, z, orbit] <;>
    unfold tr <;> grind

-- This is where the equal sums of the two cycles are essential.
-- A zero signed subsum has the same number of terms on each side if
-- the common trace is nonzero. For one term the two products coincide.
-- For two terms their omitted products coincide. Both are impossible.
theorem no_subsum {a b : K} (balance : r.tr a = r.tr b) (ht : r.tr a ≠ 0)
    (apart : ∀ {x y}, r.orbit a x → r.orbit b y → x ≠ y)
    (i j k l m : Bool)
    (e : pick i a + pick j (r.s a) + pick k (r.s (r.s a)) =
         pick l b + pick m (r.s b)) :
    i = false ∧ j = false ∧ k = false ∧ l = false ∧ m = false := by
  have p := r.choose_three a i j k
  have q := r.choose_three b l m false
  dsimp only at p q
  simp only [pick, Bool.false_eq_true, ↓reduceIte, Semiring.add_zero] at q
  rw [← balance] at q
  unfold pick at p e
  rw [e] at p
  rcases p with p|p|p|p <;> rcases q with q|q|q|q
  all_goals first
    | exact False.elim (apart p.1 q.1 rfl)
    | grind

private theorem scale_pick (i : Bool) (a t : K) (h : t ≠ 0) :
    pick i (a/t) * t = pick i a := by
  cases i <;> simp only [pick, Bool.false_eq_true, ↓reduceIte] <;> grind

theorem regular {a b : K} (balance : r.tr a = r.tr b) (ht : r.tr a ≠ 0)
    (hb : b ≠ 0) (apart : ∀ {x y}, r.orbit a x → r.orbit b y → x ≠ y) :
    Regular (r.normalized a b) := by
  have nz := r.nonzero (r.nonzero hb)
  simp only [Regular, normalized]
  constructor
  · unfold tr at balance
    grind
  · intro i j k l m h
    apply r.no_subsum balance ht apart
    have t := congrArg (fun x => x * r.s (r.s b)) h
    simp only [Semiring.right_distrib, scale_pick _ _ _ nz] at t
    exact t

-- In the other case the two *whole* sides are trace-zero elements.
-- Thus there is no factor for choosing a partition into triples.
theorem alternative {u v z : K} (h : r.Unrelated u v)
    (nz : z ≠ 0) (hz : r.tr z = 0) (hu : r.tr (u*z) = 0) (hv : r.tr (v*z) = 0) :
    Regular (r.normalized (r.fwd u v) (r.rev u v)) ∨
    (r.tr (r.fwd u v) = 0 ∧ r.tr (r.rev u v) = 0) := by
  have e := r.determinant nz hz hu hv
  by_cases t : r.tr (r.fwd u v) = 0
  · exact .inr ⟨t,e ▸ t⟩
  · have nu := h.nu
    have sv := r.nonzero (r.nonzero h.nv)
    have nb : r.rev u v ≠ 0 := by unfold rev; grind
    exact .inl (r.regular e t nb (r.distinct_edges h))

end Rotation

section Order
open OrderedRing
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

theorem cube_injective {x y : R} (h : x^3 = y^3) : x = y := by
  by_cases e : x = y
  · exact e
  have ne : x-y ≠ 0 := by grind
  have p := sq_pos ne
  have q : 0 ≤ (x+y)^2 := sq_nonneg
  have zero : (x-y)*((x-y)^2 + 3*(x+y)^2) = 0 := by grind
  have bad : (x-y)^2 + 3*(x+y)^2 = 0 := by grind
  grind
end Order

namespace Rotation
variable {K : Type} [Field K] (r : Rotation K)

-- A fixed conjugate ratio and a fixed norm determine the element, since
-- the quotient of two candidates is fixed and its cube is one.
theorem recover {x y : K} (cube : ∀ a b : K, a^3 = b^3 → a = b)
    (ny : y ≠ 0) (n : r.norm x = r.norm y) (e : x*r.s y = y*r.s x) : x = y := by
  have f := r.fixed_ratio ny e
  have a : x/y*y = x := by grind
  have b := r.norm_mul (x/y) y
  rw [a, n] at b
  have c : r.norm (x/y) = (x/y)^3 := by
    unfold norm
    rw [f, f]
    grind
  rw [c] at b
  have ne := r.norm_ne ny
  have one := cube (x/y) 1 (by grind)
  grind

theorem recover_right {u v w t : K} (cube : ∀ a b : K, a^3 = b^3 → a = b)
    (nu : u ≠ 0) (nw : w ≠ 0) (nt : t ≠ 0) (n : r.norm v = r.norm t)
    (e : r.fwd u v * r.rev w t = r.fwd w t * r.rev u v) : v = t := by
  unfold fwd rev at e
  have s : r.s v * r.s (r.s t) = r.s t * r.s (r.s v) := by grind
  have h := congrArg (fun x => r.s (r.s x)) s
  simp only [r.mul, r.cycle] at h
  exact r.recover cube nt n h

theorem recover_split {u v w t : K} (cube : ∀ a b : K, a^3 = b^3 → a = b)
    (nu : u ≠ 0) (nw : w ≠ 0) (nt : t ≠ 0) (n : r.norm v = r.norm t)
    (ha : r.fwd u v = r.fwd w t) (hb : r.rev u v = r.rev w t) :
    u = w ∧ v = t := by
  have vt := r.recover_right cube nu nw nt n (by rw [ha,hb])
  have st := r.nonzero nt
  unfold fwd at ha
  exact ⟨by rw [vt] at ha; grind, vt⟩

private theorem cross {a b c d x y : K} (nx : x ≠ 0) (ny : y ≠ 0)
    (ha : a/x = c/y) (hb : b/x = d/y) : a*d = c*b := by
  have ac : a*y = c*x := by grind
  have bd : b*y = d*x := by grind
  grind

-- Equal normalized tuples determine a ratio with a common source
-- (first and fourth entries), and one with a common target (first
-- entry and the divisor). There is no need for an injective unit map.
theorem recover_regular {u v w t : K} (cube : ∀ a b : K, a^3 = b^3 → a = b)
    (nu : u ≠ 0) (nv : v ≠ 0) (nw : w ≠ 0) (nt : t ≠ 0)
    (n : r.norm v = r.norm t) (m : r.norm u = r.norm w)
    (e : r.normalized (r.fwd u v) (r.rev u v) =
         r.normalized (r.fwd w t) (r.rev w t)) :
    u = w ∧ v = t := by
  have ha := congrArg Five.a e
  have hb := congrArg Five.d e
  simp only [normalized] at ha hb
  have sv := r.nonzero nv
  have st := r.nonzero nt
  have dx : r.s (r.s (r.rev u v)) ≠ 0 := by
    simp only [rev, r.mul, r.cycle]
    have := r.nonzero (r.nonzero nu)
    grind
  have dy : r.s (r.s (r.rev w t)) ≠ 0 := by
    simp only [rev, r.mul, r.cycle]
    have := r.nonzero (r.nonzero nw)
    grind
  have vt := r.recover_right cube nu nw nt n (cross dx dy ha hb)
  have h : r.fwd u v * r.s (r.s (r.rev w t)) =
      r.fwd w t * r.s (r.s (r.rev u v)) := by grind
  simp only [fwd, rev, r.mul, r.cycle] at h
  have uw : u*r.s (r.s w) = w*r.s (r.s u) := by grind
  have p := congrArg r.s uw
  simp only [r.mul, r.cycle] at p
  exact ⟨r.recover cube nw m (by grind), vt⟩

def tuple (u v : K) := r.normalized (r.fwd u v) (r.rev u v)

def Five.times (x y : Five K) : Five K :=
  ⟨x.a*y.a, x.b*y.b, x.c*y.c, x.d*y.d, x.e*y.e⟩

-- This identity separates the fixed coset representatives from the
-- variable units. It also gives multiplicativity on the unit pairs.
theorem tuple_mul (u v w t : K) :
    r.tuple (u*w) (v*t) = (r.tuple u v).times (r.tuple w t) := by
  have f : r.fwd (u*w) (v*t) = r.fwd u v * r.fwd w t := by
    simp only [fwd, r.mul]
    grind
  have b : r.rev (u*w) (v*t) = r.rev u v * r.rev w t := by
    simp only [rev, r.mul]
    grind
  simp only [tuple, f, b, normalized, Five.times, r.mul, Field.div_eq_mul_inv,
    Field.inv_mul]
  congr 1 <;> grind

variable [IsCharP K 0]

/-- For a single alignment, the data track ordered triples, not just
their primes. The hypotheses on the two images count values only.
They do not already bound the number of triples in their fibers. -/
theorem aligned_triples {α : Type} {A C : Nat}
    (cube : ∀ a b : K, a^3 = b^3 → a = b) (u v z : α → K)
    (irr : ∀ x, r.Unrelated (u x) (v x))
    (traces : ∀ x, z x ≠ 0 ∧ r.tr (z x) = 0 ∧
      r.tr (u x*z x) = 0 ∧ r.tr (v x*z x) = 0)
    (norms : ∀ x y, r.norm (u x) = r.norm (u y) ∧ r.norm (v x) = r.norm (v y))
    (unique : ∀ x y, u x = u y → v x = v y → x = y)
    (ess : Fits {w // Regular w ∧ ∃ x, r.tuple (u x) (v x) = w} A)
    (forward : Fits {a // r.tr a = 0 ∧ ∃ x, r.fwd (u x) (v x) = a} C)
    (backward : Fits {b // r.tr b = 0 ∧ ∃ x, r.rev (u x) (v x) = b} C) :
    Fits α (A + C^2) := by
  rw [Nat.pow_two]
  apply Fits.split (fun x => Regular (r.tuple (u x) (v x)))
  · refine ess.pull (fun x => ⟨_,x.property,x.val,rfl⟩) ?_
    intro x y eq
    obtain ⟨p,q⟩ := r.recover_regular cube (irr x.val).nu (irr x.val).nv
      (irr y.val).nu (irr y.val).nv (norms x.val y.val).2 (norms x.val y.val).1
      (congrArg Subtype.val eq)
    exact Subtype.ext (unique _ _ p q)
  · have both (x : {x // ¬ Regular (r.tuple (u x) (v x))}) :
        r.tr (r.fwd (u x.val) (v x.val)) = 0 ∧
        r.tr (r.rev (u x.val) (v x.val)) = 0 := by
      obtain ⟨nz,p,q,t⟩ := traces x.val
      exact (r.alternative (irr x.val) nz p q t).resolve_left x.property
    refine (forward.prod backward).pull
      (fun x => (⟨_,(both x).1,x.val,rfl⟩,⟨_,(both x).2,x.val,rfl⟩)) ?_
    intro x y eq
    obtain ⟨p,q⟩ := r.recover_split cube (irr x.val).nu (irr y.val).nu
      (irr y.val).nv (norms x.val y.val).2
      (congrArg (fun p => p.1.val) eq) (congrArg (fun p => p.2.val) eq)
    exact Subtype.ext (unique _ _ p q)

end Rotation

-- The rank and the exponential estimate themselves are external to
-- this file. This is the integer exponent in A(5,4), before exp.
def essExponent (n rank : Nat) := (6*n)^(3*n)*(rank+1)

theorem ess_exponent : essExponent 5 4 = 71744535000000000000000 := by decide

theorem triple_bound {α : Type} {A C : Nat} (alignment : α → Fin 9)
    (cost : ∀ i, Fits {x // alignment x = i} (A + C^2)) :
    Fits α (9 * (A + C^2)) :=
  Fits.fibers alignment (Fits.fin 9) cost

/-! ## Finite packing for the logarithms and the small generators -/

section Quantitative
open OrderedRing
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] {α : Type}

-- Cutting at consecutive thresholds works with a closed left end.
-- The final strict inequality is what protects points on the far edge.
theorem interval_code (B : Nat → R) (x : R) (n : Nat)
    (lo : B 0 ≤ x) (hi : x < B n) :
    ∃ i : Fin n, B i.val ≤ x ∧ x < B (i.val+1) := by
  induction n with
  | zero => grind
  | succ n ih =>
    by_cases h : x < B n
    · obtain ⟨i,a,b⟩ := ih h
      exact ⟨⟨i.val,by omega⟩,a,b⟩
    · exact ⟨⟨n,Nat.lt_succ_self n⟩,show B n ≤ x by grind,hi⟩

def Small (d x : R) := -d < x ∧ x < d

theorem square_packing (x y : α → R) (d : R) (n : Nat)
    (box : ∀ a, (0 ≤ x a ∧ x a < (n : R)*d) ∧ (0 ≤ y a ∧ y a < (n : R)*d))
    (close : ∀ a b, Small d (x a - x b) → Small d (y a - y b) → a = b) :
    Fits α (n^2) := by
  have cell (t : R) (ht : 0 ≤ t ∧ t < (n : R)*d) :
      ∃ i : Fin n, (i.val : R)*d ≤ t ∧ t < (i.val : R)*d+d := by
    obtain ⟨i,u,v⟩ := interval_code (fun k => (k : R)*d) t n (by grind) ht.2
    exact ⟨i,u,by rw [Semiring.natCast_succ] at v; grind⟩
  have cells (a : α) := And.intro (cell _ (box a).1) (cell _ (box a).2)
  let f := fun a => Classical.choose (cells a).1
  let g := fun a => Classical.choose (cells a).2
  have spec (a : α) :
      ((f a).val : R)*d ≤ x a ∧ x a < ((f a).val : R)*d+d ∧
      ((g a).val : R)*d ≤ y a ∧ y a < ((g a).val : R)*d+d :=
    ⟨(Classical.choose_spec (cells a).1).1, (Classical.choose_spec (cells a).1).2,
      Classical.choose_spec (cells a).2⟩
  rw [Nat.pow_two]
  refine ((Fits.fin n).prod (Fits.fin n)).pull (fun a => (f a,g a)) ?_
  intro a b e
  have ha := spec a
  have hb := spec b
  have ef : f a = f b := congrArg Prod.fst e
  have eg : g a = g b := congrArg Prod.snd e
  rw [ef, eg] at ha
  apply close <;> unfold Small <;> grind

theorem unit_spacing {D l radius : R} (disc : D ≤ 7*l + 6*radius)
    (unit : l ≤ 2*radius) : D ≤ 20*radius := by grind

def Far (r x : R) := x ≤ -r ∨ r ≤ x

-- A centered coordinate is the difference of two row logarithms.
theorem log_difference {a b L : R}
    (ha : -(2000*L) ≤ a ∧ a ≤ 2000*L) (hb : -(2000*L) ≤ b ∧ b ≤ 2000*L) :
    -(4000*L) ≤ a-b ∧ a-b ≤ 4000*L := by grind

/-- D = log(2 d_K), L = log X and l = log 2. Take k to be the floor
of 320000 L / D. Multiplying the projected coordinates by 40 avoids
division, even in the statement of the separation condition. -/
theorem pair_packing (x y z : α → R) (L D l : R) (k : Nat)
    (top : 320000*L < ((k+1 : Nat) : R)*D)
    (box : ∀ a, (-(4000*L) ≤ x a ∧ x a ≤ 4000*L) ∧
                (-(4000*L) ≤ y a ∧ y a ≤ 4000*L) ∧ x a + y a + z a = 0)
    (sep : ∀ a b, a ≠ b → ∃ radius,
      D ≤ 7*l + 6*radius ∧ l ≤ 2*radius ∧
      (Far radius (x a-x b) ∨ Far radius (y a-y b) ∨ Far radius (z a-z b))) :
    Fits α ((k+1)^2) := by
  apply square_packing (fun a => 40*(x a + 4000*L)) (fun a => 40*(y a + 4000*L)) D
  · intro a
    have := box a
    grind
  · intro a b hx hy
    by_cases e : a = b
    · exact e
    obtain ⟨d,h,u,t⟩ := sep a b e
    have s := unit_spacing h u
    have sa := (box a).2.2
    have sb := (box b).2.2
    unfold Small at hx hy
    unfold Far at t
    grind

private theorem small_product {x y : R} (hx : Small 1 x) (hy : Small 1 y) :
    Small 1 (x*y) := by
  unfold Small at *
  by_cases h : 0 ≤ x
  · have a := mul_le_mul_of_nonneg_left (Std.le_of_lt hy.1) h
    have b := mul_le_mul_of_nonneg_left (Std.le_of_lt hy.2) h
    grind
  · have a := mul_le_mul_of_nonpos_left (Std.le_of_lt hy.1) (show x ≤ 0 by grind)
    have b := mul_le_mul_of_nonpos_left (Std.le_of_lt hy.2) (show x ≤ 0 by grind)
    grind

/-- In the generator box the product on a nonzero difference has
absolute value at least one. A collision after doubling and cutting
the first two coordinates into unit intervals contradicts this. -/
theorem generator_packing (x y z : α → R)
    (box : ∀ a, Small 8 (x a) ∧ Small 8 (y a) ∧ x a + y a + z a = 0)
    (difference : ∀ a b, a ≠ b →
      Far 1 ((x a - x b)*(y a - y b)*(z a - z b))) :
    Fits α (33^2) := by
  apply square_packing (fun a => 2*(x a + 8)) (fun a => 2*(y a + 8)) (1 : R)
  · intro a
    have t := box a
    unfold Small at t
    grind
  · intro a b hx hy
    have sa := (box a).2.2
    have sb := (box b).2.2
    unfold Small at hx hy
    have t := small_product (small_product (x := x a - x b) (y := y a - y b)
      (by unfold Small; grind) (by unfold Small; grind))
      (y := z a - z b) (by unfold Small; grind)
    by_cases h : a = b
    · exact h
    have d := difference a b h
    unfold Far at d
    unfold Small at t
    grind

end Quantitative

/-! ## Heights after the choice of a reduced basis (Section 3) -/

section Heights
open OrderedRing
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] {α : Type}

private theorem times_le {a b c d : R} (ab : a ≤ b) (cd : c ≤ d)
    (c0 : 0 ≤ c) (b0 : 0 ≤ b) : a*c ≤ b*d :=
  Std.le_trans (mul_le_mul_of_nonneg_right ab c0) (mul_le_mul_of_nonneg_left cd b0)

private theorem cancel_le {x y z : R} (h : x*z ≤ y*z) (p : 0 < z) : x ≤ y := by
  by_cases e : y < x
  · have := mul_lt_mul_of_pos_right e p
    grind
  · grind

private theorem cancel_lt {x y z : R} (h : x*z < y*z) (p : 0 ≤ z) : x < y := by
  by_cases e : y ≤ x
  · have := mul_le_mul_of_nonneg_right e p
    grind
  · grind

private theorem positive_pow {a : R} (p : 0 < a) (n : Nat) : 0 < a^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; grind
  | succ n ih => rw [Semiring.pow_succ]; exact mul_pos ih p

private theorem raise_le {a b : R} (p : 0 ≤ a) (h : a ≤ b) (n : Nat) : a^n ≤ b^n := by
  induction n with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero]; grind
  | succ n ih =>
    rw [Semiring.pow_succ, Semiring.pow_succ]
    by_cases z : 0 < b
    · exact times_le ih h p (Std.le_of_lt (positive_pow z n))
    · have e : a = b := by grind
      rw [e]
      grind

private theorem raise_one {a : R} (p : 1 ≤ a) (n : Nat) : 1 ≤ a^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; grind
  | succ n ih =>
    rw [Semiring.pow_succ]
    have t := times_le ih p (by grind) (by grind)
    grind

private theorem increase {a : R} (p : 1 ≤ a) {m n : Nat} (e : m ≤ n) : a^m ≤ a^n := by
  have h := mul_le_mul_of_nonneg_left (raise_one p (n-m))
    (Std.le_of_lt (positive_pow (a := a) (by grind) m))
  rw [← Semiring.pow_add, Nat.add_sub_of_le e, Semiring.mul_one] at h
  exact h

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem power_power (x : R) (m n : Nat) : (x^m)^n = x^(m*n) := by
  induction n with
  | zero => rw [Nat.mul_zero, Semiring.pow_zero, Semiring.pow_zero]
  | succ n ih => rw [Semiring.pow_succ, ih, Nat.mul_succ, Semiring.pow_add]

-- A single monomial comparison will be used for three different cutoffs.
private theorem dominates {X h : R} (p : 2 ≤ X) (q : 1 ≤ h)
    (i j : Nat) (hi : i ≤ 2) (hj : j ≤ 95) :
    268435456*X^i*h^j ≤ 16384*X^16*h^95 := by
  have e : (16384 : R) ≤ X^(16-i) := by
    have e1 := raise_le (by grind) p 14
    have e2 := increase (a := X) (by grind) (m := 14) (n := 16-i) (by omega)
    grind
  have f := mul_le_mul_of_nonneg_right e
    (Std.le_of_lt (positive_pow (a := X) (by grind) i))
  rw [← Semiring.pow_add, Nat.sub_add_cancel (by omega)] at f
  have g : 268435456*X^i ≤ 16384*X^16 := by grind
  have k := raise_one (a := X) (by grind) 16
  have l := raise_one q j
  exact times_le g (increase q hj) (by grind) (by grind)

/-- The large-Y test implies both the absolute-height test and enough
room to absorb the constant 6400 in the approximation estimate. -/
theorem large_height {X h Y H : R} (p : 2 ≤ X) (q : 1 ≤ h)
    (basis : Y ≤ 4*h*H) (large : (2*X*h^6)^16 < Y) :
    2 < H ∧ 100*h^4 < H ∧ 256*X*h^2 < H ∧ (6400*X*h^5)^2 < H := by
  rw [CommSemiring.mul_pow, CommSemiring.mul_pow, power_power] at large
  have t : 16384*X^16*h^95 < H := by
    apply cancel_lt (z := 4*h) _ (by grind)
    have e : (16384*X^16*h^95)*(4*h) = 2^16*X^16*h^(6*16) := by
      change _ = 2^16*X^16*h^(95+1)
      rw [Semiring.pow_succ h 95]
      grind
    rw [e]
    grind
  have a := dominates p q 0 4 (by decide) (by decide)
  have b := dominates p q 1 2 (by decide) (by decide)
  have c := dominates p q 2 10 (by decide) (by decide)
  have u := raise_one q 4
  have v := mul_pos (show 0 < X by grind) (positive_pow (a := h) (by grind) 2)
  have w := mul_pos (positive_pow (a := X) (by grind) 2)
    (positive_pow (a := h) (by grind) 10)
  rw [Semiring.pow_zero, Semiring.mul_one] at a
  rw [Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul] at b
  rw [CommSemiring.mul_pow, CommSemiring.mul_pow, power_power]
  grind

-- In this statement e = |x-ξy|, t = |y| and d = |ξ-x/y|. The last
-- inequality is the squared and cleared version of d < H^(-5/2).
theorem approximation {X h H e t d : R} (q : 1 ≤ h)
    (big : 2 < H) (cut : 256*X*h^2 < H) (room : (6400*X*h^5)^2 < H)
    (error : e*H^2 ≤ 128*X*h^2) (root : H = t ∨ H ≤ e + 25*h^3*t)
    (dt : 0 < t → d*t = e) (d0 : 0 ≤ d) :
    0 < t ∧ H ≤ 50*h^3*t ∧ d*H^3 ≤ 6400*X*h^5 ∧ d^2*H^5 < 1 := by
  have h3 := raise_one q 3
  have hh := raise_one (a := H) (by grind) 2
  have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ H by grind)
  have small : 2*e < H := by
    apply cancel_lt (z := H^2) _ (by grind)
    grind
  have ht : H ≤ 50*h^3*t := by
    rcases root with u|u
    · have := mul_le_mul_of_nonneg_right h3 (show 0 ≤ t by grind)
      grind
    · grind
  have pos : 0 < t := by
    by_cases tt : t ≤ 0
    · have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ h^3 by grind) tt
      grind
    · grind
  have h2 := Std.le_of_lt (positive_pow (a := H) (by grind) 2)
  have f := mul_le_mul_of_nonneg_right ht (mul_nonneg d0 h2)
  have g := mul_le_mul_of_nonneg_left error (show 0 ≤ 50*h^3 by grind)
  have b : d*H^3 ≤ 6400*X*h^5 := by
    have aux : 50*h^3*t*(d*H^2) = 50*h^3*(e*H^2) := by rw [← dt pos]; grind
    grind
  have pre := raise_le (mul_nonneg d0 (Std.le_of_lt (positive_pow
    (a := H) (by grind) 3))) b 2
  refine ⟨pos,ht,b,cancel_lt (z := H) ?_ (by grind)⟩
  grind

end Heights

section Heights
open OrderedRing
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] {α : Type}

-- Y is the largest absolute row value, t the middle one, m the least.
-- The row sum gives Y ≤ 2t. No division by a possibly tiny row is used.
theorem least_row {m t Y X : R} (m0 : 0 ≤ m) (y0 : 0 ≤ Y)
    (mid : Y ≤ 2*t) (prod : m*t*Y ≤ X) : m*Y^2 ≤ 2*X := by
  have := mul_le_mul_of_nonneg_right mid (mul_nonneg m0 y0)
  grind

theorem row_error {m Y X H h e : R} (m0 : 0 ≤ m) (hh : 0 ≤ H)
    (basis : H ≤ 4*Y) (least : m*Y^2 ≤ 2*X) (leading : e ≤ 4*h^2*m) :
    e*H^2 ≤ 128*X*h^2 := by
  have h2 : 0 ≤ h^2 := sq_nonneg
  have a := times_le leading (raise_le hh basis 2) sq_nonneg
    (mul_nonneg (by grind) m0)
  have b := mul_le_mul_of_nonneg_right least h2
  grind

-- The two factors of 2X and h^6 together cost at most 62 powers of X
-- inside the sixteenth power. The product then controls every row below.
theorem moderate_height {X h Y : R} (p : 2 ≤ X) (q : 1 ≤ h)
    (small : h ≤ (16*X)^2) (cap : Y ≤ (2*X*h^6)^16) : Y ≤ X^992 := by
  have xp : 0 < X := by grind
  have h4 : (16 : R) ≤ X^4 := by have := raise_le (by grind) p 4; grind
  have h5 : 16*X ≤ X^5 := by
    rw [Semiring.pow_succ X 4]
    exact mul_le_mul_of_nonneg_right h4 (Std.le_of_lt xp)
  have h10 : h ≤ X^10 := by
    have t := raise_le (by grind) h5 2
    rw [power_power] at t
    exact Std.le_trans small t
  have h60 := raise_le (by grind) h10 6
  rw [power_power] at h60
  have h2 : 2*X ≤ X^2 := by
    have := mul_le_mul_of_nonneg_right p (Std.le_of_lt xp)
    grind
  have h62 : 2*X*h^6 ≤ X^62 := by
    rw [show 62 = 2 + 10*6 by decide, Semiring.pow_add]
    exact times_le h2 h60 (Std.le_of_lt (positive_pow (by grind) 6)) sq_nonneg
  have t := raise_le (mul_nonneg (by grind)
    (Std.le_of_lt (positive_pow (by grind) 6))) h62 16
  rw [power_power] at t
  exact Std.le_trans cap t

theorem row_window {X Y f : R} (p : 2 ≤ X) (q : 0 ≤ Y) (cap : Y ≤ X^992)
    (low : 1 ≤ f*Y^2) (f0 : 0 ≤ f) (high : f ≤ Y) :
    1 ≤ f*X^2000 ∧ f ≤ X^2000 := by
  have xp : 1 ≤ X := by grind
  have sq := raise_le q cap 2
  rw [power_power] at sq
  exact ⟨Std.le_trans low (mul_le_mul_of_nonneg_left
    (Std.le_trans sq (increase xp (by decide))) f0),
    Std.le_trans (Std.le_trans high cap) (increase xp (by decide))⟩

-- Evaluating a two-row minor on two distinct primitive directions
-- in the same group gives the first inequality below. The last two
-- estimates use the same small row index on the two vectors.
theorem minor_gap {a b m n h X : R} (a0 : 0 ≤ a) (ab : a ≤ b) (n0 : 0 ≤ n)
    (minor : h ≤ m*b + n*a) (first : m*a^2 ≤ 2*X) (second : n*b^2 ≤ 2*X) :
    h*a^2 ≤ 4*X*b := by
  have b0 : 0 ≤ b := by grind
  have i := mul_le_mul_of_nonneg_right minor (sq_nonneg (a := a))
  have j := mul_le_mul_of_nonneg_right first b0
  have k := mul_le_mul_of_nonneg_right second b0
  have t := mul_le_mul_of_nonneg_left (raise_le a0 ab 3) n0
  grind

-- Geometric consequences of h > (16X)^2. In this range even the
-- weaker comparison 2X ≤ h gives the required upper endpoint.
theorem large_discriminant {X h : R} (p : 2 ≤ X) (big : (16*X)^2 < h) :
    8 < h ∧ 4*X < h ∧ (2*X*h^6)^16 ≤ h^112 := by
  have a := mul_le_mul_of_nonneg_right p (show 0 ≤ X by grind)
  have e : 4*X < h := by grind
  have u := mul_le_mul_of_nonneg_right (show 2*X ≤ h by grind)
    (Std.le_of_lt (positive_pow (a := h) (by grind) 6))
  have b : 2*X*h^6 ≤ h^7 := by rw [Semiring.pow_succ h 6]; grind
  have t := raise_le (mul_nonneg (by grind)
    (Std.le_of_lt (positive_pow (by grind) 6))) b 16
  rw [power_power] at t
  exact ⟨by grind,e,t⟩

theorem tiny_unique (Y : α → R) (h : R)
    (minor : ∀ a b, a ≠ b → h ≤ 2*Y a*Y b) :
    Fits {a // 2*(Y a)^2 < h} 1 := by
  apply Fits.one
  intro a b
  apply Subtype.ext
  by_cases e : a.val = b.val
  · exact e
  have ma := a.property
  have mb := b.property
  have m := minor _ _ e
  have t : 0 ≤ (Y a.val - Y b.val)^2 := sq_nonneg
  grind

-- With an increasing scale B, two sizes in the same interval would
-- violate the gap. The proof needs only the displayed implication, so
-- it applies both to squaring and to doubling.
private theorem gaps (Y : α → R) (B : Nat → R) (n : Nat)
    (size : ∀ a, B 0 ≤ Y a ∧ Y a < B n)
    (gap : ∀ a b i, a ≠ b → Y a ≤ Y b → B i ≤ Y a → B (i+1) ≤ Y b) :
    Fits α n := by
  have cells (a : α) := interval_code B (Y a) n (size a).1 (size a).2
  let f := fun a => Classical.choose (cells a)
  have spec (a : α) : B (f a).val ≤ Y a ∧ Y a < B ((f a).val+1) :=
    Classical.choose_spec (cells a)
  refine ⟨f,fun a b e => ?_⟩
  by_cases h : a = b
  · exact h
  have ha := spec a
  have hb := spec b
  rw [e] at ha
  by_cases ab : Y a ≤ Y b
  · have := gap a b _ h ab ha.1
    grind
  · have := gap b a _ (Ne.symm h) (by grind) hb.1
    grind

-- Cubing the sizes makes the lower endpoint integral in the exponent.
-- After nine squarings 512 exceeds 3·112, including equality at the cap.
theorem nine_sizes (Y : α → R) (X h : R) (p : 2 ≤ X) (q : 8 < h)
    (large : 4*X < h)
    (range : ∀ a, 0 ≤ Y a ∧ h ≤ 2*(Y a)^2 ∧ Y a ≤ h^112)
    (separated : ∀ a b, a ≠ b → Y a ≤ Y b → h*(Y a)^2 ≤ 4*X*Y b) :
    Fits α 9 := by
  have hp : 1 ≤ h := by grind
  have start (a : α) : 2 ≤ Y a := by
    obtain ⟨p0,u,_⟩ := range a
    by_cases e : Y a ≤ 2
    · have := raise_le p0 e 2
      grind
    · grind
  have stop : h^336 < h^512 := by
    have h0 := positive_pow (a := h) (by grind) 336
    have u := mul_lt_mul_of_pos_left (show 1 < h by grind) h0
    rw [Semiring.mul_one, ← Semiring.pow_succ] at u
    exact Std.lt_of_lt_of_le u (increase hp (by decide))
  apply gaps (fun a => (Y a)^3) (fun i => h^(2^i))
  · intro a
    obtain ⟨pa,t,cap⟩ := range a
    have f := mul_le_mul_of_nonneg_right (start a) (sq_nonneg (a := Y a))
    have g := raise_le pa cap 3
    rw [power_power] at g
    constructor
    · change h^1 ≤ _
      grind
    · exact Std.lt_of_le_of_lt g stop
  · intro a b i ne ab low
    have y : Y a ≤ Y b := by
      by_cases e : Y b < Y a
      · have pp := start b
        have gt := mul_lt_mul_of_pos_right e (positive_pow (a := Y b) (by grind) 2)
        have t := mul_le_mul_of_nonneg_left
          (raise_le (range b).1 (Std.le_of_lt e) 2) (range a).1
        grind
      · grind
    have s := separated a b ne y
    have w := mul_le_mul_of_nonneg_right (show 4*X ≤ h by grind) (sq_nonneg (a := Y a))
    have t := cancel_le (x := (Y a)^2) (y := Y b) (z := 4*X) (by grind) (by grind)
    have j := raise_le sq_nonneg t 3
    have l := raise_le (Std.le_of_lt (positive_pow (a := h) (by grind) (2^i))) low 2
    rw [Nat.pow_succ, ← power_power]
    exact Std.le_trans l (by rw [power_power, ← show 2*3 = 3*2 by decide, ← power_power]; exact j)

end Heights

/-! ## The numerical bounds and their assembly -/

def perRoot : Nat := 2^28 * 18 * 13 / 100
def omitted : Nat := 3 * perRoot + 28
def C : Nat := 2000000000

-- Clear N! b^N from the Taylor polynomial at a/b. Positivity of
-- the analytic remainder and monotonicity of log are external here.
def expNumerator (a b : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*b*expNumerator a b n + a^(n+1)

theorem log_comparisons :
    6*720*5^6 < expNumerator 9 5 6 ∧
    18*24*10^4 < 5*expNumerator 13 10 4 := by decide

theorem generator_arithmetic :
    perRoot = 628138967 ∧ omitted = 1884416929 ∧
    omitted + (33^2 + 3*2000) = 1884424018 ∧ 1884424018 < C := by decide

section Heights
open OrderedRing
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] {α : Type}

-- For a natural count below the large-solution estimate at d=3,
-- δ=1/2, use the two indicated logarithm bounds before rounding.
theorem root_budget (n : Nat) (l t : R) (p : 0 ≤ l)
    (u : 10*l ≤ 18) (v : 10*t ≤ 13) (count : (n : R) ≤ 2^28*l*t) :
    n ≤ perRoot := by
  have prod := mul_le_mul_of_nonneg_left v p
  have cap : (n : R) < ((628138968 : Nat) : R) := by grind
  have := lt_of_natCast_lt_natCast _ _ cap
  rw [generator_arithmetic.1]
  omega

/-- The large-solution bound is an input for each root. The code for the
remaining directions is built here from the two minor inequalities. -/
theorem height_exceptions (Y : α → R) (row : α → Fin 3) (X h : R)
    (p : 2 ≤ X) (q : 1 ≤ h) (positive : ∀ a, 0 ≤ Y a)
    (minor : ∀ a b, a ≠ b → h ≤ 2*Y a*Y b)
    (gap : ∀ a b, a ≠ b → row a = row b → Y a ≤ Y b → h*(Y a)^2 ≤ 4*X*Y b)
    (roth : ∀ i, Fits {a // row a = i ∧ (2*X*h^6)^16 < Y a} perRoot) :
    Fits {a // X^992 < Y a} omitted := by
  unfold omitted
  apply Fits.split (fun a => (2*X*h^6)^16 < Y a.val)
  · apply Fits.fibers (fun a => row a.val.val) (Fits.fin 3)
    intro i
    exact (roth i).pull (fun a => ⟨_,a.property,a.val.property⟩)
      (fun _ _ e => by have t := congrArg Subtype.val e; exact Subtype.ext (Subtype.ext (Subtype.ext t)))
  · change Fits _ (1 + 3*9)
    apply Fits.split (fun a => 2*(Y a.val.val)^2 < h)
    · exact (tiny_unique Y h minor).pull (fun a => ⟨_,a.property⟩)
        (fun _ _ e => by have t := congrArg Subtype.val e; exact Subtype.ext (Subtype.ext (Subtype.ext t)))
    · apply Fits.fibers (fun a => row a.val.val.val) (Fits.fin 3)
      intro i
      by_cases e : h ≤ (16*X)^2
      · apply Fits.enlarge (m := 1) _ (by decide)
        apply Fits.one
        intro a _
        have lo := a.val.val.val.property
        have hi := a.val.val.property
        have := moderate_height (Y := Y a.val.val.val.val) p q e (by grind)
        grind
      · obtain ⟨big,larger,cap⟩ := large_discriminant p (show (16*X)^2 < h by grind)
        apply nine_sizes (fun a => Y a.val.val.val.val) X h p big larger
        · intro a
          have lo := a.val.property
          have hi := a.val.val.property
          exact ⟨positive _, by grind, by grind⟩
        · intro a b ne le
          exact gap _ _ (fun t => ne (Subtype.ext (Subtype.ext (Subtype.ext
            (Subtype.ext t))))) (a.property.trans b.property.symm) le

theorem generator_sizes (Y : α → R)
    (range : ∀ a, 8 ≤ Y a ∧ Y a ≤ 2^2000)
    (gap : ∀ a b, a ≠ b → Y a ≤ Y b → (Y a)^2 ≤ 4*Y b) :
    Fits α 2000 := by
  apply gaps Y (fun i => 2^i * (8 : R))
  · intro a
    have t := range a
    have u := positive_pow (a := (2 : R)) (by grind) 2000
    rw [Semiring.pow_zero]
    grind
  · intro a b i ne le lo
    have sq := gap a b ne le
    have big := (range a).1
    have f := mul_le_mul_of_nonneg_right big (show 0 ≤ Y a by grind)
    rw [Semiring.pow_succ]
    grind

/-- For generators of norm equal to the ideal norm, use X = 2 in the
exception count, but use the actual product 1 for the large sizes. -/
theorem generator_bound (Y : α → R) (row : α → Fin 3)
    (exceptional : Fits {a // 2^2000 < Y a} omitted)
    (small : Fits {a // Y a < 8} (33^2))
    (gap : ∀ a b, a ≠ b → row a = row b → Y a ≤ Y b → (Y a)^2 ≤ 4*Y b) :
    Fits α C := by
  apply Fits.enlarge (m := omitted + (33^2 + 3*2000)) _ (by decide)
  apply Fits.split (fun a => 2^2000 < Y a) exceptional
  apply Fits.split (fun a => Y a.val < 8)
  · exact small.pull (fun a => ⟨_,a.property⟩)
      (fun _ _ e => by have t := congrArg Subtype.val e; exact Subtype.ext (Subtype.ext t))
  · apply Fits.fibers (fun a => row a.val.val) (Fits.fin 3)
    intro i
    apply generator_sizes (fun a => Y a.val.val.val)
    · intro a
      have lo := a.val.property
      have hi := a.val.val.property
      grind
    · intro a b ne le
      exact gap _ _ (fun t => ne (Subtype.ext (Subtype.ext (Subtype.ext t))))
        (a.property.trans b.property.symm) le

-- The integer estimate implies the displayed real bound after
-- multiplying by D², with k the floor used in pair_packing.
theorem pair_rounding (k : Nat) (D L : R) (p : 0 < D) (floor : (k : R)*D ≤ 320000*L) :
    ((6*C^2 + 3*(k+1)^2 : Nat) : R)*D^2 ≤
    6*(C : R)^2*D^2 + 3*(D + 320000*L)^2 := by
  have n : 0 ≤ (k : R) := natCast_nonneg
  have g := mul_nonneg n (Std.le_of_lt p)
  have t := raise_le (show 0 ≤ D + (k : R)*D by grind)
    (show D + (k : R)*D ≤ D + 320000*L by grind) 2
  simp only [Nat.pow_two, Semiring.natCast_add, Semiring.natCast_mul]
  grind

end Heights

/-- Removing all pairs incident to an exceptional direction only needs
a uniform bound on partners, with no independence between the two sides.
The three residual fibers use the packing argument separately. -/
theorem pair_bound {α β γ : Type} (left : α → β) (right : α → γ)
    (P : β → Prop) (Q : γ → Prop) (k : Nat) (align : α → Fin 3)
    (badLeft : Fits {x // P x} omitted) (badRight : Fits {y // Q y} omitted)
    (partnersL : ∀ x, Fits {a // left a = x} (3*C))
    (partnersR : ∀ y, Fits {a // right a = y} (3*C))
    (packed : ∀ i, Fits {a // ¬ P (left a) ∧ ¬ Q (right a) ∧ align a = i} ((k+1)^2)) :
    Fits α (6*C^2 + 3*(k+1)^2) := by
  have budget : omitted*(3*C) + omitted*(3*C) ≤ 6*C^2 := by decide
  apply Fits.enlarge _ (Nat.add_le_add_right budget (3*(k+1)^2))
  rw [Nat.add_assoc]
  apply Fits.split (fun a => P (left a))
  · apply Fits.fibers (fun a => ⟨_,a.property⟩) badLeft
    intro x
    exact (partnersL x.val).pull (fun a => ⟨_,congrArg Subtype.val a.property⟩)
      (fun _ _ e => by have t := congrArg Subtype.val e; exact Subtype.ext (Subtype.ext t))
  · apply Fits.split (fun a => Q (right a.val))
    · apply Fits.fibers (fun a => ⟨_,a.property⟩) badRight
      intro y
      exact (partnersR y.val).pull (fun a => ⟨_,congrArg Subtype.val a.property⟩)
        (fun _ _ e => by have t := congrArg Subtype.val e; exact Subtype.ext (Subtype.ext (Subtype.ext t)))
    · apply Fits.fibers (fun a => align a.val.val) (Fits.fin 3)
      intro i
      exact (packed i).pull (fun a => ⟨_,a.val.val.property,a.val.property,a.property⟩)
        (fun _ _ e => by have t := congrArg Subtype.val e; exact Subtype.ext (Subtype.ext (Subtype.ext t)))

/-! ## Passing between the estimates in Section 3 -/

section Heights
open OrderedRing
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] {α : Type}

-- The leading coefficient is at most 24h³ and each of the three
-- factors max(1,|ξ|) is at most 25h³. The height is their product
-- with the leading coefficient, raised to the power 1/3.
theorem root_height {h r : R} (q : 1 ≤ h)
    (bound : r^3 ≤ 24*h^3*(25*h^3)^3) : r ≤ 100*h^4 := by
  have t := raise_one q 4
  have u := positive_pow (a := h) (by grind) 12
  have b : r^3 ≤ (100*h^4)^3 := by grind
  by_cases hi : 100*h^4 < r
  · have p : 0 < 100*h^4 := by grind
    have c := mul_lt_mul_of_pos_right hi (positive_pow p 2)
    have d := mul_le_mul_of_nonneg_left
      (raise_le (Std.le_of_lt p) (Std.le_of_lt hi) 2) (show 0 ≤ r by grind)
    grind
  · grind

-- The large directions assigned to one root are coded by their reduced
-- fractions. The distance equation is required only for a nonzero
-- denominator. The estimates themselves force that denominator to be
-- nonzero. H and d are the height and distance on the fraction space.
theorem large_directions {β : Type} (frac : α → β) (H d : β → R)
    (Y t m e y : α → R) (X h root : R) (p : 2 ≤ X) (q : 1 ≤ h)
    (height : root^3 ≤ 24*h^3*(25*h^3)^3)
    (rows : ∀ a, 0 ≤ m a ∧ 0 ≤ Y a ∧ Y a ≤ 2*t a ∧ m a*t a*Y a ≤ X)
    (basis : ∀ a, 0 ≤ H (frac a) ∧ H (frac a) ≤ 4*Y a ∧ Y a ≤ 4*h*H (frac a))
    (large : ∀ a, (2*X*h^6)^16 < Y a)
    (leading : ∀ a, e a ≤ 4*h^2*m a)
    (slope : ∀ a, H (frac a) = y a ∨ H (frac a) ≤ e a + 25*h^3*y a)
    (dist : ∀ a, 0 ≤ d (frac a) ∧ (0 < y a → d (frac a)*y a = e a))
    (reduced : ∀ a b, 0 < y a → 0 < y b → frac a = frac b → a = b)
    (roth : Fits {w // 2 < H w ∧ root < H w ∧ d w^2 * H w^5 < 1} perRoot) :
    Fits α perRoot := by
  have good (a : α) : 0 < y a ∧ 2 < H (frac a) ∧ root < H (frac a) ∧
      d (frac a)^2 * H (frac a)^5 < 1 := by
    obtain ⟨m0,y0,mid,prod⟩ := rows a
    obtain ⟨hh,low,high⟩ := basis a
    obtain ⟨big,r,cut,room⟩ := large_height p q high (large a)
    have err := row_error m0 hh low (least_row m0 y0 mid prod) (leading a)
    obtain ⟨pos,_,_,small⟩ :=
      approximation q big cut room err (slope a) (dist a).2 (dist a).1
    exact ⟨pos,big,Std.lt_of_le_of_lt (root_height q height) r,small⟩
  refine roth.pull (fun a => ⟨_,(good a).2⟩) ?_
  exact fun a b e => reduced a b (good a).1 (good b).1 (congrArg Subtype.val e)

/-- Combine the height exception count at X = 2, the packing on the
small box, and the gap for product one. For this argument the input
minor estimate is already the one for the actual product bound 1. -/
theorem generators_from_rows (Y x y z : α → R) (row : α → Fin 3) (h : R)
    (q : 1 ≤ h) (positive : ∀ a, 0 ≤ Y a)
    (minor : ∀ a b, a ≠ b → h ≤ 2*Y a*Y b)
    (gap : ∀ a b, a ≠ b → row a = row b → Y a ≤ Y b → h*(Y a)^2 ≤ 4*Y b)
    (roth : ∀ i, Fits {a // row a = i ∧ (2*2*h^6)^16 < Y a} perRoot)
    (box : ∀ a, Y a < 8 → Small 8 (x a) ∧ Small 8 (y a) ∧ x a + y a + z a = 0)
    (difference : ∀ a b, a ≠ b →
      Far 1 ((x a - x b)*(y a - y b)*(z a - z b))) :
    Fits α C := by
  have gap2 (a b : α) (ne : a ≠ b) (eq : row a = row b) (le : Y a ≤ Y b) :
      h*(Y a)^2 ≤ 4*2*Y b := by
    have := gap a b ne eq le
    have := positive b
    grind
  have ex := height_exceptions Y row 2 h (by grind) q positive minor gap2 roth
  apply generator_bound Y row
  · have cmp := increase (a := (2 : R)) (by grind) (m := 992) (n := 2000) (by decide)
    refine ex.pull (fun a => ⟨a.val,Std.lt_of_le_of_lt cmp a.property⟩) ?_
    intro a b e
    have t := congrArg Subtype.val e
    exact Subtype.ext t
  · exact generator_packing (fun a => x a.val) (fun a => y a.val) (fun a => z a.val)
      (fun a => box _ a.property) fun a b e => difference _ _ (fun f => e (Subtype.ext f))
  · intro a b ne eq le
    have := gap a b ne eq le
    have := mul_le_mul_of_nonneg_right q (sq_nonneg (a := Y a))
    grind
end Heights

/-! ## Local factors for agreement (Sections 6 and 7) -/

def factor (p e r : Nat) := p^(e-1) * (p+1-r)

def Table (p e r f : Nat) : Prop :=
  (p = 2 ∧ e = 1 ∧ r = 2 ∧ f = 1) ∨
  (p = 3 ∧ e = 1 ∧ r = 3 ∧ f = 1) ∨
  (p = 2 ∧ e = 1 ∧ r = 0 ∧ f = 3) ∨
  (p = 3 ∧ e = 1 ∧ r = 1 ∧ f = 3) ∨
  (p = 3 ∧ e = 2 ∧ r = 3 ∧ f = 3) ∨
  (p = 5 ∧ e = 1 ∧ r = 3 ∧ f = 3)

-- If the entire list has one or three entries, each positive local
-- factor has the same alternative. This includes the empty product.
theorem factor_of_product {x y : Nat} (h : x*y = 1 ∨ x*y = 3) :
    (x = 1 ∨ x = 3) ∧ (x = 3 → y = 1) := by
  have pos : 0 < y := by
    by_cases e : y = 0
    · simp [e] at h
    · omega
  have t := Nat.mul_le_mul_left x pos
  rw [Nat.mul_one] at t
  have s : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
  rcases s with e|e|e|e <;> subst x <;> omega

/-- Only p ≥ 2 and p ≠ 4 are used from primality. Neither p nor the
exponent is bounded in advance. -/
theorem local_table {p e r : Nat} (hp : 2 ≤ p) (notFour : p ≠ 4)
    (he : 1 ≤ e) (hr : r ≤ 3) :
    (factor p e r = 1 ∨ factor p e r = 3) ↔ Table p e r (factor p e r) := by
  constructor
  · intro h
    have a := (factor_of_product (x := p^(e-1)) (y := p+1-r) h).1
    have small : e ≤ 2 := by
      by_cases s : 2 ≤ e-1
      · have t := Nat.le_trans (Nat.pow_le_pow_left hp 2)
          (Nat.pow_le_pow_right (by omega) s)
        omega
      · omega
    unfold Table factor at *
    rcases (show e = 1 ∨ e = 2 by omega) with u|u
    · subst e
      simp only [Nat.sub_self, Nat.pow_zero, Nat.one_mul] at *
      grind
    · subst e
      change p^1 = 1 ∨ p^1 = 3 at a
      rw [Nat.pow_one] at a
      have : p = 3 := by omega
      subst p
      change 3*(4-r) = 1 ∨ 3*(4-r) = 3 at h
      have : r = 3 := by omega
      subst r
      decide
  · unfold Table
    omega

def Listed (n : Nat) : Prop :=
  n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 6 ∨ n = 9 ∨ n = 10 ∨
  n = 15 ∨ n = 18 ∨ n = 30

-- At an absent place put e = 0 and charge a factor of one.
def Slot (p e f : Nat) : Prop := (e = 0 ∧ f = 1) ∨ ∃ r, Table p e r f

theorem possible_index {a b c u v w : Nat} (h2 : Slot 2 a u) (h3 : Slot 3 b v)
    (h5 : Slot 5 c w) (budget : u*v*w = 1 ∨ u*v*w = 3) :
    Listed (2^a * 3^b * 5^c) := by
  have i : (a = 0 ∧ u = 1) ∨ (a = 1 ∧ u = 1) ∨ (a = 1 ∧ u = 3) := by
    unfold Slot Table at h2
    grind
  have j : (b = 0 ∧ v = 1) ∨ (b = 1 ∧ v = 1) ∨
      (b = 1 ∧ v = 3) ∨ (b = 2 ∧ v = 3) := by
    unfold Slot Table at h3
    grind
  have k : (c = 0 ∧ w = 1) ∨ (c = 1 ∧ w = 3) := by
    unfold Slot Table at h5
    grind
  clear h2 h3 h5
  rcases i with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases j with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    revert budget <;> unfold Listed <;> decide

-- A usable map on one side must match all components of a direction
-- tuple simultaneously. Here M and N mean divisibility by the two
-- coprime index parts. The arrows in 'transfer' are local-to-global
-- input, not a conclusion about the existence of prime values.
theorem full_list_difference {Pr Map Tuple : Type}
    (F G M N : Pr → Prop) (dir : Pr → Tuple) (image : Map → Tuple)
    (full : ∀ t, ∃ f, image f = t)
    (higherF : ∀ p, M p → ¬ F p) (higherG : ∀ p, N p → ¬ G p)
    (transfer : ∀ p, G p → ¬ M p → ¬ N p → ∀ f, image f = dir p → F p)
    (p : Pr) : (G p ∧ ¬ F p) ↔ M p ∧ G p := by
  constructor
  · rintro ⟨g,nf⟩
    refine ⟨?_,g⟩
    by_cases m : M p
    · exact m
    obtain ⟨f,e⟩ := full (dir p)
    exact False.elim (nf (transfer p g m (fun n => higherG p n g) f e))
  · exact fun h => ⟨h.2,higherF p h.1⟩

/-! ## Counting integral classes from the normalized valuation levels -/

-- The three entries are the levels at 2, 3 and 5. The maps on α
-- are supplied by the discriminant argument in the paper.
structure Layout (α : Type) where
  i : α → Fin 2
  j : α → Fin 3
  k : α → Fin 2
  unique : ∀ x y, i x = i y → j x = j y → k x = k y → x = y
  roots2 : α → Nat
  roots3 : α → Nat
  roots5 : α → Nat
  high2 : ∀ x, (i x).val = 1 → roots2 x = 1
  high3 : ∀ x, (j x).val = 1 → roots3 x = 1
  few5 : ∀ x, roots5 x ≤ 3
  -- A change at 5 gives a transitive action on the lower directions
  -- at 2, also when both forms are at the same 2-level.
  action : ∀ x y, k x ≠ k y → (i x).val ≤ (i y).val → roots2 x = 0

namespace Layout
variable {α : Type} (s : Layout α)

def cost2 (x y : α) := if (s.i x).val < (s.i y).val then factor 2 1 (s.roots2 x) else 1
def cost3 (x y : α) := if (s.j x).val < (s.j y).val then
    factor 3 ((s.j y).val - (s.j x).val) (s.roots3 x) else 1
def cost5 (x y : α) := if (s.k x).val < (s.k y).val then factor 5 1 (s.roots5 x) else 1

def Full : Prop := ∀ x y,
  s.cost2 x y * s.cost3 x y * s.cost5 x y = 1 ∨
  s.cost2 x y * s.cost3 x y * s.cost5 x y = 3

private theorem charges {a b c : Nat} (h : a*b*c = 1 ∨ a*b*c = 3) :
    (a = 1 ∨ a = 3) ∧ (b = 1 ∨ b = 3) ∧ (c = 1 ∨ c = 3) ∧
    (a = 3 → b = 1 ∧ c = 1) ∧ (c = 3 → a = 1 ∧ b = 1) := by
  have hab := (factor_of_product h).1
  have ha := (factor_of_product hab).1
  rw [Nat.mul_comm a b] at hab
  have hb := (factor_of_product hab).1
  rw [Nat.mul_comm (a*b) c] at h
  have hc := (factor_of_product h).1
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl <;> revert h <;> decide

private theorem up5 (h : s.Full) {x y : α} (lt : (s.k x).val < (s.k y).val) :
    s.cost2 x y = 1 ∧ s.cost3 x y = 1 := by
  obtain ⟨_,_,v,_,t⟩ := charges (h x y)
  apply t
  rw [cost5, ite_eq_left lt] at v ⊢
  have q := s.few5 x
  simp only [factor, Nat.sub_self, Nat.pow_zero, Nat.one_mul] at v ⊢
  omega

private theorem up2 (h : s.Full) {x y : α} (lt : (s.i x).val < (s.i y).val)
    (zero : s.roots2 x = 0) : s.cost2 x y = 3 ∧ s.cost3 x y = 1 := by
  have e : s.cost2 x y = 3 := by rw [cost2, ite_eq_left lt, zero]; decide
  exact ⟨e, ((charges (h x y)).2.2.2.1 e).1⟩

private theorem last_level {x y : α} (end3 : (s.j y).val = 2)
    (one : s.cost3 x y = 1) : (s.j x).val = 2 := by
  by_cases e : (s.j x).val = 2
  · exact e
  have lt : (s.j x).val < (s.j y).val := by omega
  rw [cost3, ite_eq_left lt, end3] at one
  rcases (show (s.j x).val = 0 ∨ (s.j x).val = 1 by omega) with f|f
  · rw [f] at one
    change 3*(4 - s.roots3 x) = 1 at one
    omega
  · rw [f, s.high3 x f] at one
    contradiction

private theorem corner_absent (h : s.Full) (a : α) (ak : (s.k a).val = 0)
    (b : α) (bk : (s.k b).val = 1) : (s.i b).val = 0 := by
  by_cases e : (s.i b).val = 1
  · by_cases p : (s.i a).val = 1
    · have := s.action b a (by omega) (by omega)
      have := s.high2 b e
      omega
    · have t := s.action a b (by omega) (by omega)
      have := (s.up2 h (x := a) (y := b) (by omega) t).1
      have := (s.up5 h (x := a) (y := b) (by omega)).1
      omega
  · omega

-- When the 5-level varies, every low 2-level has a partner at a
-- different 5-level. This gives the needed zero root count directly.
private theorem low (a b : α) (diff : s.k a ≠ s.k b)
    (x : α) (low : (s.i x).val = 0) : s.roots2 x = 0 := by
  by_cases e : s.k x = s.k a
  · exact s.action x b (by grind) (by omega)
  · exact s.action x a e (by omega)

/-- With a side point at level two over 3, all other columns have
only their last level. Code the side by 0,1,2 and the others by 3,4. -/
private theorem short (h : s.Full) (a b : α) (ak : (s.k a).val = 0) (bk : (s.k b).val = 1)
    (y : α) (jy : (s.j y).val = 2) (side : (s.i y).val = 1 ∨ (s.k y).val = 1) :
    Fits α 5 := by
  have ban (x : α) := s.corner_absent h a ak x
  rcases side with iy|ky
  · have only (x : α) (e : (s.i x).val = 0) : (s.j x).val = 2 :=
      s.last_level jy (s.up2 h (x := x) (y := y) (by omega)
        (s.low a b (by omega) x e)).2
    refine ⟨fun x => ⟨if (s.i x).val = 1 then (s.j x).val else 3+(s.k x).val,
      by split <;> omega⟩,?_⟩
    intro x z eq
    have t := congrArg Fin.val eq
    have := ban x
    have := ban z
    have := only x
    have := only z
    dsimp only at t
    split at t <;> split at t <;> apply s.unique <;> omega
  · have only (x : α) (e : (s.k x).val = 0) : (s.j x).val = 2 :=
      s.last_level jy (s.up5 h (x := x) (y := y) (by omega)).2
    refine ⟨fun x => ⟨if (s.k x).val = 1 then (s.j x).val else 3+(s.i x).val,
      by split <;> omega⟩,?_⟩
    intro x z eq
    have t := congrArg Fin.val eq
    have := ban x
    have := ban z
    have := only x
    have := only z
    dsimp only at t
    split at t <;> split at t <;> apply s.unique <;> omega

end Layout

namespace Fits

-- If a position were unused, deleting it from the code would improve
-- the bound by one. This avoids assuming that the objects are enumerable.
theorem hit {α : Type} {n : Nat} (tight : ¬ Fits α n) (f : α → Fin (n+1))
    (inj : ∀ x y, f x = f y → x = y) (i : Fin (n+1)) : ∃ x, f x = i := by
  apply Classical.byContradiction
  intro miss
  have ne (x : α) : f x ≠ i := fun e => miss ⟨x,e⟩
  apply tight
  refine ⟨fun x => ⟨if (f x).val < i.val then (f x).val else (f x).val-1,
    by have := ne x; split <;> omega⟩,?_⟩
  intro x y eq
  have := ne x
  have := ne y
  have t := congrArg Fin.val eq
  dsimp only at t
  apply inj
  split at t <;> split at t <;> omega

end Fits

namespace Layout
variable {α : Type} (s : Layout α)

def Position (i j k : Nat) := i+k ≤ 1 ∧ j ≤ 2 ∧ (j = 2 → i+k = 0)
def label (i j k : Nat) := j+3*i+5*k

private theorem labels {i j k u v w : Nat} (p : Position i j k) (q : Position u v w)
    (e : label i j k = label u v w) : i = u ∧ j = v ∧ k = w := by
  unfold Position at p q
  unfold label at e
  by_cases a : i = 0 <;> by_cases b : k = 0 <;>
    by_cases c : u = 0 <;> by_cases d : w = 0 <;> omega

private theorem pattern (h : s.Full) (tight : ¬ Fits α 6) (x : α) :
    Position (s.i x).val (s.j x).val (s.k x).val := by
  have levels (t : Fin 2) : ∃ a, s.k a = t := by
    apply Classical.byContradiction
    intro miss
    have ne (a : α) : s.k a ≠ t := fun e => miss ⟨a,e⟩
    apply tight
    refine ((Fits.fin 2).prod (Fits.fin 3)).pull (fun a => (s.i a,s.j a)) ?_
    intro a b eq
    have := ne a
    have := ne b
    exact s.unique _ _ (congrArg Prod.fst eq) (congrArg Prod.snd eq) (by omega)
  obtain ⟨a,ea⟩ := levels 0
  obtain ⟨b,eb⟩ := levels 1
  have ak : (s.k a).val = 0 := by omega
  have bk : (s.k b).val = 1 := by omega
  have ban := s.corner_absent h a ak x
  refine ⟨by omega, by omega, ?_⟩
  intro jy
  by_cases side : (s.i x).val = 1 ∨ (s.k x).val = 1
  · exact False.elim (tight ((s.short h a b ak bk x jy side).enlarge (by decide)))
  · omega

/-- The seven codes are consecutive in the order center, side at 2,
side at 5. The converse in the second conclusion rules out any hole. -/
theorem seven (h : s.Full) :
    Fits α 7 ∧ (¬ Fits α 6 → ∀ i j k : Nat, Position i j k ↔
      ∃ x, (s.i x).val = i ∧ (s.j x).val = j ∧ (s.k x).val = k) := by
  by_cases small : Fits α 6
  · exact ⟨small.enlarge (by decide),fun e => False.elim (e small)⟩
  have code {i j k} (p : Position i j k) : label i j k < 7 := by
    unfold Position at p
    unfold label
    omega
  have p := s.pattern h small
  let f : α → Fin 7 := fun x => ⟨_,code (p x)⟩
  have inj (x y : α) (e : f x = f y) : x = y := by
    obtain ⟨u,v,w⟩ := labels (p x) (p y) (congrArg Fin.val e)
    exact s.unique _ _ (Fin.ext u) (Fin.ext v) (Fin.ext w)
  refine ⟨⟨f,inj⟩,?_⟩
  intro _ i j k
  constructor
  · intro q
    obtain ⟨x,e⟩ := Fits.hit small f inj ⟨_,code q⟩
    exact ⟨x, labels (p x) q (congrArg Fin.val e)⟩
  · rintro ⟨x,rfl,rfl,rfl⟩
    exact p x

-- With trivial symmetry each charge is one. No change at 5 or
-- change into level two at 3 can occur. Parity therefore separates
-- any distinct 3-levels which occur.
theorem four (one : ∀ x y, s.cost2 x y * s.cost3 x y * s.cost5 x y = 1) :
    Fits α 4 := by
  have cheap (x y : α) : s.cost3 x y = 1 ∧ s.cost5 x y = 1 := by
    have h := one x y
    obtain ⟨a,b,c,_⟩ := charges (Or.inl h)
    rcases a with e|e <;> rw [e] at h <;>
      rcases b with f|f <;> rw [f] at h <;> omega
  have le (x y : α) : (s.k y).val ≤ (s.k x).val := by
    by_cases lt : (s.k x).val < (s.k y).val
    · have t := (cheap x y).2
      rw [cost5, ite_eq_left lt] at t
      have := s.few5 x
      simp only [factor, Nat.sub_self, Nat.pow_zero, Nat.one_mul] at t
      omega
    · omega
  refine ⟨fun x => ⟨2*(s.i x).val + (s.j x).val%2, by omega⟩,?_⟩
  intro x y eq
  have t := congrArg Fin.val eq
  dsimp only at t
  have := le x y
  have := le y x
  have hx (e : (s.j x).val = 2) := s.last_level e (cheap y x).1
  have hy (e : (s.j y).val = 2) := s.last_level e (cheap x y).1
  apply s.unique <;> omega

end Layout

/-! ## Exact integral examples (Sections 5 and 8) -/

namespace Examples

structure Form where
  a : Int
  b : Int
  c : Int
  d : Int

def Form.eval (F : Form) (x y : Int) :=
  F.a*x^3 + F.b*x^2*y + F.c*x*y^2 + F.d*y^3

def Form.disc (F : Form) :=
  F.b^2*F.c^2 - 4*F.a*F.c^3 - 4*F.b^3*F.d - 27*F.a^2*F.d^2 + 18*F.a*F.b*F.c*F.d

def P (a b : Int) : Form := ⟨a,b,-3*a-b,a⟩
def A := P 1 (-4)
def H := P 15 13
def J : Form := ⟨36,13,26,36⟩
def D2 : Form := ⟨2,1,2,2⟩
def W := P 2 1
def W' : Form := ⟨-2,41,-187,242⟩

theorem family_disc (a b : Int) :
    (P a b).disc = (9*a^2 + 3*a*b + b^2)^2 := by
  simp only [Form.disc, P]
  grind

theorem invariant (a b x y : Int) :
    (P a b).eval (-y) (x-y) = (P a b).eval x y ∧
    (P a b).eval (y-x) (-x) = (P a b).eval x y := by
  simp only [Form.eval, P]
  grind

theorem homogeneity (F : Form) (q x y : Int) :
    F.eval (q*x) (q*y) = q^3 * F.eval x y := by
  unfold Form.eval
  grind

theorem discriminants :
    A.disc = 169 ∧ J.disc = -40197836 ∧ H.disc = 2779^2 ∧
    W.disc = 43^2 ∧ W'.disc = 11^2 * W.disc := by decide

-- Positive integer with no positive divisor other than 1 and itself.
def Prime (p : Int) := 1 < p ∧ ∀ q : Int, 1 < q → p % q = 0 → p = q

theorem small_primes : Prime 2 ∧ Prime 3 ∧ Prime 5 := by
  have test (p : Int) (e : p = 2 ∨ p = 3 ∨ p = 5) : Prime p := by
    refine ⟨by omega,fun q h m => ?_⟩
    have le := Int.le_of_dvd (show 0 < p by omega) (Int.dvd_iff_emod_eq_zero.mpr m)
    have : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
    rcases this with t|t|t|t <;> subst q <;> omega
  exact ⟨test 2 (by omega),test 3 (by omega),test 5 (by omega)⟩

def On (F : Form) (L : Int → Int → Prop) (p : Int) :=
  ∃ x y, L x y ∧ F.eval x y = p

def Value (F : Form) (p : Int) := ∃ x y, F.eval x y = p

theorem On.value {F : Form} {L : Int → Int → Prop} {p : Int}
    (h : On F L p) : Value F p := by
  obtain ⟨x,y,_,e⟩ := h
  exact ⟨x,y,e⟩

-- Bring arbitrary signed coordinates into a finite rectangle. The
-- congruence for the polynomial is proved once, including negative inputs.
private theorem mul_mod {a b c d n : Int} (e : a%n = b%n) (f : c%n = d%n) :
    a*c%n = b*d%n := by rw [Int.mul_emod, e, f, ← Int.mul_emod]

private theorem add_mod {a b c d n : Int} (e : a%n = b%n) (f : c%n = d%n) :
    (a+c)%n = (b+d)%n := by rw [Int.add_emod, e, f, ← Int.add_emod]

theorem eval_mod (F : Form) (x y n : Int) :
    F.eval x y % n = F.eval (x%n) (y%n) % n := by
  have a := (Int.emod_emod x n).symm
  have b := (Int.emod_emod y n).symm
  simp only [Form.eval, Int.pow_succ, Int.pow_zero, Int.one_mul]
  repeat' first | apply add_mod | apply mul_mod | exact a | exact b | rfl

private theorem residue (n : Nat) (hn : 0 < n) (x : Int) :
    ∃ a : Fin n, (a.val : Int) = x % n := by
  have h := Int.emod_nonneg x (show (n : Int) ≠ 0 by omega)
  have k := Int.emod_lt_of_pos x (show (0 : Int) < n by omega)
  exact ⟨⟨(x%n).toNat, by omega⟩, Int.toNat_of_nonneg h⟩

-- The small-prime exclusion for H and J works on *all* integral
-- vectors. In particular it does not presume that a vector is primitive.
theorem cubes_seven (x y : Int) :
    H.eval x y % 7 = (x+2*y)^3 % 7 ∧ J.eval x y % 7 = (x+2*y)^3 % 7 := by
  have e : H.eval x y = (x+2*y)^3 + 7*(2*x^3 + x^2*y - 10*x*y^2 + y^3) := by
    simp only [H,P,Form.eval]
    grind
  have f : J.eval x y = (x+2*y)^3 + 7*(5*x^3 + x^2*y + 2*x*y^2 + 4*y^3) := by
    simp only [J,Form.eval]
    grind
  rw [e,f,Int.add_mul_emod_self_left,Int.add_mul_emod_self_left]
  exact ⟨rfl,rfl⟩

private theorem exclude {p x : Int} (hp : Prime p) (e : p%7 = x^3%7) :
    p%2 ≠ 0 ∧ p%3 ≠ 0 ∧ p%5 ≠ 0 := by
  have t : ∀ a : Fin 7, (a.val : Int)^3%7 = 0 ∨
      (a.val : Int)^3%7 = 1 ∨ (a.val : Int)^3%7 = 6 := by decide
  obtain ⟨a,ha⟩ := residue 7 (by decide) x
  have q := t a
  have eq : x^3%7 = (a.val : Int)^3%7 := by
    rw [ha]
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    have m := (Int.emod_emod x 7).symm
    exact mul_mod (mul_mod m m) m
  have d := hp.2 2 (by decide)
  have f := hp.2 3 (by decide)
  have g := hp.2 5 (by decide)
  omega

end Examples

namespace Examples

abbrev Line (s q x y : Int) := (x-s*y)%q = 0
abbrev EvenY (_x y : Int) := y%2 = 0
abbrev Both (L M : Int → Int → Prop) (x y : Int) := L x y ∧ M x y
abbrev OrbitMeets (L : Int → Int → Prop) (x y : Int) :=
  L x y ∨ L (-y) (x-y) ∨ L (y-x) (-x)

theorem rotate {a b x y p : Int} {L : Int → Int → Prop}
    (v : (P a b).eval x y = p) (hit : OrbitMeets L x y) :
    On (P a b) L p := by
  rcases hit with e|e|e
  · exact ⟨x,y,e,v⟩
  · exact ⟨-y,x-y,e,(invariant a b x y).1.trans v⟩
  · exact ⟨y-x,-x,e,(invariant a b x y).2.trans v⟩

-- By using the same residue variable on the two sides, each finite
-- check below lifts to a universal implication about integral vectors.
private theorem at_two (F : Form)
    (test : ∀ a b : Fin 2, F.eval a.val b.val % 2 ≠ 0 →
      Line 1 2 a.val b.val) (x y : Int) (h : F.eval x y % 2 ≠ 0) :
    Line 1 2 x y := by
  obtain ⟨a,u⟩ := residue 2 (by decide) x
  obtain ⟨b,v⟩ := residue 2 (by decide) y
  rw [eval_mod] at h
  have t := test a b
  rw [u,v] at t
  have := t h
  unfold Line at *
  omega

private theorem at_three (F : Form)
    (test : ∀ a b : Fin 3, F.eval a.val b.val % 3 ≠ 0 →
      Line (-1) 3 a.val b.val) (x y : Int) (h : F.eval x y % 3 ≠ 0) :
    Line (-1) 3 x y := by
  obtain ⟨a,u⟩ := residue 3 (by decide) x
  obtain ⟨b,v⟩ := residue 3 (by decide) y
  rw [eval_mod] at h
  have t := test a b
  rw [u,v] at t
  have := t h
  unfold Line at *
  omega

private theorem at_five (F : Form)
    (test : ∀ a b : Fin 5, F.eval a.val b.val % 5 ≠ 0 →
      OrbitMeets (Line 2 5) a.val b.val) (x y : Int) (h : F.eval x y % 5 ≠ 0) :
    OrbitMeets (Line 2 5) x y := by
  obtain ⟨a,u⟩ := residue 5 (by decide) x
  obtain ⟨b,v⟩ := residue 5 (by decide) y
  rw [eval_mod] at h
  have t := test a b
  rw [u,v] at t
  have := t h
  unfold OrbitMeets Line at *
  omega

theorem at_nine (x y : Int) (h : H.eval x y % 3 ≠ 0) :
    OrbitMeets (Line (-1) 9) x y := by
  have t := at_three H (by decide) x y h
  have ny : y%3 ≠ 0 := by
    rw [eval_mod] at h
    intro e
    unfold Line at t
    have f : x%3 = 0 := by omega
    rw [e,f] at h
    contradiction
  -- The three sums x+y, x-2y, y-2x cannot all miss zero modulo 9.
  unfold OrbitMeets Line
  unfold Line at t
  have u : (x+y)%9 = 0 ∨ (x+y)%9 = 3 ∨ (x+y)%9 = 6 := by omega
  have v : y%3 = 1 ∨ y%3 = 2 := by omega
  rcases u with a|a|a <;> rcases v with b|b <;> omega

/-- All six restrictions of H receive every prime value of H.
The reverse inclusions follow from On.value for each lattice. -/
theorem seven_lattices {p : Int} (hp : Prime p) (v : Value H p) :
    On H (Line (-1) 3) p ∧ On H (Line (-1) 9) p ∧
    On H EvenY p ∧ On H (Both EvenY (Line (-1) 3)) p ∧
    On H (Line 2 5) p ∧ On H (Both (Line 2 5) (Line (-1) 3)) p := by
  obtain ⟨x,y,e⟩ := v
  obtain ⟨_,p3,p5⟩ := exclude hp (e ▸ (cubes_seven x y).1 : p%7 = (x+2*y)^3%7)
  have h3 : H.eval x y % 3 ≠ 0 := by rw [e]; exact p3
  have h5 : H.eval x y % 5 ≠ 0 := by rw [e]; exact p5
  have l3 := at_three H (by decide) x y h3
  have l5 := at_five H (by decide) x y h5
  have l2 : OrbitMeets EvenY x y := by unfold OrbitMeets EvenY; omega
  have preserve (L : Int → Int → Prop) (t : OrbitMeets L x y) :
      OrbitMeets (Both L (Line (-1) 3)) x y := by
    have h : Line (-1) 3 (-y) (x-y) ∧ Line (-1) 3 (y-x) (-x) := by
      unfold Line at *
      omega
    unfold OrbitMeets Both at *
    grind
  exact ⟨⟨x,y,l3,e⟩,rotate e (at_nine x y h3),rotate e l2,rotate e (preserve _ l2),
    rotate e l5,rotate e (preserve _ l5)⟩

theorem four_lattices {p : Int} (hp : Prime p) (v : Value J p) :
    On J (Line 1 2) p ∧ On J (Line (-1) 3) p ∧ On J (Both (Line 1 2) (Line (-1) 3)) p := by
  obtain ⟨x,y,e⟩ := v
  obtain ⟨p2,p3,_⟩ := exclude hp (e ▸ (cubes_seven x y).2 : p%7 = (x+2*y)^3%7)
  have l2 := at_two J (by decide) x y (by rw [e]; exact p2)
  have l3 := at_three J (by decide) x y (by rw [e]; exact p3)
  exact ⟨⟨x,y,l2,e⟩,⟨x,y,l3,e⟩,⟨x,y,⟨l2,l3⟩,e⟩⟩

end Examples

namespace Examples

-- On a nonroot line, a vector giving a multiple of q must reduce
-- to the origin. Homogeneity then gives divisibility by q cubed.
theorem line_cube (F : Form) (s : Int) (q : Nat) (pos : 0 < q)
    (test : ∀ a b : Fin q, Line s q a.val b.val → F.eval a.val b.val % q = 0 →
      a.val = 0 ∧ b.val = 0)
    {p : Int} (h : On F (Line s q) p) (d : p % q = 0) : p % (q : Int)^3 = 0 := by
  obtain ⟨x,y,l,rfl⟩ := h
  obtain ⟨a,u⟩ := residue q pos x
  obtain ⟨b,v⟩ := residue q pos y
  have t := test a b
  rw [u,v] at t
  rw [eval_mod] at d
  have line : Line s q (x%q) (y%q) := by
    unfold Line at *
    rw [Int.sub_emod, Int.emod_emod, mul_mod (a := s) rfl (Int.emod_emod y q),
      ← Int.sub_emod]
    exact l
  obtain ⟨ax,by'⟩ := t line d
  have xx : x%(q : Int) = 0 := by omega
  have yy : y%(q : Int) = 0 := by omega
  obtain ⟨a,ha⟩ := Int.dvd_iff_emod_eq_zero.mpr xx
  obtain ⟨b,hb⟩ := Int.dvd_iff_emod_eq_zero.mpr yy
  rw [ha,hb,homogeneity]
  exact Int.emod_eq_zero_of_dvd ⟨_,rfl⟩

theorem integer_differences :
    (Value J 36 ∧ ¬ On J (Line 1 2) 36 ∧ ¬ On J (Line (-1) 3) 36) ∧
    (On J (Line 1 2) 111 ∧ ¬ On J (Line (-1) 3) 111) ∧
    (On J (Line (-1) 3) 454 ∧ ¬ On J (Line 1 2) 454) := by
  have two := @line_cube J 1 2 (by decide) (by decide)
  have three := @line_cube J (-1) 3 (by decide) (by decide)
  refine ⟨⟨⟨1,0,rfl⟩,?_,?_⟩,⟨⟨1,1,by decide,rfl⟩,?_⟩,⟨⟨1,2,by decide,rfl⟩,?_⟩⟩
  · intro h; have := two h (by decide); contradiction
  · intro h; have := three h (by decide); contradiction
  · intro h; have := three h (by decide); contradiction
  · intro h; have := two h (by decide); contradiction

-- These are exact set differences, conditional only on the argument
-- p being a positive prime. The missing value is exhibited at (1,0).
theorem discrepancy_two {p : Int} (hp : Prime p) :
    (Value D2 p ∧ ¬ On D2 (Line 1 2) p) ↔ p = 2 := by
  constructor
  · rintro ⟨⟨x,y,rfl⟩,miss⟩
    by_cases d : D2.eval x y % 2 = 0
    · exact hp.2 2 (by decide) d
    exact False.elim (miss ⟨x,y,at_two D2 (by decide) x y d,rfl⟩)
  · rintro rfl
    refine ⟨⟨1,0,rfl⟩,fun h => ?_⟩
    have := line_cube D2 1 2 (by decide) (by decide) h (by decide)
    contradiction

theorem discrepancy_three {p : Int} (hp : Prime p) :
    (Value (P 3 1) p ∧ ¬ On (P 3 1) (Line (-1) 3) p) ↔ p = 3 := by
  constructor
  · rintro ⟨⟨x,y,rfl⟩,miss⟩
    by_cases d : (P 3 1).eval x y % 3 = 0
    · exact hp.2 3 (by decide) d
    exact False.elim (miss ⟨x,y,at_three (P 3 1) (by decide) x y d,rfl⟩)
  · rintro rfl
    refine ⟨⟨1,0,rfl⟩,fun h => ?_⟩
    have := line_cube (P 3 1) (-1) 3 (by decide) (by decide) h (by decide)
    contradiction

theorem discrepancy_five {p : Int} (hp : Prime p) :
    (Value (P 5 1) p ∧ ¬ On (P 5 1) (Line 2 5) p) ↔ p = 5 := by
  constructor
  · rintro ⟨⟨x,y,rfl⟩,miss⟩
    by_cases d : (P 5 1).eval x y % 5 = 0
    · exact hp.2 5 (by decide) d
    exact False.elim (miss (rotate rfl (at_five (P 5 1) (by decide) x y d)))
  · rintro rfl
    refine ⟨⟨1,0,rfl⟩,fun h => ?_⟩
    have := line_cube (P 5 1) 2 5 (by decide) (by decide) h (by decide)
    contradiction

theorem scaled_W (x y : Int) : W.eval (-3*x+11*y) x = 11*W'.eval x y := by
  simp only [W,W',P,Form.eval]
  grind

private theorem even (F : Form) (test : ∀ a b : Fin 2, F.eval a.val b.val % 2 = 0)
    (x y : Int) : F.eval x y % 2 = 0 := by
  obtain ⟨a,u⟩ := residue 2 (by decide) x
  obtain ⟨b,v⟩ := residue 2 (by decide) y
  rw [eval_mod]
  have t := test a b
  rw [u,v] at t
  exact t

theorem fixed_divisor {p : Int} (hp : Prime p) :
    (Value W p ↔ p = 2) ∧ (Value W' p ↔ p = 2) := by
  constructor
  · constructor
    · rintro ⟨x,y,rfl⟩
      exact hp.2 _ (by decide) (even W (by decide) x y)
    · rintro rfl; exact ⟨1,0,rfl⟩
  · constructor
    · rintro ⟨x,y,rfl⟩
      exact hp.2 _ (by decide) (even W' (by decide) x y)
    · rintro rfl; exact ⟨-1,0,rfl⟩

end Examples

/-! ## From a fixed irrational quotient to one ordered pair

These statements use the same integral cubic and prime definitions as
the certificates above. No irreducibility is needed for this step.
-/

open Examples

-- A nonnegative linear combination generating the ideal of the two
-- coordinates exists by descent on the absolute second coordinate.
private theorem combination (x y : Int) :
    ∃ a b, 0 ≤ a*x+b*y ∧ a*x+b*y ∣ x ∧ a*x+b*y ∣ y := by
  by_cases z : y = 0
  · subst y
    by_cases u : 0 ≤ x
    · exact ⟨1,0,by omega,⟨1,by grind⟩,⟨0,by grind⟩⟩
    · exact ⟨-1,0,by omega,⟨-1,by grind⟩,⟨0,by grind⟩⟩
  · obtain ⟨a,b,pos,hy,hr⟩ := combination y (x%y)
    have t := Int.emod_add_mul_ediv x y
    have e : b*x + (a-b*(x/y))*y = a*y + b*(x%y) := by grind
    refine ⟨b,a-b*(x/y),?_⟩
    rw [e]
    refine ⟨pos,?_,hy⟩
    obtain ⟨c,hc⟩ := hy
    obtain ⟨d,hd⟩ := hr
    exact ⟨d + c*(x/y),by grind⟩
termination_by y.natAbs
decreasing_by
  have := Int.emod_nonneg x z
  have := Int.emod_lt x z
  omega

theorem primitive {F : Form} {x y : Int} (p : Prime (F.eval x y)) :
    ∃ a b, a*x+b*y = 1 := by
  obtain ⟨a,b,pos,hx,hy⟩ := combination x y
  let g := a*x+b*y
  obtain ⟨c,e⟩ := hx
  obtain ⟨d,f⟩ := hy
  have prod : F.eval x y = g^3 * F.eval c d := by
    rw [← homogeneity]
    exact (congrArg (fun i => F.eval i y) e).trans (congrArg (F.eval (g*c)) f)
  have pp := p.1
  have gp : 0 ≤ g := pos
  have upper := Int.le_of_dvd (show 0 < F.eval x y by omega)
    (show g^3 ∣ F.eval x y from ⟨_,prod⟩)
  refine ⟨a,b,show g = 1 from ?_⟩
  by_cases big : 1 < g
  · have eq := p.2 g big (Int.emod_eq_zero_of_dvd ⟨g^2 * F.eval c d,by grind⟩)
    have t := Int.mul_le_mul_of_nonneg_right (show 2 ≤ g by omega) gp
    have u := Int.mul_le_mul_of_nonneg_right t gp
    grind
  · by_cases z : g = 0
    · rw [z] at prod
      grind
    · omega

-- The two primitive representatives are integral multiples of one
-- another. Their multipliers have product one, and the negative sign
-- would reverse the positive value of the odd form.
theorem same_direction {F : Form} {x y u v : Int}
    (p : Prime (F.eval x y)) (q : Prime (F.eval u v)) (h : x*v = u*y) :
    x = u ∧ y = v := by
  obtain ⟨a,b,e⟩ := primitive p
  obtain ⟨c,d,f⟩ := primitive q
  let k := c*x + d*y
  have ku : k*u = x := by unfold k; grind
  have kv : k*v = y := by unfold k; grind
  have unit : k * (a*u+b*v) = 1 := by grind
  have abs := congrArg Int.natAbs unit
  rw [Int.natAbs_mul, Int.natAbs_one] at abs
  have one := Nat.eq_one_of_dvd_one (n := k.natAbs) ⟨_,abs.symm⟩
  have pp := p.1
  have qq := q.1
  have values := homogeneity F k u v
  rw [ku,kv] at values
  rcases (show k = 1 ∨ k = -1 by omega) with t|t
  · rw [t] at ku kv
    omega
  · rw [t] at values
    grind

namespace Rotation
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] (r : Rotation K)

theorem fixes_int (z : Int) : r.s (z : K) = (z : K) := by
  have h1 : r.s 1 = 1 := by
    have t := r.mul 1 1
    have n := r.nonzero (show (1 : K) ≠ 0 from Ne.symm Field.zero_ne_one)
    grind
  have pos (n : Nat) : r.s (n : K) = (n : K) := by
    induction n with
    | zero => rw [Semiring.natCast_zero,r.zero]
    | succ n ih => rw [Semiring.natCast_succ,r.add,ih,h1]
  rcases Int.natAbs_eq z with e|e
  · exact (congrArg (fun i : Int => r.s (i : K)) e).trans
      (by rw [Ring.intCast_natCast, pos, ← Ring.intCast_natCast, ← e])
  · have t := congrArg (fun i : Int => (i : K)) e
    simp only [Ring.intCast_neg, Ring.intCast_natCast] at t
    have u : (z : K) + (z.natAbs : K) = 0 := by grind
    have v := congrArg r.s u
    rw [r.add, pos, r.zero] at v
    grind

def linear (a b : K) (x y : Int) := (x : K)*a + (y : K)*b

theorem linear_shift (a b : K) (x y : Int) :
    r.s (linear a b x y) = (x : K)*r.s a + (y : K)*r.s b := by
  simp only [linear,r.add,r.mul,r.fixes_int]

variable [IsCharP K 0]

theorem determine_first {F : Form} {a b u : K} {x y w t : Int}
    (basis : a*r.s b ≠ b*r.s a) (irr : r.s u ≠ u)
    (p : Prime (F.eval x y)) (q : Prime (F.eval w t))
    (z : r.tr (linear a b x y) = 0) (uz : r.tr (u*linear a b x y) = 0)
    (v : r.tr (linear a b w t) = 0) (uv : r.tr (u*linear a b w t) = 0) :
    x = w ∧ y = t := by
  have line := r.trace_line irr z uz v uv
  rw [r.linear_shift,r.linear_shift] at line
  unfold linear at line
  have e : ((x*t-w*y : Int) : K) = 0 := by
    rw [Ring.intCast_sub,Ring.intCast_mul,Ring.intCast_mul]
    grind
  have d := (IsCharP.intCast_eq_zero_iff 0 _).mp e
  have f : x*t-w*y = 0 := by simpa using d
  exact same_direction p q (by omega)

-- Once the first vector and the quotient agree, every remaining
-- vector is determined by its image under an injective coordinate map.
theorem ordered_fiber {α : Type} (F : Form) (a b : K) (x y : α → Int)
    (u : α → K) (basis : a*r.s b ≠ b*r.s a)
    (irr : ∀ i, r.s (u i) ≠ u i) (prime : ∀ i, Prime (F.eval (x i) (y i)))
    (traces : ∀ i, r.tr (linear a b (x i) (y i)) = 0 ∧
      r.tr (u i * linear a b (x i) (y i)) = 0)
    (joint : ∀ i j, x i = x j → y i = y j →
      u i*linear a b (x i) (y i) = u j*linear a b (x j) (y j) → i = j)
    (i j : α) (h : u i = u j) : i = j := by
  have v := (traces j).2
  rw [← h] at v
  obtain ⟨ex,ey⟩ := r.determine_first basis (irr i) (prime i) (prime j)
    (traces i).1 (traces i).2 (traces j).1 v
  exact joint i j ex ey (by rw [h,ex,ey])

end Rotation

/-! ## Basis matrices for the example lattices -/

namespace Examples

-- The columns are (u,0) and (v,w). In particular the index for
-- positive u,w is uw. Both identities hold even for singular matrices.
def Form.restrict (F : Form) (u v w : Int) : Form :=
  ⟨F.a*u^3, 3*F.a*u^2*v+F.b*u^2*w, 3*F.a*u*v^2+2*F.b*u*v*w+F.c*u*w^2,
    F.eval v w⟩

theorem eval_restrict (F : Form) (u v w i j : Int) :
    (F.restrict u v w).eval i j = F.eval (u*i+v*j) (w*j) := by
  simp only [Form.restrict,Form.eval]
  grind

theorem disc_restrict (F : Form) (u v w : Int) :
    (F.restrict u v w).disc = (u*w)^6 * F.disc := by
  simp only [Form.restrict, Form.disc, Form.eval]
  grind

def BasisFor (L : Int → Int → Prop) (u v w : Int) :=
  (∀ i j, L (u*i+v*j) (w*j)) ∧
  ∀ x y, L x y → u*((x-v*(y/w))/u) + v*(y/w) = x ∧ w*(y/w) = y

theorem basis_value {L : Int → Int → Prop} {u v w : Int} (F : Form) (p : Int)
    (h : BasisFor L u v w) : Value (F.restrict u v w) p ↔ On F L p := by
  constructor
  · rintro ⟨i,j,e⟩
    exact ⟨_,_,h.1 i j,(eval_restrict F u v w i j).symm.trans e⟩
  · rintro ⟨x,y,l,e⟩
    obtain ⟨a,b⟩ := h.2 x y l
    exact ⟨(x-v*(y/w))/u,y/w,by rw [eval_restrict,a,b,e]⟩

def sevenForms := [H, H.restrict 3 (-1) 1, H.restrict 9 (-1) 1,
  H.restrict 1 0 2, H.restrict 3 (-2) 2, H.restrict 5 2 1, H.restrict 15 2 1]
def fourForms := [J, J.restrict 2 1 1, J.restrict 3 (-1) 1, J.restrict 6 (-1) 1]

theorem different_discriminants :
    (sevenForms.map Form.disc).Nodup ∧ (fourForms.map Form.disc).Nodup := by decide

private theorem agreement {F : Form} {p : Int} {L : Int → Int → Prop} {u v w : Int}
    (h : BasisFor L u v w) (hit : Value F p → On F L p) :
    Value (F.restrict u v w) p ↔ Value F p :=
  (basis_value F p h).trans ⟨On.value,hit⟩

-- These equivalences quantify over every positive prime. No enumeration
-- of prime vectors, or search limit on their coordinates, enters.
theorem seven_prime_sets {p : Int} (hp : Prime p) :
    ∀ F ∈ sevenForms, Value F p ↔ Value H p := by
  intro F mem
  simp only [sevenForms, List.mem_cons, List.not_mem_nil, or_false] at mem
  have hit := @seven_lattices p hp
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Iff.rfl
  · apply agreement (L := Line (-1) 3) _ (fun h => (hit h).1)
    unfold BasisFor Line
    constructor <;> intros <;> omega
  · apply agreement (L := Line (-1) 9) _ (fun h => (hit h).2.1)
    unfold BasisFor Line
    constructor <;> intros <;> omega
  · apply agreement (L := EvenY) _ (fun h => (hit h).2.2.1)
    unfold BasisFor EvenY
    constructor <;> intros <;> omega
  · apply agreement (L := Both EvenY (Line (-1) 3)) _ (fun h => (hit h).2.2.2.1)
    unfold BasisFor Both EvenY Line
    constructor <;> intros <;> omega
  · apply agreement (L := Line 2 5) _ (fun h => (hit h).2.2.2.2.1)
    unfold BasisFor Line
    constructor <;> intros <;> omega
  · apply agreement (L := Both (Line 2 5) (Line (-1) 3)) _ (fun h => (hit h).2.2.2.2.2)
    unfold BasisFor Both Line
    constructor <;> intros <;> omega

theorem four_prime_sets {p : Int} (hp : Prime p) :
    ∀ F ∈ fourForms, Value F p ↔ Value J p := by
  intro F mem
  simp only [fourForms, List.mem_cons, List.not_mem_nil, or_false] at mem
  have hit := @four_lattices p hp
  rcases mem with rfl|rfl|rfl|rfl
  · exact Iff.rfl
  · apply agreement (L := Line 1 2) _ (fun h => (hit h).1)
    unfold BasisFor Line
    constructor <;> intros <;> omega
  · apply agreement (L := Line (-1) 3) _ (fun h => (hit h).2.1)
    unfold BasisFor Line
    constructor <;> intros <;> omega
  · apply agreement (L := Both (Line 1 2) (Line (-1) 3)) _ (fun h => (hit h).2.2)
    unfold BasisFor Both Line
    constructor <;> intros <;> omega

-- The projective chart y = 1 and the point at infinity.
abbrev NoRoot (F : Form) (p : Nat) :=
  F.eval 1 0 % p ≠ 0 ∧ ∀ t : Fin p, F.eval t.val 1 % p ≠ 0

theorem reductions :
    NoRoot A 2 ∧ NoRoot A 11 ∧ NoRoot (P 1 0) 2 ∧
    NoRoot H 2 ∧ NoRoot J 5 ∧ NoRoot D2 3 ∧
    NoRoot (P 3 1) 2 ∧ NoRoot (P 5 1) 2 ∧ NoRoot W 3 ∧
    (∀ t : Fin 11, ((t.val : Int)^2 + t.val + 1)%11 ≠ 0) := by decide

-- Encode the vertical chart y = 0 by the extra symbol 11.
abbrev slope (x y t : Int) : Prop :=
  (t = 11 ∧ y%11 = 0 ∧ x%11 ≠ 0) ∨ (t ≠ 11 ∧ y%11 ≠ 0 ∧ Line t 11 x y)

abbrev row (x y i j k : Int) : Prop :=
  A.eval x y = 5 ∧ slope x y i ∧ slope (-y) (x-y) j ∧ slope (y-x) (-x) k

theorem orbits_at_five :
    row (-3) 8 1 11 0 ∧ row 1 (-1) 10 6 2 ∧
    row 1 (-2) 5 8 3 ∧ row (-1) 3 7 9 4 ∧
    ([1,11,0,10,6,2,5,8,3,7,9,4] : List Nat).Nodup ∧
    (∀ t : Fin 12, t.val ∈ [1,11,0,10,6,2,5,8,3,7,9,4]) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide

theorem restricted_five :
    (A.restrict 11 1 1).eval (-1) 8 = 5 ∧ (A.restrict 11 10 1).eval 1 (-1) = 5 ∧
    (A.restrict 11 5 1).eval 1 (-2) = 5 ∧ (A.restrict 11 7 1).eval (-2) 3 = 5 := by decide

theorem nonsquarefree :
    ((P 1 0).restrict 1 0 2).eval 4 1 = 24 ∧
    ((P 1 0).restrict 1 0 2).eval (-2) 1 = 24 := by decide

end Examples

namespace Examples

-- Four sample values suffice to prove admissibility, since a fixed
-- divisor must divide their gcd. The implication is uniform in F.
def samples (F : Form) : Nat :=
  Nat.gcd (Int.gcd (F.eval 1 0) (F.eval 0 1)) (Int.gcd (F.eval 1 1) (F.eval 1 (-1)))

def Admissible (F : Form) : Prop :=
  ∀ q : Nat, 1 < q → ¬ ∀ x y, (q : Int) ∣ F.eval x y

theorem admissible_of_samples {F : Form} (h : samples F = 1) : Admissible F := by
  intro q big all
  have d : q ∣ samples F := Nat.dvd_gcd (Int.dvd_gcd (all 1 0) (all 0 1))
    (Int.dvd_gcd (all 1 1) (all 1 (-1)))
  rw [h] at d
  have := Nat.eq_one_of_dvd_one d
  omega

def NoZero (F : Form) : Prop := ∀ x y, F.eval x y = 0 → x = 0 ∧ y = 0

-- If no nonzero pair gives zero modulo q, a hypothetical nonzero
-- integral zero could be divided through by q indefinitely. The proof
-- uses descent on the sum of the two absolute coordinates.
private theorem descend (F : Form) (q : Nat) (big : 2 ≤ q)
    (test : ∀ a b : Fin q, F.eval a.val b.val % q = 0 → a.val = 0 ∧ b.val = 0)
    (x y : Int) (zero : F.eval x y = 0) : x = 0 ∧ y = 0 := by
  by_cases base : x = 0 ∧ y = 0
  · exact base
  obtain ⟨a,e⟩ := residue q (by omega) x
  obtain ⟨b,f⟩ := residue q (by omega) y
  have t := test a b
  rw [e,f,← eval_mod,zero] at t
  obtain ⟨ax,by'⟩ := t (Int.zero_emod _)
  obtain ⟨u,hu⟩ := Int.dvd_iff_emod_eq_zero.mpr (show x % (q : Int) = 0 by omega)
  obtain ⟨v,hv⟩ := Int.dvd_iff_emod_eq_zero.mpr (show y % (q : Int) = 0 by omega)
  rw [hu,hv,homogeneity] at zero
  have nz : (q : Int)^3 ≠ 0 := by
    have h : (q : Int) ≠ 0 := by omega
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    exact Int.mul_ne_zero (Int.mul_ne_zero h h) h
  have step : u.natAbs + v.natAbs < x.natAbs + y.natAbs := by
    have hx := congrArg Int.natAbs hu
    have hy := congrArg Int.natAbs hv
    rw [Int.natAbs_mul,Int.natAbs_natCast] at hx hy
    have lo := Nat.mul_le_mul_right u.natAbs big
    have hi := Nat.mul_le_mul_right v.natAbs big
    omega
  obtain ⟨eu,ev⟩ := descend F q big test u v ((Int.mul_eq_zero.mp zero).resolve_left nz)
  rw [hu,hv,eu,ev]
  grind
termination_by x.natAbs + y.natAbs
decreasing_by exact step

theorem restricted_no_zero {F : Form} (h : NoZero F) (u v w : Int)
    (hu : u ≠ 0) (hw : w ≠ 0) : NoZero (F.restrict u v w) := by
  intro i j t
  rw [eval_restrict] at t
  obtain ⟨a,b⟩ := h _ _ t
  have y := (Int.mul_eq_zero.mp b).resolve_left hw
  rw [y,Int.mul_zero,Int.add_zero] at a
  exact ⟨(Int.mul_eq_zero.mp a).resolve_left hu,y⟩

theorem example_hypotheses :
    (∀ F ∈ sevenForms, Admissible F ∧ NoZero F) ∧
    (∀ F ∈ fourForms, Admissible F ∧ NoZero F) := by
  have h : NoZero H := descend H 2 (by decide) (by decide)
  have j : NoZero J := descend J 5 (by decide) (by decide)
  constructor
  · intro F e
    simp only [sevenForms,List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      refine ⟨admissible_of_samples (by decide),?_⟩
    · exact h
    all_goals exact restricted_no_zero h _ _ _ (by decide) (by decide)
  · intro F e
    simp only [fourForms,List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl|rfl <;> refine ⟨admissible_of_samples (by decide),?_⟩
    · exact j
    all_goals exact restricted_no_zero j _ _ _ (by decide) (by decide)

end Examples

/-! ## Conditional counts for ordered representations

The predicates 'keep' can select the pairwise unrelated representations.
The hypotheses below describe what the field and alignment arguments must
supply. The existence of such data is a hypothesis.
-/

abbrev Point := Int × Int
def value (F : Form) (x : Point) := F.eval x.1 x.2

def Pairs (F G : Form) (X : Int) (keep : Point × Point → Prop) :=
  {t : Point × Point // Prime (value F t.1) ∧ value F t.1 ≤ X ∧
    value F t.1 = value G t.2 ∧ keep t}

def AtPrime (F : Form) :=
  ∀ p, Prime p → Fits {x // value F x = p} (3*C)

-- For a prime value the aligned ideal has at most three choices.
-- Within one choice the coordinate map is assumed injective.
theorem at_prime_of_generators {K : Type} (F : Form) (z : Point → K)
    (inj : ∀ a b, z a = z b → a = b) (ideal : Point → Fin 3)
    (count : ∀ p, Prime p → ∀ i, Fits {w // ∃ a,
      value F a = p ∧ ideal a = i ∧ z a = w} C) : AtPrime F := by
  intro p hp
  apply Fits.fibers (fun a => ideal a.val) (Fits.fin 3)
  intro i
  refine (count p hp i).pull (fun a => ⟨_,a.val.val,a.val.property,a.property,rfl⟩) ?_
  intro a b e
  have t := congrArg Subtype.val e
  exact Subtype.ext (Subtype.ext (inj _ _ t))

-- The logarithmic data are needed only after the two exceptional
-- sets have been removed and the alignment has been fixed.
structure LogBox (α R : Type) [Field R] [LE R] [LT R] (L D l : R) where
  x : α → R
  y : α → R
  z : α → R
  box : ∀ a, (-(4000*L) ≤ x a ∧ x a ≤ 4000*L) ∧
             (-(4000*L) ≤ y a ∧ y a ≤ 4000*L) ∧ x a + y a + z a = 0
  separated : ∀ a b, a ≠ b → ∃ d, D ≤ 7*l + 6*d ∧ l ≤ 2*d ∧
    (Far d (x a-x b) ∨ Far d (y a-y b) ∨ Far d (z a-z b))

section
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

theorem pair_rigidity (F G : Form) (X : Int) (keep : Point × Point → Prop)
    (A B : Point → Prop) (badA : Fits {x // A x} omitted) (badB : Fits {y // B y} omitted)
    (left : AtPrime F) (right : AtPrime G)
    (align : Pairs F G X keep → Fin 3) (L D l : R) (k : Nat)
    (top : 320000*L < ((k+1 : Nat) : R)*D)
    (data : ∀ i, LogBox {t : Pairs F G X keep //
      ¬ A t.val.1 ∧ ¬ B t.val.2 ∧ align t = i} R L D l) :
    Fits (Pairs F G X keep) (6*C^2 + 3*(k+1)^2) := by
  apply pair_bound (fun t => t.val.1) (fun t => t.val.2) A B k align badA badB
  · intro x
    by_cases h : Prime (value F x)
    · refine (right _ h).pull (fun a => ⟨a.val.val.2,?_⟩) ?_
      · rw [← a.val.property.2.2.1, a.property]
      · intro a b e
        have t := congrArg Subtype.val e
        exact Subtype.ext (Subtype.ext (Prod.ext (a.property.trans b.property.symm) t))
    · apply Fits.enlarge (m := 1) _ (by decide)
      apply Fits.one
      intro a _
      have t := a.val.property.1
      rw [a.property] at t
      exact False.elim (h t)
  · intro y
    by_cases h : Prime (value G y)
    · refine (left _ h).pull (fun a => ⟨a.val.val.1,?_⟩) ?_
      · rw [a.val.property.2.2.1,a.property]
      · intro a b e
        have t := congrArg Subtype.val e
        exact Subtype.ext (Subtype.ext (Prod.ext t (a.property.trans b.property.symm)))
    · apply Fits.enlarge (m := 1) _ (by decide)
      apply Fits.one
      intro a _
      have t := a.val.property.1
      rw [a.val.property.2.2.1,a.property] at t
      exact False.elim (h t)
  · intro i
    exact pair_packing (data i).x (data i).y (data i).z L D l k top
      (data i).box (data i).separated

end

structure Three where
  first : Point
  second : Point
  third : Point

private theorem three_ext {a b : Three} (x : a.first = b.first)
    (y : a.second = b.second) (z : a.third = b.third) : a = b := by
  cases a
  cases b
  grind

def Triples (F G H : Form) (keep : Three → Prop) :=
  {t : Three // Prime (value F t.first) ∧ value F t.first = value G t.second ∧
    value F t.first = value H t.third ∧ keep t}

namespace Rotation
variable {K : Type} [Field K] (r : Rotation K)
attribute [local instance] Semiring.natCast Ring.intCast

-- The first two coefficients are those of the first trace-plane map.
-- b and c take the other two vectors to the aligned conjugate elements.
-- Only the projected tuple and generator images occur in the last
-- three bounds. In particular their fibers need not be given as input.
structure Alignment (α : Type) (read : α → Three) (N : Nat) where
  a₁ : K
  a₂ : K
  independent : a₁*r.s a₂ ≠ a₂*r.s a₁
  b : Point → K
  c : Point → K
  binj : ∀ x y, b x = b y → x = y
  cinj : ∀ x y, c x = c y → x = y
  u : α → K
  v : α → K
  irr : ∀ x, r.Unrelated (u x) (v x)
  fixed : ∀ x y, r.norm (u x) = r.norm (u y) ∧ r.norm (v x) = r.norm (v y)
  equations : ∀ x,
    let t := read x
    let z := linear a₁ a₂ t.first.1 t.first.2
    r.tr z = 0 ∧ z ≠ 0 ∧ b t.second = u x*z ∧ c t.third = v x*z ∧
      r.tr (b t.second) = 0 ∧ r.tr (c t.third) = 0
  ess : Fits {w // Regular w ∧ ∃ x, r.tuple (u x) (v x) = w} N
  forward : Fits {a // r.tr a = 0 ∧ ∃ x, r.fwd (u x) (v x) = a} C
  backward : Fits {a // r.tr a = 0 ∧ ∃ x, r.rev (u x) (v x) = a} C

variable [IsCharP K 0] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

/-- N can be taken to be the integer part of the ESS estimate at
(5,4). The first prime condition already gives the primitive vector
needed for the line argument. -/
theorem triple_rigidity (F G H : Form) (keep : Three → Prop) (N : Nat)
    (align : Triples F G H keep → Fin 9)
    (data : ∀ i, r.Alignment {t : Triples F G H keep // align t = i}
      (fun a => a.val.val) N) :
    Fits (Triples F G H keep) (9*(N + C^2)) := by
  apply triple_bound align
  intro i
  let T := {t : Triples F G H keep // align t = i}
  let d := data i
  let z (a : T) := linear d.a₁ d.a₂ a.val.val.first.1 a.val.val.first.2
  have traces (a : T) : z a ≠ 0 ∧ r.tr (z a) = 0 ∧ r.tr (d.u a*z a) = 0 ∧
      r.tr (d.v a*z a) = 0 := by
    obtain ⟨p,n,b,c,q,t⟩ := d.equations a
    exact ⟨n,p,b ▸ q,c ▸ t⟩
  refine r.aligned_triples (fun _ _ h => cube_injective h)
    d.u d.v z d.irr traces d.fixed ?_ d.ess d.forward d.backward
  intro a b u v
  have t := (traces b).2.2.1
  rw [← u] at t
  have e := r.determine_first d.independent (d.irr a).left
    (F := F) a.val.property.1 b.val.property.1
    (traces a).2.1 (traces a).2.2.1 (traces b).2.1 t
  have first : a.val.val.first = b.val.val.first := Prod.ext e.1 e.2
  have eq : z a = z b := by unfold z; rw [first]
  obtain ⟨_,_,a₂,a₃,_⟩ := d.equations a
  obtain ⟨_,_,b₂,b₃,_⟩ := d.equations b
  have second : a.val.val.second = b.val.val.second := by
    apply d.binj
    rw [a₂,b₂]
    change d.u a*z a = d.u b*z b
    rw [u,eq]
  have third : a.val.val.third = b.val.val.third := by
    apply d.cinj
    rw [a₃,b₃]
    change d.v a*z a = d.v b*z b
    rw [v,eq]
  exact Subtype.ext (Subtype.ext (three_ext first second third))

end Rotation

/-! ## Coordinates on the trace plane

We now connect the counts above to a relation on actual integral vectors.
In a cyclic cubic extension the fixed elements of a generator are exactly
the rationals. We express that condition by an equation with the generator.
This avoids choosing a representation of rational numbers inside the field.
-/

namespace Rotation
variable {K : Type} [Field K] (r : Rotation K)
attribute [local instance] Semiring.natCast Ring.intCast

theorem sub (x y : K) : r.s (x-y) = r.s x - r.s y := by
  have t := r.add (x-y) y
  have e : x-y+y = x := by grind
  rw [e] at t
  grind

-- The alternating product of two trace-zero columns is fixed. In
-- particular the two Cramer numerators and the denominator are fixed.
def wedge (x y : K) := x*r.s y - y*r.s x

theorem wedge_fixed {x y : K} (hx : r.tr x = 0) (hy : r.tr y = 0) :
    r.s (r.wedge x y) = r.wedge x y := by
  simp only [wedge, r.sub, r.mul]
  unfold tr at hx hy
  grind

theorem fixed_div {x y : K} (hx : r.s x = x) (hy : r.s y = y) (ny : y ≠ 0) :
    r.s (x/y) = x/y := r.fixed_ratio ny (by rw [hx,hy]; grind)

theorem coordinates {a b z : K} (ha : r.tr a = 0) (hb : r.tr b = 0)
    (ind : a*r.s b ≠ b*r.s a) (hz : r.tr z = 0) :
    ∃ x y, r.s x = x ∧ r.s y = y ∧ x*a + y*b = z := by
  have n : r.wedge a b ≠ 0 := by unfold wedge; grind
  refine ⟨_,_,r.fixed_div (r.wedge_fixed hz hb) (r.wedge_fixed ha hb) n,
    r.fixed_div (r.wedge_fixed ha hz) (r.wedge_fixed ha hb) n,?_⟩
  have eq (t : K) : t/r.wedge a b * r.wedge a b = t := by grind
  have first := eq (r.wedge z b)
  have second := eq (r.wedge a z)
  unfold wedge at *
  grind

-- There is a concrete choice of annihilator in the cyclic case.
-- Multiplying x - θy by σθ - σ²θ puts both coefficients in the
-- trace kernel. Their first two conjugate rows are independent.
theorem annihilator {θ : K} (irr : r.s θ ≠ θ) :
    let a := r.s θ - r.s (r.s θ)
    let b := 0 - θ*a
    r.tr a = 0 ∧ r.tr b = 0 ∧ a*r.s b ≠ b*r.s a ∧
      ∀ x y : K, r.norm (x*a + y*b) = r.norm a * r.norm (x-θ*y) := by
  have nz : r.s θ - r.s (r.s θ) ≠ 0 := by
    have h := r.nonzero (show θ - r.s θ ≠ 0 by grind)
    rw [r.sub] at h
    exact h
  have nz' := r.nonzero nz
  rw [r.sub, r.cycle] at nz'
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · simp only [tr,r.sub,r.cycle]
    grind
  · simp only [tr,r.sub,r.zero,r.mul,r.cycle]
    grind
  · simp only [r.sub,r.zero,r.mul,r.cycle]
    grind
  · intro x y
    rw [← r.norm_mul]
    congr 1
    grind

def polynomial (F : Form) (x y : K) : K :=
  cubic (F.a : K) (F.b : K) (F.c : K) (F.d : K) x y

theorem polynomial_int (F : Form) (x y : Int) :
    polynomial F (x : K) (y : K) = (F.eval x y : K) := by
  simp only [polynomial,cubic,Form.eval,Ring.intCast_add,Ring.intCast_mul,Ring.intCast_pow]

structure Plane (F : Form) where
  a : K
  b : K
  ta : r.tr a = 0
  tb : r.tr b = 0
  independent : a*r.s b ≠ b*r.s a
  scale : K
  nonzero : scale ≠ 0
  represents : ∀ x y, r.s x = x → r.s y = y →
    r.norm (x*a + y*b) = scale * polynomial F x y

-- The splitting of the original cubic is input. The normalization here
-- need not be positive, since only ratios of the scales will be used.
def planeOfRoot (F : Form) (θ c : K) (irr : r.s θ ≠ θ) (nc : c ≠ 0)
    (split : ∀ x y, r.s x = x → r.s y = y →
      r.norm (x-θ*y) = c * polynomial F x y) : r.Plane F where
  a := r.s θ - r.s (r.s θ)
  b := 0 - θ*(r.s θ - r.s (r.s θ))
  ta := (r.annihilator irr).1
  tb := (r.annihilator irr).2.1
  independent := (r.annihilator irr).2.2.1
  scale := r.norm (r.s θ - r.s (r.s θ)) * c
  nonzero := by
    have n := r.nonzero (show θ - r.s θ ≠ 0 by grind)
    rw [r.sub] at n
    have := r.norm_ne n
    grind
  represents := by
    intro x y hx hy
    rw [(r.annihilator irr).2.2.2,split x y hx hy]
    grind

/-- A matrix over the fixed field, with ordinary substitution and a
prescribed image for the first column vector. -/
def Related (F G : Form) (p q : Point) : Prop :=
  ∃ i j k l : K, r.s i = i ∧ r.s j = j ∧ r.s k = k ∧ r.s l = l ∧
    i*l ≠ j*k ∧
    (∀ x y, r.s x = x → r.s y = y →
      polynomial G (i*x+j*y) (k*x+l*y) = polynomial F x y) ∧
    i*(p.1 : K)+j*(p.2 : K) = (q.1 : K) ∧ k*(p.1 : K)+l*(p.2 : K) = (q.2 : K)

variable {r} {F G : Form}

def Plane.atPoint (P : r.Plane F) (p : Point) := linear P.a P.b p.1 p.2

theorem Plane.trace (P : r.Plane F) (p : Point) : r.tr (P.atPoint p) = 0 := by
  have a := P.ta
  have b := P.tb
  simp only [atPoint,linear,tr,r.add,r.mul,r.fixes_int] at *
  grind

theorem Plane.norm_at (P : r.Plane F) (p : Point) :
    r.norm (P.atPoint p) = P.scale * (value F p : K) := by
  unfold atPoint linear value
  rw [P.represents _ _ (r.fixes_int _) (r.fixes_int _),polynomial_int]

theorem Plane.unique (P : r.Plane F) {x y u v : K}
    (hx : r.s x = x) (hy : r.s y = y) (hu : r.s u = u) (hv : r.s v = v)
    (eq : x*P.a+y*P.b = u*P.a+v*P.b) : x = u ∧ y = v := by
  have s := congrArg r.s eq
  simp only [r.add,r.mul,hx,hy,hu,hv] at s
  have := P.independent
  grind

variable [IsCharP K 0]

private theorem int_eq {x y : Int} (e : (x : K) = (y : K)) : x = y := by
  have h : ((x-y : Int) : K) = 0 := by rw [Ring.intCast_sub]; grind
  have t := (IsCharP.intCast_eq_zero_iff 0 _).mp h
  have : x-y = 0 := by simpa using t
  omega

theorem Plane.injective (P : r.Plane F) {p q : Point}
    (h : P.atPoint p = P.atPoint q) : p = q := by
  have t := P.unique (r.fixes_int p.1) (r.fixes_int p.2)
    (r.fixes_int q.1) (r.fixes_int q.2) h
  exact Prod.ext (int_eq t.1) (int_eq t.2)

theorem Plane.ne (P : r.Plane F) {p : Point} (prime : Prime (value F p)) :
    P.atPoint p ≠ 0 := by
  intro h
  have e := P.norm_at p
  rw [h] at e
  have n := P.nonzero
  have v : (value F p : K) = 0 := by unfold norm at e; grind
  have z := int_eq (y := 0) (show (value F p : K) = ((0 : Int) : K) by grind)
  have := prime.1
  omega

theorem quotient_norm (P : r.Plane F) (Q : r.Plane G) {p q : Point} {u : K}
    (prime : Prime (value F p)) (same : value F p = value G q)
    (eq : Q.atPoint q = u*P.atPoint p) : r.norm u * P.scale = Q.scale := by
  have t := Q.norm_at q
  rw [eq,r.norm_mul,P.norm_at,← same] at t
  have n := r.norm_ne (P.ne prime)
  rw [P.norm_at] at n
  grind

-- Multiplication by a fixed u sends the first basis into the second
-- trace plane. Cramer's rule gives the matrix columns, and the minor
-- after substitution is u² times the original nonzero minor.
theorem related_of_fixed (P : r.Plane F) (Q : r.Plane G) {p q : Point} {u : K}
    (prime : Prime (value F p)) (same : value F p = value G q)
    (eq : Q.atPoint q = u*P.atPoint p) (hu : r.s u = u) :
    r.Related F G p q := by
  have keep (a : K) (ha : r.tr a = 0) : r.tr (u*a) = 0 := by
    simp only [tr,r.mul,hu] at *
    grind
  obtain ⟨i,k,hi,hk,a⟩ := r.coordinates Q.ta Q.tb Q.independent (keep P.a P.ta)
  obtain ⟨j,l,hj,hl,b⟩ := r.coordinates Q.ta Q.tb Q.independent (keep P.b P.tb)
  have xfix (x y : K) (hx : r.s x = x) (hy : r.s y = y) :
      r.s (i*x+j*y) = i*x+j*y := by rw [r.add,r.mul,r.mul,hi,hj,hx,hy]
  have yfix (x y : K) (hx : r.s x = x) (hy : r.s y = y) :
      r.s (k*x+l*y) = k*x+l*y := by rw [r.add,r.mul,r.mul,hk,hl,hx,hy]
  have map (x y : K) :
      (i*x+j*y)*Q.a+(k*x+l*y)*Q.b = u*(x*P.a+y*P.b) := by grind
  have pp := P.ne prime
  have qq := Q.ne (show Prime (value G q) by rw [← same]; exact prime)
  have n : u ≠ 0 := by grind
  refine ⟨i,j,k,l,hi,hj,hk,hl,?_,?_,?_⟩
  · have sa := congrArg r.s a
    have sb := congrArg r.s b
    simp only [r.add,r.mul,hi,hj,hk,hl,hu] at sa sb
    have e : (i*l-j*k)*(Q.a*r.s Q.b-Q.b*r.s Q.a) =
        u^2*(P.a*r.s P.b-P.b*r.s P.a) := by grind
    have := P.independent
    grind
  · intro x y hx hy
    have t := Q.represents _ _ (xfix x y hx hy) (yfix x y hx hy)
    rw [map,r.norm_mul,P.represents x y hx hy,← Semiring.mul_assoc,
      quotient_norm P Q prime same eq] at t
    have := Q.nonzero
    grind
  · apply Q.unique (xfix _ _ (r.fixes_int _) (r.fixes_int _))
      (yfix _ _ (r.fixes_int _) (r.fixes_int _)) (r.fixes_int _) (r.fixes_int _)
    rw [map]
    exact eq.symm

end Rotation

/-! ## The group used for the five-variable equation

Use norm-one units. Two quotients in the same alignment differ by such
a unit, since their norms agree even in sign. A rank bound is expressed
by saying that a positive power of each element is a word in a fixed
list of generators and their inverses. The powers may vary by element.
-/

namespace Rotation
variable {K : Type} [Field K] (r : Rotation K)

structure Units where
  has : K → Prop
  one : has 1
  mul : ∀ {x y}, has x → has y → has (x*y)
  inv : ∀ {x}, has x → has x⁻¹
  shift : ∀ {x}, has x → has (r.s x)
  norm : ∀ {x}, has x → r.norm x = 1

def word (a b : K) (i j k l : Nat) := a^i*(a⁻¹)^j*(b^k*(b⁻¹)^l)

def Units.rankTwo {r : Rotation K} (U : r.Units) : Prop :=
  ∃ a b, U.has a ∧ U.has b ∧ ∀ x, U.has x →
    ∃ n i j k l : Nat, 0 < n ∧ x^n = word a b i j k l

namespace Five

def one : Five K := ⟨1,1,1,1,1⟩
def inv (w : Five K) : Five K := ⟨w.a⁻¹,w.b⁻¹,w.c⁻¹,w.d⁻¹,w.e⁻¹⟩
def power (w : Five K) (n : Nat) : Five K := ⟨w.a^n,w.b^n,w.c^n,w.d^n,w.e^n⟩

def wordOf (a b : Five K) (i j k l : Nat) :=
  ((a.power i).times (a.inv.power j)).times ((b.power k).times (b.inv.power l))

def Nonzero (w : Five K) : Prop := w.a ≠ 0 ∧ w.b ≠ 0 ∧ w.c ≠ 0 ∧ w.d ≠ 0 ∧ w.e ≠ 0

structure Group (G : Five K → Prop) : Prop where
  identity : G one
  mul : ∀ {x y}, G x → G y → G (x.times y)
  inverse : ∀ {x}, G x → G x.inv
  nz : ∀ {x}, G x → x.Nonzero

def rankFour (G : Five K → Prop) : Prop :=
  ∃ a b c d, G a ∧ G b ∧ G c ∧ G d ∧ ∀ w, G w →
    ∃ n i j k l p q s t : Nat, 0 < n ∧
      w.power n = (wordOf a b i j k l).times (wordOf c d p q s t)

theorem inverse_of_product {x y : Five K} (e : x.times y = one) :
    x.Nonzero ∧ x.inv = y := by
  cases x
  cases y
  simp only [times,one,Nonzero,inv,Five.mk.injEq] at *
  grind

end Five

-- This is the sole external counting hypothesis for nondegenerate
-- solutions. The coefficient signs are built into Regular. Thus the
-- actual coefficients are c.a, c.b, c.c, -c.d, -c.e.
def ESS (K : Type) [Field K] (N : Nat) : Prop :=
  ∀ G : Five K → Prop, Five.Group G → Five.rankFour G →
    ∀ c : Five K, c.Nonzero → Fits {w // G w ∧ Regular (c.times w)} N

theorem tuple_one : r.tuple 1 1 = Five.one := by
  have t := r.mul 1 1
  have n := r.nonzero (show (1 : K) ≠ 0 from Ne.symm Field.zero_ne_one)
  have h : r.s 1 = 1 := by grind
  simp only [tuple,normalized,fwd,rev,h,Semiring.one_mul,Five.one]
  congr 1 <;> grind

theorem tuple_inverse {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    (r.tuple x y).Nonzero ∧ (r.tuple x y).inv = r.tuple x⁻¹ y⁻¹ := by
  apply Five.inverse_of_product
  rw [← r.tuple_mul,show x*x⁻¹ = 1 by grind,show y*y⁻¹ = 1 by grind,r.tuple_one]

theorem tuple_power (x y : K) (n : Nat) :
    (r.tuple x y).power n = r.tuple (x^n) (y^n) := by
  induction n with
  | zero =>
    rw [Semiring.pow_zero,Semiring.pow_zero,r.tuple_one]
    simp only [Five.one,Five.power,Semiring.pow_zero]
  | succ n ih =>
    rw [Semiring.pow_succ,Semiring.pow_succ,r.tuple_mul,← ih]
    simp only [Five.times,Five.power,Semiring.pow_succ]

theorem tuple_word {a b c d : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (i j k l : Nat) :
    Five.wordOf (r.tuple a b) (r.tuple c d) i j k l =
      r.tuple (word a c i j k l) (word b d i j k l) := by
  simp only [Five.wordOf,(r.tuple_inverse ha hb).2,(r.tuple_inverse hc hd).2,
    r.tuple_power,← r.tuple_mul,word]

variable {r}

theorem Units.ne (U : r.Units) {x : K} (hx : U.has x) : x ≠ 0 := by
  have t := U.norm hx
  unfold Rotation.norm at t
  grind

def Units.image (U : r.Units) (w : Five K) :=
  ∃ x y, U.has x ∧ U.has y ∧ r.tuple x y = w

theorem Units.group (U : r.Units) : Five.Group U.image := by
  constructor
  · exact ⟨1,1,U.one,U.one,r.tuple_one⟩
  · rintro _ _ ⟨x,y,hx,hy,rfl⟩ ⟨a,b,ha,hb,rfl⟩
    exact ⟨_,_,U.mul hx ha,U.mul hy hb,r.tuple_mul x y a b⟩
  · rintro _ ⟨x,y,hx,hy,rfl⟩
    exact ⟨_,_,U.inv hx,U.inv hy,(r.tuple_inverse (U.ne hx) (U.ne hy)).2.symm⟩
  · rintro _ ⟨x,y,hx,hy,rfl⟩
    exact (r.tuple_inverse (U.ne hx) (U.ne hy)).1

private theorem pow_product (a : K) (i m : Nat) : a^(i*m) = (a^i)^m := by
  induction m with
  | zero => rw [Nat.mul_zero,Semiring.pow_zero,Semiring.pow_zero]
  | succ m ih => rw [Nat.mul_succ,Semiring.pow_add,ih,Semiring.pow_succ]

private theorem word_pow (a b : K) (i j k l m : Nat) :
    (word a b i j k l)^m = word a b (i*m) (j*m) (k*m) (l*m) := by
  simp only [word,CommSemiring.mul_pow,pow_product]

private theorem word_one (i j k l : Nat) : word (1 : K) 1 i j k l = 1 := by
  have h : (1 : K)⁻¹ = 1 := by grind
  simp only [word,h,Semiring.one_pow,Semiring.one_mul]

-- A common exponent nm works for the two unit coordinates. Its image
-- uses the generators from (a,1), (b,1), (1,a), (1,b).
theorem Units.image_rank (U : r.Units) (h : U.rankTwo) : Five.rankFour U.image := by
  obtain ⟨a,b,ha,hb,span⟩ := h
  refine ⟨r.tuple a 1,r.tuple b 1,r.tuple 1 a,r.tuple 1 b,
    ⟨_,_,ha,U.one,rfl⟩,⟨_,_,hb,U.one,rfl⟩,⟨_,_,U.one,ha,rfl⟩,⟨_,_,U.one,hb,rfl⟩,?_⟩
  rintro _ ⟨x,y,hx,hy,rfl⟩
  obtain ⟨n,i,j,k,l,hn,e⟩ := span x hx
  obtain ⟨m,p,q,s,t,hm,f⟩ := span y hy
  refine ⟨n*m,i*m,j*m,k*m,l*m,p*n,q*n,s*n,t*n,Nat.mul_pos hn hm,?_⟩
  have u := U.ne U.one
  rw [r.tuple_power,r.tuple_word (U.ne ha) u (U.ne hb) u,
    r.tuple_word u (U.ne ha) u (U.ne hb),word_one,word_one,← r.tuple_mul,
    Semiring.mul_one,Semiring.one_mul,pow_product x,Nat.mul_comm n m,
    pow_product y,e,f,word_pow,word_pow]

def Units.coset (U : r.Units) (a x : K) : Prop := ∃ e, U.has e ∧ x = a*e

theorem Units.products (U : r.Units) {a b x y : K}
    (hx : U.coset a x) (hy : U.coset b y) :
    U.coset (r.fwd a b) (r.fwd x y) ∧ U.coset (r.rev a b) (r.rev x y) := by
  obtain ⟨e,he,rfl⟩ := hx
  obtain ⟨f,hf,rfl⟩ := hy
  refine ⟨⟨_,U.mul he (U.shift hf),?_⟩,⟨_,U.mul he (U.shift (U.shift hf)),?_⟩⟩ <;>
    simp only [fwd,rev,r.mul] <;> grind

-- Counting an image only needs a choice of one preimage for each
-- output. No multiplicity estimate on the map from units is used.
theorem Units.regular_count (U : r.Units) {N : Nat} (h : U.rankTwo) (ess : ESS K N)
    {α : Type} {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (u v : α → K)
    (left : ∀ x, U.coset a (u x)) (right : ∀ x, U.coset b (v x)) :
    Fits {w // Regular w ∧ ∃ x, r.tuple (u x) (v x) = w} N := by
  let c := r.tuple a b
  let T := {w // U.image w ∧ Regular (c.times w)}
  have count : Fits T N :=
    ess U.image U.group (U.image_rank h) c (r.tuple_inverse ha hb).1
  let S := {w // Regular w ∧ ∃ x, r.tuple (u x) (v x) = w}
  have pre (w : S) : ∃ t : T, c.times t.val = w.val := by
    obtain ⟨x,e⟩ := w.property.2
    obtain ⟨i,hi,p⟩ := left x
    obtain ⟨j,hj,q⟩ := right x
    rw [p,q,r.tuple_mul] at e
    exact ⟨⟨r.tuple i j,⟨i,j,hi,hj,rfl⟩,e.symm ▸ w.property.1⟩,e⟩
  refine count.pull (fun w => Classical.choose (pre w)) ?_
  intro w z eq
  have f := Classical.choose_spec (pre w)
  rw [eq] at f
  exact Subtype.ext (f.symm.trans (Classical.choose_spec (pre z)))

end Rotation

/-! ## Alignments for the ordered counts

The arithmetic input for a pair of forms consists of three possible
conjugate planes for the second form, with one unit coset for each.
Only coverage is required. Even if several choices work, we count a
representation once by selecting one of them.
-/

namespace Rotation
variable {K : Type} [Field K] {r : Rotation K} {F G H : Form}

def ratio (P : r.Plane F) (Q : r.Plane G) (p q : Point) :=
  Q.atPoint q / P.atPoint p

structure Cover (P : r.Plane F) (G : Form) (U : r.Units) where
  plane : Fin 3 → r.Plane G
  base : Fin 3 → K
  nonzero : ∀ i, base i ≠ 0
  covers : ∀ p q, Prime (value F p) → value F p = value G q →
    ∃ i, U.coset (base i) (ratio P (plane i) p q)

def Units.Generators (U : r.Units) : Prop :=
  ∀ a, a ≠ 0 → Fits {z // r.tr z = 0 ∧ U.coset a z} C

-- In particular the product bound in the split case has no factor
-- for permutations of the three traces.
theorem Units.split_count (U : r.Units) (bound : U.Generators)
    {α : Type} {a : K} (ha : a ≠ 0) (z : α → K)
    (hz : ∀ x, U.coset a (z x)) :
    Fits {w // r.tr w = 0 ∧ ∃ x, z x = w} C := by
  refine (bound a ha).pull (fun w => ⟨w.val,w.property.1,?_⟩) ?_
  · obtain ⟨x,e⟩ := w.property.2
    rw [← e]
    exact hz x
  · intro _ _ e
    have t := congrArg Subtype.val e
    exact Subtype.ext t

def separatePairs (r : Rotation K) (F G : Form) (t : Point × Point) :=
  ¬ r.Related F G t.1 t.2

def separateTriples (r : Rotation K) (F G H : Form) (t : Three) :=
  ¬ r.Related F G t.first t.second ∧ ¬ r.Related F H t.first t.third ∧
  ¬ r.Related G H t.second t.third

abbrev ExceptionalPairs (r : Rotation K) (F G : Form) (X : Int) :=
  Pairs F G X (r.separatePairs F G)

abbrev ExceptionalTriples (r : Rotation K) (F G H : Form) :=
  Triples F G H (r.separateTriples F G H)

variable [IsCharP K 0]

theorem ratio_eq (P : r.Plane F) (Q : r.Plane G) {p : Point}
    (prime : Prime (value F p)) (q : Point) :
    Q.atPoint q = ratio P Q p q * P.atPoint p := by
  have := P.ne prime
  unfold ratio
  grind

theorem ratio_ne (P : r.Plane F) (Q : r.Plane G) {p q : Point}
    (prime : Prime (value F p)) (same : value F p = value G q) :
    ratio P Q p q ≠ 0 := by
  have := Q.ne (same ▸ prime)
  have := ratio_eq P Q prime q
  grind

theorem ratio_irr (P : r.Plane F) (Q : r.Plane G) {p q : Point}
    (prime : Prime (value F p)) (same : value F p = value G q)
    (apart : ¬ r.Related F G p q) : r.s (ratio P Q p q) ≠ ratio P Q p q :=
  fun fixed => apart (related_of_fixed P Q prime same (ratio_eq P Q prime q) fixed)

theorem ratios_unrelated (P : r.Plane F) (Q : r.Plane G) (T : r.Plane H)
    (w : r.ExceptionalTriples F G H) :
    r.Unrelated (ratio P Q w.val.first w.val.second) (ratio P T w.val.first w.val.third) := by
  obtain ⟨prime,fg,fh,ab,ac,bc⟩ := w.property
  have u := ratio_ne P Q prime fg
  have v := ratio_ne P T prime fh
  refine ⟨u,v,ratio_irr P Q prime fg ab,ratio_irr P T prime fh ac,?_⟩
  intro mixed
  apply bc
  apply related_of_fixed Q T (fg ▸ prime) (fg.symm.trans fh) _ (r.fixed_ratio u mixed.symm)
  have g := ratio_eq P Q prime w.val.second
  have t := ratio_eq P T prime w.val.third
  grind

theorem fixed_norm (P : r.Plane F) (Q : r.Plane G) {p q x y : Point}
    (hp : Prime (value F p)) (ep : value F p = value G q)
    (hx : Prime (value F x)) (ex : value F x = value G y) :
    r.norm (ratio P Q p q) = r.norm (ratio P Q x y) := by
  have a := quotient_norm P Q hp ep (ratio_eq P Q hp q)
  have b := quotient_norm P Q hx ex (ratio_eq P Q hx y)
  have n := P.nonzero
  grind

variable {N : Nat} {U : r.Units}

-- Build the data for one alignment from the common-prime and
-- non-equivalence conditions on the actual vectors.
def aligned {α : Type} (read : α → r.ExceptionalTriples F G H)
    (P : r.Plane F) (Q : r.Plane G) (T : r.Plane H)
    {a b : K} (na : a ≠ 0) (nb : b ≠ 0)
    (left : ∀ x, U.coset a (ratio P Q (read x).val.first (read x).val.second))
    (right : ∀ x, U.coset b (ratio P T (read x).val.first (read x).val.third))
    (rank : U.rankTwo) (ess : ESS K N) (gen : U.Generators) :
    r.Alignment α (fun x => (read x).val) N where
  a₁ := P.a
  a₂ := P.b
  independent := P.independent
  b := Q.atPoint
  c := T.atPoint
  binj := fun _ _ h => Q.injective h
  cinj := fun _ _ h => T.injective h
  u := fun x => ratio P Q (read x).val.first (read x).val.second
  v := fun x => ratio P T (read x).val.first (read x).val.third
  irr := fun x => ratios_unrelated P Q T (read x)
  fixed := fun x y =>
    ⟨fixed_norm P Q (read x).property.1 (read x).property.2.1
      (read y).property.1 (read y).property.2.1,
     fixed_norm P T (read x).property.1 (read x).property.2.2.1
      (read y).property.1 (read y).property.2.2.1⟩
  equations := fun x =>
    ⟨P.trace (read x).val.first,P.ne (read x).property.1,
      ratio_eq P Q (read x).property.1 _,ratio_eq P T (read x).property.1 _,
      Q.trace _,T.trace _⟩
  ess := U.regular_count rank ess na nb _ _ left right
  forward := U.split_count gen (a := r.fwd a b)
    (by have := r.nonzero nb; unfold fwd; grind) _
    (fun x => (U.products (left x) (right x)).1)
  backward := U.split_count gen (a := r.rev a b)
    (by have := r.nonzero (r.nonzero nb); unfold rev; grind) _
    (fun x => (U.products (left x) (right x)).2)

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem triples_of_cosets (P : r.Plane F) (Q : Cover P G U) (T : Cover P H U)
    (rank : U.rankTwo) (ess : ESS K N) (gen : U.Generators) :
    Fits (r.ExceptionalTriples F G H) (9*(N+C^2)) := by
  let S := r.ExceptionalTriples F G H
  have l (w : S) := Q.covers _ _ w.property.1 w.property.2.1
  have h (w : S) := T.covers _ _ w.property.1 w.property.2.2.1
  let i (w : S) := Classical.choose (l w)
  let j (w : S) := Classical.choose (h w)
  let tag (w : S) : Fin 9 := ⟨3*(i w).val+(j w).val,by omega⟩
  apply r.triple_rigidity F G H _ N tag
  intro t
  let m : Fin 3 := ⟨t.val/3,by omega⟩
  let n : Fin 3 := ⟨t.val%3,by omega⟩
  refine aligned (fun w : {w : S // tag w = t} => w.val) P (Q.plane m) (T.plane n)
    (Q.nonzero m) (T.nonzero n) ?_ ?_ rank ess gen
  · intro w
    have e : 3*(i w.val).val+(j w.val).val = t.val := congrArg Fin.val w.property
    have mi : m = i w.val := Fin.ext (by dsimp only [m]; omega)
    rw [mi]
    exact Classical.choose_spec (l w.val)
  · intro w
    have e : 3*(i w.val).val+(j w.val).val = t.val := congrArg Fin.val w.property
    have nj : n = j w.val := Fin.ext (by dsimp only [n]; omega)
    rw [nj]
    exact Classical.choose_spec (h w.val)

end Rotation

/-! ## From evaluated rows to the exceptional directions

The hypotheses here are local to a single reduced basis. They separate
the determinant lower bound from the estimates on the sizes of its
entries. We need no order on the set of directions and no enumeration.
-/

section Rows
open OrderedRing
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] {α : Type}

def Within (b x : R) := -b ≤ x ∧ x ≤ b

theorem Within.mul {a b x y : R} (f : Within a x) (g : Within b y) :
    Within (a*b) (x*y) := by
  unfold Within at *
  have h : 0 ≤ a := by grind
  have p := mul_le_mul_of_nonneg_left g.1 h
  have q := mul_le_mul_of_nonneg_left g.2 h
  by_cases e : 0 ≤ y
  · have := mul_le_mul_of_nonneg_right f.1 e
    have := mul_le_mul_of_nonneg_right f.2 e
    grind
  · have := mul_le_mul_of_nonneg_right f.1 (show 0 ≤ -y by grind)
    have := mul_le_mul_of_nonneg_right f.2 (show 0 ≤ -y by grind)
    grind

theorem evaluated_minor {x y z w a b c d h : R}
    (hx : Within a x) (hy : Within b y) (hz : Within c z) (hw : Within d w)
    (minor : Far h (x*w-y*z)) : h ≤ a*d + b*c := by
  have p := hx.mul hw
  have q := hy.mul hz
  unfold Far at minor
  unfold Within at p q
  grind

-- The letters m,t,Y refer to the increasing rearrangement of the
-- three magnitudes. row chooses a least one, including in a tie.
-- Each direction pair is tested with one further row. In the paper
-- every other row works since the integral vector minor is nonzero.
structure Rows (α R : Type) [Field R] [LE R] where
  h : R
  scale : 1 ≤ h
  L : α → Fin 3 → R
  Y : α → R
  m : α → R
  t : α → R
  row : α → Fin 3
  order : ∀ a, 0 ≤ m a ∧ m a ≤ t a ∧ t a ≤ Y a ∧ Y a ≤ 2*t a
  upper : ∀ a i, Within (Y a) (L a i)
  least : ∀ a, Within (m a) (L a (row a))
  apart : ∀ a b, a ≠ b → ∀ i, ∃ j, Far h (L a i*L b j - L a j*L b i)

namespace Rows
variable (B : Rows α R)

def ProductBound (X : R) := ∀ a, B.m a * B.t a * B.Y a ≤ X

theorem positive (a : α) : 0 ≤ B.Y a := by
  have := B.order a
  grind

theorem minor (a b : α) (ne : a ≠ b) : B.h ≤ 2*B.Y a*B.Y b := by
  obtain ⟨j,h⟩ := B.apart a b ne 0
  have := evaluated_minor (B.upper a 0) (B.upper a j) (B.upper b 0) (B.upper b j) h
  grind

theorem gap {X : R} (bound : B.ProductBound X) (a b : α) (ne : a ≠ b)
    (same : B.row a = B.row b) (le : B.Y a ≤ B.Y b) :
    B.h*B.Y a^2 ≤ 4*X*B.Y b := by
  obtain ⟨j,h⟩ := B.apart a b ne (B.row a)
  have m := B.least b
  rw [← same] at m
  have det := evaluated_minor (B.least a) (B.upper a j) m (B.upper b j) h
  have low (x : α) := least_row (B.order x).1 (B.positive x)
    (B.order x).2.2.2 (bound x)
  exact minor_gap (B.positive a) le (B.order b).1 (by grind) (low a) (low b)

def Large (X : R) (i : Fin 3) :=
  {a // B.row a = i ∧ (2*X*B.h^6)^16 < B.Y a}

/-- This is the external large-solution input, with the exponent 5/2
cleared by squaring. The two real logarithm estimates are supplied
separately from the integer count. -/
def Roth {β : Type} (H d : β → R) (root : R) : Prop :=
  ∃ (n : Nat) (l t : R), 0 ≤ l ∧ 10*l ≤ 18 ∧ 10*t ≤ 13 ∧
    (n : R) ≤ 2^28*l*t ∧ Fits {w // 2 < H w ∧ root < H w ∧ d w^2 * H w^5 < 1} n

-- A fraction space and reduced-basis inequalities for each of the
-- three real roots. y and e represent |y| and |x - ξy| respectively.
def Approximation (X : R) : Prop :=
  ∀ i, ∃ (β : Type) (frac : B.Large X i → β) (H d : β → R)
      (root : R) (e y : B.Large X i → R),
    root^3 ≤ 24*B.h^3*(25*B.h^3)^3 ∧
    (∀ a, 0 ≤ H (frac a) ∧ H (frac a) ≤ 4*B.Y a.val ∧
      B.Y a.val ≤ 4*B.h*H (frac a)) ∧
    (∀ a, e a ≤ 4*B.h^2*B.m a.val) ∧
    (∀ a, H (frac a) = y a ∨ H (frac a) ≤ e a + 25*B.h^3*y a) ∧
    (∀ a, 0 ≤ d (frac a) ∧ (0 < y a → d (frac a)*y a = e a)) ∧
    (∀ a b, 0 < y a → 0 < y b → frac a = frac b → a = b) ∧
    Roth H d root

theorem large {X : R} (lo : 2 ≤ X) (bound : B.ProductBound X)
    (input : B.Approximation X) (i : Fin 3) : Fits (B.Large X i) perRoot := by
  obtain ⟨β,frac,H,d,root,e,y,height,basis,leading,slope,dist,reduced,
    n,l,t,p,u,v,count,sol⟩ := input i
  exact large_directions frac H d (fun a => B.Y a.val) (fun a => B.t a.val)
    (fun a => B.m a.val) e y X B.h root lo B.scale height
    (fun a => ⟨(B.order _).1,B.positive _,(B.order _).2.2.2,bound a.val⟩)
    basis (fun a => a.property.2) leading slope dist reduced
    (sol.enlarge (root_budget n l t p u v count))

theorem exceptions {X : R} (lo : 2 ≤ X) (bound : B.ProductBound X)
    (input : B.Approximation X) :
    Fits {a // X^992 < B.Y a} omitted :=
  height_exceptions B.Y B.row X B.h lo B.scale B.positive B.minor (B.gap bound)
    (B.large lo bound input)

-- The lower bound on the product propagates the upper bound for the
-- largest row to a two-sided window for every row.
theorem window {X : R} (lo : 2 ≤ X) {a : α} (prod : 1 ≤ B.m a*B.t a*B.Y a)
    (good : ¬ X^992 < B.Y a) {f : R} (hf : B.m a ≤ f ∧ f ≤ B.Y a) :
    1 ≤ f*X^2000 ∧ f ≤ X^2000 := by
  obtain ⟨m,mt,ty,_⟩ := B.order a
  have y := B.positive a
  have b := times_le hf.1 ty (by grind) (by grind)
  have h := mul_le_mul_of_nonneg_right b y
  exact row_window lo y (by grind) (by grind) (by grind) hf.2

-- A generator needs the height test at 2 but the gap at 1. These
-- different cutoffs are kept explicit through the application.
theorem generators (bound : B.ProductBound 1) (input : B.Approximation 2)
    (sum : ∀ a, B.L a 0 + B.L a 1 + B.L a 2 = 0)
    (diff : ∀ a b, a ≠ b → Far 1
      ((B.L a 0 - B.L b 0)*(B.L a 1 - B.L b 1)*(B.L a 2 - B.L b 2))) :
    Fits α C := by
  have two : B.ProductBound 2 := fun a => Std.le_trans (bound a) (by grind)
  refine generators_from_rows B.Y (fun a => B.L a 0) (fun a => B.L a 1)
    (fun a => B.L a 2) B.row B.h B.scale B.positive B.minor ?_
    (B.large (by grind) two input) ?_ diff
  · intro a b ne same le
    have := B.gap bound a b ne same le
    grind
  · intro a lt
    have x := B.upper a 0
    have y := B.upper a 1
    unfold Within at x y
    exact ⟨by unfold Small; grind,by unfold Small; grind,sum a⟩

end Rows
end Rows

/-! ## Cosets and logarithms for the pair bound -/

def Representations (F : Form) (cut : Int) :=
  {p : Point // Prime (value F p) ∧ value F p ≤ cut}

namespace Rotation
variable {K R : Type} [Field K] [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] {r : Rotation K} {U : r.Units}
  {F G : Form} {cut : Int} {X : R}

-- The geometric input is for generators of a fixed ideal in trace
-- coordinates. For a negative norm the sign can first be reversed.
def Units.GeneratorRows (U : r.Units) (R : Type) [Field R] [LE R] [LT R] : Prop :=
  ∀ a, a ≠ 0 → ∃ B : Rows {z // r.tr z = 0 ∧ U.coset a z} R,
    B.ProductBound 1 ∧ B.Approximation 2 ∧
    (∀ z, B.L z 0 + B.L z 1 + B.L z 2 = 0) ∧
    (∀ z w, z ≠ w → Far 1
      ((B.L z 0 - B.L w 0)*(B.L z 1 - B.L w 1)*(B.L z 2 - B.L w 2)))

theorem Units.generators_of_rows (h : U.GeneratorRows R) : U.Generators := by
  intro a ha
  obtain ⟨B,prod,input,sum,diff⟩ := h a ha
  exact B.generators prod input sum diff

-- At a fixed prime the ideal argument supplies up to three cosets.
-- A coset can be repeated or unused, also when the prime is not split.
def PrimeCover (P : r.Plane F) (U : r.Units) : Prop :=
  ∀ p, Prime p → ∃ a : Fin 3 → K, (∀ i, a i ≠ 0) ∧
    ∀ w, value F w = p → ∃ i, U.coset (a i) (P.atPoint w)

theorem at_prime_of_cosets [IsCharP K 0] (P : r.Plane F)
    (h : PrimeCover P U) (gen : U.Generators) : AtPrime F := by
  intro p hp
  obtain ⟨a,n,cover⟩ := h p hp
  let S := {x // value F x = p}
  let idx (w : S) := Classical.choose (cover w.val w.property)
  apply Fits.fibers idx (Fits.fin 3)
  intro i
  refine (gen _ (n i)).pull (fun w => ⟨P.atPoint w.val.val,P.trace _,?_⟩) ?_
  · have h : U.coset (a (idx w.val)) (P.atPoint w.val.val) :=
      Classical.choose_spec (cover w.val.val w.val.property)
    rw [w.property] at h
    exact h
  · intro x y e
    have eq := congrArg Subtype.val e
    exact Subtype.ext (Subtype.ext (P.injective eq))

/-- The inequalities on a nonidentity norm-one unit are the two
logarithmic consequences of the discriminant and integral-norm tests.
The function log acts on positive magnitudes. The three coordinates
of emb are logs of absolute values in the three real embeddings. -/
structure Logs (U : r.Units) (R : Type) [Field R] [LE R] [LT R] where
  log : R → R
  mono : ∀ {x y}, 0 < x → x ≤ y → log x ≤ log y
  mul : ∀ {x y}, 0 < x → 0 < y → log (x*y) = log x + log y
  emb : K → Fin 3 → R
  div : ∀ {x y}, x ≠ 0 → y ≠ 0 → ∀ i, emb (x/y) i = emb x i - emb y i
  primeLog : Int → R
  D : R
  positive : 0 < D
  unit : ∀ {e}, U.has e → e ≠ 1 → ∃ d,
    D ≤ 7*log 2 + 6*d ∧ log 2 ≤ 2*d ∧
    (Far d (emb e 0) ∨ Far d (emb e 1) ∨ Far d (emb e 2))

namespace Logs
open OrderedRing
attribute [local instance] Semiring.natCast Ring.intCast
variable (g : Logs U R)

theorem power {x : R} (h : 0 < x) (n : Nat) :
    g.log (x^n) = (n : R)*g.log x := by
  induction n with
  | zero =>
    have := g.mul (x := 1) (y := 1) (by grind) (by grind)
    rw [Semiring.pow_zero,Semiring.natCast_zero]
    grind
  | succ n ih =>
    rw [Semiring.pow_succ,g.mul (positive_pow h n) h,ih,Semiring.natCast_succ]
    grind

theorem inside {f : R} (lo : 2 ≤ X) (nonneg : 0 ≤ f)
    (window : 1 ≤ f*X^2000 ∧ f ≤ X^2000) :
    -(2000*g.log X) ≤ g.log f ∧ g.log f ≤ 2000*g.log X := by
  have p : 0 < X := by grind
  have t := positive_pow p 2000
  have fp : 0 < f := by
    by_cases z : f = 0
    · rw [z] at window
      grind
    · grind
  have upper := g.mono fp window.2
  have lower := g.mono (by grind) window.1
  rw [g.mul fp t,g.power p] at lower
  rw [g.power p] at upper
  have := g.mul (x := 1) (y := 1) (by grind) (by grind)
  grind

-- A fixed center works on the entire alignment. Conjugating the
-- second plane may permute its rows, which leaves both extremes intact.
structure Matches (P : r.Plane F) (B : Rows (Representations F cut) R) where
  center : R
  sizes : ∀ (a : Representations F cut) (i : Fin 3), ∃ f,
    (B.m a ≤ f ∧ f ≤ B.Y a) ∧ g.emb (P.atPoint a.val) i = center + g.log f
  sum : ∀ a : Representations F cut,
    let z := P.atPoint a.val
    g.emb z 0 + g.emb z 1 + g.emb z 2 = 3*center + g.primeLog (value F a.val)

end Logs

structure PrimeRows (F : Form) (cut : Int) (X : R) where
  B : Rows (Representations F cut) R
  upper : B.ProductBound X
  lower : ∀ a, 1 ≤ B.m a * B.t a * B.Y a
  approximation : B.Approximation X

namespace PrimeRows
variable (A : PrimeRows F cut X)

def Bad (p : Point) : Prop :=
  ∃ a : Representations F cut, a.val = p ∧ X^992 < A.B.Y a

theorem omitted_points (lo : 2 ≤ X) : Fits {p // A.Bad p} omitted := by
  refine (A.B.exceptions lo A.upper A.approximation).pull
    (fun p => ⟨Classical.choose p.property,(Classical.choose_spec p.property).2⟩) ?_
  intro p q e
  have t := congrArg (fun a => a.val.val) e
  exact Subtype.ext ((Classical.choose_spec p.property).1.symm.trans
    (t.trans (Classical.choose_spec q.property).1))

theorem centered (g : Logs U R) (P : r.Plane F) (m : g.Matches P A.B)
    (lo : 2 ≤ X) (a : Representations F cut) (good : ¬ A.Bad a.val) (i : Fin 3) :
    -(2000*g.log X) ≤ g.emb (P.atPoint a.val) i - m.center ∧
      g.emb (P.atPoint a.val) i - m.center ≤ 2000*g.log X := by
  obtain ⟨f,h,e⟩ := m.sizes a i
  have n : 0 ≤ f := Std.le_trans (A.B.order _).1 h.1
  have w := A.B.window lo (A.lower a) (fun t => good ⟨a,rfl,t⟩) h
  have := g.inside lo n w
  rw [e]
  grind

end PrimeRows
end Rotation

namespace Rotation
variable {K R : Type} [Field K] [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] {r : Rotation K} {U : r.Units}
  {F G : Form} {cut : Int} {X : R}

theorem Units.quotient (U : r.Units) {a x y : K} (na : a ≠ 0)
    (hx : U.coset a x) (hy : U.coset a y) : U.has (x/y) := by
  obtain ⟨i,u,rfl⟩ := hx
  obtain ⟨j,v,rfl⟩ := hy
  have n := U.ne v
  have e : a*i/(a*j) = i*j⁻¹ := by
    rw [Field.div_eq_mul_inv,Field.inv_mul]
    grind
  rw [e]
  exact U.mul u (U.inv v)

variable [IsCharP K 0]

theorem ratio_injective (P : r.Plane F) (Q : r.Plane G)
    {w t : r.ExceptionalPairs F G cut}
    (e : ratio P Q w.val.1 w.val.2 = ratio P Q t.val.1 t.val.2) : w = t := by
  obtain ⟨wp,_,wg,wn⟩ := w.property
  obtain ⟨tp,_,tg,_⟩ := t.property
  have x := Q.trace w.val.2
  have y := Q.trace t.val.2
  rw [ratio_eq P Q wp w.val.2] at x
  rw [ratio_eq P Q tp t.val.2,← e] at y
  have eq := r.determine_first P.independent (ratio_irr P Q wp wg wn)
    (F := F) wp tp (P.trace w.val.1) x (P.trace t.val.1) y
  have first : w.val.1 = t.val.1 := Prod.ext eq.1 eq.2
  apply Subtype.ext
  refine Prod.ext first (Q.injective ?_)
  rw [ratio_eq P Q wp w.val.2,ratio_eq P Q tp t.val.2,e,first]

-- Center each quotient by the difference of the two fixed centers.
-- Subtracting two such coordinates cancels both centers. The resulting
-- unit is nontrivial by the trace-line argument for the ordered pair.
def box_of_coset {α : Type} (read : α → r.ExceptionalPairs F G cut)
    (inj : ∀ w t, read w = read t → w = t)
    (P : r.Plane F) (Q : r.Plane G) {a : K} (na : a ≠ 0)
    (coset : ∀ w, U.coset a (ratio P Q (read w).val.1 (read w).val.2))
    (A : PrimeRows F cut X) (B : PrimeRows G cut X)
    (left : ∀ w, ¬ A.Bad (read w).val.1) (right : ∀ w, ¬ B.Bad (read w).val.2)
    (g : Logs U R) (m : g.Matches P A.B) (n : g.Matches Q B.B) (lo : 2 ≤ X) :
    LogBox α R (g.log X) g.D (g.log 2) := by
  let u (w : α) := ratio P Q (read w).val.1 (read w).val.2
  let c (w : α) (i : Fin 3) := g.emb (u w) i - (n.center - m.center)
  have nz (w : α) : u w ≠ 0 := ratio_ne P Q (read w).property.1 (read w).property.2.2.1
  refine ⟨fun w => c w 0,fun w => c w 1,fun w => c w 2,?_,?_⟩
  · intro w
    let p := (read w).val.1
    let q := (read w).val.2
    obtain ⟨hp,le,eq,_⟩ := (read w).property
    have hq : Prime (value G q) := eq ▸ hp
    let s : Representations F cut := ⟨p,hp,le⟩
    let t : Representations G cut := ⟨q,hq,eq ▸ le⟩
    have row (i : Fin 3) :
        c w i = (g.emb (Q.atPoint q) i - n.center) - (g.emb (P.atPoint p) i - m.center) := by
      unfold c u ratio
      rw [g.div (Q.ne hq) (P.ne hp)]
      grind
    have small (i : Fin 3) : -(4000*g.log X) ≤ c w i ∧ c w i ≤ 4000*g.log X := by
      rw [row]
      exact log_difference (B.centered g Q n lo t (right w) i)
        (A.centered g P m lo s (left w) i)
    refine ⟨small 0,small 1,?_⟩
    have f := m.sum s
    have h := n.sum t
    dsimp only [s,t] at f h
    have same : value F p = value G q := eq
    rw [same] at f
    rw [row,row,row]
    grind
  · intro w t ne
    have unit := U.quotient na (coset w) (coset t)
    have notOne : u w/u t ≠ 1 := by
      intro e
      have := nz t
      exact ne (inj _ _ (ratio_injective P Q (by change u w = u t; grind)))
    obtain ⟨d,disc,norm,far⟩ := g.unit unit notOne
    refine ⟨d,disc,norm,?_⟩
    have diff (i : Fin 3) : g.emb (u w/u t) i = c w i - c t i := by
      rw [g.div (nz w) (nz t)]
      unfold c
      grind
    change Far d (g.emb (u w/u t) 0) ∨ Far d (g.emb (u w/u t) 1) ∨
      Far d (g.emb (u w/u t) 2) at far
    rw [diff,diff,diff] at far
    exact far

end Rotation

/-! ## Conditional forms of both bounds of Theorem 1

For a real X take cut to be its integer part. The estimates on the
rows are at X itself. The pair conclusion includes the comparison
with the displayed bound after multiplying by the positive D².
-/

namespace Rotation
variable {K R : Type} [Field K] [IsCharP K 0] [Field R] [LE R] [LT R]
  [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
  {r : Rotation K} {U : r.Units} {F G H : Form} {cut : Int} {X : R}
attribute [local instance] Semiring.natCast Ring.intCast

theorem pair_estimate (P : r.Plane F) (Q : Cover P G U)
    (pf : PrimeCover P U) (pg : PrimeCover (Q.plane 0) U)
    (gen : U.GeneratorRows R) (A : PrimeRows F cut X) (B : PrimeRows G cut X)
    (lo : 2 ≤ X) (g : Logs U R) (m : g.Matches P A.B)
    (n : ∀ i, g.Matches (Q.plane i) B.B)
    (k : Nat) (floor : (k : R)*g.D ≤ 320000*g.log X)
    (top : 320000*g.log X < ((k+1 : Nat) : R)*g.D) :
    Fits (r.ExceptionalPairs F G cut) (6*C^2 + 3*(k+1)^2) ∧
    ((6*C^2 + 3*(k+1)^2 : Nat) : R)*g.D^2 ≤
      6*(C : R)^2*g.D^2 + 3*(g.D + 320000*g.log X)^2 := by
  let S := r.ExceptionalPairs F G cut
  have choice (w : S) := Q.covers _ _ w.property.1 w.property.2.2.1
  let tag (w : S) := Classical.choose (choice w)
  have bound := Units.generators_of_rows gen
  refine ⟨pair_rigidity F G cut _ A.Bad B.Bad (A.omitted_points lo) (B.omitted_points lo)
    (at_prime_of_cosets P pf bound) (at_prime_of_cosets _ pg bound) tag
    (g.log X) g.D (g.log 2) k top ?_,pair_rounding k _ _ g.positive floor⟩
  intro i
  let T := {w : S // ¬ A.Bad w.val.1 ∧ ¬ B.Bad w.val.2 ∧ tag w = i}
  refine box_of_coset (fun w : T => w.val) (fun _ _ h => Subtype.ext h)
    P (Q.plane i) (Q.nonzero i) ?_ A B (fun w => w.property.1)
      (fun w => w.property.2.1) g m (n i) lo
  intro w
  have h : U.coset (Q.base (tag w.val))
      (ratio P (Q.plane (tag w.val)) w.val.val.1 w.val.val.2) :=
    Classical.choose_spec (choice w.val)
  rw [w.property.2.2] at h
  exact h

-- For ESS take N = floor(exp(essExponent 5 4)). As in the paper, the
-- bound on triples uses no height cutoff on any of the input vectors.
theorem triple_estimate [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
    [OrderedRing K] (P : r.Plane F) (Q : Cover P G U) (T : Cover P H U)
    (gen : U.GeneratorRows R) (rank : U.rankTwo) {N : Nat} (ess : ESS K N) :
    Fits (r.ExceptionalTriples F G H) (9*(N+C^2)) :=
  triples_of_cosets P Q T rank ess (Units.generators_of_rows gen)

end Rotation

/-! ## Integral changes of variables and the witnesses in Section 5

For the four restrictions at 11 equal discriminants alone give no
separation. We will use a second covariant, the quadratic Hessian,
and check a short list of its smallest possible values.
-/

namespace Examples

def Form.change (F : Form) (i j k l : Int) : Form :=
  ⟨F.eval i k,
    3*F.a*i^2*j + F.b*(i^2*l+2*i*j*k) + F.c*(j*k^2+2*i*k*l) + 3*F.d*k^2*l,
    3*F.a*i*j^2 + F.b*(j^2*k+2*i*j*l) + F.c*(i*l^2+2*j*k*l) + 3*F.d*k*l^2,
    F.eval j l⟩

theorem eval_change (F : Form) (i j k l x y : Int) :
    (F.change i j k l).eval x y = F.eval (i*x+j*y) (k*x+l*y) := by
  simp only [Form.change,Form.eval]
  grind

def Form.hessian (F : Form) (x y : Int) :=
  (F.b^2-3*F.a*F.c)*x^2 + (F.b*F.c-9*F.a*F.d)*x*y + (F.c^2-3*F.b*F.d)*y^2

theorem change_hessian (F : Form) (i j k l x y : Int) :
    (F.change i j k l).hessian x y =
      (i*l-j*k)^2 * F.hessian (i*x+j*y) (k*x+l*y) := by
  simp only [Form.change,Form.eval,Form.hessian]
  grind

-- The discriminant of the quadratic Hessian is -3 times that of
-- the cubic. Evaluating at two columns and their sum recovers its
-- three coefficients without dividing by 2.
private theorem hessian_disc (F : Form) (i j k l : Int) :
    4*F.hessian i k * F.hessian j l -
      (F.hessian (i+j) (k+l) - F.hessian i k - F.hessian j l)^2 =
    3*(i*l-j*k)^2*F.disc := by
  simp only [Form.hessian,Form.disc]
  grind

theorem change_disc (F : Form) (i j k l : Int) :
    (F.change i j k l).disc = (i*l-j*k)^6 * F.disc := by
  have a := hessian_disc (F.change i j k l) 1 0 0 1
  simp only [change_hessian,Int.mul_one,Int.mul_zero,Int.add_zero,
    Int.zero_add] at a
  have b := hessian_disc F i j k l
  have c := congrArg (fun x => (i*l-j*k)^4*x) b
  grind

-- Unimodularity over the integers is expressed by det² = 1.
def IntegralMap (F G : Form) (i j k l : Int) : Prop :=
  (i*l-j*k)^2 = 1 ∧ ∀ x y, F.eval x y = G.eval (i*x+j*y) (k*x+l*y)

def Equivalent (F G : Form) : Prop := ∃ i j k l, IntegralMap F G i j k l

variable {F G : Form} {i j k l : Int}

theorem IntegralMap.coefficients (h : IntegralMap F G i j k l) :
    F = G.change i j k l := by
  have eval (x y : Int) : F.eval x y = (G.change i j k l).eval x y :=
    (h.2 x y).trans (eval_change G i j k l x y).symm
  generalize G.change i j k l = T at eval ⊢
  have a := eval 1 0
  have b := eval 0 1
  have c := eval 1 1
  have d := eval 1 (-1)
  clear eval
  cases F
  cases T
  simp only [Form.eval,Form.mk.injEq] at a b c d ⊢
  grind

theorem IntegralMap.hessian (h : IntegralMap F G i j k l) (x y : Int) :
    F.hessian x y = G.hessian (i*x+j*y) (k*x+l*y) := by
  rw [h.coefficients,change_hessian,h.1,Int.one_mul]

theorem Equivalent.disc (h : Equivalent F G) : F.disc = G.disc := by
  obtain ⟨i,j,k,l,m⟩ := h
  rw [m.coefficients,change_disc]
  have := m.1
  grind

theorem Equivalent.symm (h : Equivalent F G) : Equivalent G F := by
  obtain ⟨i,j,k,l,m⟩ := h
  let d := i*l-j*k
  have e : d*(i*l-j*k) = 1 := by unfold d; have := m.1; grind
  refine ⟨d*l,-d*j,-d*k,d*i,?_,?_⟩
  · have := m.1
    unfold d
    grind
  · intro x y
    have a : i*(d*l*x + -d*j*y) + j*(-d*k*x+d*i*y) = x := by grind
    have b : k*(d*l*x + -d*j*y) + l*(-d*k*x+d*i*y) = y := by grind
    rw [m.2,a,b]

-- Even an integral automorphism outside the displayed orbit list
-- could not identify two of these vectors. Their Hessians differ.
theorem four_orbits {x y u v : Int}
    (p : (x,y) ∈ [(-3,8),(1,-1),(1,-2),(-1,3)])
    (q : (u,v) ∈ [(-3,8),(1,-1),(1,-2),(-1,3)])
    (h : IntegralMap A A i j k l) (e : i*x+j*y = u) (f : k*x+l*y = v) :
    x = u ∧ y = v := by
  have t := h.hessian x y
  rw [e,f] at t
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at p q
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    revert t <;> decide

def norm2 (x y : Int) := x^2-x*y+y^2
def level (t : Int) := A.restrict 11 t 1

theorem level_hessian (t x y : Int) :
    (level t).hessian x y = 11^2 * 13 * norm2 (11*x+t*y) y := by
  simp only [level,Form.hessian,Form.restrict,Form.eval,A,P,norm2]
  grind

private theorem short_coords {x y : Int} (small : norm2 x y ≤ 7) :
    ∃ a b : Fin 7, x = (a.val : Int)-3 ∧ y = (b.val : Int)-3 := by
  have bound (u : Int) (h : u^2 ≤ 9) : -3 ≤ u ∧ u ≤ 3 := by
    have bad (v : Int) (e : 4 ≤ v) : 16 ≤ v^2 := by
      have := Int.mul_le_mul_of_nonneg_right e (show 0 ≤ v by omega)
      grind
    by_cases p : 4 ≤ u
    · have := bad _ p
      omega
    by_cases q : 4 ≤ -u
    · have := bad _ q
      grind
    omega
  unfold norm2 at small
  have a := OrderedRing.sq_nonneg (a := x-2*y)
  have b := OrderedRing.sq_nonneg (a := 2*x-y)
  have bx := bound x (by grind)
  have by' := bound y (by grind)
  exact ⟨⟨(x+3).toNat,by omega⟩,⟨(y+3).toNat,by omega⟩,
    by change x = ((x+3).toNat : Int)-3; omega,
    by change y = ((y+3).toNat : Int)-3; omega⟩

-- Each test uses a vector of the first lattice. Look for its value
-- and Hessian simultaneously on the second lattice. The bound above
-- proves completeness of the seven-by-seven search in base coordinates.
private theorem distinguish (t s x y : Int) (small : norm2 (11*x+t*y) y ≤ 7)
    (test : ∀ a b : Fin 7,
      let u := (a.val : Int)-3
      let v := (b.val : Int)-3
      (u-s*v)%11 = 0 → norm2 u v = norm2 (11*x+t*y) y →
        A.eval u v ≠ A.eval (11*x+t*y) y) :
    ¬ Equivalent (level t) (level s) := by
  rintro ⟨i,j,k,l,h⟩
  let r := i*x+j*y
  let v := k*x+l*y
  have e := h.hessian x y
  rw [level_hessian,level_hessian] at e
  have same : norm2 (11*r+s*v) v = norm2 (11*x+t*y) y := by
    unfold r v
    omega
  obtain ⟨a,b,ha,hb⟩ := short_coords (Int.le_trans (Int.le_of_eq same) small)
  have chk := test a b
  dsimp only at chk
  rw [← ha,← hb] at chk
  apply chk (by omega) same
  have z := (h.2 x y).symm
  simp only [level,eval_restrict,Int.one_mul] at z
  exact z

theorem four_classes :
    ¬ Equivalent (level 1) (level 10) ∧ ¬ Equivalent (level 1) (level 5) ∧
    ¬ Equivalent (level 1) (level 7) ∧ ¬ Equivalent (level 10) (level 5) ∧
    ¬ Equivalent (level 10) (level 7) ∧ ¬ Equivalent (level 5) (level 7) := by
  refine ⟨distinguish _ _ 0 1 ?_ ?_,distinguish _ _ 0 1 ?_ ?_,
    distinguish _ _ 0 1 ?_ ?_,distinguish _ _ 1 (-1) ?_ ?_,
    distinguish _ _ 1 (-1) ?_ ?_,distinguish _ _ 1 (-2) ?_ ?_⟩ <;> decide

end Examples

namespace Examples

theorem level_discriminant (t : Int) : (level t).disc = 11^6 * 169 := by
  rw [level,disc_restrict,Int.mul_one]
  rfl

def Q24 := (P 1 0).restrict 1 0 2

-- Clearing the denominator 2 in the rational symmetry gives an
-- integral matrix of determinant 4. Its image at (4,1) is twice
-- (-2,1), and the value of the form scales by 2³ at every point.
theorem doubled_symmetry :
    (0 : Int)*(-2)-(-4)*1 = 4 ∧
    ((-4 : Int)*1, (4 : Int)-2*1) = (2*(-2),2*1) ∧
    ∀ x y : Int, Q24.eval (-4*y) (x-2*y) = 8*Q24.eval x y := by
  refine ⟨by decide,by decide,?_⟩
  intro x y
  simp only [Q24,Form.restrict,Form.eval,P]
  grind

-- The first column of an integral symmetry has quadratic norm one.
-- The cubic fixes its sign. Its mixed coefficient and the Hessian
-- then determine the second column.
theorem trivial_symmetry {i j k l : Int} (h : IntegralMap Q24 Q24 i j k l) :
    i = 1 ∧ j = 0 ∧ k = 0 ∧ l = 1 := by
  have q (x y : Int) : Q24.hessian x y = 36*((x-y)^2+3*y^2) := by
    simp only [Q24,P,Form.restrict,Form.hessian,Form.eval]
    grind
  have eq := h.hessian 1 0
  rw [q,q] at eq
  have sq := OrderedRing.sq_nonneg (a := i-k)
  have zero : k = 0 := by
    by_cases hz : k = 0
    · exact hz
    have t := OrderedRing.sq_pos hz
    grind
  subst k
  have v := h.2 1 0
  simp only [Q24,P,Form.restrict,Form.eval] at v
  have one : i = 1 := by grind
  subst i
  have e := congrArg Form.b h.coefficients
  simp only [Q24,P,Form.restrict,Form.change,Form.eval] at e
  have two := h.hessian 1 1
  have three := h.hessian 0 1
  rw [q,q] at two three
  grind

theorem no_integral_match :
    ¬ ∃ i j k l, IntegralMap Q24 Q24 i j k l ∧ i*4+j*1 = -2 ∧ k*4+l*1 = 1 := by
  rintro ⟨i,j,k,l,h,x,_⟩
  have := trivial_symmetry h
  omega

end Examples

/-! ## Further checks on the integral examples -/

namespace Examples

theorem level_hypotheses (t : Int) (h : t = 1 ∨ t = 10 ∨ t = 5 ∨ t = 7) :
    Admissible (level t) ∧ NoZero (level t) := by
  constructor
  · apply admissible_of_samples
    rcases h with rfl|rfl|rfl|rfl <;> decide
  · exact restricted_no_zero (descend A 2 (by decide) (by decide)) _ _ _ (by decide) (by decide)

-- For each of the two lists, any integral equivalence between two
-- members is already equality of forms. This uses the full substitution
-- identity, so no classification of the rational symmetries is needed.
private theorem by_discriminant {L : List Form} (h : (L.map Form.disc).Nodup)
    {F G : Form} (f : F ∈ L) (g : G ∈ L) (eq : Equivalent F G) : F = G := by
  have same := eq.disc
  induction L with
  | nil => simp at f
  | cons A L ih =>
    rw [List.map_cons,List.nodup_cons] at h
    rcases List.mem_cons.mp f with rfl|ft <;> rcases List.mem_cons.mp g with rfl|gt
    · rfl
    · exact False.elim (h.1 (List.mem_map.mpr ⟨_,gt,same.symm⟩))
    · exact False.elim (h.1 (List.mem_map.mpr ⟨_,ft,same⟩))
    · exact ih h.2 ft gt

theorem distinct_classes {F G : Form} (e : Equivalent F G) :
    (F ∈ sevenForms → G ∈ sevenForms → F = G) ∧
    (F ∈ fourForms → G ∈ fourForms → F = G) :=
  ⟨fun f g => by_discriminant different_discriminants.1 f g e,
   fun f g => by_discriminant different_discriminants.2 f g e⟩

-- A rational sixth power in lowest terms cannot give the factor 11²
-- in the discriminant ratio. Testing one residue at a time suffices.
private theorem sixth_mod_eleven (m : Int) (h : m^6%11 = 0) : m%11 = 0 := by
  obtain ⟨a,e⟩ := residue 11 (by decide) m
  have test : ∀ i : Fin 11, (i.val : Int)^6%11 = 0 → (i.val : Int) = 0 := by decide
  have t := test a
  have power (n : Nat) : (m%11)^n%11 = m^n%11 := by
    induction n with
    | zero => simp only [Int.pow_zero]
    | succ n ih =>
      rw [Int.pow_succ,Int.pow_succ,Int.mul_emod,ih,Int.emod_emod,← Int.mul_emod]
  change (a.val : Int) = m%11 at e
  rw [e,power] at t
  exact t h

theorem fixed_ratio_impossible (m n : Int) (reduced : ¬ (m%11 = 0 ∧ n%11 = 0)) :
    m^6 * W.disc ≠ n^6 * W'.disc := by
  intro h
  obtain ⟨_,_,_,w,v⟩ := discriminants
  rw [v,w] at h
  have e : m^6 = 11^2*n^6 := by grind
  have f := sixth_mod_eleven m (by omega)
  obtain ⟨a,ha⟩ := Int.dvd_iff_emod_eq_zero.mpr f
  rw [ha] at e
  have g : n^6 = 11^4*a^6 := by grind
  exact reduced ⟨f,sixth_mod_eleven n (by omega)⟩

theorem fixed_no_zero : NoZero W ∧ NoZero W' := by
  have w := descend W 3 (by decide) (by decide)
  refine ⟨w,?_⟩
  intro x y h
  have t := scaled_W x y
  rw [h,Int.mul_zero] at t
  have := w _ _ t
  omega

end Examples

/-! ## Rank from two-dimensional packing

Here is a finite alternative to the fundamental parallelogram argument
in Section 2. An independent triple would give n³ different products
with exponents below n. Their logarithms fit in a square whose side
grows linearly in n. The contradiction only uses an integer covering
bound for the log coordinates of each of the three fixed units.
-/

namespace Fits

-- Delete the code of the last element and close the gap.
theorem fin_le {n m : Nat} (h : Fits (Fin n) m) : n ≤ m := by
  induction n generalizing m with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨f,hf⟩ := h
    cases m with
    | zero => exact Fin.elim0 (f 0)
    | succ m =>
      let last := f ⟨n,by omega⟩
      let val (i : Fin n) := (f ⟨i.val,by omega⟩).val
      have sep (i : Fin n) : val i ≠ last.val := by
        intro e
        have eq : (⟨i.val,by omega⟩ : Fin (n+1)) = ⟨n,by omega⟩ := hf _ _ (Fin.ext e)
        have bad : i.val = n := congrArg Fin.val eq
        omega
      have lt (i : Fin n) : val i < m+1 := (f _).isLt
      apply Nat.succ_le_succ
      apply ih
      refine ⟨fun i => ⟨if val i < last.val then val i else val i - 1,?_⟩,?_⟩
      · have := sep i
        have := lt i
        split <;> omega
      · intro i j e
        have a := sep i
        have b := sep j
        have eq := congrArg Fin.val e
        dsimp only at eq
        have same : val i = val j := by split at eq <;> split at eq <;> omega
        have t : (⟨i.val,by omega⟩ : Fin (n+1)) = ⟨j.val,by omega⟩ := hf _ _ (Fin.ext same)
        have v := congrArg Fin.val t
        exact Fin.ext v

private theorem decode (a b : Nat) :
    ∃ g : Fin (a*b) → Fin a × Fin b, ∀ x y, g x = g y → x = y := by
  by_cases zero : b = 0
  · rw [zero,Nat.mul_zero]
    exact ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  have pos : 0 < b := by omega
  refine ⟨fun i => (⟨i.val/b,Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm b a]; exact i.isLt)⟩,
    ⟨i.val%b,Nat.mod_lt _ pos⟩),?_⟩
  intro x y e
  have q : x.val/b = y.val/b := congrArg (fun p => p.1.val) e
  have r : x.val%b = y.val%b := congrArg (fun p => p.2.val) e
  have a := Nat.mod_add_div x.val b
  rw [q,r,Nat.mod_add_div] at a
  exact Fin.ext a.symm

theorem cube_le {n m : Nat} (h : Fits (Fin n × Fin n × Fin n) m) :
    n*(n*n) ≤ m := by
  obtain ⟨g,hg⟩ := decode n n
  obtain ⟨f,hf⟩ := decode n (n*n)
  apply fin_le
  refine h.pull (fun p => ((f p).1,g (f p).2)) ?_
  intro x y e
  have a := congrArg Prod.fst e
  have b := congrArg Prod.snd e
  exact hf _ _ (Prod.ext a (hg _ _ b))

end Fits

namespace Rotation
variable {K : Type} [Field K] {r : Rotation K}

def Spans (a b c : K) : Prop := ∃ n i j k l : Nat, 0 < n ∧ c^n = word a b i j k l

private theorem cancelled_power {x : K} (h : x ≠ 0) (n : Nat) : x^n * (x⁻¹)^n = 1 := by
  rw [← CommSemiring.mul_pow,show x*x⁻¹ = 1 by grind,Semiring.one_pow]

private theorem exponent_unique {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (outside : ¬ Spans a b c) {i j k p q t : Nat}
    (e : a^i*b^j*c^k = a^p*b^q*c^t) : k = t := by
  have less {u v w x y z : Nat} (lt : z < w)
      (eq : a^u*b^v*c^w = a^x*b^y*c^z) : False := by
    apply outside
    refine ⟨w-z,x,u,y,v,Nat.sub_pos_of_lt lt,?_⟩
    rw [show w = w-z+z from (Nat.sub_add_cancel (Nat.le_of_lt lt)).symm,
      Semiring.pow_add] at eq
    have cu := cancelled_power ha u
    have cv := cancelled_power hb v
    have cz := cancelled_power hc z
    have step : a^u*b^v*c^(w-z) = a^x*b^y := by grind
    unfold word
    grind
  rcases Nat.lt_trichotomy k t with h|h|h
  · exact False.elim (less h e.symm)
  · exact h
  · exact False.elim (less h e)

def unitProduct (a b c : K) {n : Nat} (p : Fin n × Fin n × Fin n) :=
  a^p.1.val * b^p.2.1.val * c^p.2.2.val

theorem products_injective {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (first : ¬ Spans 1 1 a) (second : ¬ Spans a 1 b) (third : ¬ Spans a b c)
    {n : Nat} (p q : Fin n × Fin n × Fin n) (e : unitProduct a b c p = unitProduct a b c q) :
    p = q := by
  obtain ⟨i,j,k⟩ := p
  obtain ⟨u,v,w⟩ := q
  dsimp only [unitProduct] at e
  have one : (1 : K) ≠ 0 := Ne.symm Field.zero_ne_one
  have kw : k = w := Fin.ext (exponent_unique ha hb hc third e)
  subst w
  have nz := cancelled_power hc k.val
  have ab : a^i.val*b^j.val = a^u.val*b^v.val := by grind
  have jv : j = v := Fin.ext (exponent_unique ha one hb second
    (i := i.val) (p := u.val) (j := 0) (q := 0) (by simpa only
      [Semiring.pow_zero,Semiring.mul_one] using ab))
  subst v
  have nz' := cancelled_power hb j.val
  have aa : a^i.val = a^u.val := by grind
  have iu : i = u := Fin.ext (exponent_unique one one ha first
    (i := 0) (p := 0) (j := 0) (q := 0) (by simpa only
      [Semiring.pow_zero,Semiring.one_mul] using aa))
  rw [iu]

-- The covering constant m can depend on the three units. We choose n
-- after them, so no uniform estimate on their logarithms is required.
theorem Units.rank_of_packing (U : r.Units)
    (packing : ∀ a b c, U.has a → U.has b → U.has c → ∃ m : Nat, ∀ n : Nat,
      Fits {x // ∃ p : Fin n × Fin n × Fin n, unitProduct a b c p = x} ((m*n+1)^2)) :
    U.rankTwo := by
  by_cases h : ∀ a, U.has a → Spans 1 1 a
  · exact ⟨1,1,U.one,U.one,h⟩
  obtain ⟨a,ha⟩ := Classical.not_forall.mp h
  have ua := Classical.byContradiction (fun e => ha (fun t => False.elim (e t)))
  by_cases h : ∀ b, U.has b → Spans a 1 b
  · exact ⟨a,1,ua,U.one,h⟩
  obtain ⟨b,hb⟩ := Classical.not_forall.mp h
  have ub := Classical.byContradiction (fun e => hb (fun t => False.elim (e t)))
  refine ⟨a,b,ua,ub,?_⟩
  intro c uc
  change Spans a b c
  apply Classical.byContradiction
  intro hc
  obtain ⟨m,pack⟩ := packing a b c ua ub uc
  let n := (m+1)^2+1
  have pos : 0 < n := Nat.succ_pos _
  have inj := products_injective (n := n) (U.ne ua) (U.ne ub) (U.ne uc)
    (fun s => ha (fun _ => s)) (fun s => hb (fun _ => s)) hc
  have bound := Fits.cube_le ((pack n).pull (fun p => ⟨_,p,rfl⟩)
    (fun x y e => inj x y (congrArg Subtype.val e)))
  have step : m*n+1 ≤ (m+1)*n := by rw [Nat.succ_mul]; omega
  have cmp := Nat.le_trans bound (Nat.pow_le_pow_left step 2)
  have small : (m+1)^2 < n := Nat.lt_succ_self _
  have lt := Nat.mul_lt_mul_of_pos_right small (Nat.mul_pos pos pos)
  grind

end Rotation

namespace Rotation
variable {K R : Type} [Field K] [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] {r : Rotation K} {U : r.Units}
attribute [local instance] Semiring.natCast Ring.intCast
open OrderedRing

theorem Units.power (U : r.Units) {x : K} (hx : U.has x) (n : Nat) : U.has (x^n) := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact U.one
  | succ n ih => rw [Semiring.pow_succ]; exact U.mul ih hx

namespace Logs
variable (g : Logs U R)

theorem add_on_units {x y : K} (hx : U.has x) (hy : U.has y) (i : Fin 3) :
    g.emb (x*y) i = g.emb x i + g.emb y i := by
  have n := U.ne hy
  have h := g.div (U.ne (U.mul hx hy)) n i
  rw [show x*y/y = x by grind] at h
  grind

theorem powers_on_units {x : K} (hx : U.has x) (n : Nat) (i : Fin 3) :
    g.emb (x^n) i = (n : R)*g.emb x i := by
  induction n with
  | zero =>
    have h := g.add_on_units U.one U.one i
    rw [Semiring.one_mul] at h
    rw [Semiring.pow_zero,Semiring.natCast_zero]
    grind
  | succ n ih =>
    rw [Semiring.pow_succ,g.add_on_units (U.power hx n) hx,ih,Semiring.natCast_succ]
    grind

-- This is the small part of the Archimedean property needed here.
-- The integer is chosen separately for each individual unit.
def Covered := ∀ x, U.has x → ∃ m : Nat, ∀ i, Within ((m : R)*g.D) (g.emb x i)
def UnitSums := ∀ x, U.has x → g.emb x 0 + g.emb x 1 + g.emb x 2 = 0

private theorem power_box {x : K} (hx : U.has x) {m n : Nat}
    (box : ∀ i, Within ((m : R)*g.D) (g.emb x i)) (j : Fin n) (i : Fin 3) :
    Within ((n : R)*((m : R)*g.D)) (g.emb (x^j.val) i) := by
  have hi : (j.val : R) ≤ (n : R) := by
    obtain ⟨d,e⟩ := Nat.le.dest (Nat.le_of_lt j.isLt)
    have p : 0 ≤ (d : R) := natCast_nonneg
    have eq := congrArg (fun a : Nat => (a : R)) e
    rw [Semiring.natCast_add] at eq
    grind
  have p : 0 ≤ (j.val : R) := natCast_nonneg
  rw [g.powers_on_units hx]
  exact Within.mul (by unfold Within; grind) (box i)

theorem rank_two (sum : g.UnitSums) (cover : g.Covered) : U.rankTwo := by
  apply U.rank_of_packing
  intro a b c ha hb hc
  obtain ⟨ma,ba⟩ := cover a ha
  obtain ⟨mb,bb⟩ := cover b hb
  obtain ⟨mc,bc⟩ := cover c hc
  refine ⟨320000*(ma+mb+mc),?_⟩
  intro n
  let S := {x // ∃ p : Fin n × Fin n × Fin n, unitProduct a b c p = x}
  let L := (n : R)*(((ma : R)+mb+mc)*g.D)
  have top : 320000*L < ((320000*(ma+mb+mc)*n+1 : Nat) : R)*g.D := by
    have := g.positive
    simp only [L,Semiring.natCast_add,Semiring.natCast_mul]
    grind
  have unit (x : S) : U.has x.val := by
    obtain ⟨⟨i,j,k⟩,e⟩ := x.property
    rw [← e]
    exact U.mul (U.mul (U.power ha i.val) (U.power hb j.val)) (U.power hc k.val)
  have box (x : S) (i : Fin 3) : Within (4000*L) (g.emb x.val i) := by
    obtain ⟨⟨j,k,l⟩,e⟩ := x.property
    rw [← e]
    dsimp only [unitProduct]
    rw [g.add_on_units (U.mul (U.power ha _) (U.power hb _)) (U.power hc _),
      g.add_on_units (U.power ha _) (U.power hb _)]
    have f := g.power_box ha ba j i
    have h := g.power_box hb bb k i
    have t := g.power_box hc bc l i
    unfold Within at f h t ⊢
    unfold L
    grind
  apply pair_packing (fun x : S => g.emb x.val 0) (fun x => g.emb x.val 1)
    (fun x => g.emb x.val 2) L g.D (g.log 2) _ top
    (fun x => ⟨box x 0,box x 1,sum _ (unit x)⟩)
  intro x y ne
  have e : U.has (x.val/y.val) := by
    rw [Field.div_eq_mul_inv]
    exact U.mul (unit x) (U.inv (unit y))
  have ny := U.ne (unit y)
  have nontrivial : x.val/y.val ≠ 1 := fun h => ne (Subtype.ext (by grind))
  obtain ⟨d,h,u,far⟩ := g.unit e nontrivial
  simp only [g.div (U.ne (unit x)) ny] at far
  exact ⟨d,h,u,far⟩

end Logs

-- This version eliminates the separate rank hypothesis by using the
-- same unit separation inputs as for the ordered pairs.
theorem triples_from_logs [IsCharP K 0] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K] {F G H : Form} (P : r.Plane F)
    (Q : Cover P G U) (T : Cover P H U) (gen : U.GeneratorRows R)
    (g : Logs U R) (sum : g.UnitSums) (cover : g.Covered)
    {N : Nat} (ess : ESS K N) :
    Fits (r.ExceptionalTriples F G H) (9*(N+C^2)) :=
  triple_estimate P Q T gen (g.rank_two sum cover) ess

end Rotation

/-! ## Two inputs to the height and separation arguments

The following calculations spell out how elementary bounds on
conjugates and basis vectors give the scalar inequalities used above.
They work over an ordered field. The existence of the indicated
algebraic embeddings and of a reduced lattice basis is separate.
-/

section Geometry
open OrderedRing
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

-- The discriminant of a power basis is a square of three differences.
-- The field discriminant is bounded by it by the index formula.
theorem conjugate_bound {x y z H d : R} (hx : Within H x) (hy : Within H y)
    (hz : Within H z) (index : d ≤ ((x-y)*(y-z)*(z-x))^2) :
    d ≤ (2*H)^6 := by
  have diff {u v : R} (a : Within H u) (b : Within H v) : Within (2*H) (u-v) := by
    unfold Within at *
    grind
  have t := ((diff hx hy).mul (diff hy hz)).mul (diff hz hx)
  have := (t.mul t).2
  grind

-- For a nontrivial norm-one unit the norm of ε² - 1 is a nonzero
-- integer. If all three absolute values were below √2, every factor
-- in this norm would have magnitude strictly less than one.
theorem integral_norm_test {x y z H : R}
    (hx : Within H x) (hy : Within H y) (hz : Within H z)
    (nx : x ≠ 0) (ny : y ≠ 0) (nz : z ≠ 0)
    (integral : Far 1 ((x^2-1)*(y^2-1)*(z^2-1))) : 2 ≤ H^2 := by
  by_cases h : H^2 < 2
  · have small {u : R} (hu : Within H u) (n : u ≠ 0) : Small 1 (u^2-1) := by
      have := (hu.mul hu).2
      have := sq_pos n
      unfold Small
      grind
    have t := small_product (small_product (small hx nx) (small hy ny)) (small hz nz)
    unfold Small at t
    unfold Far at integral
    grind
  · grind

-- H can be the largest absolute conjugate. One coordinate then
-- equals log H, which suffices even when the largest absolute log
-- comes from a smaller conjugate. This supplies the unit test in Logs.
theorem unit_separation (log : R → R)
    (mono : ∀ {a b}, 0 < a → a ≤ b → log a ≤ log b)
    (mul : ∀ {a b}, 0 < a → 0 < b → log (a*b) = log a + log b)
    {x y z H d l₁ l₂ l₃ : R} (pd : 0 < d) (ph : 0 < H)
    (hx : Within H x) (hy : Within H y) (hz : Within H z)
    (nx : x ≠ 0) (ny : y ≠ 0) (nz : z ≠ 0)
    (index : d ≤ ((x-y)*(y-z)*(z-x))^2)
    (integral : Far 1 ((x^2-1)*(y^2-1)*(z^2-1)))
    (maximum : log H = l₁ ∨ log H = l₂ ∨ log H = l₃) :
    ∃ s, log (2*d) ≤ 7*log 2 + 6*s ∧ log 2 ≤ 2*s ∧
      (Far s l₁ ∨ Far s l₂ ∨ Far s l₃) := by
  have power {a : R} (p : 0 < a) (n : Nat) : log (a^n) = (n : R)*log a := by
    induction n with
    | zero =>
      have := mul (a := 1) (b := 1) (by grind) (by grind)
      rw [Semiring.pow_zero,Semiring.natCast_zero]
      grind
    | succ n ih =>
      rw [Semiring.pow_succ,mul (positive_pow p n) p,ih,Semiring.natCast_succ]
      grind
  have two : (0 : R) < 2 := by grind
  have t := mono pd (conjugate_bound hx hy hz index)
  have u := mono two (integral_norm_test hx hy hz nx ny nz integral)
  rw [power (mul_pos two ph),mul two ph] at t
  rw [power ph] at u
  refine ⟨log H,?_,by grind,?_⟩
  · rw [mul two pd]
    grind
  · unfold Far
    grind

-- The squared area is the Gram determinant. Each of its three
-- squared minors contributes the same amount on the trace plane.
theorem plane_area {a b c d e f : R} (x : a+c+e = 0) (y : b+d+f = 0) :
    (a^2+c^2+e^2)*(b^2+d^2+f^2)-(a*b+c*d+e*f)^2 = 3*(a*d-b*c)^2 := by
  have p : e = -(a+c) := by grind
  have q : f = -(b+d) := by grind
  rw [p,q]
  grind

-- Let a and b be the squared lengths of the shortest vector and
-- its reduced companion. The projection and area estimates give
-- 4ab ≤ a² + 12h². This proves both length bounds without square roots.
theorem reduced_lengths {a b h : R} (ha : 1 ≤ a) (ab : a ≤ b) (hh : 1 ≤ h)
    (projection : 4*a*b ≤ a^2 + 12*h^2) :
    a ≤ 2*h ∧ a ≤ (2*h)^2 ∧ b ≤ (2*h)^2 := by
  have lower := mul_le_mul_of_nonneg_left ab (show 0 ≤ a by grind)
  have sq : a^2 ≤ (2*h)^2 := by grind
  have first : a ≤ 2*h := by
    by_cases hi : 2*h < a
    · have := mul_pos (show 0 < a-2*h by grind) (show 0 < a+2*h by grind)
      grind
    · grind
  have upper := mul_le_mul_of_nonneg_right ha (show 0 ≤ b by grind)
  grind

theorem Within.add {x y a b : R} (hx : Within a x) (hy : Within b y) :
    Within (a+b) (x+y) := by unfold Within at *; grind

-- For a two-row minor of magnitude h, Cramer's rule bounds each
-- coordinate by 4Y. The forward bound uses only the two coefficients.
theorem basis_comparison {a b c d x y H h Y : R}
    (p : 0 < h) (ha : Within (2*h) a) (hb : Within (2*h) b)
    (hc : Within (2*h) c) (hd : Within (2*h) d)
    (determinant : a*d-b*c = h ∨ a*d-b*c = -h)
    (u : Within Y (a*x+b*y)) (v : Within Y (c*x+d*y))
    (hx : Within H x) (hy : Within H y) :
    Within (4*Y) x ∧ Within (4*Y) y ∧ Within (4*h*H) (a*x+b*y) := by
  have solve {z w t : R} (e : (a*d-b*c)*z = w-t)
      (hw : Within (Y*(2*h)) w) (ht : Within (Y*(2*h)) t) :
      Within (4*Y) z := by
    unfold Within at hw ht ⊢
    have eq : h*z = w-t ∨ -(h*z) = w-t := by grind
    exact ⟨cancel_le (z := h) (by grind) p,cancel_le (z := h) (by grind) p⟩
  refine ⟨solve ?_ (u.mul hd) (v.mul hb),solve ?_ (v.mul ha) (u.mul hc),?_⟩
  · grind
  · grind
  · have := (ha.mul hx).add (hb.mul hy)
    unfold Within at *
    grind

-- The two mixed coefficients have three summands each. A bound
-- for all four works uniformly, also for a negative leading term.
theorem coefficient_sizes {a b c d e f h : R} (p : 1 ≤ h)
    (ha : Within (2*h) a) (hb : Within (2*h) b) (hc : Within (2*h) c)
    (hd : Within (2*h) d) (he : Within (2*h) e) (hf : Within (2*h) f) :
    Within (24*h^3) (a*c*e) ∧ Within (24*h^3) (a*c*f+a*d*e+b*c*e) ∧
    Within (24*h^3) (a*d*f+b*c*f+b*d*e) ∧ Within (24*h^3) (b*d*f) := by
  have w := (ha.mul hc).mul he
  have x := (((ha.mul hc).mul hf).add ((ha.mul hd).mul he)).add ((hb.mul hc).mul he)
  have y := (((ha.mul hd).mul hf).add ((hb.mul hc).mul hf)).add ((hb.mul hd).mul he)
  have z := (hb.mul hd).mul hf
  have := raise_one p 3
  unfold Within at w x y z ⊢
  grind

-- Write a,c,e for the magnitudes of the first coefficients and
-- r for |x - ξy|. The row magnitude is m = ar. Bounding the other
-- two coefficients avoids division by the possibly small a.
theorem leading_term {a c e h m r : R} (p : 1 ≤ a*c*e)
    (cc : 0 ≤ c ∧ c ≤ 2*h) (ee : 0 ≤ e ∧ e ≤ 2*h)
    (m0 : 0 ≤ m) (r0 : 0 ≤ r) (row : a*r = m) :
    r ≤ 4*h^2*m := by
  have t := mul_le_mul_of_nonneg_right p r0
  have s := times_le cc.2 ee.2 ee.1 (Std.le_trans cc.1 cc.2)
  have u := mul_le_mul_of_nonneg_right s m0
  have q : a*c*e*r = c*e*m := by rw [← row]; grind
  rw [q,Semiring.one_mul] at t
  grind

-- Here t is the modulus of a root. The input inequality follows
-- from the triangle inequality and the nonzero integral leading term.
theorem cubic_root_bound {h t : R} (p : 1 ≤ h)
    (root : t^3 ≤ 24*h^3*(t^2+t+1)) : t ≤ 25*h^3 := by
  have hh := raise_one p 3
  by_cases high : 25*h^3 < t
  · have t0 : 0 < t := by grind
    have a := mul_le_mul_of_nonneg_right root (show 0 ≤ t-1 by grind)
    have b := mul_lt_mul_of_pos_right (show 24*h^3 < t-1 by grind) (positive_pow t0 3)
    grind
  · grind

end Geometry

end CubicPrimes

/-! ## Sharp indices and the two nonsingleton discrepancies -/

namespace CubicPrimes

/-- The additional hypothesis at two expresses transitivity on the
three directions when there are three usable maps and the index is even. -/
theorem sharp_index {a b c u v w : Nat} (h2 : Slot 2 a u) (h3 : Slot 3 b v)
    (h5 : Slot 5 c w) (budget : u*v*w = 1 ∨ u*v*w = 3)
    (transitive : u*v*w = 3 → a ≠ 0 → u = 3) :
    let n := 2^a * 3^b * 5^c
    n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 6 ∨ n = 9 ∨ n = 15 := by
  have i : (a = 0 ∧ u = 1) ∨ (a = 1 ∧ u = 1) ∨ (a = 1 ∧ u = 3) := by
    unfold Slot Table at h2
    grind
  have j : (b = 0 ∧ v = 1) ∨ (b = 1 ∧ v = 1) ∨
      (b = 1 ∧ v = 3) ∨ (b = 2 ∧ v = 3) := by
    unfold Slot Table at h3
    grind
  have k : (c = 0 ∧ w = 1) ∨ (c = 1 ∧ w = 3) := by
    unfold Slot Table at h5
    grind
  clear h2 h3 h5
  rcases i with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases j with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    revert budget transitive <;> decide

namespace Examples

def R23 : Form := ⟨2,0,7,3⟩
def S35 := P 3 (-7)

private theorem horizontal (F : Form) (q : Nat) (pos : 0 < q)
    (test : ∀ a b : Fin q, Line 0 q a.val b.val →
      (Form.mk F.d F.c F.b F.a).eval a.val b.val % q = 0 → a.val = 0 ∧ b.val = 0)
    {p x y : Int} (l : y % q = 0) (v : F.eval x y = p) (d : p % q = 0) :
    p % (q : Int)^3 = 0 := by
  apply line_cube _ 0 q pos test _ d
  refine ⟨y,x,by simpa [Line] using l,?_⟩
  rw [← v]
  simp only [Form.eval]
  grind

theorem discrepancy_two_three {p : Int} (hp : Prime p) :
    (Value R23 p ∧ ¬ On R23 (fun x y => x%2 = 0 ∧ y%3 = 0) p) ↔ p = 2 ∨ p = 3 := by
  constructor
  · rintro ⟨⟨x,y,rfl⟩,miss⟩
    by_cases d : R23.eval x y % 2 = 0
    · exact Or.inl (hp.2 _ (by decide) d)
    by_cases e : R23.eval x y % 3 = 0
    · exact Or.inr (hp.2 _ (by decide) e)
    have two : ∀ a b : Fin 2, R23.eval a.val b.val % 2 ≠ 0 → a.val = 0 := by decide
    have three : ∀ a b : Fin 3, R23.eval a.val b.val % 3 ≠ 0 → b.val = 0 := by decide
    obtain ⟨a,u⟩ := residue 2 (by decide) x
    obtain ⟨b,v⟩ := residue 2 (by decide) y
    obtain ⟨c,w⟩ := residue 3 (by decide) x
    obtain ⟨f,z⟩ := residue 3 (by decide) y
    have m := two a b (by rw [u,v]; rw [eval_mod] at d; exact d)
    have n := three c f (by rw [w,z]; rw [eval_mod] at e; exact e)
    exact False.elim (miss ⟨x,y,⟨by omega,by omega⟩,rfl⟩)
  · rintro (rfl|rfl)
    · refine ⟨⟨1,0,rfl⟩,?_⟩
      rintro ⟨x,y,⟨u,_⟩,v⟩
      have := line_cube R23 0 2 (by decide) (by decide)
        ⟨x,y,by simpa [Line] using u,v⟩ (by decide)
      contradiction
    · refine ⟨⟨0,1,rfl⟩,?_⟩
      rintro ⟨x,y,⟨_,u⟩,v⟩
      have := horizontal R23 3 (by decide) (by decide) u v (by decide)
      contradiction

theorem discrepancy_three_five {p : Int} (hp : Prime p) :
    (Value S35 p ∧ ¬ On S35 (fun x y => Line (-1) 3 x y ∧ y%5 = 0) p) ↔
      p = 3 ∨ p = 5 := by
  constructor
  · rintro ⟨⟨x,y,rfl⟩,miss⟩
    by_cases d : S35.eval x y % 3 = 0
    · exact Or.inl (hp.2 _ (by decide) d)
    by_cases e : S35.eval x y % 5 = 0
    · exact Or.inr (hp.2 _ (by decide) e)
    have h := at_three S35 (by decide) x y d
    have five : ∀ a b : Fin 5, S35.eval a.val b.val % 5 ≠ 0 →
        b.val = 0 ∨ a.val = b.val ∨ a.val = 0 := by decide
    obtain ⟨a,u⟩ := residue 5 (by decide) x
    obtain ⟨b,v⟩ := residue 5 (by decide) y
    have f := five a b (by rw [u,v]; rw [eval_mod] at e; exact e)
    apply False.elim
    apply miss
    apply rotate (a := 3) (b := -7) (x := x) (y := y) rfl
    unfold OrbitMeets Line at *
    omega
  · rintro (rfl|rfl)
    · refine ⟨⟨1,0,rfl⟩,?_⟩
      rintro ⟨x,y,⟨u,_⟩,v⟩
      have := line_cube S35 (-1) 3 (by decide) (by decide) ⟨x,y,u,v⟩ (by decide)
      contradiction
    · refine ⟨⟨1,-1,by decide⟩,?_⟩
      rintro ⟨x,y,⟨_,u⟩,v⟩
      have := horizontal S35 5 (by decide) (by decide) u v (by decide)
      contradiction

end Examples
end CubicPrimes
