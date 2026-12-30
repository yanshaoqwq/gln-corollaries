import Init

/-!
# Distinct signed discriminants

In §§3 and 6 the entries of a factor row are labelled and signed. We assign
the primes of |D| to positions and recover the missing coordinate from a
nonzero difference. We group the original points by the signed integer D.
See multiplicity_witness and distinct_discriminants.

For §5 we count the exceptional incidences in two orders and give a finite
union bound with separate costs for ordinary and exceptional primes. The
last section supplies the endpoint estimate for each progression of indices.
See exceptional_double_count, sieve_deletions and local_progression_bound.

All arguments are finite. The public theorems and definitions have no
dependencies on axioms.
-/

namespace DistinctDiscriminants

variable {α β : Type}

-- Elementary identities used in the integer and list counts.

private theorem mulAssoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Nat.mul_succ, Nat.mul_succ b, Nat.mul_add, ih]

private theorem absNegOfNat (n : Nat) : (Int.negOfNat n).natAbs = n := by
  cases n
  · rfl
  · rfl

private theorem absMul (x y : Int) : (x * y).natAbs = x.natAbs * y.natAbs := by
  cases x with
  | ofNat =>
    cases y with
    | ofNat => rfl
    | negSucc => exact absNegOfNat _
  | negSucc =>
    cases y with
    | ofNat => exact absNegOfNat _
    | negSucc => rfl

private theorem negCastAdd (a b : Nat) :
    -(a : Int) + -(b : Int) = -((a + b : Nat) : Int) := by
  cases a with
  | zero =>
    rw [Nat.zero_add]
    cases b
    · rfl
    · rfl
  | succ a =>
    cases b with
    | zero => rfl
    | succ b =>
      rw [Nat.succ_add]
      rfl

private theorem diffNatSucc (a b : Nat) :
    Int.subNatNat (a+1) (b+1) = Int.subNatNat a b := by
  unfold Int.subNatNat
  rw [Nat.succ_sub_succ, Nat.succ_sub_succ]

private theorem diffNatZero (a : Nat) : Int.subNatNat a 0 = (a : Int) := by
  unfold Int.subNatNat
  rw [Nat.zero_sub]
  rfl

private theorem diffPos (a b : Nat) :
    Int.subNatNat (a + b) a = (b : Int) := by
  rw [Nat.add_comm]
  induction a with
  | zero => exact diffNatZero _
  | succ a ih => exact (diffNatSucc _ _).trans ih

private theorem diffNeg (a b : Nat) :
    Int.subNatNat a (a + b) = -(b : Int) := by
  rw [Nat.add_comm]
  induction a with
  | zero =>
    cases b
    · rfl
    · rfl
  | succ a ih => exact (diffNatSucc _ _).trans ih

private theorem splitNat (a b : Nat) :
    (∃ c, a = b + c) ∨ (∃ c, b = a + c) := by
  induction a generalizing b with
  | zero => exact .inr ⟨b, (Nat.zero_add _).symm⟩
  | succ a ih =>
    cases b with
    | zero => exact .inl ⟨_, (Nat.zero_add _).symm⟩
    | succ b =>
      rcases ih b with ⟨c, h⟩ | ⟨c, h⟩
      · exact .inl ⟨c, (congrArg Nat.succ h).trans (Nat.succ_add b c).symm⟩
      · exact .inr ⟨c, (congrArg Nat.succ h).trans (Nat.succ_add a c).symm⟩

private theorem diffSub (a b : Nat) :
    Int.subNatNat a b - (a : Int) = -(b : Int) := by
  rcases splitNat a b with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · rw [diffPos, Nat.add_comm]
    have h (x y : Nat) : (x : Int) - (y : Int) = Int.subNatNat x y := by
      cases y with
      | zero => exact (diffNatZero x).symm
      | succ y => rfl
    exact (h _ _).trans (diffNeg _ _)
  · rw [diffNeg, Nat.add_comm]
    exact negCastAdd _ _

private theorem diffAdd (a b : Nat) :
    Int.subNatNat a b + (b : Int) = (a : Int) := by
  rcases splitNat a b with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · rw [diffPos, Nat.add_comm]
    rfl
  · rw [diffNeg, Nat.add_comm]
    have h (x y : Nat) : -(x : Int) + (y : Int) = Int.subNatNat y x := by
      cases x with
      | zero =>
        change Int.ofNat (0 + y) = _
        rw [Nat.zero_add]
        exact (diffNatZero y).symm
      | succ x => rfl
    exact (h _ _).trans (diffPos _ _)

private theorem sumSub (a b : Int) : a + b - a = b := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b =>
      cases a with
      | zero => exact congrArg Int.ofNat (Nat.zero_add b)
      | succ a => exact diffPos (a+1) b
    | negSucc b => exact diffSub a (b+1)
  | negSucc a =>
    cases b with
    | ofNat b => exact diffAdd b (a+1)
    | negSucc b =>
      have h := diffNeg (a+1) (b+1)
      rw [Nat.succ_add] at h
      exact h

private theorem negCastMul (a : Nat) (x : Int) :
    -(a : Int) * x = -((a : Int) * x) := by
  cases a with
  | zero =>
    cases x with
    | ofNat x =>
      change Int.ofNat (0 * x) = -Int.ofNat (0 * x)
      rw [Nat.zero_mul]
      rfl
    | negSucc x =>
      change Int.negOfNat (0 * x.succ) = -Int.negOfNat (0 * x.succ)
      rw [Nat.zero_mul]
      rfl
  | succ a =>
    cases x with
    | ofNat x => rfl
    | negSucc x => exact (Int.neg_neg (Int.ofNat (a.succ * x.succ))).symm

private theorem castMulNeg (a b : Nat) :
    (a : Int) * -(b : Int) = -((a * b : Nat) : Int) := by
  cases b
  · rfl
  · rfl

private theorem castAssoc (a b : Nat) (x : Int) :
    (a : Int) * ((b : Int) * x) = ((a * b : Nat) : Int) * x := by
  cases x with
  | ofNat x => exact congrArg Int.ofNat (mulAssoc a b x).symm
  | negSucc x =>
    change (a : Int) * -((b * x.succ : Nat) : Int) = -((a * b * x.succ : Nat) : Int)
    rw [castMulNeg, mulAssoc]

private theorem squareMul (q x : Int) : q * (q * x) = q ^ 2 * x := by
  have h (a : Nat) : a ^ 2 = a * a := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  cases q with
  | ofNat a =>
    change (a : Int) * ((a : Int) * x) = ((a ^ 2 : Nat) : Int) * x
    rw [castAssoc, h]
  | negSucc a =>
    change -(a.succ : Int) * (-(a.succ : Int) * x) = ((a.succ ^ 2 : Nat) : Int) * x
    have hn (b : Nat) (z : Int) : (b : Int) * -z = -((b : Int) * z) := by
      cases z with
      | ofNat c => exact castMulNeg b c
      | negSucc c => exact (Int.neg_neg (Int.ofNat (b * c.succ))).symm
    rw [negCastMul, negCastMul, hn, Int.neg_neg, castAssoc, h]

/-- Coefficients in ascending order. For a list of length n+1 this is
    the homogeneous evaluation with terms d^(n-j) * aⱼ * q^j. -/
def homogeneous (d q : Int) : List Int → Int
  | [] => 0
  | a :: as => d ^ as.length * a + q * homogeneous d q as

/-- The missing linear term forces the square in (3), over the integers. -/
theorem square_dvd_gap (d q b : Int) (tail : List Int) :
    q ^ 2 ∣ homogeneous d q (b :: 0 :: tail) - d ^ (tail.length + 1) * b := by
  refine ⟨homogeneous d q tail, ?_⟩
  rw [homogeneous, homogeneous, List.length_cons, sumSub, Int.mul_zero]
  have hz (z : Int) : 0 + z = z := by
    cases z with
    | ofNat n => exact congrArg Int.ofNat (Nat.zero_add n)
    | negSucc n => rfl
  rw [hz, squareMul]

/-! ## Ordered signed factorizations

Start with k independent signs. Each prime in the supplied product can be put
in any one of the k positions. The lists used as covers may have repetitions.
-/

/-- Primality in the form needed to take a prime out of one entry. -/
def IsPrime (p : Nat) : Prop :=
  1 < p ∧ ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b

/-- A squarefree positive integer presented by its distinct prime factors. -/
def PrimeList (m : Nat) (ps : List Nat) : Prop :=
  ps.prod = m ∧ ps.Nodup ∧ ∀ p ∈ ps, IsPrime p

/-- Product of the absolute values of the labelled factors. -/
def magnitude (row : List Int) : Nat := (row.map Int.natAbs).prod

private theorem magCons (x : Int) (xs : List Int) :
    magnitude (x :: xs) = x.natAbs * magnitude xs := rfl

private theorem lenAppend (xs ys : List α) :
    (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih =>
    rw [List.cons_append, List.length_cons, List.length_cons, ih, Nat.succ_add]

private theorem fromAppend {x : α} {xs ys : List α} (h : x ∈ xs ++ ys) :
    x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil => exact .inr h
  | cons a xs ih =>
    cases h with
    | head => exact .inl (.head _)
    | tail _ ht =>
      rcases ih ht with hx | hy
      · exact .inl (.tail _ hx)
      · exact .inr hy

private theorem lenMap (f : α → β) (xs : List α) :
    (xs.map f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg Nat.succ ih

private theorem inMap (f : α → β) {xs : List α} {x : α} (h : x ∈ xs) :
    f x ∈ xs.map f := by
  induction h with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

private theorem fromMap {f : α → β} {xs : List α} {y : β} (h : y ∈ xs.map f) :
    ∃ x ∈ xs, f x = y := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    cases h with
    | head => exact ⟨a, .head _, rfl⟩
    | tail _ ht =>
      obtain ⟨x, hx, he⟩ := ih ht
      exact ⟨x, .tail _ hx, he⟩

private theorem inRows {f : α → List β} {xs : List α} {x : α} {y : β}
    (hx : x ∈ xs) (hy : y ∈ f x) : y ∈ xs.flatMap f := by
  induction hx with
  | head => exact List.mem_append_left _ hy
  | tail _ _ ih => exact List.mem_append_right _ ih

private theorem allRows {f : α → List β} {xs : List α} {P : β → Prop}
    (h : ∀ x ∈ xs, ∀ y ∈ f x, P y) : ∀ y ∈ xs.flatMap f, P y := by
  induction xs with
  | nil =>
    intro y hy
    cases hy
  | cons x xs ih =>
    intro y hy
    rcases fromAppend (xs := f x) (ys := xs.flatMap f) hy with h₁ | h₂
    · exact h x (.head _) y h₁
    · exact ih (fun z hz => h z (.tail _ hz)) y h₂

private theorem lenRows {f : α → List β} {xs : List α} {n : Nat}
    (h : ∀ x ∈ xs, (f x).length = n) : (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => exact (Nat.zero_mul _).symm
  | cons x xs ih =>
    change (f x ++ xs.flatMap f).length = _
    rw [lenAppend, h x (.head _), ih (fun z hz => h z (.tail _ hz)),
        List.length_cons, Nat.succ_mul, Nat.add_comm]

private def place (p : Nat) : List Int → List (List Int)
  | [] => []
  | a :: as => ((p : Int) * a :: as) :: (place p as).map (List.cons a)

private theorem lenPlace (p : Nat) (xs : List Int) :
    (place p xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [place, List.length_cons, lenMap, ih, List.length_cons]

private theorem placedLen (p : Nat) (xs : List Int) :
    ∀ ys ∈ place p xs, ys.length = xs.length := by
  induction xs with
  | nil =>
    intro ys hy
    cases hy
  | cons x xs ih =>
    intro ys hy
    rw [place] at hy
    cases hy with
    | head => rfl
    | tail _ ht =>
      obtain ⟨zs, hz, rfl⟩ := fromMap ht
      exact congrArg Nat.succ (ih _ hz)

private theorem signs (x : Int) :
    x = (x.natAbs : Int) ∨ x = -(x.natAbs : Int) := by
  cases x with
  | ofNat => exact .inl rfl
  | negSucc => exact .inr rfl

private theorem extractSign {p : Nat} {x : Int} (h : p ∣ x.natAbs) :
    ∃ z : Int, x = (p : Int) * z := by
  obtain ⟨a, ha⟩ := h
  rcases signs x with hs | hs
  · rw [ha] at hs
    exact ⟨(a : Int), hs⟩
  · rw [ha] at hs
    exact ⟨-(a : Int), hs.trans (castMulNeg p a).symm⟩

private theorem strip {p : Nat} (hp : IsPrime p) (xs : List Int)
    (hd : p ∣ magnitude xs) :
    ∃ ys, ys.length = xs.length ∧ magnitude xs = p * magnitude ys ∧ xs ∈ place p ys := by
  induction xs with
  | nil =>
    obtain ⟨c, hc⟩ := hd
    change 1 = p * c at hc
    cases c with
    | zero => cases hc
    | succ c =>
      have h := Nat.le_mul_of_pos_right p (Nat.succ_pos c)
      rw [← hc] at h
      exact False.elim (Nat.not_lt_of_ge h hp.1)
  | cons x xs ih =>
    rcases hp.2 x.natAbs (magnitude xs) hd with hx | ht
    · obtain ⟨z, rfl⟩ := extractSign hx
      refine ⟨z :: xs, rfl, ?_, .head _⟩
      rw [magCons, absMul, magCons]
      exact mulAssoc _ _ _
    · obtain ⟨ys, hl, hm, hy⟩ := ih ht
      refine ⟨x :: ys, congrArg Nat.succ hl, ?_, .tail _ (inMap (List.cons x) hy)⟩
      rw [magCons, hm, magCons, ← mulAssoc, Nat.mul_comm x.natAbs p, mulAssoc]

private theorem oneFactors (a b : Nat) (h : a * b = 1) : a = 1 ∧ b = 1 := by
  cases b with
  | zero => cases h
  | succ b =>
    cases a with
    | zero =>
      rw [Nat.zero_mul] at h
      cases h
    | succ a =>
      have ha := Nat.le_mul_of_pos_right (a+1) (Nat.succ_pos b)
      have hb := Nat.le_mul_of_pos_left (b+1) (Nat.succ_pos a)
      rw [h] at ha hb
      exact ⟨Nat.le_antisymm ha (Nat.succ_pos _), Nat.le_antisymm hb (Nat.succ_pos _)⟩

private def both (xs : List Int) : List (List Int) := [1 :: xs, -1 :: xs]

private theorem unitRows (k : Nat) :
    ∃ rows : List (List Int), rows.length = 2 ^ k ∧
      (∀ r ∈ rows, r.length = k) ∧
      ∀ r : List Int, r.length = k → magnitude r = 1 → r ∈ rows := by
  induction k with
  | zero =>
    refine ⟨[[]], rfl, ?_, ?_⟩
    · intro r hr
      cases hr with
      | head => rfl
      | tail _ ht => cases ht
    · intro r hl _
      cases r with
      | nil => exact .head _
      | cons => cases hl
  | succ k ih =>
    obtain ⟨rows, hs, hl, hc⟩ := ih
    refine ⟨rows.flatMap both, ?_, ?_, ?_⟩
    · rw [lenRows (f := both) (n := 2) (fun _ _ => rfl), hs, Nat.pow_succ]
    · apply allRows
      intro r hr t ht
      have h := congrArg Nat.succ (hl r hr)
      cases ht with
      | head => exact h
      | tail _ ht =>
        cases ht with
        | head => exact h
        | tail _ ht => cases ht
    · intro r hlen hm
      cases r with
      | nil => cases hlen
      | cons x xs =>
        obtain ⟨hx, ht⟩ := oneFactors x.natAbs (magnitude xs) hm
        apply inRows (f := both) (hc xs (Nat.succ.inj hlen) ht)
        rcases signs x with h | h
        · rw [hx] at h
          rw [h]
          exact .head _
        · rw [hx] at h
          rw [h]
          exact .tail _ (.head _)

/-- All length-k ordered signed rows of the given magnitude fit in this cover.
    The size is exact for the list of choices. No disjointness is needed. -/
theorem signed_factor_cover (k : Nat) (ps : List Nat) (hp : ∀ p ∈ ps, IsPrime p) :
    ∃ rows : List (List Int), rows.length = 2 ^ k * k ^ ps.length ∧
      (∀ r ∈ rows, r.length = k) ∧
      ∀ r : List Int, r.length = k → magnitude r = ps.prod → r ∈ rows := by
  induction ps with
  | nil =>
    rw [List.length_nil, Nat.pow_zero, Nat.mul_one]
    exact unitRows k
  | cons p ps ih =>
    have prime := hp p (.head _)
    obtain ⟨rows, hs, hl, hc⟩ := ih (fun t ht => hp t (.tail _ ht))
    refine ⟨rows.flatMap (place p), ?_, ?_, ?_⟩
    · have size : ∀ r ∈ rows, (place p r).length = k :=
        fun r hr => (lenPlace _ _).trans (hl r hr)
      rw [lenRows size, hs, List.length_cons, Nat.pow_succ, mulAssoc]
    · exact allRows (fun r hr t ht => (placedLen p r t ht).trans (hl r hr))
    · intro r hlen hm
      change magnitude r = p * ps.prod at hm
      obtain ⟨ys, hy, he, hm'⟩ := strip prime r ⟨_, hm⟩
      have hc' := Nat.eq_of_mul_eq_mul_left (Nat.lt_trans (Nat.succ_pos 0) prime.1)
        (he.symm.trans hm)
      exact inRows (f := place p) (hc ys (hy.trans hlen) hc') hm'

/-! ## Counting finite fibres

Both the parameter lists and their images retain their original types. In
particular, the final image uses equality of integers, including the sign.
-/

/-- The original points whose label equals y. -/
def fiber [DecidableEq β] (f : α → β) (y : β) : List α → List α
  | [] => []
  | x :: xs =>
    if f x = y then x :: fiber f y xs else fiber f y xs

/-- Sum of natural weights over a list, with multiplicities. -/
def total (xs : List α) (w : α → Nat) : Nat :=
  xs.foldr (fun x s => w x + s) 0

private theorem totalCons (w : α → Nat) (x : α) (xs : List α) :
    total (x :: xs) w = w x + total xs w := rfl

private def testMem [DecidableEq α] (x : α) : (xs : List α) → Decidable (x ∈ xs)
  | [] => .isFalse (fun h => nomatch h)
  | y :: ys =>
    if h : x = y then .isTrue (h ▸ List.Mem.head ys)
    else
      match testMem x ys with
      | .isTrue hx => .isTrue (.tail _ hx)
      | .isFalse hx => .isFalse (by
          intro he
          cases he with
          | head => exact h rfl
          | tail _ ht => exact hx ht)

/-- Each value of f on the list is counted once, even if many points give it. -/
def values [DecidableEq β] (f : α → β) : List α → List β
  | [] => []
  | x :: xs =>
    let ys := values f xs
    @ite _ (f x ∈ ys) (testMem _ _) ys (f x :: ys)

/-- No label is repeated in the image. -/
theorem values_nodup [DecidableEq β] (f : α → β) (xs : List α) :
    (values f xs).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [values]
    cases testMem (f x) (values f xs) with
    | isTrue => exact ih
    | isFalse h =>
      exact .cons (fun y hy he => h (he ▸ hy)) ih

/-- The entries of the image are exactly the labels attained. -/
theorem mem_values [DecidableEq β] (f : α → β) (xs : List α) (y : β) :
    y ∈ values f xs ↔ ∃ x ∈ xs, f x = y := by
  induction xs with
  | nil =>
    constructor
    · intro h
      cases h
    · rintro ⟨_, h, _⟩
      cases h
  | cons x xs ih =>
    rw [values]
    cases testMem (f x) (values f xs) with
    | isTrue hm =>
      constructor
      · intro hy
        obtain ⟨z, hz, he⟩ := ih.mp hy
        exact ⟨z, .tail _ hz, he⟩
      · rintro ⟨z, hz, rfl⟩
        cases hz with
        | head => exact hm
        | tail _ ht => exact ih.mpr ⟨_, ht, rfl⟩
    | isFalse =>
      constructor
      · intro hy
        cases hy with
        | head => exact ⟨_, .head _, rfl⟩
        | tail _ ht =>
          obtain ⟨z, hz, he⟩ := ih.mp ht
          exact ⟨_, .tail _ hz, he⟩
      · rintro ⟨z, hz, rfl⟩
        cases hz with
        | head => exact .head _
        | tail _ ht => exact .tail _ (ih.mpr ⟨_, ht, rfl⟩)

private theorem inValues [DecidableEq β] (f : α → β) {xs : List α} {x : α}
    (h : x ∈ xs) : f x ∈ values f xs :=
  (mem_values _ _ _).mpr ⟨_, h, rfl⟩

/-- A fibre retains precisely the original points with the specified label. -/
theorem mem_fiber [DecidableEq β] (f : α → β) (y : β) (xs : List α) (x : α) :
    x ∈ fiber f y xs ↔ x ∈ xs ∧ f x = y := by
  induction xs with
  | nil =>
    constructor
    · intro h
      cases h
    · rintro ⟨h, _⟩
      cases h
  | cons a xs ih =>
    rw [fiber]
    split
    next he =>
      constructor
      · intro h
        cases h with
        | head => exact ⟨.head _, he⟩
        | tail _ ht =>
          obtain ⟨hx, hf⟩ := ih.mp ht
          exact ⟨.tail _ hx, hf⟩
      · rintro ⟨hx, hf⟩
        cases hx with
        | head => exact .head _
        | tail _ ht => exact .tail _ (ih.mpr ⟨ht, hf⟩)
    next he =>
      constructor
      · intro h
        obtain ⟨hx, hf⟩ := ih.mp h
        exact ⟨.tail _ hx, hf⟩
      · rintro ⟨hx, hf⟩
        cases hx with
        | head => exact False.elim (he hf)
        | tail _ ht => exact ih.mpr ⟨ht, hf⟩

private theorem fiberSub [DecidableEq β] {f : α → β} {y : β} {xs : List α} {x : α}
    (hx : x ∈ fiber f y xs) : x ∈ xs := ((mem_fiber _ _ _ _).mp hx).1

private theorem fiberPairwise [DecidableEq β] {R : α → α → Prop}
    (f : α → β) (y : β) {xs : List α}
    (h : xs.Pairwise R) : (fiber f y xs).Pairwise R := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    cases h with
    | cons ha ht =>
      rw [fiber]
      split
      · exact .cons (fun z hz => ha z (fiberSub hz)) (ih ht)
      · exact ih ht

private theorem fiberNodup [DecidableEq β] (f : α → β) (y : β) {xs : List α}
    (h : xs.Nodup) : (fiber f y xs).Nodup :=
  fiberPairwise f y h

private theorem totalLe {xs : List α} {u v : α → Nat} (h : ∀ x ∈ xs, u x ≤ v x) :
    total xs u ≤ total xs v := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x (.head _)) (ih (fun a ha => h a (.tail _ ha)))

private theorem totalConst (xs : List α) (c : Nat) :
    total xs (fun _ => c) = c * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [totalCons, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

private theorem totalAdd (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [totalCons, ih, totalCons f, totalCons g, Nat.add_assoc,
        ← Nat.add_assoc (g x), Nat.add_comm (g x), Nat.add_assoc, Nat.add_assoc]

private def hits [DecidableEq β] (v : β) (ys : List β) : Nat :=
  total ys (fun y => if v = y then 1 else 0)

private theorem hitsPos [DecidableEq β] {v : β} {ys : List β}
    (hv : v ∈ ys) : 1 ≤ hits v ys := by
  induction hv with
  | head =>
    rw [hits, totalCons, ite_eq_left rfl]
    exact Nat.le_add_right _ _
  | tail _ _ ih => exact Nat.le_trans ih (Nat.le_add_left _ _)

private theorem hitsZero [DecidableEq β] {v : β} {ys : List β}
    (hv : v ∉ ys) : hits v ys = 0 := by
  induction ys with
  | nil => rfl
  | cons a ys ih =>
    have h : v ≠ a := fun he => hv (he ▸ List.Mem.head _)
    change (if v = a then 1 else 0) + hits v ys = _
    rw [ite_eq_right h, ih (fun ht => hv (.tail _ ht))]

private theorem hitsOne [DecidableEq β] {v : β} {ys : List β}
    (hn : ys.Nodup) (hv : v ∈ ys) : hits v ys = 1 := by
  induction ys with
  | nil => cases hv
  | cons a ys ih =>
    cases hn with
    | cons ha ht =>
      change (if v = a then 1 else 0) + hits v ys = _
      cases hv with
      | head => rw [ite_eq_left rfl, hitsZero (fun h => ha _ h rfl)]
      | tail _ hm => rw [ite_eq_right (fun e => ha _ hm e.symm), ih ht hm]

private theorem countCons [DecidableEq β] (f : α → β) (x : α) (xs : List α)
    (ys : List β) :
    total ys (fun y => (fiber f y (x :: xs)).length) =
      hits (f x) ys + total ys (fun y => (fiber f y xs).length) := by
  unfold hits
  rw [← totalAdd]
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [totalCons, totalCons (fun z => (if f x = z then 1 else 0) + _), ih, fiber]
    split
    · rw [List.length_cons, Nat.add_comm 1]
    · rw [Nat.zero_add]

private theorem coverCount [DecidableEq β] (f : α → β) (xs : List α) (ys : List β)
    (hc : ∀ x ∈ xs, f x ∈ ys) :
    xs.length ≤ total ys (fun y => (fiber f y xs).length) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.length_cons, countCons, Nat.add_comm xs.length]
    exact Nat.add_le_add (hitsPos (hc x (.head _))) (ih (fun z hz => hc z (.tail _ hz)))

private theorem exactCount [DecidableEq β] (f : α → β) (xs : List α) (ys : List β)
    (hn : ys.Nodup) (hc : ∀ x ∈ xs, f x ∈ ys) :
    total ys (fun y => (fiber f y xs).length) = xs.length := by
  induction xs with
  | nil =>
    change total ys (fun _ => 0) = 0
    rw [totalConst, Nat.zero_mul]
  | cons x xs ih =>
    rw [countCons, hitsOne hn (hc x (.head _)), ih (fun z hz => hc z (.tail _ hz)),
        Nat.add_comm 1]
    rfl

/-- Exact partition by the observed values. The input list may repeat points. -/
theorem sum_fibers [DecidableEq β] (f : α → β) (xs : List α) :
    total (values f xs) (fun y => (fiber f y xs).length) = xs.length :=
  exactCount f xs _ (values_nodup _ _) (fun _ hx => inValues _ hx)

private theorem byGroups [DecidableEq β] (f : α → β) (xs : List α)
    (ys : List β) (c : Nat) (hc : ∀ x ∈ xs, f x ∈ ys)
    (hb : ∀ y ∈ ys, (fiber f y xs).length ≤ c) :
    xs.length ≤ c * ys.length := by
  rw [← totalConst]
  exact Nat.le_trans (coverCount f xs ys hc) (totalLe hb)

private theorem single {xs : List α} (hn : xs.Nodup)
    (h : ∀ x ∈ xs, ∀ y ∈ xs, x = y) : xs.length ≤ 1 := by
  cases xs with
  | nil => exact Nat.zero_le _
  | cons x xs =>
    cases xs with
    | nil => exact Nat.le_refl _
    | cons y ys =>
      cases hn with
      | cons ha _ =>
        exact False.elim (ha y (.head _) (h x (.head _) y (.tail _ (.head _))))

/-! ## Recovering the missing coordinate

The first two slots of a row are b and C. The remaining entries are treated
as labelled integers. No decomposition of the last entry P is used.
-/

/-- The difference in (3). Direct list elimination avoids any
    extra assumptions. Short lists cannot satisfy Fits. -/
def gap (n : Nat) (r : List Int) : Int :=
  r.casesOn 0 fun b rest => rest.casesOn 0 fun c _ => c - (n : Int) ^ n * b

/-- The finite polynomial data used from (2) and (3). The coefficients after
    the missing linear term may differ at every point of the same fibre. -/
def Fits (n k : Nat) (D q : Int) (r : List Int) : Prop :=
  r.length = k ∧ (D = r.prod ∨ D = -r.prod) ∧ gap n r ≠ 0 ∧
  ∃ (b : Int) (tail rest : List Int), tail.length + 1 = n ∧
    r = b :: homogeneous (n : Int) q (b :: 0 :: tail) :: rest

/-- Injectivity of the labelled map on the supplied points only. -/
def Separates (row : α → List Int) (q : α → Int) (xs : List α) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ xs, row x = row y → q x = q y → x = y

private theorem onFiber [DecidableEq β] {row : α → List Int} {q : α → Int}
    {xs : List α} (h : Separates row q xs) (f : α → β) (y : β) :
    Separates row q (fiber f y xs) :=
  fun _ hx _ hy => h _ (fiberSub hx) _ (fiberSub hy)

private theorem prodMagnitude (r : List Int) : r.prod.natAbs = magnitude r := by
  induction r with
  | nil => rfl
  | cons a r ih => rw [List.prod_cons, absMul, ih, magCons]

private theorem fitsMagnitude {n k : Nat} {D q : Int} {r : List Int}
    (h : Fits n k D q r) : magnitude r = D.natAbs := by
  rcases h.2.1 with hD | hD
  · rw [hD, prodMagnitude]
  · rw [hD, Int.natAbs_neg, prodMagnitude]

private theorem fitsSquare {n k : Nat} {D q : Int} {r : List Int}
    (h : Fits n k D q r) : q ^ 2 ∣ gap n r := by
  obtain ⟨b, tail, rest, ht, hr⟩ := h.2.2.2
  rw [hr, ← ht]
  exact square_dvd_gap _ _ _ _

/-- A positive divisor whose square still divides m. The last conjunct records
    the weaker condition used when applying an ordinary divisor estimate. -/
def SquareDivisor (m a : Nat) : Prop := 0 < a ∧ a ^ 2 ∣ m ∧ a ∣ m

/-- Passing from signed q and a nonzero integer gap to natural divisors. -/
theorem abs_square_divisor {g q : Int} (hg : g ≠ 0) (hd : q ^ 2 ∣ g) :
    SquareDivisor g.natAbs q.natAbs := by
  obtain ⟨z, hz⟩ := hd
  rw [← squareMul] at hz
  have hm := congrArg Int.natAbs hz
  rw [absMul, absMul] at hm
  have hpos : 0 < g.natAbs := by
    cases g with
    | ofNat a => exact Nat.pos_of_ne_zero (fun h => hg (congrArg Int.ofNat h))
    | negSucc a => exact Nat.succ_pos _
  refine ⟨Nat.pos_of_ne_zero ?_, ⟨z.natAbs, ?_⟩, ⟨_, hm⟩⟩
  · intro h
    rw [h, Nat.zero_mul] at hm
    rw [hm] at hpos
    exact Nat.lt_irrefl _ hpos
  · rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, mulAssoc]
    exact hm

private theorem twoSigns (xs : List α) (q : α → Int) (hn : xs.Nodup)
    (hi : ∀ x ∈ xs, ∀ y ∈ xs, q x = q y → x = y)
    (a : Nat) (ha : ∀ x ∈ xs, (q x).natAbs = a) : xs.length ≤ 2 := by
  have hc : ∀ x ∈ xs, q x ∈ [(a : Int), -(a : Int)] := by
    intro x hx
    have h := signs (q x)
    rw [ha x hx] at h
    rcases h with h | h
    · rw [h]
      exact .head _
    · rw [h]
      exact .tail _ (.head _)
  apply byGroups q xs [(a : Int), -(a : Int)] 1 hc
  intro v _
  apply single (fiberNodup q v hn)
  intro x hx y hy
  obtain ⟨hx', he⟩ := (mem_fiber _ _ _ _).mp hx
  obtain ⟨hy', hf⟩ := (mem_fiber _ _ _ _).mp hy
  exact hi x hx' y hy' (he.trans hf.symm)

/-- For one fixed factor row, distinct absolute q values give distinct
    positive integers whose squares divide the gap. Each has at most two signs. -/
theorem row_multiplicity {n k : Nat} {D : Int} (q : α → Int) (xs : List α)
    (r : List Int) (hn : xs.Nodup)
    (hi : ∀ x ∈ xs, ∀ y ∈ xs, q x = q y → x = y)
    (hf : ∀ x ∈ xs, Fits n k D (q x) r) :
    let ds := values (fun x => (q x).natAbs) xs
    ds.Nodup ∧ (∀ a ∈ ds, SquareDivisor (gap n r).natAbs a) ∧
    xs.length ≤ 2 * ds.length := by
  let f := fun x => (q x).natAbs
  refine ⟨values_nodup _ _, ?_, byGroups f xs (values f xs) 2 (fun _ h => inValues f h) ?_⟩
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := (mem_values f xs a).mp ha
    exact abs_square_divisor (hf x hx).2.2.1 (fitsSquare (hf x hx))
  · intro a _
    apply twoSigns _ q (fiberNodup f a hn) _ a
    · intro x hx
      exact ((mem_fiber _ _ _ _).mp hx).2
    · exact fun _ hx _ hy => hi _ (fiberSub hx) _ (fiberSub hy)

private theorem largest (w : α → Nat) (xs : List α) (h : xs ≠ []) :
    ∃ x ∈ xs, ∀ y ∈ xs, w y ≤ w x := by
  induction xs with
  | nil => exact False.elim (h rfl)
  | cons x xs ih =>
    cases xs with
    | nil =>
      refine ⟨x, .head _, ?_⟩
      intro y hy
      cases hy with
      | head => exact Nat.le_refl _
      | tail _ ht => cases ht
    | cons a xs =>
      obtain ⟨z, hz, hm⟩ := ih (fun he => nomatch he)
      rcases Nat.le_total (w x) (w z) with hx | hx
      · refine ⟨z, .tail _ hz, ?_⟩
        intro y hy
        cases hy with
        | head => exact hx
        | tail _ ht => exact hm y ht
      · refine ⟨x, .head _, ?_⟩
        intro y hy
        cases hy with
        | head => exact Nat.le_refl _
        | tail _ ht => exact Nat.le_trans (hm y ht) hx

private theorem rowBound {n k : Nat} {D : Int} (xs : List α) (row : α → List Int)
    (q : α → Int) (hn : xs.Nodup) (hi : Separates row q xs)
    (hf : ∀ x ∈ xs, Fits n k D (q x) (row x)) (r : List Int) :
    ∃ ds : List Nat, ds.Nodup ∧ (∀ a ∈ ds, SquareDivisor (gap n r).natAbs a) ∧
      (fiber row r xs).length ≤ 2 * ds.length := by
  refine ⟨_, row_multiplicity (n := n) (k := k) (D := D) q _ r (fiberNodup row r hn) ?_ ?_⟩
  · intro x hx y hy
    obtain ⟨hx', he⟩ := (mem_fiber _ _ _ _).mp hx
    obtain ⟨hy', hh⟩ := (mem_fiber _ _ _ _).mp hy
    exact hi x hx' y hy' (he.trans hh.symm)
  · intro x hx
    obtain ⟨hx', he⟩ := (mem_fiber _ _ _ _).mp hx
    rw [← he]
    exact hf x hx'

/-- For a nonempty fibre of a single signed discriminant, the divisor loss
    can be witnessed by distinct positive integers whose squares divide
    one actual nonzero gap.
    No upper bound on any divisor function occurs among the hypotheses. -/
theorem multiplicity_witness {n k : Nat} {D : Int} (ps : List Nat)
    (hp : PrimeList D.natAbs ps) (xs : List α) (row : α → List Int) (q : α → Int)
    (hne : xs ≠ []) (hn : xs.Nodup) (hi : Separates row q xs)
    (hf : ∀ x ∈ xs, Fits n k D (q x) (row x)) :
    ∃ x ∈ xs, gap n (row x) ≠ 0 ∧ ∃ ds : List Nat, ds.Nodup ∧
      (∀ a ∈ ds, SquareDivisor (gap n (row x)).natAbs a) ∧
      xs.length ≤ 2 ^ (k + 1) * k ^ ps.length * ds.length := by
  obtain ⟨rows, size, _, cover⟩ := signed_factor_cover k ps hp.2.2
  have hc : ∀ x ∈ xs, row x ∈ rows := by
    intro x hx
    exact cover _ (hf x hx).1 ((fitsMagnitude (hf x hx)).trans hp.1.symm)
  obtain ⟨x, hx, hm⟩ := largest (fun y => (fiber row (row y) xs).length) xs hne
  obtain ⟨ds, hd, hdiv, hsize⟩ := rowBound xs row q hn hi hf (row x)
  refine ⟨x, hx, (hf x hx).2.2.1, ds, hd, hdiv, ?_⟩
  have bound : ∀ r ∈ rows, (fiber row r xs).length ≤ 2 * ds.length := by
    intro r _
    cases he : fiber row r xs with
    | nil => exact Nat.zero_le _
    | cons y ys =>
      have hy : y ∈ fiber row r xs := he.symm ▸ List.Mem.head ys
      obtain ⟨hy', hr⟩ := (mem_fiber _ _ _ _).mp hy
      rw [← he, ← hr]
      exact Nat.le_trans (hm y hy') hsize
  have h := byGroups row xs rows _ hc bound
  rw [size, Nat.mul_comm (2 * ds.length), ← mulAssoc, mulAssoc (2 ^ k),
      Nat.mul_comm (k ^ ps.length) 2, ← mulAssoc, ← Nat.pow_succ] at h
  exact h

/-- Cardinal formulation of τ(m) ≤ t for m positive. It quantifies only over
    distinct positive divisors of m, independently of any parameter family. -/
def DivisorBound (m t : Nat) : Prop :=
  ∀ ds : List Nat, ds.Nodup → (∀ a ∈ ds, 0 < a ∧ a ∣ m) → ds.length ≤ t

/-- In particular one may take the size of any complete list of positive
    divisors. Repetitions or surplus entries in the cover do no harm. -/
theorem divisor_bound_of_cover (m : Nat) (cover : List Nat)
    (hc : ∀ a : Nat, 0 < a → a ∣ m → a ∈ cover) :
    DivisorBound m cover.length := by
  intro ds hn hd
  have h : ds.length ≤ 1 * cover.length := by
    apply byGroups (fun a => a) ds cover
    · exact fun a ha => hc a (hd a ha).1 (hd a ha).2
    · intro a _
      apply single (fiberNodup _ _ hn)
      intro x hx y hy
      exact ((mem_fiber _ _ _ _).mp hx).2.trans ((mem_fiber _ _ _ _).mp hy).2.symm
  rw [Nat.one_mul] at h
  exact h

/-- The finite multiplicity bound of §3 for a prescribed signed D, including
    the empty fibre. The divisor bound is needed only at gaps that occur. -/
theorem signed_multiplicity {n k t : Nat} {D : Int} (ps : List Nat)
    (hp : PrimeList D.natAbs ps) (xs : List α) (row : α → List Int) (q : α → Int)
    (hn : xs.Nodup) (hi : Separates row q xs)
    (hf : ∀ x ∈ xs, Fits n k D (q x) (row x))
    (ht : ∀ x ∈ xs, DivisorBound (gap n (row x)).natAbs t) :
    xs.length ≤ 2 ^ (k + 1) * k ^ ps.length * t := by
  cases xs with
  | nil => exact Nat.zero_le _
  | cons a xs =>
    obtain ⟨x, hx, _, ds, hd, hv, hb⟩ :=
      multiplicity_witness ps hp (a :: xs) row q (fun e => nomatch e) hn hi hf
    have hu := ht x hx ds hd (fun u hu => ⟨(hv u hu).1, (hv u hu).2.2⟩)
    exact Nat.le_trans hb (Nat.mul_le_mul_left _ hu)

/-! ## Counting the signed image -/

/-- A finite version of the division in §6 with no numerical estimates.
    In a nonempty family, one actual gap and one actual prime list suffice
    to witness the loss in passing to distinct discriminants. -/
theorem distinct_discriminants_witness {n k : Nat} (xs : List α) (disc : α → Int)
    (row : α → List Int) (q : α → Int)
    (hne : xs ≠ []) (hn : xs.Nodup) (hi : Separates row q xs)
    (hf : ∀ x ∈ xs, Fits n k (disc x) (q x) (row x))
    (hp : ∀ x ∈ xs, ∃ ps, PrimeList (disc x).natAbs ps) :
    ∃ x ∈ xs, gap n (row x) ≠ 0 ∧
      ∃ ps ds : List Nat, PrimeList (disc x).natAbs ps ∧ ds.Nodup ∧
        (∀ a ∈ ds, SquareDivisor (gap n (row x)).natAbs a) ∧
        xs.length ≤ 2 ^ (k + 1) * k ^ ps.length * ds.length * (values disc xs).length := by
  obtain ⟨y, hy, hmax⟩ := largest (fun a => (fiber disc (disc a) xs).length) xs hne
  obtain ⟨ps, hps⟩ := hp y hy
  have hy' : y ∈ fiber disc (disc y) xs := (mem_fiber _ _ _ _).mpr ⟨hy, rfl⟩
  have hne' : fiber disc (disc y) xs ≠ [] := by
    intro he
    rw [he] at hy'
    cases hy'
  have hr : ∀ z ∈ fiber disc (disc y) xs, Fits n k (disc y) (q z) (row z) := by
    intro z hz
    obtain ⟨hz', he⟩ := (mem_fiber _ _ _ _).mp hz
    rw [← he]
    exact hf z hz'
  obtain ⟨x, hx, hg, ds, hd, hv, hb⟩ :=
    multiplicity_witness ps hps _ row q hne' (fiberNodup _ _ hn) (onFiber hi _ _) hr
  obtain ⟨hx', he⟩ := (mem_fiber _ _ _ _).mp hx
  refine ⟨x, hx', hg, ps, ds, ?_, hd, hv, ?_⟩
  · rw [he]
    exact hps
  · apply byGroups disc xs _ _ (fun _ h => inValues disc h)
    intro D hD
    obtain ⟨z, hz, rfl⟩ := (mem_values _ _ _).mp hD
    exact Nat.le_trans (hmax z hz) hb

/-- Sum separate bounds for the different signed values. A and B need not be
    constant across the family. The prime and divisor inputs are independent. -/
theorem distinct_discriminants_weighted {n k : Nat} (xs : List α) (disc : α → Int)
    (row : α → List Int) (q : α → Int) (A B : Int → Nat)
    (hn : xs.Nodup) (hi : Separates row q xs)
    (hf : ∀ x ∈ xs, Fits n k (disc x) (q x) (row x))
    (hp : ∀ x ∈ xs, ∃ ps, PrimeList (disc x).natAbs ps ∧ k ^ ps.length ≤ A (disc x))
    (ht : ∀ x ∈ xs, DivisorBound (gap n (row x)).natAbs (B (disc x))) :
    xs.length ≤ total (values disc xs) (fun D => 2 ^ (k + 1) * A D * B D) := by
  rw [← sum_fibers disc xs]
  apply totalLe
  intro D hD
  obtain ⟨x, hx, rfl⟩ := (mem_values _ _ _).mp hD
  obtain ⟨ps, hps, ha⟩ := hp x hx
  have hf' : ∀ z ∈ fiber disc (disc x) xs, Fits n k (disc x) (q z) (row z) := by
    intro z hz
    obtain ⟨hz', he⟩ := (mem_fiber _ _ _ _).mp hz
    rw [← he]
    exact hf z hz'
  have ht' : ∀ z ∈ fiber disc (disc x) xs,
      DivisorBound (gap n (row z)).natAbs (B (disc x)) := by
    intro z hz
    obtain ⟨hz', he⟩ := (mem_fiber _ _ _ _).mp hz
    rw [← he]
    exact ht z hz'
  have h := signed_multiplicity ps hps _ row q (fiberNodup _ _ hn) (onFiber hi _ _) hf' ht'
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ha))

/-- Uniform finite bound in the direction used to deduce a lower bound on the
    number of distinct signed integers. It holds even for zero surviving points. -/
theorem distinct_discriminants {n k : Nat} (xs : List α) (disc : α → Int)
    (row : α → List Int) (q : α → Int) (A B : Nat)
    (hn : xs.Nodup) (hi : Separates row q xs)
    (hf : ∀ x ∈ xs, Fits n k (disc x) (q x) (row x))
    (hp : ∀ x ∈ xs, ∃ ps, PrimeList (disc x).natAbs ps ∧ k ^ ps.length ≤ A)
    (ht : ∀ x ∈ xs, DivisorBound (gap n (row x)).natAbs B) :
    xs.length ≤ 2 ^ (k + 1) * A * B * (values disc xs).length := by
  have h := distinct_discriminants_weighted xs disc row q (fun _ => A) (fun _ => B)
    hn hi hf hp ht
  rw [totalConst] at h
  exact h

/-! ## Exceptional primes in §5

A second use of the finite sum. After clearing denominators one can charge
B times a reciprocal weight plus a fixed rounding cost at every incidence.
The estimate uses column counts for small primes and row counts for the tail.
-/

private theorem totalScale (xs : List α) (b : Nat) (w : α → Nat) :
    total xs (fun x => b * w x) = b * total xs w := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [totalCons, totalCons w, ih, Nat.mul_add]

private theorem transpose (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) =
      total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change 0 = total ys (fun _ => 0)
    rw [totalConst, Nat.zero_mul]
  | cons x xs ih =>
    rw [totalCons, ih]
    exact (totalAdd ys (f x) (fun y => total xs (fun a => f a y))).symm

private theorem addMul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c, Nat.mul_comm c]

/-- A weight paid only at an incidence, for example when p divides R(y). -/
def charge (hit : Bool) (w : Nat) : Nat := if hit then w else 0

private theorem chargeScale (b : Bool) (w : Nat) : charge b w = w * charge b 1 := by
  cases b with
  | false => rfl
  | true => exact (Nat.mul_one _).symm

private theorem column (ys : List α) (hit : α → Nat → Bool) (p w v C : Nat)
    (hc : p * total ys (fun y => charge (hit y p) 1) ≤ C * ys.length)
    (hw : w ≤ p * v) :
    total ys (fun y => charge (hit y p) w) ≤ (C * ys.length) * v := by
  let count := fun y => charge (hit y p) 1
  calc
    _ ≤ total ys (fun y => w * count y) :=
        totalLe (fun y _ => Nat.le_of_eq (chargeScale _ _))
    _ = w * total ys count := totalScale _ _ _
    _ ≤ p * v * total ys count := Nat.mul_le_mul_right _ hw
    _ = v * (p * total ys count) := by rw [Nat.mul_comm p v, mulAssoc]
    _ ≤ v * (C * ys.length) := Nat.mul_le_mul_left _ hc
    _ = _ := Nat.mul_comm _ _

/-- The finite exceptional-prime estimate, including one rounding cost Q for
    each incidence. For the application take w(p) = Q/p, v(p) = Q/p² below
    the cutoff and zero above it, and U = Q/cut. The hypotheses also allow
    upper weights. No small-prime bound is required on each individual row. -/
theorem exceptional_double_count (ys : List α) (ps : List Nat)
    (hit : α → Nat → Bool) (w v : Nat → Nat) (cut C L U B Q : Nat)
    (hrow : ∀ y ∈ ys, total ps (fun p => charge (hit y p) 1) ≤ L)
    (hcol : ∀ p ∈ ps, p ≤ cut →
      p * total ys (fun y => charge (hit y p) 1) ≤ C * ys.length)
    (hsmall : ∀ p ∈ ps, p ≤ cut → w p ≤ p * v p)
    (hlarge : ∀ p ∈ ps, cut < p → w p ≤ U) :
    total ys (fun y => total ps (fun p => charge (hit y p) (B * w p + Q))) ≤
      (B * (C * total ps v) + (B * U + Q) * L) * ys.length := by
  let small := fun y p => if p ≤ cut then charge (hit y p) (w p) else 0
  have byPrime : ∀ p ∈ ps, total ys (fun y => small y p) ≤ (C * ys.length) * v p := by
    intro p hp
    by_cases hc : p ≤ cut
    · have hs : ∀ y ∈ ys, small y p ≤ charge (hit y p) (w p) := by
        intro y _
        unfold small
        rw [ite_eq_left hc]
        exact Nat.le_refl _
      exact Nat.le_trans (totalLe hs) (column ys hit p _ _ C (hcol p hp hc) (hsmall p hp hc))
    · have hs : ∀ y ∈ ys, small y p ≤ 0 := by
        intro y _
        unfold small
        rw [ite_eq_right hc]
        exact Nat.le_refl _
      have h := totalLe (v := fun _ => 0) hs
      rw [totalConst, Nat.zero_mul] at h
      exact Nat.le_trans h (Nat.zero_le _)
  have hs : total ys (fun y => total ps (small y)) ≤ C * total ps v * ys.length := by
    rw [transpose, mulAssoc C, Nat.mul_comm (total ps v), ← mulAssoc C, ← totalScale]
    exact totalLe byPrime
  have byPoint : ∀ y ∈ ys, total ps (fun p => charge (hit y p) (B * w p + Q)) ≤
      B * total ps (small y) + (B * U + Q) * L := by
    intro y hy
    let count := fun p => charge (hit y p) 1
    have hb : ∀ p ∈ ps, charge (hit y p) (B * w p + Q) ≤
        B * small y p + (B * U + Q) * count p := by
      intro p hp
      unfold small count
      cases hit y p with
      | false => exact Nat.zero_le _
      | true =>
        change B * w p + Q ≤ B * (if p ≤ cut then w p else 0) + (B * U + Q) * 1
        rw [Nat.mul_one]
        split
        · exact Nat.add_le_add_left (Nat.le_add_left _ _) _
        next h =>
          rw [Nat.mul_zero, Nat.zero_add]
          exact Nat.add_le_add (Nat.mul_le_mul_left B (hlarge p hp (Nat.lt_of_not_ge h)))
            (Nat.le_refl _)
    have h := totalLe (v := fun p => B * small y p + (B * U + Q) * count p) hb
    rw [totalAdd, totalScale, totalScale] at h
    exact Nat.le_trans h (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ (hrow y hy)))
  have h := totalLe (v := fun y => B * total ps (small y) + (B * U + Q) * L) byPoint
  rw [totalAdd, totalScale, totalConst] at h
  rw [addMul, mulAssoc B]
  exact Nat.le_trans h (Nat.add_le_add (Nat.mul_le_mul_left _ hs) (Nat.le_refl _))

private theorem oneCharge (ps : List Nat) (bad : Nat → Bool) (Q : Nat)
    (h : ∃ p ∈ ps, bad p = true) : Q ≤ total ps (fun p => charge (bad p) Q) := by
  obtain ⟨p, hp, he⟩ := h
  induction hp with
  | head =>
    rw [totalCons, he]
    exact Nat.le_add_right _ _
  | tail _ _ ih => exact Nat.le_trans ih (Nat.le_add_left _ _)

/-- Union bound for an arbitrary list of removed points, with separate local
    costs for ordinary and exceptional primes. Each point needs at least one
    reason for deletion. There is no disjointness assumption on the failures.

    The local counts on each line are scaled by Q. In (5), d is n-1 and
    regular p is B * (Q/p²) + Q up to the ordinary cutoff and zero above it.
    One can replace this schedule by any nonuniform bounds.
-/
theorem sieve_deletions [DecidableEq α] (ys : List α) (ps : List Nat)
    (removed : List β) (line : β → α) (bad : β → Nat → Bool)
    (hit : α → Nat → Bool) (regular w v : Nat → Nat) (cut C L U B Q d : Nat)
    (hlines : ∀ x ∈ removed, line x ∈ ys)
    (hcover : ∀ x ∈ removed, ∃ p ∈ ps, bad x p = true)
    (hlocal : ∀ y ∈ ys, ∀ p ∈ ps,
      total (fiber line y removed) (fun x => charge (bad x p) Q) ≤
        d * (if hit y p then B * w p + Q else regular p))
    (hrow : ∀ y ∈ ys, total ps (fun p => charge (hit y p) 1) ≤ L)
    (hcol : ∀ p ∈ ps, p ≤ cut →
      p * total ys (fun y => charge (hit y p) 1) ≤ C * ys.length)
    (hsmall : ∀ p ∈ ps, p ≤ cut → w p ≤ p * v p)
    (hlarge : ∀ p ∈ ps, cut < p → w p ≤ U) :
    Q * removed.length ≤
      d * (total ps regular + (B * (C * total ps v) + (B * U + Q) * L)) * ys.length := by
  let extra := fun y p => charge (hit y p) (B * w p + Q)
  have perLine : ∀ y ∈ ys, Q * (fiber line y removed).length ≤
      d * (total ps regular + total ps (extra y)) := by
    intro y hy
    let cost := fun x p => charge (bad x p) Q
    have hc : ∀ x ∈ fiber line y removed, Q ≤ total ps (cost x) :=
      fun x hx => oneCharge ps (bad x) Q (hcover x (fiberSub hx))
    have h := totalLe (u := fun _ => Q) (v := fun x => total ps (cost x)) hc
    rw [totalConst, transpose] at h
    rw [← totalAdd, ← totalScale]
    apply Nat.le_trans h
    apply totalLe
    intro p hp
    apply Nat.le_trans (hlocal y hy p hp)
    apply Nat.mul_le_mul_left
    unfold extra
    cases hit y p with
    | false => exact Nat.le_add_right _ _
    | true => exact Nat.le_add_left _ _
  have h := Nat.mul_le_mul_left Q (coverCount line removed ys hlines)
  rw [← totalScale] at h
  have h' := totalLe (u := fun y => Q * (fiber line y removed).length)
    (v := fun y => d * (total ps regular + total ps (extra y))) perLine
  rw [totalScale ys d, totalAdd, totalConst] at h'
  rw [mulAssoc d, addMul]
  apply Nat.le_trans (Nat.le_trans h h')
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_refl _)
    (exceptional_double_count ys ps hit w v cut C L U B Q hrow hcol hsmall hlarge))

/-! ## Rounding on a progression

Positions refer to the B consecutive candidates along a line. After passing
to indices, a single residue class gives positions a + m*j. No uniformity
of the actual class labels from one line to the next is needed.
-/

private theorem spacing {x y a m i j : Nat} (h : x < y)
    (hx : x = a + m * i) (hy : y = a + m * j) : x + m ≤ y := by
  rw [hx, hy] at h ⊢
  have hij : i < j := by
    apply Nat.lt_of_not_ge
    intro he
    exact Nat.not_lt_of_ge (Nat.add_le_add (Nat.le_refl a) (Nat.mul_le_mul_left m he)) h
  rw [Nat.add_assoc, ← Nat.mul_succ]
  exact Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ hij)

private theorem progressionSpan (index : α → Nat) (a m B : Nat) (x : α) (xs : List α)
    (hs : (x :: xs).Pairwise (fun u v => index u < index v))
    (hb : ∀ z ∈ x :: xs, index z < B)
    (ha : ∀ z ∈ x :: xs, ∃ i, index z = a + m * i) :
    index x + m * xs.length < B := by
  induction xs generalizing x with
  | nil => exact hb x (.head _)
  | cons y ys ih =>
    cases hs with
    | cons hxy ht =>
      obtain ⟨i, hi⟩ := ha x (.head _)
      obtain ⟨j, hj⟩ := ha y (.tail _ (.head _))
      have h := spacing (hxy y (.head _)) hi hj
      have hr := ih y ht (fun z hz => hb z (.tail _ hz)) (fun z hz => ha z (.tail _ hz))
      rw [List.length_cons, Nat.mul_succ, Nat.add_comm (m * ys.length), ← Nat.add_assoc]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add h (Nat.le_refl _)) hr

/-- The endpoint loss for a single residue class in the index interval [0,B).
    No divisibility of B by m is required. -/
theorem progression_rounding (xs : List α) (index : α → Nat) (a m B : Nat)
    (hs : xs.Pairwise (fun u v => index u < index v))
    (hb : ∀ z ∈ xs, index z < B)
    (ha : ∀ z ∈ xs, ∃ i, index z = a + m * i) :
    m * xs.length ≤ B + m := by
  cases xs with
  | nil => exact Nat.zero_le _
  | cons x xs =>
    have h := progressionSpan index a m B x xs hs hb ha
    have h' := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_lt h)
    rw [List.length_cons, Nat.mul_succ]
    exact Nat.add_le_add h' (Nat.le_refl _)

private theorem chargeCount (xs : List α) (bad : α → Bool) (Q : Nat) :
    total xs (fun x => charge (bad x) Q) = Q * (fiber bad true xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [totalCons, fiber, ih]
    cases bad x with
    | false => exact Nat.zero_add _
    | true =>
      change Q + _ = Q * (_ :: _).length
      rw [List.length_cons, Nat.mul_succ, Nat.add_comm]

/-- The local inequality used in sieve_deletions. Every marked position
    belongs to one of at most d labels, each in a single index progression.
    Taking Q = m*w clears the denominator in d * (B/m + 1). -/
theorem local_progression_bound [DecidableEq β] (xs : List α) (index : α → Nat)
    (bad : α → Bool) (label : α → β) (classes : List β) (m B w Q d : Nat)
    (hq : Q = m * w) (hd : classes.length ≤ d)
    (hs : xs.Pairwise (fun u v => index u < index v))
    (hb : ∀ x ∈ xs, index x < B)
    (hc : ∀ x ∈ xs, bad x = true → label x ∈ classes)
    (ha : ∀ c ∈ classes, ∃ a, ∀ x ∈ xs, bad x = true → label x = c →
      ∃ i, index x = a + m * i) :
    total xs (fun x => charge (bad x) Q) ≤ d * (B * w + Q) := by
  let marked := fiber bad true xs
  have cover : ∀ x ∈ marked, label x ∈ classes := by
    intro x hx
    obtain ⟨hx', he⟩ := (mem_fiber _ _ _ _).mp hx
    exact hc x hx' he
  have bound : ∀ c ∈ classes, m * (fiber label c marked).length ≤ B + m := by
    intro c hmem
    obtain ⟨a, hprog⟩ := ha c hmem
    apply progression_rounding _ index a m B (fiberPairwise _ _ (fiberPairwise _ _ hs))
    · exact fun z hz => hb z (fiberSub (fiberSub hz))
    · intro z hz
      obtain ⟨hm, he⟩ := (mem_fiber _ _ _ _).mp hz
      obtain ⟨hz', hbad⟩ := (mem_fiber _ _ _ _).mp hm
      exact hprog z hz' hbad he
  have h := Nat.mul_le_mul_left m (coverCount label marked classes cover)
  rw [← totalScale] at h
  have h' := Nat.le_trans h (totalLe (v := fun _ => B + m) bound)
  rw [totalConst] at h'
  have h'' := Nat.le_trans h' (Nat.mul_le_mul_left (B + m) hd)
  rw [chargeCount, hq, Nat.mul_comm m w, mulAssoc]
  calc
    _ ≤ w * ((B + m) * d) := Nat.mul_le_mul_left _ h''
    _ = _ := by rw [← mulAssoc, Nat.mul_add, Nat.mul_comm w B, Nat.mul_comm _ d]

end DistinctDiscriminants

-- Audit every public definition and theorem in this companion.
#print axioms DistinctDiscriminants.homogeneous
#print axioms DistinctDiscriminants.square_dvd_gap
#print axioms DistinctDiscriminants.IsPrime
#print axioms DistinctDiscriminants.PrimeList
#print axioms DistinctDiscriminants.magnitude
#print axioms DistinctDiscriminants.signed_factor_cover
#print axioms DistinctDiscriminants.fiber
#print axioms DistinctDiscriminants.total
#print axioms DistinctDiscriminants.values
#print axioms DistinctDiscriminants.values_nodup
#print axioms DistinctDiscriminants.mem_values
#print axioms DistinctDiscriminants.mem_fiber
#print axioms DistinctDiscriminants.sum_fibers
#print axioms DistinctDiscriminants.gap
#print axioms DistinctDiscriminants.Fits
#print axioms DistinctDiscriminants.Separates
#print axioms DistinctDiscriminants.SquareDivisor
#print axioms DistinctDiscriminants.abs_square_divisor
#print axioms DistinctDiscriminants.row_multiplicity
#print axioms DistinctDiscriminants.multiplicity_witness
#print axioms DistinctDiscriminants.DivisorBound
#print axioms DistinctDiscriminants.divisor_bound_of_cover
#print axioms DistinctDiscriminants.signed_multiplicity
#print axioms DistinctDiscriminants.distinct_discriminants_witness
#print axioms DistinctDiscriminants.distinct_discriminants_weighted
#print axioms DistinctDiscriminants.distinct_discriminants
#print axioms DistinctDiscriminants.charge
#print axioms DistinctDiscriminants.exceptional_double_count
#print axioms DistinctDiscriminants.sieve_deletions
#print axioms DistinctDiscriminants.progression_rounding
#print axioms DistinctDiscriminants.local_progression_bound
