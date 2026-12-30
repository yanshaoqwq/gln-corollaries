import Init

/-!
# Product pools and the tail moment in §5.2 of TwistExtremes

All sums are counting sums. The scale D and numerator E give the bias E / D.
The only randomness in a tuple comes from the Cartesian product of the pools.
-/

set_option autoImplicit false
namespace TwistPools

variable {α β P Q J F : Type}

/-! ## Counting sums and products -/

def card (xs : List α) : Int := xs.length
def S (xs : List α) (f : α → Int) : Int := (xs.map f).sum
def prod (xs : List α) (f : α → Int) : Int := (xs.map f).prod
def absI (a : Int) : Int := a.natAbs

theorem card_nn (xs : List α) : 0 ≤ card xs := Int.natCast_nonneg _
theorem abs_nn (a : Int) : 0 ≤ absI a := Int.natCast_nonneg _
theorem le_abs (a : Int) : a ≤ absI a := by unfold absI; omega

@[simp] theorem abs_mul (a b : Int) : absI (a*b) = absI a * absI b := by
  simp [absI, Int.natAbs_mul]

theorem abs_sub (a b : Int) : absI (a-b) ≤ absI a + absI b := by
  unfold absI
  omega

theorem abs_even (a : Int) (s : Nat) : absI a ^ (2*s) = a ^ (2*s) := by
  have sq : absI a * absI a = a*a := by
    rcases Int.natAbs_eq a with h|h <;> unfold absI
    · rw [← h]
    · conv => rhs; rw [h, Int.neg_mul_neg]
  rw [Nat.two_mul, Int.pow_add, Int.pow_add, ← Int.mul_pow, ← Int.mul_pow, sq]

theorem pow_mono {a b : Int} (ha : 0 ≤ a) (h : a ≤ b) (n : Nat) : a^n ≤ b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ, Int.pow_succ]
    exact Int.mul_le_mul ih h ha (Int.pow_nonneg (Int.le_trans ha h))

@[simp] theorem S_nil (f : α → Int) : S [] f = 0 := rfl
@[simp] theorem S_cons (x : α) (xs : List α) (f : α → Int) :
    S (x :: xs) f = f x + S xs f := List.sum_cons
@[simp] theorem prod_nil (f : α → Int) : prod [] f = 1 := rfl
@[simp] theorem prod_cons (x : α) (xs : List α) (f : α → Int) :
    prod (x :: xs) f = f x * prod xs f := List.prod_cons

theorem S_map (xs : List α) (g : α → β) (f : β → Int) :
    S (xs.map g) f = S xs (fun x => f (g x)) := by
  simp only [S, List.map_map, Function.comp_def]

theorem S_flat (xs : List α) (g : α → List β) (f : β → Int) :
    S (xs.flatMap g) f = S xs (fun x => S (g x) f) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
    rw [List.flatMap_cons, S_cons, ← ih]
    simp only [S, List.map_append, List.sum_append]

theorem S_const (xs : List α) (c : Int) : S xs (fun _ => c) = card xs * c := by
  induction xs with
  | nil => simp [card]
  | cons _ _ ih =>
    simp only [S_cons, ih, card, List.length_cons, Int.natCast_add, Int.natCast_one,
      Int.add_mul, Int.one_mul, Int.add_comm]

@[simp] theorem S_zero (xs : List α) : S xs (fun _ => 0) = 0 := by simp [S_const]
theorem S_one (xs : List α) : S xs (fun _ => 1) = card xs := by simp [S_const]

theorem S_add (xs : List α) (f g : α → Int) :
    S xs (fun x => f x + g x) = S xs f + S xs g := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [S_cons, ih]; omega

theorem S_sub (xs : List α) (f g : α → Int) :
    S xs (fun x => f x - g x) = S xs f - S xs g := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [S_cons, ih]; omega

theorem S_mul (xs : List α) (f : α → Int) (c : Int) :
    S xs (fun x => f x * c) = S xs f * c := by
  induction xs <;> simp_all only [S_nil, S_cons, Int.add_mul, Int.zero_mul]

theorem mul_S (xs : List α) (c : Int) (f : α → Int) :
    S xs (fun x => c * f x) = c * S xs f := by
  induction xs <;> simp_all only [S_nil, S_cons, Int.mul_add, Int.mul_zero]

theorem S_swap (xs : List α) (ys : List β) (f : α → β → Int) :
    S xs (fun x => S ys (f x)) = S ys (fun y => S xs (fun x => f x y)) := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp only [S_cons, S_add, ih]

theorem S_le (xs : List α) {f g : α → Int} (h : ∀ x ∈ xs, f x ≤ g x) :
    S xs f ≤ S xs g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    rw [S_cons, S_cons]
    exact Int.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem S_eq (xs : List α) {f g : α → Int} (h : ∀ x ∈ xs, f x = g x) :
    S xs f = S xs g :=
  Int.le_antisymm (S_le xs fun x hx => Int.le_of_eq (h x hx))
    (S_le xs fun x hx => Int.le_of_eq (h x hx).symm)

theorem S_nn (xs : List α) {f : α → Int} (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ S xs f := by
  rw [← S_zero xs]
  exact S_le xs h

theorem abs_S (xs : List α) (f : α → Int) :
    absI (S xs f) ≤ S xs (fun x => absI (f x)) := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    rw [S_cons, S_cons]
    unfold absI at *
    have := Int.natAbs_add_le (f x) (S xs f)
    omega

theorem S_delta [DecidableEq α] (xs : List α) (nd : xs.Nodup) (p : α) (c : Int) :
    S xs (fun x => if x = p then c else 0) = if p ∈ xs then c else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp nd
    rw [S_cons, ih ht]
    by_cases h : x = p
    · subst x; simp [hn]
    · simp [h, Ne.symm h]

theorem prod_mul (xs : List α) (f g : α → Int) :
    prod xs (fun x => f x * g x) = prod xs f * prod xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [prod_cons, prod_cons, prod_cons, ih]
    ac_rfl

theorem abs_prod (xs : List α) (f : α → Int) :
    absI (prod xs f) = prod xs (fun x => absI (f x)) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => rw [prod_cons, prod_cons, abs_mul, ih]

theorem prod_one (xs : List α) : prod xs (fun _ => 1) = 1 := by
  induction xs <;> simp_all

theorem prod_nn (xs : List α) {f : α → Int} (h : ∀ x, 0 ≤ f x) : 0 ≤ prod xs f := by
  induction xs with
  | nil => rw [prod_nil]; decide
  | cons x xs ih => rw [prod_cons]; exact Int.mul_nonneg (h x) ih

theorem prod_erase [DecidableEq α] {p : α} {xs : List α} (h : p ∈ xs) (f : α → Int) :
    prod xs f = f p * prod (xs.erase p) f := by
  induction xs with
  | nil => simp at h
  | cons q xs ih =>
    by_cases he : q = p
    · subst q; simp
    · rw [prod_cons, List.erase_cons_tail (by simpa using he), prod_cons,
        ih ((List.mem_cons.mp h).resolve_left (Ne.symm he)), Int.mul_left_comm]


/-! ## Independent uniform draws, with replacement across slots -/

def draws : List (List Q) → List (List Q)
  | [] => [[]]
  | L :: Ls => L.flatMap fun q => (draws Ls).map (q :: ·)

theorem S_draws (L : List Q) (Ls : List (List Q)) (f : List Q → Int) :
    S (draws (L :: Ls)) f = S L (fun q => S (draws Ls) (fun t => f (q :: t))) := by
  simp only [draws, S_flat, S_map]

theorem card_draws_cons (L : List Q) (Ls : List (List Q)) :
    card (draws (L :: Ls)) = card L * card (draws Ls) := by
  rw [← S_one, S_draws]
  simp only [S_one, S_const]

theorem card_draws (Ls : List (List Q)) : card (draws Ls) = prod Ls card := by
  induction Ls with
  | nil => rfl
  | cons L Ls ih => rw [card_draws_cons, prod_cons, ih]

theorem mem_draws {q : Q} {t L : List Q} {Ls : List (List Q)} :
    q :: t ∈ draws (L :: Ls) ↔ q ∈ L ∧ t ∈ draws Ls := by
  simp [draws]

theorem length_draw {Ls : List (List Q)} {t : List Q} (ht : t ∈ draws Ls) :
    t.length = Ls.length := by
  induction Ls generalizing t with
  | nil => simp [draws] at ht; simp [ht]
  | cons L Ls ih =>
    cases t with
    | nil => simp [draws] at ht
    | cons q t => simp [ih (mem_draws.mp ht).2]

theorem draws_nodup {Ls : List (List Q)} (hn : ∀ L ∈ Ls, L.Nodup) :
    (draws Ls).Nodup := by
  induction Ls with
  | nil => simp [draws]
  | cons L Ls ih =>
    have hnL := hn L (by simp)
    have ht := ih (fun l hl => hn l (by simp [hl]))
    apply List.pairwise_flatMap.mpr
    constructor
    · intro q _
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun h e => h (List.cons.inj e).2) ht
    · apply List.Pairwise.imp _ hnL
      intro q q' h u hu v hv he
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
      exact h (List.cons.inj he).1

theorem size_lower {Ls : List (List Q)} {M : Int} (hm : 0 ≤ M)
    (h : ∀ L ∈ Ls, M ≤ card L) : M ^ Ls.length ≤ card (draws Ls) := by
  induction Ls with
  | nil => simp [card, draws]
  | cons L Ls ih =>
    rw [List.length_cons, Int.pow_succ, Int.mul_comm, card_draws_cons]
    exact Int.mul_le_mul (h L (by simp)) (ih fun l hl => h l (by simp [hl]))
      (Int.pow_nonneg hm) (card_nn _)

/-- Words of length n in a fixed alphabet. -/
def words (ps : List P) (n : Nat) := draws (List.replicate n ps)

theorem S_words (ps : List P) (n : Nat) (f : List P → Int) :
    S (words ps (n+1)) f = S ps (fun p => S (words ps n) (fun w => f (p :: w))) := by
  unfold words
  rw [List.replicate_succ, S_draws]

theorem word_mem {ps w : List P} {n : Nat} (h : w ∈ words ps n) :
    w.length = n ∧ w ⊆ ps := by
  constructor
  · simpa only [List.length_replicate] using length_draw h
  · induction n generalizing w with
    | zero => simp [words, draws] at h; simp [h]
    | succ n ih =>
      change w ∈ draws (List.replicate (n+1) ps) at h
      rw [List.replicate_succ] at h
      cases w with
      | nil => simp [draws] at h
      | cons p w =>
        obtain ⟨hp, hw⟩ := mem_draws.mp h
        exact List.cons_subset.mpr ⟨hp, ih hw⟩

theorem expand (ps : List P) (n : Nat) (f : P → Int) :
    S (words ps n) (fun w => prod w f) = (S ps f)^n := by
  induction n with
  | zero => simp [words, draws]
  | succ n ih =>
    rw [S_words]
    simp only [prod_cons, mul_S, ih, S_mul, Int.pow_succ, Int.mul_comm]

/-! ## Cancellation of identical pairs -/

def Sign (x : Int) : Prop := x = 1 ∨ x = -1

theorem Sign.mul {x y : Int} (hx : Sign x) (hy : Sign y) : Sign (x*y) := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp [Sign]

theorem Sign.abs {x : Int} (hx : Sign x) : absI x = 1 := by
  rcases hx with rfl|rfl <;> decide

theorem Sign.sq {x : Int} (hx : Sign x) : x*x = 1 := by
  rcases hx with rfl|rfl <;> decide

theorem sign_prod (xs : List α) {f : α → Int} (hf : ∀ x, Sign (f x)) :
    Sign (prod xs f) := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons x xs ih => rw [prod_cons]; exact (hf x).mul ih

theorem trivial_sum (xs : List α) {f : α → Int} (hf : ∀ x, Sign (f x)) :
    absI (S xs f) ≤ card xs := by
  apply Int.le_trans (abs_S xs f)
  simp only [fun x => (hf x).abs, S_one, Int.le_refl]

section Parity
variable [DecidableEq P]

def oddPart : List P → List P
  | [] => []
  | p :: w =>
    let u := oddPart w
    if p ∈ u then u.erase p else p :: u

theorem oddPart_spec (w : List P) :
    (oddPart w).Nodup ∧ oddPart w ⊆ w ∧ (oddPart w).length ≤ w.length := by
  induction w with
  | nil => simp [oddPart]
  | cons p w ih =>
    obtain ⟨nd, sub, len⟩ := ih
    simp only [oddPart]
    split
    · exact ⟨nd.erase p, fun _ h => List.mem_cons_of_mem p (sub (List.mem_of_mem_erase h)),
        Nat.le_trans List.length_erase_le (Nat.le_succ_of_le len)⟩
    · exact ⟨List.nodup_cons.mpr ⟨by assumption, nd⟩, List.cons_subset_cons p sub,
        Nat.succ_le_succ len⟩

theorem cancel (w : List P) (f : P → Int) (hf : ∀ p, Sign (f p)) :
    prod w f = prod (oddPart w) f := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rw [prod_cons, ih, oddPart]
    split
    · next h => rw [prod_erase h, ← Int.mul_assoc, (hf p).sq, Int.one_mul]
    · rw [prod_cons]

/-- A nonempty reduced word can be detected by changing just one sign. -/
theorem prod_away (p : P) {w : List P} (hn : p ∉ w) :
    prod w (fun x => if x = p then -1 else 1) = 1 := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [List.mem_cons, not_or] at hn
    rw [prod_cons, ite_eq_right (Ne.symm hn.1), ih hn.2, Int.one_mul]

theorem empty_iff (w : List P) :
    oddPart w = [] ↔ ∀ f : P → Int, (∀ p, Sign (f p)) → prod w f = 1 := by
  constructor
  · intro h f hf; rw [cancel w f hf, h, prod_nil]
  · intro h
    have hd := (oddPart_spec w).1
    cases he : oddPart w with
    | nil => rfl
    | cons p u =>
      rw [he] at hd
      let f := fun x : P => if x = p then (-1 : Int) else 1
      have hf : ∀ x, Sign (f x) := by intro x; unfold f; split <;> simp [Sign]
      have ha := h f hf
      rw [cancel w f hf, he, prod_cons] at ha
      simp [f, prod_away p (List.nodup_cons.mp hd).1] at ha

theorem partner {p : P} {w : List P} (h : oddPart (p :: w) = []) :
    p ∈ w ∧ oddPart (w.erase p) = [] := by
  have hm : p ∈ w := by
    by_cases hp : p ∈ oddPart w
    · exact (oddPart_spec w).2.1 hp
    · simp [oddPart, hp] at h
  refine ⟨hm, (empty_iff _).mpr ?_⟩
  intro f hf
  have e := (empty_iff _).mp h f hf
  rw [prod_cons, prod_erase hm, ← Int.mul_assoc, (hf p).sq, Int.one_mul] at e
  exact e

end Parity


/-! ## Weighted counting of words with empty odd part -/

def mass (ps : List P) (A : P → Int) (n : Nat) (f : List P → Int) : Int :=
  S (words ps n) fun w => prod w A * f w

theorem mass_zero (ps : List P) (A : P → Int) (f : List P → Int) :
    mass ps A 0 f = f [] := by simp [mass, words, draws]

theorem mass_step (ps : List P) (A : P → Int) (n : Nat) (f : List P → Int) :
    mass ps A (n+1) f = S ps (fun q => A q * mass ps A n (fun w => f (q :: w))) := by
  unfold mass
  rw [S_words]
  simp only [prod_cons, Int.mul_assoc, mul_S]

theorem mass_nn (ps : List P) {A : P → Int} (ha : ∀ x, 0 ≤ A x)
    (n : Nat) {f : List P → Int} (hf : ∀ w, 0 ≤ f w) :
    0 ≤ mass ps A n f :=
  S_nn _ fun w _ => Int.mul_nonneg (prod_nn w ha) (hf w)

theorem mass_le (ps : List P) {A : P → Int} (ha : ∀ x, 0 ≤ A x)
    (n : Nat) {f g : List P → Int} (h : ∀ w, f w ≤ g w) :
    mass ps A n f ≤ mass ps A n g :=
  S_le _ fun w _ => Int.mul_le_mul_of_nonneg_left (h w) (prod_nn w ha)

section Pairing
variable [DecidableEq P]

/-- Keep words containing p, evaluate the test after deleting its first occurrence. -/
def removeAtFirst (p : P) (f : List P → Int) (w : List P) : Int :=
  if p ∈ w then f (w.erase p) else 0

theorem removal_step {ps : List P} (nd : ps.Nodup) {p : P} (hp : p ∈ ps)
    {A : P → Int} (ha : ∀ x, 0 ≤ A x) (n : Nat)
    {f : List P → Int} (hf : ∀ w, 0 ≤ f w) :
    mass ps A (n+1) (removeAtFirst p f) ≤ A p * mass ps A n f +
      S ps (fun q => A q * mass ps A n (removeAtFirst p (fun w => f (q :: w)))) := by
  have e := S_delta ps nd p (A p * mass ps A n f)
  rw [ite_eq_left hp] at e
  rw [mass_step, ← e, ← S_add]
  apply S_le
  intro q _
  by_cases h : q = p
  · subst q
    rw [ite_eq_left rfl]
    have eq : (fun w => removeAtFirst p f (p :: w)) = f := by
      funext w
      simp [removeAtFirst]
    rw [eq]
    apply Int.le_add_of_nonneg_right
    apply Int.mul_nonneg (ha p)
    apply mass_nn ps ha
    intro w
    unfold removeAtFirst
    split
    · exact hf _
    · exact Int.le_refl _
  · rw [ite_eq_right h, Int.zero_add]
    apply Int.mul_le_mul_of_nonneg_left _ (ha q)
    apply mass_le ps ha
    intro w
    simp [removeAtFirst, Ne.symm h, List.erase_cons_tail (by simpa using h : ¬(q == p) = true)]

/-- There are at most n+1 positions in which to reinsert p. -/
theorem removal_bound {ps : List P} (nd : ps.Nodup) {p : P} (hp : p ∈ ps)
    {A : P → Int} (ha : ∀ x, 0 ≤ A x) (n : Nat)
    {f : List P → Int} (hf : ∀ w, 0 ≤ f w) :
    mass ps A (n+1) (removeAtFirst p f) ≤ ((n+1 : Nat) : Int) * A p * mass ps A n f := by
  induction n generalizing f with
  | zero =>
    apply Int.le_trans (removal_step nd hp ha 0 hf)
    simp [mass_zero, removeAtFirst]
  | succ n ih =>
    apply Int.le_trans (removal_step nd hp ha (n+1) hf)
    let c := ((n+1 : Nat) : Int) * A p
    have aux :
        S ps (fun q => A q * mass ps A (n+1) (removeAtFirst p (fun w => f (q :: w)))) ≤
        c * mass ps A (n+1) f := by
      rw [mass_step ps A _ f, ← mul_S]
      apply S_le
      intro q _
      rw [Int.mul_left_comm c]
      exact Int.mul_le_mul_of_nonneg_left (ih (fun w => hf (q :: w))) (ha q)
    apply Int.le_trans (Int.add_le_add_left aux _)
    unfold c
    rw [Int.natCast_add (n+1) 1, Int.natCast_one, Int.add_mul, Int.one_mul, Int.add_mul,
      Int.add_comm]
    exact Int.le_refl _

def evenWord (w : List P) : Int := if oddPart w = [] then 1 else 0

theorem even_nn (w : List P) : 0 ≤ evenWord w := by
  unfold evenWord
  split <;> decide

theorem charge (p : P) (w : List P) :
    evenWord (p :: w) ≤ removeAtFirst p evenWord w := by
  by_cases h : oddPart (p :: w) = []
  · obtain ⟨hm, he⟩ := partner h
    simp [evenWord, removeAtFirst, h, hm, he]
  · rw [evenWord, ite_eq_right h, removeAtFirst]
    split
    · exact even_nn _
    · exact Int.le_refl _

def squares (ps : List P) (A : P → Int) := S ps fun p => A p * A p

omit [DecidableEq P] in
theorem squares_nn (ps : List P) {A : P → Int} (ha : ∀ p, 0 ≤ A p) :
    0 ≤ squares ps A := S_nn _ fun p _ => Int.mul_nonneg (ha p) (ha p)

/-- The recurrence counts all choices for the partner of the first position. -/
theorem pair_step {ps : List P} (nd : ps.Nodup) {A : P → Int} (ha : ∀ p, 0 ≤ A p)
    (n : Nat) :
    mass ps A (n+1+1) evenWord ≤
      (((n+1 : Nat) : Int) * squares ps A) * mass ps A n evenWord := by
  rw [mass_step, squares, ← mul_S, ← S_mul]
  apply S_le
  intro p hp
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_left
    (Int.le_trans (mass_le ps ha (n+1) (charge p)) (removal_bound nd hp ha n even_nn)) (ha p))
  apply Int.le_of_eq
  ac_rfl

theorem diagonal {ps : List P} (nd : ps.Nodup) {A : P → Int} (ha : ∀ p, 0 ≤ A p)
    (s : Nat) :
    mass ps A (2*s) evenWord ≤ ((↑(2*s : Nat) : Int) * squares ps A)^s := by
  induction s with
  | zero => simp [mass_zero, evenWord, oddPart]
  | succ s ih =>
    rw [Nat.mul_succ, Int.pow_succ, Int.mul_comm (_ ^ s)]
    apply Int.le_trans (pair_step nd ha (2*s))
    have mono : ∀ i j : Nat, i ≤ j → (i : Int) * squares ps A ≤ (j : Int) * squares ps A :=
      fun _ _ h => Int.mul_le_mul_of_nonneg_right (by omega) (squares_nn ps ha)
    have nn (i : Nat) := Int.mul_nonneg (Int.natCast_nonneg i) (squares_nn ps ha)
    exact Int.mul_le_mul (mono _ _ (by omega))
      (Int.le_trans ih (pow_mono (nn _) (mono _ _ (by omega)) s))
      (mass_nn ps ha _ even_nn) (nn _)

end Pairing


/-! ## A single pool with bias E / D suffices for a nonzero column -/

/-- The signs for one generator can have arbitrary internal dependencies. -/
def Signed (σ : Q → P → Int) := ∀ q p, Sign (σ q p)

/-- The nonempty, squarefree character tests at one pool. -/
def Bias (ps : List P) (σ : Q → P → Int) (s : Nat) (D E : Int) (L : List Q) : Prop :=
  ∀ u : List P, u.Nodup → u ⊆ ps → u ≠ [] → u.length ≤ 2*s →
    D * absI (S L (fun q => prod u (σ q))) ≤ E * card L

/-- Multiply precisely the signs selected by the bits of the column b. -/
def chi (σ : Q → P → Int) : List Bool → List Q → P → Int
  | bit :: b, q :: t, p => (if bit then σ q p else 1) * chi σ b t p
  | _, _, _ => 1

theorem chi_sign {σ : Q → P → Int} (hs : Signed σ) (b : List Bool) (t : List Q)
    (p : P) : Sign (chi σ b t p) := by
  induction b generalizing t with
  | nil => exact Or.inl rfl
  | cons bit b ih =>
    cases t with
    | nil => exact Or.inl rfl
    | cons q t =>
      rw [chi]
      apply Sign.mul _ (ih t)
      split
      · exact hs _ _
      · exact Or.inl rfl

def correlation (Ls : List (List Q)) (σ : Q → P → Int) (b : List Bool) (u : List P) :=
  S (draws Ls) fun t => prod u (chi σ b t)

/-- Factorization is across generator slots. It holds even for equal pools. -/
theorem factor (L : List Q) (Ls : List (List Q)) (σ : Q → P → Int)
    (bit : Bool) (b : List Bool) (u : List P) :
    correlation (L :: Ls) σ (bit :: b) u =
      S L (fun q => prod u (fun p => if bit then σ q p else 1)) * correlation Ls σ b u := by
  unfold correlation
  rw [S_draws]
  simp only [chi, prod_mul, mul_S, S_mul]

theorem corr_trivial {σ : Q → P → Int} (hs : Signed σ)
    (Ls : List (List Q)) (b : List Bool) (u : List P) :
    absI (correlation Ls σ b u) ≤ card (draws Ls) :=
  trivial_sum _ fun t => sign_prod _ (chi_sign hs b t)

theorem corr_nonempty {ps u : List P} {Ls : List (List Q)} {σ : Q → P → Int}
    {s : Nat} {D E : Int} (hs : Signed σ) (he : 0 ≤ E)
    (hb : ∀ L ∈ Ls, Bias ps σ s D E L)
    {b : List Bool} (hl : b.length = Ls.length) (hn : true ∈ b)
    (hu : u.Nodup) (sub : u ⊆ ps) (hne : u ≠ []) (len : u.length ≤ 2*s) :
    D * absI (correlation Ls σ b u) ≤ E * card (draws Ls) := by
  induction Ls generalizing b with
  | nil => simp at hl; simp [hl] at hn
  | cons L Ls ih =>
    cases b with
    | nil => simp at hn
    | cons bit b =>
      rw [factor, abs_mul, card_draws_cons]
      cases bit with
      | true =>
        simp only [ite_true]
        rw [← Int.mul_assoc, ← Int.mul_assoc E]
        exact Int.mul_le_mul (hb L (by simp) u hu sub hne len)
          (corr_trivial hs Ls b u) (abs_nn _) (Int.mul_nonneg he (card_nn L))
      | false =>
        simp only [Bool.false_eq_true, ite_false, prod_one, S_one]
        have eq : absI (card L) = card L := by unfold absI card; omega
        rw [eq, Int.mul_left_comm, Int.mul_left_comm E]
        apply Int.mul_le_mul_of_nonneg_left _ (card_nn L)
        exact ih (fun l h => hb l (by simp [h])) (by simpa using hl) (by simpa using hn)

/-- Either all letters pair off, or the one-pool estimate applies. -/
theorem corr_word [DecidableEq P] {ps : List P} {Ls : List (List Q)} {σ : Q → P → Int}
    {s : Nat} {D E : Int} (hs : Signed σ) (hd : 0 ≤ D) (he : 0 ≤ E)
    (hb : ∀ L ∈ Ls, Bias ps σ s D E L)
    {b : List Bool} (hl : b.length = Ls.length) (hn : true ∈ b)
    {w : List P} (hw : w ∈ words ps (2*s)) :
    D * absI (correlation Ls σ b w) ≤ card (draws Ls) * (D * evenWord w + E) := by
  by_cases hz : oddPart w = []
  · rw [evenWord, ite_eq_left hz, Int.mul_one, Int.mul_comm (card _)]
    exact Int.mul_le_mul (by omega) (corr_trivial hs Ls b w) (abs_nn _) (by omega)
  · have eq : correlation Ls σ b w = correlation Ls σ b (oddPart w) := by
      apply S_eq
      exact fun t _ => cancel w _ (chi_sign hs b t)
    rw [evenWord, ite_eq_right hz, Int.mul_zero, Int.zero_add, eq, Int.mul_comm (card _)]
    obtain ⟨nd, sub, len⟩ := oddPart_spec w
    obtain ⟨hwlen, hwsub⟩ := word_mem hw
    exact corr_nonempty hs he hb hl hn nd (fun _ h => hwsub (sub h)) hz (by omega)


/-! ## The signed even moment and Markov's inequality -/

def test (ps : List P) (σ : Q → P → Int) (a : P → Int) (b : List Bool) (t : List Q) :=
  S ps fun p => a p * chi σ b t p

def l1 (ps : List P) (a : P → Int) := S ps fun p => absI (a p)
def l2sq (ps : List P) (a : P → Int) := squares ps (fun p => absI (a p))

theorem l1_nn (ps : List P) (a : P → Int) : 0 ≤ l1 ps a := S_nn _ fun _ _ => abs_nn _
theorem l2sq_nn (ps : List P) (a : P → Int) : 0 ≤ l2sq ps a :=
  squares_nn _ fun _ => abs_nn _

/-- Numerator in (24), scaled by D. V bounds the sum of squares, W the absolute sum. -/
def cost (s : Nat) (D E V W : Int) :=
  D * ((↑(2*s : Nat) : Int) * V)^s + E * W^(2*s)

theorem cost_le {ps : List P} {a : P → Int} {D E V W : Int} (s : Nat)
    (hd : 0 ≤ D) (he : 0 ≤ E) (hv : l2sq ps a ≤ V) (hw : l1 ps a ≤ W) :
    cost s D E (l2sq ps a) (l1 ps a) ≤ cost s D E V W := by
  apply Int.add_le_add
  · apply Int.mul_le_mul_of_nonneg_left _ hd
    exact pow_mono (Int.mul_nonneg (Int.natCast_nonneg _) (l2sq_nn _ _))
      (Int.mul_le_mul_of_nonneg_left hv (Int.natCast_nonneg _)) s
  · exact Int.mul_le_mul_of_nonneg_left (pow_mono (l1_nn _ _) hw _) he

theorem expand_tests (ps : List P) (Ls : List (List Q)) (σ : Q → P → Int)
    (a : P → Int) (b : List Bool) (s : Nat) :
    S (draws Ls) (fun t => absI (test ps σ a b t) ^ (2*s)) =
      S (words ps (2*s)) (fun w => prod w a * correlation Ls σ b w) := by
  simp only [abs_even, test, ← expand, prod_mul]
  rw [S_swap]
  simp only [correlation, mul_S]

/-- Integer form of the first inequality of (24), before bounding either norm. -/
theorem moment [DecidableEq P] {ps : List P} {Ls : List (List Q)} {σ : Q → P → Int}
    {s : Nat} {D E : Int} (nd : ps.Nodup) (hs : Signed σ) (hd : 0 ≤ D) (he : 0 ≤ E)
    (hb : ∀ L ∈ Ls, Bias ps σ s D E L)
    {b : List Bool} (hl : b.length = Ls.length) (hn : true ∈ b) (a : P → Int) :
    D * S (draws Ls) (fun t => absI (test ps σ a b t) ^ (2*s)) ≤
      card (draws Ls) * cost s D E (l2sq ps a) (l1 ps a) := by
  let A := fun p => absI (a p)
  let R := card (draws Ls)
  have ha : ∀ p, 0 ≤ A p := fun p => abs_nn _
  have hr : 0 ≤ R := card_nn _
  rw [expand_tests, ← mul_S]
  calc
    _ ≤ S (words ps (2*s)) (fun w => R * (D * (prod w A * evenWord w) + E * prod w A)) := by
      apply S_le
      intro w hw
      apply Int.le_trans (Int.mul_le_mul_of_nonneg_left (le_abs _) hd)
      rw [abs_mul, abs_prod, Int.mul_left_comm]
      apply Int.le_trans (Int.mul_le_mul_of_nonneg_left (corr_word hs hd he hb hl hn hw)
        (prod_nn w ha))
      apply Int.le_of_eq
      change prod w A * (R * (D * evenWord w + E)) = _
      rw [Int.mul_add, Int.mul_add, Int.mul_add]
      ac_rfl
    _ = R * (D * mass ps A (2*s) evenWord + E * (S ps A)^(2*s)) := by
      rw [mul_S, S_add, mul_S, mul_S, expand]
      rfl
    _ ≤ _ := Int.mul_le_mul_of_nonneg_left
      (Int.add_le_add (Int.mul_le_mul_of_nonneg_left (diagonal nd ha s) hd) (Int.le_refl _)) hr

def fails (H x : Int) : Int := if H ≤ absI x then 1 else 0

theorem fails_nn (H x : Int) : 0 ≤ fails H x := by unfold fails; split <;> decide

theorem markov (xs : List α) (f : α → Int) (s : Nat) {H : Int} (hh : 0 ≤ H) :
    H ^ (2*s) * S xs (fun x => fails H (f x)) ≤ S xs (fun x => absI (f x) ^ (2*s)) := by
  rw [← mul_S]
  apply S_le
  intro x _
  rw [fails]
  split
  · next h => rw [Int.mul_one]; exact pow_mono hh h _
  · rw [Int.mul_zero]; exact Int.pow_nonneg (abs_nn _)

theorem one_failure [DecidableEq P] {ps : List P} {Ls : List (List Q)} {σ : Q → P → Int}
    {s : Nat} {D E V W H : Int} (nd : ps.Nodup) (hs : Signed σ) (hd : 0 ≤ D) (he : 0 ≤ E)
    (hb : ∀ L ∈ Ls, Bias ps σ s D E L)
    {b : List Bool} (hl : b.length = Ls.length) (hn : true ∈ b) {a : P → Int}
    (hv : l2sq ps a ≤ V) (hw : l1 ps a ≤ W) (hh : 0 ≤ H) :
    D * H ^ (2*s) * S (draws Ls) (fun t => fails H (test ps σ a b t)) ≤
      card (draws Ls) * cost s D E V W := by
  rw [Int.mul_assoc]
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (markov _ _ s hh) hd)
    (Int.le_trans (moment nd hs hd he hb hl hn a)
      (Int.mul_le_mul_of_nonneg_left (cost_le s hd he hv hw) (card_nn _)))


/-! ## Counting nonnegative scores on a list -/

theorem S_member {xs : List α} {f : α → Int} (hf : ∀ x ∈ xs, 0 ≤ f x)
    {x : α} (hx : x ∈ xs) : f x ≤ S xs f := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    have h := hf y (by simp)
    have ht : ∀ z ∈ ys, 0 ≤ f z := fun z hz => hf z (List.mem_cons_of_mem y hz)
    rw [S_cons]
    rcases List.mem_cons.mp hx with rfl | hm
    · exact Int.le_add_of_nonneg_right (S_nn ys ht)
    · have := ih ht hm
      omega

theorem S_eq_zero_iff {xs : List α} {f : α → Int} (hf : ∀ x ∈ xs, 0 ≤ f x) :
    S xs f = 0 ↔ ∀ x ∈ xs, f x = 0 := by
  constructor
  · intro h x hx
    exact Int.le_antisymm (Int.le_trans (S_member hf hx) (Int.le_of_eq h)) (hf x hx)
  · intro h
    exact (S_eq xs (g := fun _ => 0) h).trans (S_zero xs)

/-- A double sum with a common bound on each column of the inner table. -/
theorem S_union (xs : List α) (ys : List β) (f : α → β → Int) {d c : Int}
    (h : ∀ y ∈ ys, d * S xs (fun x => f x y) ≤ c) :
    d * S xs (fun x => S ys (f x)) ≤ card ys * c := by
  rw [S_swap, ← mul_S, ← S_const ys c]
  exact S_le ys h

/-! ## Coincidence of two specified slots -/

section Collision
variable [DecidableEq Q]

/-- The indicator that slot j has value q. -/
def hit (j : Nat) (q : Q) (t : List Q) : Int := if t[j]? = some q then 1 else 0

/-- The exact marginal, without dividing by a pool size. -/
theorem hit_count {Ls : List (List Q)} {K : List Q} {j : Nat}
    (hk : Ls[j]? = some K) (nk : K.Nodup) (q : Q) :
    card K * S (draws Ls) (hit j q) =
      (if q ∈ K then 1 else 0) * card (draws Ls) := by
  induction Ls generalizing j with
  | nil => simp at hk
  | cons L Ls ih =>
    rw [S_draws, card_draws_cons]
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst L
      simp only [hit, List.getElem?_cons_zero, Option.some.injEq, S_const, mul_S,
        S_delta K nk q]
      ac_rfl
    | succ j =>
      rw [List.getElem?_cons_succ] at hk
      have tail (x : Q) (t : List Q) : hit (j+1) q (x :: t) = hit j q t := by
        simp only [hit, List.getElem?_cons_succ]
      simp only [tail]
      rw [S_const L, Int.mul_left_comm, ih hk, Int.mul_left_comm]

/-- Count common elements by testing membership in the other pool. -/
def overlap (L K : List Q) : Int := S L fun q => if q ∈ K then 1 else 0

theorem overlap_le (L K : List Q) : overlap L K ≤ card L := by
  rw [← S_one]
  apply S_le
  intro q _
  split <;> decide

theorem overlap_comm {L K : List Q} (nl : L.Nodup) (nk : K.Nodup) :
    overlap L K = overlap K L := by
  unfold overlap
  simp only [← S_delta K nk _ 1]
  rw [S_swap]
  apply S_eq
  intro q _
  simp only [eq_comm (a := q), S_delta L nl]

/-- Used on indices i < j < t.length. -/
def same (i j : Nat) (t : List Q) : Int := if t[i]? = t[j]? then 1 else 0

theorem same_nn (i j : Nat) (t : List Q) : 0 ≤ same i j t := by
  unfold same
  split <;> decide

/-- On the Cartesian product the exact numerator for equality is the
intersection size, including when the two slots use the very same list. -/
theorem same_count {Ls : List (List Q)} {L K : List Q} {i j : Nat}
    (hi : Ls[i]? = some L) (hj : Ls[j]? = some K) (hij : i < j)
    (nk : K.Nodup) :
    card L * card K * S (draws Ls) (same i j) = overlap L K * card (draws Ls) := by
  induction Ls generalizing i j with
  | nil => simp at hi
  | cons A Ls ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [List.getElem?_cons_succ] at hj
      rw [S_draws, card_draws_cons]
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst A
        have head (q : Q) (t : List Q) : same 0 (j+1) (q :: t) = hit j q t := by
          simp only [same, hit, List.getElem?_cons_zero, List.getElem?_cons_succ,
            eq_comm (a := some q)]
        simp only [head]
        rw [Int.mul_assoc, ← mul_S L (card K)]
        simp only [hit_count hj nk, S_mul, overlap]
        ac_rfl
      | succ i =>
        rw [List.getElem?_cons_succ] at hi
        have tail (q : Q) (t : List Q) : same (i+1) (j+1) (q :: t) = same i j t := by
          simp only [same, List.getElem?_cons_succ]
        simp only [tail, S_const]
        rw [Int.mul_left_comm, ih hi hj (by omega), Int.mul_left_comm]

/-- Each of the two sizes separately works as a multiplier. -/
theorem same_bound {Ls : List (List Q)} {L K : List Q} {i j : Nat}
    (hi : Ls[i]? = some L) (hj : Ls[j]? = some K) (hij : i < j)
    (nl : L.Nodup) (nk : K.Nodup) (hl : 0 < card L) (hk : 0 < card K) :
    card L * S (draws Ls) (same i j) ≤ card (draws Ls) ∧
    card K * S (draws Ls) (same i j) ≤ card (draws Ls) := by
  have eq := same_count hi hj hij nk
  constructor
  · apply Int.le_of_mul_le_mul_left _ hk
    rw [Int.mul_left_comm, ← Int.mul_assoc, eq, overlap_comm nl nk]
    exact Int.mul_le_mul_of_nonneg_right (overlap_le K L) (card_nn _)
  · apply Int.le_of_mul_le_mul_left _ hl
    rw [← Int.mul_assoc, eq]
    exact Int.mul_le_mul_of_nonneg_right (overlap_le L K) (card_nn _)

end Collision

/-! ## Union over unordered pairs of slots -/

/-- Count i < j < n by the larger index. -/
def pairs (n : Nat) : Int := S (List.range n) fun j => (j : Int)

theorem twice_pairs (n : Nat) : 2 * pairs n = (n : Int) * ((n : Int) - 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have e : pairs (n+1) = pairs n + (n : Int) := by
      simp [pairs, S, List.range_succ]
    rw [e, Int.natCast_add, Int.natCast_one, Int.add_sub_cancel, Int.add_mul, Int.one_mul]
    rw [Int.mul_sub, Int.mul_one] at ih
    omega

def collision [DecidableEq Q] (t : List Q) : Int := if t.Nodup then 0 else 1

theorem collision_le [DecidableEq Q] (t : List Q) :
    collision t ≤ S (List.range t.length) (fun j =>
      S (List.range j) fun i => same i j t) := by
  have hn (j : Nat) : 0 ≤ S (List.range j) (fun i => same i j t) :=
    S_nn _ fun _ _ => same_nn _ _ _
  rw [collision]
  split
  · exact S_nn _ fun j _ => hn j
  · next h =>
    apply Int.le_of_not_gt
    intro hlt
    apply h
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij he
    have h1 := S_member (xs := List.range t.length) (fun j _ => hn j) (List.mem_range.mpr hj)
    have h2 := S_member (xs := List.range j) (fun i _ => same_nn i j t) (List.mem_range.mpr hij)
    have h3 : same i j t = 1 := by
      simp only [same, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, he, ite_true]
    omega

/-- The aggregate collision count on the unconditioned product. -/
theorem collision_bound [DecidableEq Q] {Ls : List (List Q)} {M : Int}
    (hm : 0 < M) (nd : ∀ L ∈ Ls, L.Nodup) (size : ∀ L ∈ Ls, M ≤ card L) :
    M * S (draws Ls) collision ≤ pairs Ls.length * card (draws Ls) := by
  have per (i j : Nat) (hij : i < j) (hj : j < Ls.length) :
      M * S (draws Ls) (same i j) ≤ card (draws Ls) := by
    have hi := Nat.lt_trans hij hj
    have mi := List.getElem_mem (l := Ls) hi
    have mj := List.getElem_mem (l := Ls) hj
    have bd := same_bound (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)
      hij (nd _ mi) (nd _ mj) (Int.lt_of_lt_of_le hm (size _ mi))
      (Int.lt_of_lt_of_le hm (size _ mj))
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right (size _ mi)
      (S_nn _ fun t _ => same_nn i j t)) bd.1
  calc
    _ ≤ M * S (draws Ls) (fun t => S (List.range Ls.length) (fun j =>
          S (List.range j) (fun i => same i j t))) := by
        apply Int.mul_le_mul_of_nonneg_left _ (Int.le_of_lt hm)
        apply S_le
        intro t ht
        rw [← length_draw ht]
        exact collision_le t
    _ = S (List.range Ls.length) (fun j =>
          M * S (draws Ls) (fun t => S (List.range j) (fun i => same i j t))) := by
        rw [S_swap, mul_S]
    _ ≤ S (List.range Ls.length) (fun j => (j : Int) * card (draws Ls)) := by
        apply S_le
        intro j hj
        have bd := S_union (draws Ls) (List.range j) (fun t i => same i j t)
          (fun i hi => per i j (List.mem_range.mp hi) (List.mem_range.mp hj))
        simpa only [card, List.length_range] using bd
    _ = _ := S_mul _ _ _

/-! ## All nonzero columns and all coefficient rows -/

def bits (n : Nat) := words [false, true] n
def columns (n : Nat) := (bits n).filter fun b => decide (true ∈ b)

theorem mem_bits {n : Nat} {b : List Bool} : b ∈ bits n ↔ b.length = n := by
  constructor
  · exact fun h => (word_mem h).1
  · intro h
    subst n
    induction b with
    | nil => simp [bits, words, draws]
    | cons e b ih =>
      unfold bits words
      rw [List.length_cons, List.replicate_succ, mem_draws]
      exact ⟨by cases e <;> simp, ih⟩

theorem bits_nodup (n : Nat) : (bits n).Nodup := by
  apply draws_nodup
  intro L h
  rw [(List.mem_replicate.mp h).2]
  decide

theorem columns_nodup (n : Nat) : (columns n).Nodup :=
  List.Pairwise.filter _ (bits_nodup n)

theorem mem_columns {n : Nat} {b : List Bool} :
    b ∈ columns n ↔ b.length = n ∧ true ∈ b := by
  simp only [columns, List.mem_filter, mem_bits, decide_eq_true_eq]

theorem card_bits (n : Nat) : card (bits n) = (2 : Int)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold bits words
    rw [List.replicate_succ, card_draws_cons, Int.pow_succ, Int.mul_comm (_ ^ n), ← ih]
    rfl

theorem removed (xs : List α) (keep : α → Bool) :
    card xs - card (xs.filter keep) = S xs (fun x => if keep x then 0 else 1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons, S_cons]
    unfold card at *
    split <;> simp only [List.length_cons] <;> omega

theorem card_columns (n : Nat) : card (columns n) = (2 : Int)^n - 1 := by
  have h : List.replicate n false ∈ bits n := mem_bits.mpr List.length_replicate
  have e : card (bits n) - card (columns n) = 1 := by
    have delta := S_delta _ (bits_nodup n) (List.replicate n false) 1
    rw [ite_eq_left h] at delta
    rw [columns, removed]
    refine Eq.trans ?_ delta
    apply S_eq
    intro b hb
    simp only [decide_eq_true_eq]
    by_cases ht : true ∈ b
    · have ne : b ≠ List.replicate n false := by
        intro he
        simp [he] at ht
      simp [ht, ne]
    · have aux (u : List Bool) (hn : true ∉ u) : u = List.replicate u.length false := by
        induction u with
        | nil => rfl
        | cons x u ih =>
          simp only [List.mem_cons, not_or] at hn
          rw [List.length_cons, List.replicate_succ]
          cases x with
          | false => exact congrArg (false :: ·) (ih hn.2)
          | true => exact False.elim (hn.1 rfl)
      have he := aux b ht
      rw [mem_bits.mp hb] at he
      rw [ite_eq_right ht, ite_eq_left he]
  rw [card_bits] at e
  omega

/-- Count failed tests with multiplicities. Rows may even be repeated. -/
def misses (ps : List P) (js : List J) (a : J → P → Int) (σ : Q → P → Int)
    (r : Nat) (H : Int) (t : List Q) : Int :=
  S js fun j => S (columns r) fun b => fails H (test ps σ (a j) b t)

theorem misses_nn (ps : List P) (js : List J) (a : J → P → Int) (σ : Q → P → Int)
    (r : Nat) (H : Int) (t : List Q) : 0 ≤ misses ps js a σ r H t :=
  S_nn _ fun _ _ => S_nn _ fun _ _ => fails_nn _ _

/-- Strict success corresponds to the inclusive failure threshold in one_failure. -/
def Passes (ps : List P) (js : List J) (a : J → P → Int) (σ : Q → P → Int)
    (r : Nat) (H : Int) (t : List Q) : Prop :=
  ∀ j ∈ js, ∀ b : List Bool, b.length = r → true ∈ b → absI (test ps σ (a j) b t) < H

theorem misses_zero_iff (ps : List P) (js : List J) (a : J → P → Int) (σ : Q → P → Int)
    (r : Nat) (H : Int) (t : List Q) :
    misses ps js a σ r H t = 0 ↔ Passes ps js a σ r H t := by
  have z (x : Int) : fails H x = 0 ↔ absI x < H := by
    unfold fails
    by_cases hx : H ≤ absI x
    · rw [ite_eq_left hx]
      exact iff_of_false (by decide) (Int.not_lt_of_ge hx)
    · rw [ite_eq_right hx]
      exact iff_of_true rfl (Int.lt_of_not_ge hx)
  have row (j : J) :
      S (columns r) (fun b => fails H (test ps σ (a j) b t)) = 0 ↔
      ∀ b ∈ columns r, fails H (test ps σ (a j) b t) = 0 :=
    S_eq_zero_iff fun _ _ => fails_nn _ _
  unfold misses
  rw [S_eq_zero_iff (fun _ _ => S_nn _ (fun _ _ => fails_nn _ _))]
  constructor
  · intro h j hj b hl hn
    exact (z _).mp ((row j).mp (h j hj) b (mem_columns.mpr ⟨hl, hn⟩))
  · intro h j hj
    apply (row j).mpr
    intro b hb
    obtain ⟨hl, hn⟩ := mem_columns.mp hb
    exact (z _).mpr (h j hj b hl hn)

/-- Summed failure count on the full product, with precisely k (2^r - 1) tests. -/
theorem moment_union [DecidableEq P] {ps : List P} {Ls : List (List Q)}
    {js : List J} {a : J → P → Int} {σ : Q → P → Int} {s : Nat} {D E V W H : Int}
    (nd : ps.Nodup) (hs : Signed σ) (hd : 0 ≤ D) (he : 0 ≤ E)
    (hb : ∀ L ∈ Ls, Bias ps σ s D E L)
    (hv : ∀ j ∈ js, l2sq ps (a j) ≤ V) (hw : ∀ j ∈ js, l1 ps (a j) ≤ W) (hh : 0 ≤ H) :
    D * H ^ (2*s) * S (draws Ls) (misses ps js a σ Ls.length H) ≤
      card (draws Ls) * (card js * ((2 : Int)^Ls.length - 1) * cost s D E V W) := by
  have row (j : J) (hj : j ∈ js) :
      D * H ^ (2*s) * S (draws Ls) (fun t =>
        S (columns Ls.length) fun b => fails H (test ps σ (a j) b t)) ≤
      card (columns Ls.length) * (card (draws Ls) * cost s D E V W) := by
    apply S_union
    intro b h
    obtain ⟨hl, hn⟩ := mem_columns.mp h
    exact one_failure nd hs hd he hb hl hn (hv j hj) (hw j hj) hh
  apply Int.le_trans (S_union (draws Ls) js _ row)
  rw [card_columns]
  apply Int.le_of_eq
  ac_rfl

/-! ## Filter the original draws once -/

def survivors [DecidableEq Q] (Ls : List (List Q)) (ps : List P) (js : List J)
    (a : J → P → Int) (σ : Q → P → Int) (H : Int) : List (List Q) :=
  (draws Ls).filter fun t => decide (t.Nodup ∧ misses ps js a σ Ls.length H t = 0)

theorem mem_survivors [DecidableEq Q] {Ls : List (List Q)} {ps : List P} {js : List J}
    {a : J → P → Int} {σ : Q → P → Int} {H : Int} {t : List Q} :
    t ∈ survivors Ls ps js a σ H ↔
    t ∈ draws Ls ∧ t.Nodup ∧ Passes ps js a σ Ls.length H t := by
  simp only [survivors, List.mem_filter, decide_eq_true_eq, misses_zero_iff]

theorem survivors_nodup [DecidableEq Q] {Ls : List (List Q)} (nd : ∀ L ∈ Ls, L.Nodup)
    (ps : List P) (js : List J) (a : J → P → Int) (σ : Q → P → Int) (H : Int) :
    (survivors Ls ps js a σ H).Nodup := by
  exact List.Pairwise.filter _ (draws_nodup nd)

/-- Every deleted tuple is charged at least once, even if several failures occur. -/
theorem removed_le [DecidableEq Q] (Ls : List (List Q)) (ps : List P) (js : List J)
    (a : J → P → Int) (σ : Q → P → Int) (H : Int) :
    card (draws Ls) - card (survivors Ls ps js a σ H) ≤
    S (draws Ls) collision + S (draws Ls) (misses ps js a σ Ls.length H) := by
  rw [survivors, removed, ← S_add]
  apply S_le
  intro t _
  have := misses_nn ps js a σ Ls.length H t
  simp only [decide_eq_true_eq, collision]
  by_cases ht : t.Nodup
  · by_cases hz : misses ps js a σ Ls.length H t = 0
    · simp [ht, hz]
    · simp [ht, hz]
      omega
  · simp [ht]
    exact Int.le_add_of_nonneg_right this

/-! ## Quantitative lower bounds -/

/-- m is a common lower bound on the pool sizes. -/
structure Limits where
  s : Nat
  D : Int
  E : Int
  V : Int
  W : Int
  H : Int
  m : Int

def Limits.scale (u : Limits) : Int := u.D * u.H ^ (2*u.s)
def Limits.den (u : Limits) : Int := u.m * u.scale
def Limits.loss (u : Limits) (r : Nat) (k : Int) : Int :=
  pairs r * u.scale + u.m * (k * ((2 : Int)^r - 1) * cost u.s u.D u.E u.V u.W)

/-- These hypotheses concern single pools or single rows, before any draws. -/
structure Bounds (u : Limits) (Ls : List (List Q)) (ps : List P) (js : List J)
    (a : J → P → Int) (σ : Q → P → Int) : Prop where
  hd : 0 < u.D
  he : 0 ≤ u.E
  hh : 0 < u.H
  hm : 0 < u.m
  nd : ps.Nodup
  hs : Signed σ
  distinct : ∀ L ∈ Ls, L.Nodup
  size : ∀ L ∈ Ls, u.m ≤ card L
  bias : ∀ L ∈ Ls, Bias ps σ u.s u.D u.E L
  sq : ∀ j ∈ js, l2sq ps (a j) ≤ u.V
  norm : ∀ j ∈ js, l1 ps (a j) ≤ u.W

theorem combine_counts {R G C F m d p f : Int} (hm : 0 ≤ m) (hd : 0 ≤ d)
    (removed_bd : R - G ≤ C + F) (hc : m * C ≤ p * R) (hf : d * F ≤ R * f) :
    R * (m * d - (p * d + m * f)) ≤ m * d * G := by
  have h : m * d * (R-G) ≤ R * (p * d + m * f) := by
    calc
      _ ≤ m * d * (C+F) := Int.mul_le_mul_of_nonneg_left removed_bd (Int.mul_nonneg hm hd)
      _ = d * (m * C) + m * (d * F) := by rw [Int.mul_add]; ac_rfl
      _ ≤ d * (p * R) + m * (R * f) :=
        Int.add_le_add (Int.mul_le_mul_of_nonneg_left hc hd) (Int.mul_le_mul_of_nonneg_left hf hm)
      _ = _ := by rw [Int.mul_add R]; ac_rfl
  rw [Int.mul_sub, Int.mul_comm (m * d) R] at h
  rw [Int.mul_sub]
  omega

section Counts
variable {u : Limits} {Ls : List (List Q)} {ps : List P} {js : List J}
    {a : J → P → Int} {σ : Q → P → Int}

theorem Bounds.scale_pos (h : Bounds u Ls ps js a σ) : 0 < u.scale :=
  Int.mul_pos h.hd (Int.pow_pos h.hh)

theorem Bounds.den_pos (h : Bounds u Ls ps js a σ) : 0 < u.den :=
  Int.mul_pos h.hm h.scale_pos

variable [DecidableEq P] [DecidableEq Q]

/-- Compute a count by rounding the two upper bounds down separately.
For a zero minimum or nonpositive threshold return the trivial bound. -/
def Limits.lowerCount (u : Limits) (r : Nat) (k R : Int) : Int :=
  if 0 < u.m ∧ 0 < u.H then
    max 0 (R - (pairs r * R) / u.m -
      (R * (k * ((2 : Int)^r - 1) * cost u.s u.D u.E u.V u.W)) / u.scale)
  else 0

theorem rounded_count (h : Bounds u Ls ps js a σ) :
    u.lowerCount Ls.length (card js) (card (draws Ls)) ≤
      card (survivors Ls ps js a σ u.H) := by
  have hc := collision_bound h.hm h.distinct h.size
  have hf := moment_union h.nd h.hs (Int.le_of_lt h.hd) h.he h.bias h.sq h.norm
    (Int.le_of_lt h.hh)
  rw [Int.mul_comm u.m] at hc
  rw [Int.mul_comm (u.D * _)] at hf
  have c := Int.le_ediv_of_mul_le h.hm hc
  have f := Int.le_ediv_of_mul_le h.scale_pos hf
  have hr := Int.le_trans (removed_le Ls ps js a σ u.H) (Int.add_le_add c f)
  rw [Limits.lowerCount, ite_eq_left (And.intro h.hm h.hh)]
  exact Int.max_le.mpr ⟨card_nn _, by omega⟩

/-- The full product times the surviving fraction, with denominators cleared. -/
theorem remaining (h : Bounds u Ls ps js a σ) :
    card (draws Ls) * (u.den - u.loss Ls.length (card js)) ≤
      u.den * card (survivors Ls ps js a σ u.H) :=
  combine_counts (Int.le_of_lt h.hm) (Int.le_of_lt h.scale_pos)
    (removed_le Ls ps js a σ u.H) (collision_bound h.hm h.distinct h.size)
    (moment_union h.nd h.hs (Int.le_of_lt h.hd) h.he h.bias h.sq h.norm (Int.le_of_lt h.hh))

/-- Any desired retained fraction A / B follows from one numerical comparison. -/
theorem retained (h : Bounds u Ls ps js a σ) {A B : Int} (hb : 0 ≤ B)
    (budget : B * u.loss Ls.length (card js) ≤ (B - A) * u.den) :
    A * card (draws Ls) ≤ B * card (survivors Ls ps js a σ u.H) := by
  have e : A * u.den ≤ B * (u.den - u.loss Ls.length (card js)) := by
    rw [Int.sub_mul] at budget
    rw [Int.mul_sub]
    omega
  apply Int.le_of_mul_le_mul_left _ h.den_pos
  calc
    _ = card (draws Ls) * (A * u.den) := by ac_rfl
    _ ≤ card (draws Ls) * (B * (u.den - u.loss Ls.length (card js))) :=
      Int.mul_le_mul_of_nonneg_left e (card_nn _)
    _ = B * (card (draws Ls) * (u.den - u.loss Ls.length (card js))) := by ac_rfl
    _ ≤ B * (u.den * card (survivors Ls ps js a σ u.H)) :=
      Int.mul_le_mul_of_nonneg_left (remaining h) hb
    _ = _ := by ac_rfl

/-- Absolute count using just the common size bound, including the one-slot case. -/
theorem many (h : Bounds u Ls ps js a σ) {A B : Int} (ha : 0 ≤ A) (hb : 0 < B)
    (budget : B * u.loss Ls.length (card js) ≤ (B - A) * u.den) :
    A * u.m ^ Ls.length ≤ B * card (survivors Ls ps js a σ u.H) :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_left
    (size_lower (Int.le_of_lt h.hm) h.size) ha) (retained h (Int.le_of_lt hb) budget)

theorem exists_survivor (h : Bounds u Ls ps js a σ)
    (budget : u.loss Ls.length (card js) < u.den) :
    ∃ t ∈ draws Ls, t.Nodup ∧ Passes ps js a σ Ls.length u.H t := by
  have hr := Int.lt_of_lt_of_le (Int.pow_pos h.hm) (size_lower (Int.le_of_lt h.hm) h.size)
  have hp := Int.lt_of_lt_of_le (Int.mul_pos hr (Int.sub_pos_of_lt budget)) (remaining h)
  have hg : 0 < card (survivors Ls ps js a σ u.H) := by
    apply Int.lt_of_not_ge
    intro hn
    have hz := Int.mul_le_mul_of_nonneg_left hn (Int.le_of_lt h.den_pos)
    rw [Int.mul_zero] at hz
    omega
  unfold card at hg
  obtain ⟨t, ht⟩ := List.length_pos_iff_exists_mem.mp (Int.ofNat_lt.mp hg)
  exact ⟨t, mem_survivors.mp ht⟩

end Counts

/-! ## Concrete prime pools for a fixed prescription -/

/-- Coordinatewise specification of the same recursive Cartesian product. -/
theorem mem_draws_iff {Ls : List (List Q)} {t : List Q} :
    t ∈ draws Ls ↔ t.length = Ls.length ∧
      ∀ i (ht : i < t.length) (hl : i < Ls.length), t[i] ∈ Ls[i] := by
  induction Ls generalizing t with
  | nil =>
    constructor
    · exact fun ht => ⟨length_draw ht, fun _ _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
    · rintro ⟨hlen, _⟩
      cases t with
      | nil => exact List.Mem.head _
      | cons _ _ => exact False.elim (Nat.succ_ne_zero _ hlen)
  | cons L Ls ih =>
    cases t with
    | nil =>
      constructor
      · exact fun h => False.elim (Nat.succ_ne_zero _ (length_draw h).symm)
      · exact fun h => False.elim (Nat.succ_ne_zero _ h.1.symm)
    | cons q t =>
      rw [mem_draws, ih]
      constructor
      · rintro ⟨hq, hlen, ht⟩
        refine ⟨by simp [hlen], ?_⟩
        intro i hi hj
        cases i with
        | zero => exact hq
        | succ i => exact ht i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
      · rintro ⟨hlen, ht⟩
        refine ⟨ht 0 (by simp) (by simp), by simpa using hlen, ?_⟩
        intro i hi hj
        exact ht (i+1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)

namespace PrimePools

/-- A bounded divisor test, usable in a finite filter. -/
def Prime (q : Nat) : Prop := 2 ≤ q ∧ ∀ d, d < q → d ∣ q → d = 1

instance (q : Nat) : Decidable (Prime q) := by unfold Prime; infer_instance

theorem prime_iff (q : Nat) :
    Prime q ↔ 2 ≤ q ∧ ∀ d, d ∣ q → d = 1 ∨ d = q := by
  constructor
  · rintro ⟨h, hd⟩
    refine ⟨h, ?_⟩
    intro d hdiv
    have := Nat.le_of_dvd (by omega : 0 < q) hdiv
    by_cases he : d = q
    · exact Or.inr he
    · exact Or.inl (hd d (by omega) hdiv)
  · rintro ⟨h, hd⟩
    exact ⟨h, fun d hlt hdiv => (hd d hdiv).resolve_right (Nat.ne_of_lt hlt)⟩

def primes (lo hi : Nat) : List Nat :=
  (List.range (hi+1)).filter fun q => decide (lo < q ∧ Prime q)

theorem mem_primes {lo hi q : Nat} :
    q ∈ primes lo hi ↔ lo < q ∧ q ≤ hi ∧ Prime q := by
  simp only [primes, List.mem_filter, List.mem_range, decide_eq_true_eq, Nat.lt_succ_iff]
  exact ⟨fun ⟨a, b, c⟩ => ⟨b, a, c⟩, fun ⟨a, b, c⟩ => ⟨b, a, c⟩⟩

theorem primes_nodup (lo hi : Nat) : (primes lo hi).Nodup := by
  apply List.Pairwise.filter
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simp only [List.getElem_range]
  exact Nat.ne_of_lt hij

/-- Total sign table. On the intended arguments p does not divide q. -/
def symbol (q p : Nat) : Int :=
  if ∃ z, z < p ∧ z*z % p = q % p then 1 else -1

theorem signed_symbol : Signed symbol := by
  intro q p
  unfold symbol
  split <;> simp [Sign]

/-- g p i is the bit prescribed at the early prime p for coordinate i. -/
structure Setup where
  X : Nat
  Y : Nat
  T : Nat
  modulus : Nat
  excluded : List Nat
  r : Nat
  g : Nat → Nat → Bool

variable (c : Setup)

def early : List Nat := (primes 0 c.Y).filter fun p => decide (p ∉ c.excluded)
def tail : List Nat := primes c.Y c.T

theorem mem_early {p : Nat} :
    p ∈ early c ↔ p ≤ c.Y ∧ Prime p ∧ p ∉ c.excluded := by
  simp only [early, List.mem_filter, decide_eq_true_eq, mem_primes]
  constructor
  · exact fun ⟨⟨_, h, hp⟩, he⟩ => ⟨h, hp, he⟩
  · rintro ⟨h, hp, he⟩
    have := hp.1
    exact ⟨⟨by omega, h, hp⟩, he⟩

def Prescribed (i q : Nat) : Prop :=
  ∀ p ∈ early c, symbol q p = if c.g p i then -1 else 1

instance (i q : Nat) : Decidable (Prescribed c i q) := by
  unfold Prescribed
  infer_instance

def pool (i : Nat) : List Nat :=
  (primes c.X (2*c.X)).filter fun q => decide (q % c.modulus = 1 ∧ Prescribed c i q)

def pools : List (List Nat) := (List.range c.r).map (pool c)

theorem length_pools : (pools c).length = c.r := by simp [pools]

theorem pool_nodup (i : Nat) : (pool c i).Nodup :=
  List.Pairwise.filter _ (primes_nodup _ _)

theorem on_pools {F : List Nat → Prop} (h : ∀ i < c.r, F (pool c i)) :
    ∀ L ∈ pools c, F L := by
  intro L hL
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hL
  exact h i (List.mem_range.mp hi)

theorem mem_pool {i q : Nat} :
    q ∈ pool c i ↔ c.X < q ∧ q ≤ 2*c.X ∧ Prime q ∧ q % c.modulus = 1 ∧ Prescribed c i q := by
  simp only [pool, List.mem_filter, mem_primes, decide_eq_true_eq, and_assoc]

/-- Exactly the prime, interval and local conditions, in slot order. -/
def Admissible (t : List Nat) : Prop :=
  t.length = c.r ∧ ∀ i (hi : i < t.length),
    c.X < t[i] ∧ t[i] ≤ 2*c.X ∧ Prime t[i] ∧ t[i] % c.modulus = 1 ∧ Prescribed c i t[i]

theorem mem_prime_draws {t : List Nat} : t ∈ draws (pools c) ↔ Admissible c t := by
  have slot (i : Nat) (hi : i < (pools c).length) : (pools c)[i] = pool c i := by
    simp [pools]
  rw [mem_draws_iff]
  constructor
  · rintro ⟨hlen, ht⟩
    refine ⟨hlen.trans (length_pools c), ?_⟩
    intro i hi
    have hi' : i < (pools c).length := by omega
    have hm := ht i hi hi'
    rw [slot i hi'] at hm
    exact (mem_pool c).mp hm
  · rintro ⟨hlen, ht⟩
    refine ⟨hlen.trans (length_pools c).symm, ?_⟩
    intro i hi hi'
    rw [slot i hi']
    exact (mem_pool c).mpr (ht i hi)


/-- Under the separation in §5.2, every symbol used at a drawn coordinate
has nonzero numerator modulo the testing prime. -/
theorem no_zero {t : List Nat} (ht : Admissible c t) (hy : c.Y ≤ c.X) (htx : c.T ≤ c.X)
    {i : Nat} (hi : i < t.length) {p : Nat} (hp : p ∈ early c ∨ p ∈ tail c) :
    ¬p ∣ t[i] := by
  have hq := ht.2 i hi
  have small : 2 ≤ p ∧ p < t[i] := by
    rcases hp with h | h
    · obtain ⟨hle, hpr, _⟩ := (mem_early c).mp h
      exact ⟨hpr.1, Nat.lt_of_le_of_lt (Nat.le_trans hle hy) hq.1⟩
    · obtain ⟨_, hle, hpr⟩ := mem_primes.mp h
      exact ⟨hpr.1, Nat.lt_of_le_of_lt (Nat.le_trans hle htx) hq.1⟩
  intro hdiv
  have := hq.2.2.1.2 p small.2 hdiv
  omega

/-- Count simultaneous true bits. Only the parity enters the character. -/
def dot : List Bool → List Bool → Nat
  | e :: b, f :: g => (if e && f then 1 else 0) + dot b g
  | _, _ => 0

def location (t : List Nat) (p : Nat) : List Bool :=
  t.map fun q => decide (symbol q p = -1)

theorem chi_symbol (b : List Bool) (t : List Nat) (p : Nat) :
    chi symbol b t p = (-1 : Int) ^ dot b (location t p) := by
  induction b generalizing t with
  | nil => simp [chi, dot]
  | cons e b ih =>
    cases t with
    | nil => simp [chi, location, dot]
    | cons q t =>
      rw [chi, ih]
      unfold location
      rw [List.map_cons, dot, Int.pow_add]
      rcases signed_symbol q p with h | h <;> cases e <;> simp [h]

theorem prescribed_location {t : List Nat} (ht : Admissible c t) {p : Nat}
    (hp : p ∈ early c) :
    location t p = (List.range c.r).map (c.g p) := by
  apply List.ext_getElem
  · simp [location, ht.1]
  · intro i hi _
    have hi' : i < t.length := by simpa [location] using hi
    have he := (ht.2 i hi').2.2.2.2 p hp
    simp only [location, List.getElem_map, List.getElem_range, he]
    cases c.g p i <;> decide

/-- The tail sum in bit notation. -/
def tailSum (a : Nat → Nat → Int) (j : Nat) (b : List Bool) (t : List Nat) : Int :=
  S (tail c) fun p => a j p * (-1 : Int) ^ dot b (location t p)

theorem test_eq_tailSum (a : Nat → Nat → Int) (j : Nat) (b : List Bool) (t : List Nat) :
    test (tail c) symbol (a j) b t = tailSum c a j b t := by
  simp only [test, tailSum, chi_symbol]

def good (k : Nat) (a : Nat → Nat → Int) (H : Int) : List (List Nat) :=
  survivors (pools c) (tail c) (List.range k) a symbol H

theorem good_nodup (k : Nat) (a : Nat → Nat → Int) (H : Int) : (good c k a H).Nodup :=
  survivors_nodup (on_pools c fun i _ => pool_nodup c i) _ _ _ _ _

theorem mem_good {k : Nat} {a : Nat → Nat → Int} {H : Int} {t : List Nat} :
    t ∈ good c k a H ↔ Admissible c t ∧ t.Nodup ∧
      ∀ j < k, ∀ b : List Bool, b.length = c.r → true ∈ b →
        absI (tailSum c a j b t) < H := by
  simp only [good, mem_survivors, mem_prime_draws, Passes, length_pools,
    List.mem_range, test_eq_tailSum]

/-- Explicit numerical inputs at this prescription. No conditions on tuples. -/
structure Estimates (k : Nat) (a : Nat → Nat → Int) (u : Limits) : Prop where
  hd : 0 < u.D
  he : 0 ≤ u.E
  hh : 0 < u.H
  hm : 0 < u.m
  size : ∀ i < c.r, u.m ≤ card (pool c i)
  bias : ∀ i < c.r, Bias (tail c) symbol u.s u.D u.E (pool c i)
  sq : ∀ j < k, l2sq (tail c) (a j) ≤ u.V
  norm : ∀ j < k, l1 (tail c) (a j) ≤ u.W

variable {c} {k : Nat} {a : Nat → Nat → Int} {u : Limits}

theorem Estimates.bounds (h : Estimates c k a u) :
    Bounds u (pools c) (tail c) (List.range k) a symbol where
  hd := h.hd
  he := h.he
  hh := h.hh
  hm := h.hm
  nd := primes_nodup _ _
  hs := signed_symbol
  distinct := on_pools c fun i _ => pool_nodup c i
  size := on_pools c h.size
  bias := on_pools c h.bias
  sq := fun j hj => h.sq j (List.mem_range.mp hj)
  norm := fun j hj => h.norm j (List.mem_range.mp hj)

/-- Exact product-size version. This holds even when the right budget is large. -/
theorem prime_remaining (h : Estimates c k a u) :
    prod (pools c) card * (u.den - u.loss c.r k) ≤ u.den * card (good c k a u.H) := by
  have hrem := remaining h.bounds
  rw [card_draws, length_pools, show card (List.range k) = (k : Int) by simp [card]] at hrem
  exact hrem

/-- A counted list with no repeated tuples and no repeated coordinate in any tuple.
The equivalence specifies every test directly, over all nonzero bit columns. -/
theorem many_prime_tuples (h : Estimates c k a u) {A B : Int} (ha : 0 ≤ A) (hb : 0 < B)
    (budget : B * u.loss c.r k ≤ (B - A) * u.den) :
    (good c k a u.H).Nodup ∧
    (∀ t, t ∈ good c k a u.H ↔ Admissible c t ∧ t.Nodup ∧
      ∀ j < k, ∀ b : List Bool, b.length = c.r → true ∈ b →
        absI (tailSum c a j b t) < u.H) ∧
    A * u.m ^ c.r ≤ A * prod (pools c) card ∧
    A * prod (pools c) card ≤ B * card (good c k a u.H) := by
  refine ⟨good_nodup _ _ _ _, fun _ => mem_good c, ?_, ?_⟩
  · apply Int.mul_le_mul_of_nonneg_left _ ha
    have bd := size_lower (Int.le_of_lt h.hm) h.bounds.size
    rwa [length_pools, card_draws] at bd
  · have hb' : B * u.loss (pools c).length (card (List.range k)) ≤ (B - A) * u.den := by
      simpa only [length_pools, card, List.length_range] using budget
    have bd := retained h.bounds (Int.le_of_lt hb) hb'
    rw [card_draws] at bd
    exact bd


theorem Estimates.nonneg_cost (h : Estimates c k a u) :
    0 ≤ (k : Int) * cost u.s u.D u.E u.V u.W := by
  cases k with
  | zero => simp
  | succ k =>
    have hv := Int.le_trans (l2sq_nn _ _) (h.sq 0 (Nat.succ_pos k))
    have hw := Int.le_trans (l1_nn _ _) (h.norm 0 (Nat.succ_pos k))
    apply Int.mul_nonneg (Int.natCast_nonneg _)
    exact Int.add_nonneg (Int.mul_nonneg (Int.le_of_lt h.hd)
      (Int.pow_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) hv)))
      (Int.mul_nonneg h.he (Int.pow_nonneg hw))

/-- Finite form of proportion 1 - o(1). Charge at most 1/(2z) to each
source of loss, using kY as in §5.2. Taking z = 2 gives at least half. -/
theorem section52 (h : Estimates c k a u) (hY : 2^c.r ≤ c.Y) {z : Int} (hz : 1 ≤ z)
    (coll : z * ((c.r : Int) * ((c.r : Int) - 1)) ≤ u.m)
    (tests : 2*z * ((k : Int) * c.Y * cost u.s u.D u.E u.V u.W) ≤ u.scale) :
    (z - 1) * u.m ^ c.r ≤ (z - 1) * prod (pools c) card ∧
    (z - 1) * prod (pools c) card ≤ z * card (good c k a u.H) := by
  let f := cost u.s u.D u.E u.V u.W
  have less : (k : Int) * ((2 : Int)^c.r - 1) * f ≤ (k : Int) * c.Y * f := by
    have hpow : (2 : Int)^c.r ≤ (c.Y : Int) := by
      have hcast := Int.ofNat_le.mpr hY
      simpa only [Int.natCast_pow, show ((2 : Nat) : Int) = 2 by rfl] using hcast
    rw [Int.mul_right_comm, Int.mul_right_comm (k : Int) (c.Y : Int)]
    exact Int.mul_le_mul_of_nonneg_left (by omega) h.nonneg_cost
  have h1 : 2*z * (pairs c.r * u.scale) ≤ u.den := by
    rw [← twice_pairs] at coll
    calc
      _ = z * (2 * pairs c.r) * u.scale := by ac_rfl
      _ ≤ _ := Int.mul_le_mul_of_nonneg_right coll (Int.le_of_lt h.bounds.scale_pos)
  have h2 : 2*z * (u.m * ((k : Int) * ((2 : Int)^c.r - 1) * f)) ≤ u.den := by
    rw [Int.mul_left_comm]
    exact Int.mul_le_mul_of_nonneg_left
      (Int.le_trans (Int.mul_le_mul_of_nonneg_left less (by omega)) tests) (Int.le_of_lt h.hm)
  have budget : z * u.loss c.r k ≤ (z - (z - 1)) * u.den := by
    have bd : 2 * (z * u.loss c.r k) ≤ u.den + u.den := by
      rw [← Int.mul_assoc, Limits.loss, Int.mul_add]
      exact Int.add_le_add h1 h2
    rw [show z - (z - 1) = 1 by omega, Int.one_mul]
    omega
  exact (many_prime_tuples h (by omega) (by omega) budget).2.2

end PrimePools

/-! ## Computing finite bounds from the input lists -/

/-- Nonnegative maximum, with value zero for the empty list. -/
def peak (xs : List α) (f : α → Int) : Int :=
  xs.foldr (fun x r => max (f x) r) 0

theorem peak_nn (xs : List α) (f : α → Int) : 0 ≤ peak xs f := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    change 0 ≤ max (f x) (peak xs f)
    omega

theorem le_peak {xs : List α} {x : α} (h : x ∈ xs) (f : α → Int) :
    f x ≤ peak xs f := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    change f x ≤ max (f y) (peak ys f)
    rcases List.mem_cons.mp h with rfl | hm
    · omega
    · have := ih hm
      omega

/-- A nonempty family gets its actual minimum. For no slots use one. -/
def minSize : List (List Q) → Int
  | [] => 1
  | [L] => card L
  | L :: K :: Ls => min (card L) (minSize (K :: Ls))

theorem minSize_nn (Ls : List (List Q)) : 0 ≤ minSize Ls := by
  induction Ls with
  | nil => rw [minSize]; decide
  | cons L Ls ih =>
    have := card_nn L
    cases Ls <;> rw [minSize] <;> omega

theorem minSize_le {Ls : List (List Q)} {L : List Q} (h : L ∈ Ls) :
    minSize Ls ≤ card L := by
  induction Ls with
  | nil => simp at h
  | cons K Ls ih =>
    cases Ls with
    | nil => simp at h; rw [minSize, h]; exact Int.le_refl _
    | cons A As =>
      rw [minSize]
      rcases List.mem_cons.mp h with rfl | hm
      · omega
      · have := ih hm
        omega

/-- Exactly the nonempty squarefree words of length at most 2s. -/
def probes [DecidableEq P] (ps : List P) (s : Nat) : List (List P) :=
  ((List.range (2*s+1)).flatMap (words ps)).filter fun w => decide (w.Nodup ∧ w ≠ [])

theorem mem_probes [DecidableEq P] {ps w : List P} {s : Nat} :
    w ∈ probes ps s ↔ w.Nodup ∧ w ⊆ ps ∧ w ≠ [] ∧ w.length ≤ 2*s := by
  simp only [probes, List.mem_filter, List.mem_flatMap, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨n, hn, hw⟩, nd, ne⟩
    obtain ⟨len, sub⟩ := word_mem hw
    exact ⟨nd, sub, ne, by omega⟩
  · rintro ⟨nd, sub, ne, len⟩
    refine ⟨⟨w.length, by omega, ?_⟩, nd, ne⟩
    apply mem_draws_iff.mpr
    refine ⟨by simp, ?_⟩
    intro i hi hj
    rw [List.getElem_replicate]
    exact sub (List.getElem_mem hi)

/-- Worst absolute, unnormalized sum over the finite bias tests. -/
def worst [DecidableEq P] (Ls : List (List Q)) (ps : List P) (σ : Q → P → Int)
    (s : Nat) : Int :=
  peak Ls fun L => peak (probes ps s) fun w => absI (S L fun q => prod w (σ q))

theorem bias_measured [DecidableEq P] {Ls : List (List Q)} {L : List Q}
    (h : L ∈ Ls) (ps : List P) (σ : Q → P → Int) (s : Nat) :
    Bias ps σ s (minSize Ls) (worst Ls ps σ s) L := by
  intro w nd sub ne len
  have hw := (mem_probes (ps := ps) (s := s)).mpr ⟨nd, sub, ne, len⟩
  rw [Int.mul_comm (minSize Ls)]
  exact Int.mul_le_mul (Int.le_trans (le_peak hw _) (le_peak h _)) (minSize_le h)
    (minSize_nn _) (peak_nn _ _)


namespace PrimePools

/-- One choice computed entirely from the data. A common denominator equal
to the minimum size works with an unnormalized maximum for E. -/
def measured (c : Setup) (k : Nat) (a : Nat → Nat → Int) (s : Nat) (H : Int) : Limits where
  s := s
  D := minSize (pools c)
  E := worst (pools c) (tail c) symbol s
  V := peak (List.range k) fun j => l2sq (tail c) (a j)
  W := peak (List.range k) fun j => l1 (tail c) (a j)
  H := H
  m := minSize (pools c)

variable {c : Setup} {k : Nat} {a : Nat → Nat → Int} {s : Nat} {H : Int}

theorem measured_estimates (hm : 0 < minSize (pools c)) (hh : 0 < H) :
    Estimates c k a (measured c k a s H) where
  hd := hm
  he := peak_nn _ _
  hh := hh
  hm := hm
  size := fun i hi => minSize_le (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  bias := fun i hi => bias_measured (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩) _ _ _
  sq := fun _ hj => le_peak (List.mem_range.mpr hj) _
  norm := fun _ hj => le_peak (List.mem_range.mpr hj) _

/-- Unconditional integer lower bound computed without enumerating tuples. -/
theorem measured_count (c : Setup) (k : Nat) (a : Nat → Nat → Int) (s : Nat) (H : Int) :
    (measured c k a s H).lowerCount c.r k (prod (pools c) card) ≤ card (good c k a H) := by
  by_cases hp : 0 < minSize (pools c) ∧ 0 < H
  · have h := measured_estimates (k := k) (a := a) (s := s) hp.1 hp.2
    have bd := rounded_count h.bounds
    rw [length_pools, card_draws, show card (List.range k) = (k : Int) by simp [card]] at bd
    exact bd
  · rw [Limits.lowerCount]
    split
    · next h => exact False.elim (hp h)
    · exact card_nn _

/-- The product-size bound requires only a positive threshold when all
estimates are computed from the lists. If a pool is empty both sides vanish. -/
theorem measured_remaining (c : Setup) (k : Nat) (a : Nat → Nat → Int) (s : Nat)
    (hh : 0 < H) :
    let u := measured c k a s H
    prod (pools c) card * (u.den - u.loss c.r k) ≤ u.den * card (good c k a H) := by
  by_cases hm : 0 < minSize (pools c)
  · exact prime_remaining (measured_estimates (k := k) (a := a) (s := s) hm hh)
  · have := minSize_nn (pools c)
    have hz : minSize (pools c) = 0 := by omega
    simp [Limits.den, Limits.loss, Limits.scale, measured, hz]

/-- A numerical test for an absolute count on specified prime data.
No size, bias, or row estimates need to be supplied. -/
theorem measured_many (c : Setup) (k : Nat) (a : Nat → Nat → Int) (s : Nat)
    (hh : 0 < H) {A B : Int} (ha : 0 ≤ A) (hb : 0 < B)
    (budget : let u := measured c k a s H
              B * u.loss c.r k ≤ (B - A) * u.den) :
    A * minSize (pools c) ^ c.r ≤ B * card (good c k a H) := by
  by_cases hm : 0 < minSize (pools c)
  · have h := measured_estimates (k := k) (a := a) (s := s) hm hh
    have bd := (many_prime_tuples h ha hb budget).2.2
    exact Int.le_trans bd.1 bd.2
  · have := minSize_nn (pools c)
    have hz : minSize (pools c) = 0 := by omega
    have hr : c.r ≠ 0 := by
      intro he
      simp [pools, he, minSize] at hz
    rw [hz, Int.zero_pow hr, Int.mul_zero]
    exact Int.mul_nonneg (Int.le_of_lt hb) (card_nn _)

end PrimePools
end TwistPools
