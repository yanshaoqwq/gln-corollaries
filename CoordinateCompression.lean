import Init

/-!
Step signs are recorded from the origin outwards. A list starts with the
most recent step of a walk that was read from infinity towards the origin.
The sign of the density follows the step, so precedes the atom in the list.
-/

namespace CoordinateWalk

inductive Sign where
  | pos | neg
  deriving DecidableEq, Repr
open Sign

structure Step where
  side : Sign
  atom : Bool
  deriving Repr

def height : List Step → Int
  | [] => 0
  | ⟨pos, _⟩ :: w => height w + 1
  | ⟨neg, _⟩ :: w => height w - 1

def downs : List Step → Int
  | [] => 0
  | ⟨pos, _⟩ :: w => downs w
  | ⟨neg, _⟩ :: w => downs w + 1

def regular : List Step → Prop
  | [] => True
  | a :: w => regular w ∧ 0 ≤ height (a :: w) ∧ (a.side = neg → a.atom = true)

def interval (h : Int) (s : List Sign) : List Sign :=
  if h < 0 then neg :: s else if 0 < h then pos :: s else s

def word : List Step → List Sign
  | [] => []
  | a :: w => interval (height (a :: w))
      (if a.atom then a.side :: word w else word w)

def join : List Sign → List Sign → Int
  | neg :: _, pos :: _ | pos :: _, neg :: _ => 1
  | _, _ => 0

def changes : List Sign → Int
  | [] => 0
  | a :: s => join [a] s + changes s

def cost : List Sign → Int
  | neg :: _ => 1
  | _ => 0

def slack (k : Int) (s : List Sign) := 2*k - changes s - cost s

/-- The extra lower bound pays for a positive atom splitting a negative
interval. The last implication records the case of no loss. -/
def inv (h k : Int) (s : List Sign) (ok : Prop) : Prop :=
  (h < 0 → cost s = 1) ∧ 0 ≤ slack k s ∧ 0 ≤ slack k s + 2*h + 1 ∧
  (slack k s = 0 → ok ∧ (h = 0 → cost s = 1))

set_option maxHeartbeats 1500000 in
theorem advance (h k : Int) (s : List Sign) (ok : Prop)
    (ih : inv h k s ok) (present : Bool) :
    inv (h+1) k (interval (h+1) (if present then pos :: s else s))
      (ok ∧ 0 ≤ h+1) := by
  rcases s with _ | ⟨(_ | _), s⟩
  all_goals
    by_cases hOk : ok <;> cases present <;>
      by_cases ha : h+1 < 0 <;> by_cases hb : 0 < h+1 <;>
      simp [interval, inv, slack, changes, cost, join, *] at ih ⊢ <;> omega

set_option maxHeartbeats 1500000 in
theorem retreat (h k : Int) (s : List Sign) (ok : Prop)
    (ih : inv h k s ok) (present : Bool) :
    inv (h-1) (k+1) (interval (h-1) (if present then neg :: s else s))
      (ok ∧ 0 ≤ h-1 ∧ present = true) := by
  rcases s with _ | ⟨(_ | _), s⟩
  all_goals
    by_cases hOk : ok <;> cases present <;>
      by_cases ha : h-1 < 0 <;> by_cases hb : 1 < h <;>
      simp [interval, inv, slack, changes, cost, join, *] at ih ⊢ <;> omega


theorem half (a : Step) (w : List Step) :
    inv (height (a :: w)) (downs (a :: w)) (word (a :: w))
        (regular (a :: w)) := by
  induction w generalizing a with
  | nil =>
    rcases a with ⟨s,b⟩
    cases s <;> cases b <;>
      simp [inv, height, downs, word, regular, interval, slack, cost, changes, join]
  | cons b w ih =>
    have h := ih b
    rcases a with ⟨s,t⟩
    cases s with
    | pos => simpa [regular, word, downs, height] using advance _ _ _ _ h t
    | neg => simpa [regular, word, downs, height] using
        retreat _ _ _ _ h t

def budget (w : List Step) := slack (downs w) (word w)

theorem control (w : List Step) :
    0 ≤ budget w ∧
    (budget w = 0 → regular w ∧ 0 ≤ height w ∧
      (height w = 0 → w = [] ∨ cost (word w) = 1)) := by
  cases w with
  | nil => simp [budget, slack, word, downs, height, regular, changes, cost]
  | cons a w =>
    have ⟨_,p,q,h⟩ := half a w
    unfold budget
    exact ⟨p, fun e => ⟨(h e).1, by omega, fun hz => Or.inr ((h e).2 hz)⟩⟩

/-- Concatenate the reversed left word and the right word at the origin. -/
def variations (u v : List Step) :=
  changes (word u) + changes (word v) + join (word u) (word v)

theorem seam (s t : List Sign) :
    join s t ≤ cost s + cost t ∧
    (join s t = cost s + cost t →
     (s = [] → cost t = 0) ∧ (t = [] → cost s = 0) ∧
     (cost s = 1 → cost t = 0)) := by
  cases s with
  | nil =>
    cases t with
    | nil => decide
    | cons b t => cases b <;> simp [join, cost]
  | cons a s =>
    cases t with
    | nil => cases a <;> simp [join, cost]
    | cons b t => cases a <;> cases b <;> simp [join, cost]

theorem bound (u v : List Step) :
    variations u v ≤ 2 * (downs u + downs v) := by
  have h := (control u).1
  have g := (control v).1
  have q := (seam (word u) (word v)).1
  unfold budget slack at h g
  unfold variations
  omega

theorem sharp (u v : List Step)
    (h : variations u v = 2 * (downs u + downs v)) :
    regular u ∧ regular v ∧
    (0 < downs u + downs v → 0 < height u + height v) := by
  obtain ⟨pu, qu⟩ := control u
  obtain ⟨pv, qv⟩ := control v
  obtain ⟨pj, qj⟩ := seam (word u) (word v)
  unfold variations at h
  unfold budget slack at pu pv qu qv
  obtain ⟨ru, hu, zu⟩ := qu (by omega)
  obtain ⟨rv, hv, zv⟩ := qv (by omega)
  obtain ⟨left, right, both⟩ := qj (by omega)
  refine ⟨ru, rv, ?_⟩
  intro hd
  apply Classical.byContradiction
  intro hf
  rcases zu (by omega) with rfl | cu <;> rcases zv (by omega) with rfl | cv
  · simp [downs] at hd
  · have := left rfl
    omega
  · have := right rfl
    omega
  · have := both cu
    omega

theorem boundary (u v : List Step)
    (h : ¬ (regular u ∧ regular v)) :
    variations u v < 2 * (downs u + downs v) := by
  have g := bound u v
  apply Classical.byContradiction
  intro hf
  have q := sharp u v (by omega)
  exact h ⟨q.1,q.2.1⟩

theorem balanced (u v : List Step)
    (hd : 0 < downs u + downs v) (h : height u + height v = 0) :
    variations u v < 2 * (downs u + downs v) := by
  have g := bound u v
  apply Classical.byContradiction
  intro hf
  have q := (sharp u v (by omega)).2.2 hd
  omega

/-- A missing negative atom on a specified side. -/
def missing : List Step → Prop
  | [] => False
  | a :: w => (a.side = neg ∧ a.atom = false) ∨ missing w

theorem complete (w : List Step) (h : regular w) : ¬ missing w := by
  induction w with
  | nil => simp [missing]
  | cons a w ih =>
    obtain ⟨q,_,g⟩ := h
    rintro (⟨s,t⟩ | m)
    · have := g s
      simp_all
    · exact ih q m

/-- The cost at the outer end, counting an empty word as zero. -/
def outer : List Sign → Int
  | [] => 0
  | [a] => cost [a]
  | _ :: b :: s => outer (b :: s)

theorem parity (s : List Sign) :
    (outer s = 0 ∨ outer s = 1) ∧
    ∃ m : Int, changes s + cost s + outer s = 2 * m := by
  induction s with
  | nil => exact ⟨Or.inl rfl, 0, rfl⟩
  | cons a s ih =>
    cases s with
    | nil =>
      cases a
      · exact ⟨Or.inl rfl, 0, rfl⟩
      · exact ⟨Or.inr rfl, 1, rfl⟩
    | cons b s =>
      obtain ⟨p,m,h⟩ := ih
      refine ⟨p, ?_⟩
      cases a <;> cases b
      · exact ⟨m, by simp only [changes, join, cost, outer] at h ⊢; omega⟩
      · exact ⟨m, by simp only [changes, join, cost, outer] at h ⊢; omega⟩
      · exact ⟨m+1, by simp only [changes, join, cost, outer] at h ⊢; omega⟩
      · exact ⟨m, by simp only [changes, join, cost, outer] at h ⊢; omega⟩

theorem charge (w : List Step) (a : Int)
    (h : a = 0 ∨ (a = 1 ∧ missing w)) :
    a ≤ budget w ∧ (budget w = a → outer (word w) = a) := by
  obtain ⟨b,q⟩ := control w
  obtain ⟨p,m,g⟩ := parity (word w)
  have e : a ≤ budget w := by
    rcases h with rfl | ⟨rfl,t⟩
    · exact b
    · have hb : budget w ≠ 0 := fun f => complete w (q f).1 t
      omega
  refine ⟨e, ?_⟩
  unfold budget slack
  rcases h with rfl | ⟨rfl,_⟩ <;> omega

/-- Mark at most one missing atom on each side. A mark saves a change,
and in the sharp case determines the outer sign on that side. -/
theorem marked (u v : List Step) (a b : Int)
    (ha : a = 0 ∨ (a = 1 ∧ missing u)) (hb : b = 0 ∨ (b = 1 ∧ missing v)) :
    variations u v ≤ 2 * (downs u + downs v) - a - b ∧
    (variations u v = 2 * (downs u + downs v) - a - b →
      outer (word u) = a ∧ outer (word v) = b) := by
  obtain ⟨pu,qu⟩ := charge u a ha
  obtain ⟨pv,qv⟩ := charge v b hb
  have hj := (seam (word u) (word v)).1
  unfold variations
  unfold budget slack at pu qu pv qv
  exact ⟨by omega, fun _ => ⟨qu (by omega), qv (by omega)⟩⟩

/-- Negative indicator at an extreme of the full word. If that
half is empty, take the inner sign of the other half instead. -/
def extreme (s t : List Sign) :=
  if s = [] then cost t else outer s

theorem orientation (u v : List Step) (a b : Int)
    (ha : a = 0 ∨ (a = 1 ∧ missing u)) (hb : b = 0 ∨ (b = 1 ∧ missing v))
    (hv : variations u v = 2 * (downs u + downs v) - a - b) :
    extreme (word u) (word v) = a ∧ extreme (word v) (word u) = b := by
  obtain ⟨ou,ov⟩ := (marked u v a b ha hb).2 hv
  have pu := (charge u a ha).1
  have pv := (charge v b hb).1
  obtain ⟨sj,eq⟩ := seam (word u) (word v)
  unfold variations at hv
  unfold budget slack at pu pv
  obtain ⟨left,right,_⟩ := eq (by omega)
  unfold extreme
  constructor
  · split
    · next e => rw [left e, ← ou, e]; rfl
    · exact ou
  · split
    · next e => rw [right e, ← ov, e]; rfl
    · exact ov

end CoordinateWalk

#print axioms CoordinateWalk.half
#print axioms CoordinateWalk.bound
#print axioms CoordinateWalk.sharp
#print axioms CoordinateWalk.boundary
#print axioms CoordinateWalk.balanced
#print axioms CoordinateWalk.marked
#print axioms CoordinateWalk.orientation
