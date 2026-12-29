/-!
# Spacing and counting for delayed mismatch

Only Lean's core library is used. The labels of parameters are the positive
squarefree parts of 7^7 m^6 - 6^6. All estimates in this file are finite.
-/

namespace DelayedMismatch

/-! ## A gap for two integral points on the same conic -/

private theorem cross {a b d x z u v : Nat}
    (hu : d * u^2 + b = a * x^2) (hv : d * v^2 + b = a * z^2) :
    d * (x*v)^2 + b * x^2 = d * (z*u)^2 + b * z^2 := by
  calc
    _ = (d * v^2 + b) * x^2 := by grind only
    _ = (d * u^2 + b) * z^2 := by rw [hu, hv]; ac_rfl
    _ = _ := by grind only

private theorem difference {d s t : Nat} (h : t ≤ s) :
    d * (s+t) * (s-t) + d * t^2 = d * s^2 := by
  have aux (r : Nat) : d * (r+t+t) * r + d * t^2 = d * (r+t)^2 := by
    grind only
  simpa only [Nat.sub_add_cancel h] using aux (s-t)

/-- If c ≤ a-b and C ≥ b²/(4c), the positive determinant has
    d * det² * x² < C * z². No nonsquare hypothesis is needed. -/
theorem conic_gap {a b c C d x z u v : Nat}
    (ha : c + b ≤ a) (hC : b^2 ≤ 4*c*C) (hb : 0 < b)
    (hx : 0 < x) (hxz : x < z)
    (hu : d * u^2 + b = a * x^2) (hv : d * v^2 + b = a * z^2) :
    z*u < x*v ∧ d * (x*v - z*u)^2 * x^2 < C * z^2 := by
  have h := cross hu hv
  have hl := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hxz (by decide : 2 ≠ 0)) hb
  have ht : z*u < x*v := by
    apply Nat.lt_of_not_le
    intro hn
    have := Nat.mul_le_mul_left d (Nat.pow_le_pow_left hn 2)
    omega
  refine ⟨ht, ?_⟩
  have hup : d * (2 * (z*u)) * (x*v - z*u) < b * z^2 := by
    have hle := Nat.mul_le_mul_right (x*v - z*u)
      (Nat.mul_le_mul_left d (show 2 * (z*u) ≤ x*v + z*u by omega))
    have hd := difference (d := d) (Nat.le_of_lt ht)
    have hp : 0 < b * x^2 := Nat.mul_pos hb (Nat.pow_pos hx)
    omega
  have hlo : c * x^2 ≤ d * u^2 := by
    have hb' : b ≤ b * x^2 := Nat.le_mul_of_pos_right b (Nat.pow_pos hx)
    have hmul := Nat.mul_le_mul_right (x^2) ha
    rw [Nat.add_mul, ← hu] at hmul
    omega
  apply Nat.lt_of_mul_lt_mul_left (a := 4*c*z^2)
  calc
    _ = (4*d*(x*v - z*u)^2*z^2) * (c*x^2) := by ac_rfl
    _ ≤ (4*d*(x*v - z*u)^2*z^2) * (d*u^2) := Nat.mul_le_mul_left _ hlo
    _ = (d * (2 * (z*u)) * (x*v - z*u))^2 := by
      simp only [Nat.mul_pow, show (2:Nat)^2 = 4 from rfl, Nat.pow_two d]
      ac_rfl
    _ < (b * z^2)^2 := Nat.pow_lt_pow_left hup (by decide)
    _ = b^2 * (z^2)^2 := Nat.mul_pow _ _ _
    _ ≤ 4*c*C * (z^2)^2 := Nat.mul_le_mul_right _ hC
    _ = _ := by rw [Nat.pow_two (z^2)]; ac_rfl

/-- A representation of the absolute polynomial discriminant, with the
    constant moved to the left to avoid truncated subtraction. -/
def Rep (m d u : Nat) : Prop := d * u^2 + 46656 = 823543 * m^6

def det (m n u v : Nat) : Nat := m^3 * v - n^3 * u

theorem Rep.positive {m d u : Nat} (h : Rep m d u) : 0 < m ∧ 0 < d ∧ 0 < u := by
  unfold Rep at h
  have hm : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro e
    simp [e] at h
  have : 1 ≤ m^6 := Nat.one_le_pow _ _ hm
  exact ⟨hm, Nat.pos_of_ne_zero (by intro e; rw [e, Nat.zero_mul] at h; omega),
    Nat.pos_of_ne_zero (by intro e; simp [e] at h; omega)⟩

/-- Explicit uniform spacing in the sextic family, including imprimitive points. -/
theorem sextic_gap {m n d u v : Nat} (h : m < n) (hm : Rep m d u) (hn : Rep n d v) :
    0 < det m n u v ∧ d * (det m n u v)^2 * m^6 < 701 * n^6 := by
  have hpos := hm.positive.1
  unfold Rep at hm hn
  simp only [show 6 = 3*2 from rfl, Nat.pow_mul] at hm hn ⊢
  have hg := conic_gap (c := 776887) (C := 701) (by decide) (by decide) (by decide)
    (Nat.pow_pos hpos) (Nat.pow_lt_pow_left h (by decide)) hm hn
  exact ⟨Nat.sub_pos_of_lt hg.1, hg.2⟩

/-! ## Canonical square classes without factorization hypotheses -/

def Squarefree (d : Nat) : Prop := ∀ r, r^2 ∣ d → r ≤ 1

/-- Search downwards for a square divisor. Used as a specification,
    with no evaluation of a long search required in the proofs. -/
private def search (D : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => if (k+1)^2 ∣ D then k+1 else search D k

private theorem search_spec (D k : Nat) :
    0 < search D k ∧ (search D k)^2 ∣ D ∧
    ∀ r, r ≤ k → r^2 ∣ D → r ≤ search D k := by
  induction k with
  | zero => simp [search]
  | succ k ih =>
    rw [search]
    split
    · rename_i h
      exact ⟨Nat.succ_pos k, h, fun _ hr _ => hr⟩
    · rename_i h
      refine ⟨ih.1, ih.2.1, fun r hr hd => ih.2.2 r ?_ hd⟩
      have : r ≠ k+1 := by intro e; exact h (e ▸ hd)
      omega

def value (m : Nat) := 823543 * m^6 - 46656
def scale (m : Nat) := search (value m) (value m).sqrt
def label (m : Nat) := value m / (scale m)^2

theorem label_mul (m : Nat) : label m * (scale m)^2 = value m :=
  Nat.div_mul_cancel (search_spec _ _).2.1

theorem label_rep {m : Nat} (hm : 0 < m) : Rep m (label m) (scale m) := by
  unfold Rep
  rw [label_mul]
  have := Nat.one_le_pow 6 m hm
  exact Nat.sub_add_cancel (by omega)

theorem label_squarefree {m : Nat} (hm : 0 < m) : Squarefree (label m) := by
  have hp := (label_rep hm).positive
  have hv : 0 < value m := by
    rw [← label_mul]
    exact Nat.mul_pos hp.2.1 (Nat.pow_pos hp.2.2)
  intro r h
  have hd : (r * scale m)^2 ∣ value m := by
    rw [Nat.mul_pow, ← label_mul]
    exact Nat.mul_dvd_mul h (Nat.dvd_refl _)
  have hs : r * scale m ≤ (value m).sqrt := by
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_not_le
    intro he
    have ht := Nat.le_of_dvd hv hd
    rw [Nat.pow_two] at ht
    exact Nat.not_le_of_gt (Nat.lt_succ_sqrt (value m)) (Nat.le_trans (Nat.mul_le_mul he he) ht)
  have hmax : r * scale m ≤ scale m := (search_spec _ _).2.2 _ hs hd
  exact Nat.le_of_mul_le_mul_right (by simpa using hmax) hp.2.2

/-- Uniqueness even if the two given square multipliers have a common factor. -/
theorem squarefree_unique {d e u v : Nat} (hd : Squarefree d) (he : Squarefree e)
    (hu : 0 < u) (hv : 0 < v) (h : d * u^2 = e * v^2) : d = e := by
  let g := u.gcd v
  have hg : 0 < g := Nat.gcd_pos_of_pos_left v hu
  have h₁ : g * (u/g) = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have h₂ : g * (v/g) = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hred : d * (u/g)^2 = e * (v/g)^2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hg : 0 < g^2)
    rw [Nat.mul_left_comm, ← Nat.mul_pow, h₁, Nat.mul_left_comm (g^2), ← Nat.mul_pow, h₂, h]
  have hc := (Nat.coprime_div_gcd_div_gcd hg).pow 2 2
  have ha : u/g ≤ 1 := he _ (hc.dvd_of_dvd_mul_right (by rw [← hred]; exact Nat.dvd_mul_left _ _))
  have hb : v/g ≤ 1 := hd _ (hc.symm.dvd_of_dvd_mul_right (by rw [hred]; exact Nat.dvd_mul_left _ _))
  have hpu : 0 < u/g := Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_left u v)) hg
  have hpv : 0 < v/g := Nat.div_pos (Nat.le_of_dvd hv (Nat.gcd_dvd_right u v)) hg
  simp only [show u/g = 1 by omega, show v/g = 1 by omega, Nat.one_pow, Nat.mul_one] at hred
  exact hred

theorem same_class_iff {m n : Nat} (hm : 0 < m) (hn : 0 < n) :
    label m = label n ↔ ∃ a b : Nat, 0 < a ∧ 0 < b ∧ value m * a^2 = value n * b^2 := by
  have hu := (label_rep hm).positive.2.2
  have hv := (label_rep hn).positive.2.2
  constructor
  · intro h
    refine ⟨scale n, scale m, hv, hu, ?_⟩
    rw [← label_mul m, ← label_mul n, h, Nat.mul_right_comm]
  · rintro ⟨a, b, ha, hb, h⟩
    apply squarefree_unique (label_squarefree hm) (label_squarefree hn)
      (Nat.mul_pos hu ha) (Nat.mul_pos hv hb)
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.mul_assoc, ← Nat.mul_assoc, label_mul, label_mul, h]

/-! ## Local restrictions and degeneracy -/

def Eligible (m : Nat) : Prop := m % 6 = 1 ∨ m % 6 = 5

theorem Eligible.pos {m : Nat} (h : Eligible m) : 0 < m := by
  unfold Eligible at h
  omega

theorem Rep.mod_four {m d u : Nat} (h : Rep m d u) (hm : Eligible m) : d % 4 = 3 := by
  unfold Rep at h
  unfold Eligible at hm
  have ha : m^6 % 4 = 1 := by
    rw [Nat.pow_mod]
    rcases (show m%4 = 1 ∨ m%4 = 3 by omega) with e|e <;> rw [e] <;> decide
  have hb : d * u^2 % 4 = 3 := by omega
  rw [Nat.mul_mod, Nat.pow_mod] at hb
  rcases (show u%4 = 0 ∨ u%4 = 1 ∨ u%4 = 2 ∨ u%4 = 3 by omega) with e|e|e|e <;>
    rw [e] at hb <;> simp at hb <;> omega

theorem Rep.not_seven {m d u : Nat} (h : Rep m d u) : ¬ 7 ∣ d := by
  intro hd
  have := Nat.dvd_mul_right_of_dvd hd (u^2)
  unfold Rep at h
  omega

theorem Rep.no_square {m d u : Nat} (h : Rep m d u) (hm : Eligible m) :
    (∀ r : Nat, d ≠ r^2) ∧ (∀ r : Nat, 7*d ≠ r^2) := by
  constructor
  · intro r e
    have hr := h.mod_four hm
    rw [e, Nat.pow_mod] at hr
    rcases (show r%4 = 0 ∨ r%4 = 1 ∨ r%4 = 2 ∨ r%4 = 3 by omega) with k|k|k|k <;>
      rw [k] at hr <;> contradiction
  · intro r e
    have hr : r^2 % 7 = 0 := by rw [← e, Nat.mul_mod_right]
    rw [Nat.pow_mod] at hr
    have h₇ : 7 ∣ r := by
      apply Nat.dvd_of_mod_eq_zero
      rcases (show r%7 = 0 ∨ r%7 = 1 ∨ r%7 = 2 ∨ r%7 = 3 ∨ r%7 = 4 ∨ r%7 = 5 ∨ r%7 = 6
        by omega) with k|k|k|k|k|k|k
      · exact k
      all_goals rw [k] at hr; contradiction
    apply h.not_seven
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 7)
    rw [e, ← Nat.pow_two]
    exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mpr h₇

/-! ## Separation on an interval -/

theorem interval_gap {m n d u v R : Nat} (h : m < n) (hr : n ≤ R*m)
    (hm : Rep m d u) (hn : Rep n d v) :
    0 < det m n u v ∧ d * (det m n u v)^2 < 701 * R^6 := by
  have ⟨hp, ht⟩ := sextic_gap h hm hn
  refine ⟨hp, Nat.lt_of_mul_lt_mul_right (a := m^6) ?_⟩
  apply Nat.lt_of_lt_of_le ht
  rw [Nat.mul_assoc 701, ← Nat.mul_pow]
  exact Nat.mul_le_mul_left 701 (Nat.pow_le_pow_left hr 6)

theorem distinct_large {m n R : Nat} (hm : 0 < m) (h : m < n) (hr : n ≤ R*m)
    (hd : 701 * R^6 ≤ label m) : label m ≠ label n := by
  intro e
  have hn := label_rep (Nat.lt_trans hm h)
  rw [← e] at hn
  have ⟨hp, ht⟩ := interval_gap h hr (label_rep hm) hn
  exact Nat.not_le_of_lt ht (Nat.le_trans hd (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp)))

/-- A common divisor is cubed in the determinant. A whole interval of
    multiples of q is injective whenever 3 times its top is at most q
    times its bottom. -/
theorem distinct_multiples {m n q : Nat} (hm : 0 < m) (h : m < n)
    (ha : q ∣ m) (hb : q ∣ n) (hr : 3*n ≤ q*m) : label m ≠ label n := by
  intro e
  have hn := label_rep (Nat.lt_trans hm h)
  rw [← e] at hn
  have ⟨hp, ht⟩ := sextic_gap h (label_rep hm) hn
  have hd : q^3 ∣ det m n (scale m) (scale n) := by
    have hc {a : Nat} (ha : q ∣ a) := (Nat.pow_dvd_pow_iff (by decide : 3 ≠ 0)).mpr ha
    exact Nat.dvd_sub (Nat.dvd_mul_right_of_dvd (hc ha) _) (Nat.dvd_mul_right_of_dvd (hc hb) _)
  have hl := Nat.pow_le_pow_left (Nat.le_of_dvd hp hd) 2
  have hs := Nat.pow_le_pow_left hr 6
  rw [Nat.mul_pow, Nat.mul_pow] at hs
  rw [← Nat.pow_mul] at hl
  apply Nat.not_le_of_lt ht
  calc
    _ ≤ 3^6 * n^6 := Nat.mul_le_mul_right _ (by decide)
    _ ≤ q^6 * m^6 := hs
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_trans hl
      (Nat.le_mul_of_pos_left _ (label_rep hm).positive.2.1))

/-! ## A second norm identity gives injectivity even on [T,4T] -/

private theorem norm_identity {a b d x z u v : Nat}
    (hu : d * u^2 + b = a * x^2) (hv : d * v^2 + b = a * z^2) (ht : z*u ≤ x*v) :
    (a*x*z - d*u*v)^2 = b^2 + a*d*(x*v - z*u)^2 := by
  have hle : d*u*v ≤ a*x*z := by
    have hs : (d*u*v)^2 ≤ (a*x*z)^2 := by
      calc
        _ = (d*u^2)*(d*v^2) := by grind only
        _ ≤ (a*x^2)*(a*z^2) := Nat.mul_le_mul (by omega) (by omega)
        _ = _ := by grind only
    exact Nat.le_of_not_lt fun h => Nat.not_le_of_lt (Nat.pow_lt_pow_left h (by decide)) hs
  have hs (r s : Nat) (h : s ≤ r) : (r-s)^2 + 2*r*s = r^2 + s^2 := by
    have aux (t : Nat) : t^2 + 2*(t+s)*s = (t+s)^2 + s^2 := by grind only
    simpa only [Nat.sub_add_cancel h] using aux (r-s)
  apply Nat.add_right_cancel (m := 2*(a*x*z)*(d*u*v))
  calc
    _ = (a*x*z)^2 + (d*u*v)^2 := hs _ _ hle
    _ = (a*x^2) * (a*z^2) + (d*u*v)^2 := by grind only
    _ = b^2 + (a*x^2)*(d*v^2) + (a*z^2)*(d*u^2) := by rw [← hu, ← hv]; grind only
    _ = b^2 + a*d*((x*v)^2 + (z*u)^2) := by grind only
    _ = _ := by rw [← hs _ _ ht, Nat.mul_add, ← Nat.add_assoc]; congr 1; ac_rfl

private theorem coprime_seven {n : Nat} (h : ¬7 ∣ n) : Nat.Coprime 7 n := by
  unfold Nat.Coprime
  rw [Nat.gcd_rec]
  rcases (show n%7 = 1 ∨ n%7 = 2 ∨ n%7 = 3 ∨ n%7 = 4 ∨ n%7 = 5 ∨ n%7 = 6
      by omega) with k|k|k|k|k|k <;> rw [k] <;> decide

private theorem parity {m d u : Nat} (h : Rep m d u) (hm : Eligible m) :
    m^3 % 2 = 1 ∧ d % 2 = 1 ∧ u % 2 = 1 := by
  have := h.mod_four hm
  unfold Eligible at hm
  unfold Rep at h
  have ho : m%2 = 1 := by omega
  have hx : m^3 % 2 = 1 := by rw [Nat.pow_mod, ho]
  have hz : m^6 % 2 = 1 := by rw [Nat.pow_mod, ho]
  have hu : d*u^2 % 2 = 1 := by omega
  refine ⟨hx, by omega, ?_⟩
  rw [Nat.mul_mod, Nat.pow_mod, show d%2 = 1 by omega] at hu
  rcases (show u%2 = 0 ∨ u%2 = 1 by omega) with e|e
  · rw [e] at hu; contradiction
  · exact e

private theorem norm_dvd {p : Nat} (hp : p%2 = 0) (hl : 46656 < p)
    (hh : 823543 ∣ (p+46656)*(p-46656)) : 1647086 ∣ p+46656 ∨ 1647086 ∣ p-46656 := by
  have aux {x : Nat} (h₂ : 2 ∣ x) (ha : 823543 ∣ x) : 1647086 ∣ x :=
    (show Nat.Coprime 2 823543 by decide).mul_dvd_of_dvd_of_dvd h₂ ha
  have e₁ : 2 ∣ p+46656 := Nat.dvd_add (Nat.dvd_of_mod_eq_zero hp) (by decide)
  have e₂ : 2 ∣ p-46656 := Nat.dvd_sub (Nat.dvd_of_mod_eq_zero hp) (by decide)
  by_cases hs : 7 ∣ p+46656
  · have ht : ¬7 ∣ p-46656 := by
      intro hd
      have he : p-46656 + (46656+46656) = p+46656 := by
        rw [← Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt hl)]
      rw [← he] at hs
      exact (by decide : ¬7 ∣ 46656+46656) ((Nat.dvd_add_iff_right hd).mpr hs)
    have hc := (coprime_seven ht).pow_left 7
    exact Or.inl (aux e₁ (hc.dvd_of_dvd_mul_right hh))
  · have hc := (coprime_seven hs).pow_left 7
    exact Or.inr (aux e₂ (hc.dvd_of_dvd_mul_left hh))

/-- For each j ≥ 0 the two possibilities 2a(j+1) ± b are
    indexed by 2j and 2j+1. -/
private def normValue (i : Nat) : Nat :=
  1647086 * (i/2+1) - 46656 + 93312 * (i%2)

private theorem norm_index {p w : Nat} (h : p^2 = 46656^2 + 823543*w)
    (hp : p%2 = 0) (hw : 0 < w) :
    ∃ i, p = normValue i ∧ 1600430 ≤ p ∧ 8*(i+1)*46656 ≤ p := by
  have hl : 46656 < p := by
    apply Nat.lt_of_not_le
    intro he
    have := Nat.pow_le_pow_left he 2
    omega
  have hh : 823543 ∣ (p+46656)*(p-46656) := by
    have hd := difference (d := 1) (Nat.le_of_lt hl)
    simp only [Nat.one_mul] at hd
    exact ⟨w, by omega⟩
  rcases norm_dvd hp hl hh with ⟨j,hj⟩ | ⟨j,hj⟩
  · cases j with
    | zero => omega
    | succ j =>
      refine ⟨2*j, ?_⟩
      unfold normValue
      rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.mul_mod_right]
      omega
  · cases j with
    | zero => omega
    | succ j =>
      refine ⟨2*j+1, ?_⟩
      unfold normValue
      rw [show (2*j+1)/2 = j from by omega, show (2*j+1)%2 = 1 from by omega]
      omega

private theorem norm_upper {a b d x z u v : Nat}
    (hu : d*u^2 + b = a*x^2) (ht : z*u ≤ x*v) :
    (a*x*z-d*u*v)*x ≤ b*z := by
  rw [Nat.sub_mul]
  have h₁ : a*x*z*x = d*u*(z*u) + b*z := by
    calc
      _ = a*x^2*z := by grind only
      _ = _ := by rw [← hu]; grind only
  have h₂ : d*u*v*x = d*u*(x*v) := by ac_rfl
  rw [h₁, h₂]
  have := Nat.mul_le_mul_left (d*u) ht
  omega

private theorem collision_index {m n d u v : Nat} (hm : Eligible m) (hn : Eligible n)
    (hlt : m < n) (hu : Rep m d u) (hv : Rep n d v) :
    ∃ i, (normValue i)^2 = 46656^2 + 823543*(d*(det m n u v)^2) ∧
      1600430 ≤ normValue i ∧ 8*(i+1)*m^3 ≤ n^3 := by
  have ⟨hx, hd, ha⟩ := parity hu hm
  have ⟨hz, _, hb⟩ := parity hv hn
  have hpos := (sextic_gap hlt hu hv).1
  have hw := Nat.mul_pos hu.positive.2.1 (Nat.pow_pos hpos : 0 < (det m n u v)^2)
  unfold det at hpos
  simp only [Rep, show 6 = 3*2 from rfl, Nat.pow_mul] at hu hv
  have hid := norm_identity hu hv (Nat.le_of_lt (Nat.lt_of_sub_pos hpos))
  rw [Nat.mul_assoc 823543 d] at hid
  have hp : (823543*m^3*n^3 - d*u*v) % 2 = 0 := by
    have h₁ : 823543*m^3*n^3 % 2 = 1 := by
      rw [Nat.mul_mod, Nat.mul_mod 823543, hx, hz]
    have h₂ : d*u*v % 2 = 1 := by
      rw [Nat.mul_mod, Nat.mul_mod d, hd, ha, hb]
    omega
  obtain ⟨i, he, hl, hs⟩ := norm_index hid hp hw
  refine ⟨i, by rw [← he]; exact hid, he ▸ hl, ?_⟩
  apply Nat.le_of_mul_le_mul_left (c := 46656) _ (by decide)
  rw [← Nat.mul_assoc, Nat.mul_comm 46656]
  exact Nat.le_trans (Nat.mul_le_mul_right _ hs)
    (norm_upper hu (Nat.le_of_lt (Nat.lt_of_sub_pos hpos)))

/-- Every collision of eligible parameters has d times the square of
    its determinant at least 4*(7^7-6^6). -/
theorem det_lower {m n d u v : Nat} (hm : Eligible m) (hn : Eligible n)
    (hlt : m < n) (hu : Rep m d u) (hv : Rep n d v) : 3107548 ≤ d * (det m n u v)^2 := by
  obtain ⟨_, h, hl, _⟩ := collision_index hm hn hlt hu hv
  have hs := Nat.pow_le_pow_left hl 2
  rw [h] at hs
  apply Nat.le_of_mul_le_mul_left (c := 823543) _ (by decide)
  exact Nat.le_of_add_le_add_left (a := 46656^2) hs

theorem fourfold_gap {m n : Nat} (hm : Eligible m) (hn : Eligible n) (h : m < n)
    (he : label m = label n) : 4*m < n := by
  apply Nat.lt_of_not_le
  intro hle
  have hv := label_rep hn.pos
  rw [← he] at hv
  have hg := (interval_gap h hle (label_rep hm.pos) hv).2
  have := det_lower hm hn h (label_rep hm.pos) hv
  omega

theorem fourfold_nodup (ms : List Nat) (T : Nat) (h : ms.Nodup)
    (hr : ∀ m ∈ ms, Eligible m ∧ T ≤ m ∧ m ≤ 4*T) : (ms.map label).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp h)
  intro m n hm hn hne he
  have ⟨h₁, _, _⟩ := hr m hm
  have ⟨h₂, _, _⟩ := hr n hn
  rcases Nat.lt_or_gt_of_ne hne with ht|ht
  · have := fourfold_gap h₁ h₂ ht he
    omega
  · have := fourfold_gap h₂ h₁ ht he.symm
    omega

/-- Eligible parameters also give odd multipliers, so Δ is even. -/
private theorem even_det {m n d u v : Nat} (hm : Eligible m) (hn : Eligible n)
    (hu : Rep m d u) (hv : Rep n d v) : 2 ∣ det m n u v := by
  have ha := parity hu hm
  have hb := parity hv hn
  have h₁ : m^3*v % 2 = 1 := by rw [Nat.mul_mod, ha.1, hb.2.2]
  have h₂ : n^3*u % 2 = 1 := by rw [Nat.mul_mod, hb.1, ha.2.2]
  unfold det
  omega

private theorem mod_twelve (d : Nat) (ha : d%4 = 3) (hb : d%3 = 1) (hc : d ≠ 7) :
    d%12 = 7 ∧ 12 ≤ d := by omega

private theorem label_mod {m : Nat} (hm : Eligible m) :
    label m % 12 = 7 ∧ 12 ≤ label m := by
  have h := label_rep hm.pos
  have hd := h.mod_four hm
  have h₇ : label m ≠ 7 := fun he => h.not_seven (by rw [he]; exact Nat.dvd_refl _)
  have ha : m^6 % 3 = 1 := by
    unfold Eligible at hm
    rw [Nat.pow_mod]
    rcases (show m%3 = 1 ∨ m%3 = 2 by omega) with e|e <;> rw [e] <;> decide
  unfold Rep at h
  have hu : label m * (scale m)^2 % 3 = 1 := by omega
  rw [Nat.mul_mod, Nat.pow_mod] at hu
  have h₃ : label m % 3 = 1 := by
    rcases (show scale m%3 = 0 ∨ scale m%3 = 1 ∨ scale m%3 = 2 by omega) with e|e|e <;>
      rw [e] at hu <;> simp at hu <;> omega
  exact mod_twelve _ hd h₃ h₇

/-! ## A global bound for the cost of discarding possible collisions -/

private theorem split_length (p : Nat → Bool) (xs : List Nat) :
    (xs.filter p).length + (xs.filter fun x => !p x).length = xs.length := by
  simpa only [List.length_append] using (List.filter_append_perm p xs).length_eq

private theorem length_of_counts (xs : List Nat) (K U : Nat)
    (hx : ∀ x ∈ xs, x < U) (hk : ∀ x, xs.count x ≤ K) : xs.length ≤ K*U := by
  induction U generalizing xs with
  | zero =>
    cases xs with
    | nil => simp
    | cons x xs => exact False.elim (Nat.not_lt_zero x (hx x (by simp)))
  | succ U ih =>
    have hleft := hk U
    rw [List.count_eq_length_filter] at hleft
    have hright : (xs.filter fun x => !(x == U)).length ≤ K*U := by
      apply ih
      · intro x h
        obtain ⟨hm, hn⟩ := List.mem_filter.mp h
        have := hx x hm
        simp at hn
        omega
      · exact fun x => Nat.le_trans (List.filter_sublist.count_le x) (hk x)
    rw [Nat.mul_succ, ← split_length (fun x => x == U) xs]
    omega

private theorem count_once {xs : List Nat} (h : xs.Nodup) (x : Nat) : xs.count x ≤ 1 := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have ⟨hn, ht⟩ := List.nodup_cons.mp h
    by_cases e : y = x
    · subst y
      simp only [List.count_cons_self, List.count_eq_zero.mpr hn, Nat.zero_add, Nat.le_refl]
    · rw [List.count_cons_of_ne e]
      exact ih ht

private theorem length_by_injection (xs : List Nat) (U : Nat) (f : Nat → Nat)
    (h : xs.Nodup) (hr : ∀ x ∈ xs, f x < U)
    (hi : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : xs.length ≤ U := by
  rw [← List.length_map (f := f), ← Nat.one_mul U]
  apply length_of_counts
  · intro i he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact hr x hx
  · apply count_once
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp h)
    exact fun hx hy hne he => hne (hi _ hx _ hy he)

/-- At most U/12 labels below U on each dyadic interval. -/
private theorem slice_count (ms : List Nat) (T U : Nat) (h : ms.Nodup)
    (hr : ∀ m ∈ ms, Eligible m ∧ T ≤ m ∧ m ≤ 2*T ∧ label m < U) :
    ms.length ≤ U/12 := by
  have hd := fourfold_nodup ms T h (fun m hm => by
    obtain ⟨ha, hb, hc, _⟩ := hr m hm
    exact ⟨ha, hb, by omega⟩)
  have aux (d : Nat) (he : d ∈ ms.map label) : d%12 = 7 ∧ 12 ≤ d ∧ d < U := by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
    have ⟨ha, _, _, hb⟩ := hr m hm
    exact ⟨(label_mod ha).1, (label_mod ha).2, hb⟩
  rw [← List.length_map (f := label)]
  apply length_by_injection _ _ (fun d => d/12-1) hd
  · intro d he
    have := aux d he
    omega
  · intro d hd e he hde
    have := aux d hd
    have := aux e he
    omega

/-- On doubling T the label cutoff falls by a factor of 64, up to rounding. -/
theorem tail_count (ms : List Nat) (T U : Nat) (h : ms.Nodup)
    (hr : ∀ m ∈ ms, Eligible m ∧ T ≤ m ∧ label m * m^6 < U * T^6) :
    9*ms.length ≤ U := by
  induction U using Nat.strongRecOn generalizing ms T with
  | ind U ih =>
    have hlabel (m : Nat) (hm : m ∈ ms) : label m < U := by
      obtain ⟨_, ht, hl⟩ := hr m hm
      exact Nat.lt_of_mul_lt_mul_right
        (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 6)) hl)
    by_cases he : ms = []
    · simp [he]
    have hU : 4 ≤ U := by
      obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil ms he
      have := (label_mod (hr m hm).1).2
      have := hlabel m hm
      omega
    let p := fun m => decide (m ≤ 2*T)
    have hlo : (ms.filter p).length ≤ U/12 := by
      apply slice_count _ T U (List.filter_sublist.nodup h)
      intro m hm
      have ⟨ha, hb⟩ := List.mem_filter.mp hm
      exact ⟨(hr m ha).1, (hr m ha).2.1, of_decide_eq_true hb, hlabel m ha⟩
    let V := (U+63)/64
    have hV : V < U ∧ 4*V ≤ U ∧ U ≤ V*2^6 := by unfold V; omega
    have hhi : 9*(ms.filter fun m => !p m).length ≤ V := by
      apply ih V hV.1 _ (2*T) (List.filter_sublist.nodup h)
      intro m hm
      obtain ⟨ha, hb⟩ := List.mem_filter.mp hm
      simp [p] at hb
      refine ⟨(hr m ha).1, Nat.le_of_lt hb, Nat.lt_of_lt_of_le (hr m ha).2.2 ?_⟩
      rw [Nat.mul_pow, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ hV.2.2
    rw [← split_length p ms]
    omega

/-- Keep all m with d m⁶ ≥ 176 M⁶. -/
def separated (M : Nat) (ms : List Nat) :=
  ms.filter fun m => decide (176 * M^6 ≤ label m * m^6)

private theorem map_injective (ms : List Nat) (h : ms.Nodup)
    (hc : ∀ m ∈ ms, ∀ n ∈ ms, m < n → label m ≠ label n) : (ms.map label).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp h)
  intro m n hm hn he
  rcases Nat.lt_or_gt_of_ne he with ht|ht
  · exact hc m hm n hn ht
  · exact Ne.symm (hc n hn m hm ht)

theorem separated_nodup (ms : List Nat) (M : Nat) (h : ms.Nodup)
    (hr : ∀ m ∈ ms, Eligible m ∧ m ≤ M) : ((separated M ms).map label).Nodup := by
  apply map_injective _ (List.filter_sublist.nodup h)
  intro m hm n hn ht he
  have ⟨ha, hb⟩ := List.mem_filter.mp hm
  have hc := (hr m ha).1
  have ⟨hd, hu⟩ := hr n (List.mem_filter.mp hn).1
  have hv := label_rep hd.pos
  rw [← he] at hv
  have ⟨hp, hg⟩ := sextic_gap ht (label_rep hc.pos) hv
  have h₂ := Nat.le_of_dvd hp (even_det hc hd (label_rep hc.pos) hv)
  apply Nat.not_le_of_lt hg
  calc
    _ ≤ 4 * (176 * M^6) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hu _)
    _ ≤ 4 * (label m * m^6) := Nat.mul_le_mul_left _ (of_decide_eq_true hb)
    _ ≤ _ := by
      rw [← Nat.mul_assoc, Nat.mul_comm 4]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ 2))

/-- A finite estimate for every selection of eligible parameters. -/
theorem separated_count (ms : List Nat) (M T U : Nat) (h : ms.Nodup)
    (hr : ∀ m ∈ ms, Eligible m) (hu : 176 * M^6 ≤ U * T^6) :
    ms.length ≤ (separated M ms).length + (T+1)/3 + U/9 := by
  let p := fun m => decide (176 * M^6 ≤ label m * m^6)
  let bad := ms.filter fun m => !p m
  let small := fun m => decide (m < T)
  have hb : bad.Nodup := List.filter_sublist.nodup h
  have hs : (bad.filter small).length ≤ (T+1)/3 := by
    have aux (m : Nat) (hm : m ∈ bad.filter small) : (m%6 = 1 ∨ m%6 = 5) ∧ m < T := by
      obtain ⟨ha, ht⟩ := List.mem_filter.mp hm
      exact ⟨hr m (List.mem_filter.mp ha).1, of_decide_eq_true ht⟩
    apply length_by_injection _ _ (fun m => m/3) (List.filter_sublist.nodup hb)
    · intro m hm
      have := aux m hm
      omega
    · intro m hm n hn he
      have := aux m hm
      have := aux n hn
      omega
  have hl : 9*(bad.filter fun m => !small m).length ≤ U := by
    apply tail_count _ T U (List.filter_sublist.nodup hb)
    intro m hm
    obtain ⟨ha, ht⟩ := List.mem_filter.mp hm
    obtain ⟨hx, hy⟩ := List.mem_filter.mp ha
    simp [small] at ht
    simp [p] at hy
    exact ⟨hr m hx, ht, Nat.lt_of_lt_of_le hy hu⟩
  have hsplit : (separated M ms).length + bad.length = ms.length := split_length p ms
  have := split_length small bad
  omega

/-- For M ≤ B⁷, obtain distinct labels after losing at most B⁶ entries. -/
theorem global_count (ms : List Nat) (M B : Nat) (h : ms.Nodup)
    (hr : ∀ m ∈ ms, Eligible m ∧ m ≤ M) (hB : M ≤ B^7) :
    ((separated M ms).map label).Nodup ∧
    ms.length ≤ ((separated M ms).map label).length + B^6 := by
  refine ⟨separated_nodup ms M h hr, ?_⟩
  have hu : 176 * M^6 ≤ 3 * B^6 * (2 * B^6)^6 := by
    calc
      _ ≤ (3 * 2^6) * (B^7)^6 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hB _)
      _ = _ := by
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, show 7*6 = 6 + 6*6 from rfl,
          Nat.pow_add]
        ac_rfl
  have := separated_count ms M (2 * B^6) (3 * B^6) h (fun m hm => (hr m hm).1) hu
  rw [List.length_map]
  omega

/-! ## Two explicit progressions inside any finite cutoff -/

theorem Eligible.mul {a b : Nat} (ha : Eligible a) (hb : Eligible b) : Eligible (a*b) := by
  unfold Eligible at *
  rw [Nat.mul_mod]
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rw [ha, hb] <;> decide

theorem eligible_prod {ps : List Nat} (hp : ∀ p ∈ ps, Eligible p) : Eligible ps.prod := by
  induction ps with
  | nil => exact Or.inl rfl
  | cons p ps ih =>
    exact (hp p (by simp)).mul (ih (fun q hq => hp q (by simp [hq])))

theorem dvd_prod {ps : List Nat} {p : Nat} (hp : p ∈ ps) : p ∣ ps.prod := by
  induction ps with
  | nil => simp at hp
  | cons q ps ih =>
    rcases List.mem_cons.mp hp with rfl|h
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (ih h) _

/-- The integers congruent to ±1 modulo six in (6 lo, 6 hi]. -/
def blocks (lo hi : Nat) :=
  List.range' (6*lo+1) (hi-lo) 6 ++ List.range' (6*lo+5) (hi-lo) 6

theorem mem_blocks {t lo hi : Nat} :
    t ∈ blocks lo hi ↔ Eligible t ∧ 6*lo < t ∧ t ≤ 6*hi := by
  simp only [blocks, List.mem_append, List.mem_range', Eligible]
  constructor
  · rintro (⟨i, hi, he⟩|⟨i, hi, he⟩) <;> omega
  · rintro ⟨h, h₁, h₂⟩
    rcases h with h|h
    · exact Or.inl ⟨t/6 - lo, by omega, by omega⟩
    · exact Or.inr ⟨t/6 - lo, by omega, by omega⟩

private theorem blocks_nodup (lo hi : Nat) : (blocks lo hi).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨List.nodup_range' 6 (by decide), List.nodup_range' 6 (by decide), ?_⟩
  intro a ha b hb
  obtain ⟨i, _, _⟩ := List.mem_range'.mp ha
  obtain ⟨j, _, _⟩ := List.mem_range'.mp hb
  omega

def progression (q lo hi : Nat) := (blocks lo hi).map fun t => q*t

theorem progression_length (q lo hi : Nat) :
    ((progression q lo hi).map label).length = 2*(hi-lo) := by
  simp only [progression, blocks, List.length_map, List.length_append, List.length_range']
  omega

theorem progression_mem {m q lo hi : Nat} (hq : Eligible q) (h : m ∈ progression q lo hi) :
    Eligible m ∧ q ∣ m ∧ 6*q*lo < m ∧ m ≤ 6*q*hi := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
  obtain ⟨he, ha, hb⟩ := mem_blocks.mp ht
  rw [Nat.mul_comm 6 q, Nat.mul_assoc q 6, Nat.mul_assoc q 6]
  exact ⟨hq.mul he, Nat.dvd_mul_right _ _, Nat.mul_lt_mul_of_pos_left ha hq.pos,
    Nat.mul_le_mul_left _ hb⟩

theorem progression_nodup {q lo hi : Nat} (hq : Eligible q) (hr : 3*hi ≤ q*lo) :
    ((progression q lo hi).map label).Nodup := by
  apply map_injective
  · rw [progression, List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply List.Pairwise.imp _ (List.nodup_iff_pairwise_ne.mp (blocks_nodup lo hi))
    exact fun hn he => hn (Nat.eq_of_mul_eq_mul_left hq.pos he)
  intro m hm n hn ht
  obtain ⟨he, ha, hl, _⟩ := progression_mem hq hm
  obtain ⟨_, hb, _, hu⟩ := progression_mem hq hn
  apply distinct_multiples he.pos ht ha hb
  calc
    _ ≤ 3 * (6*q*hi) := Nat.mul_le_mul_left _ hu
    _ = 6*q*(3*hi) := by ac_rfl
    _ ≤ 6*q*(q*lo) := Nat.mul_le_mul_left _ hr
    _ = q*(6*q*lo) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_lt hl)

theorem label_bound {m M : Nat} (hm : Eligible m) (h : m ≤ M) :
    0 < label m ∧ label m % 4 = 3 ∧ label m < 823543 * M^6 := by
  have hu := label_rep hm.pos
  refine ⟨hu.positive.2.1, hu.mod_four hm, ?_⟩
  have := Nat.le_mul_of_pos_right (label m) (Nat.pow_pos hu.positive.2.2 : 0 < (scale m)^2)
  have := Nat.pow_le_pow_left h 6
  unfold Rep at hu
  omega

/-- Finite CRT count. The list ps need only consist of integers congruent to
    ±1 mod 6. For the application it lists the imposed primes. The count uses
    natural subtraction, so a very short interval can give an empty list. -/
theorem progression_up_to (ps : List Nat) (M : Nat) (hp : ∀ p ∈ ps, Eligible p) :
    let q := ps.prod
    let H := M / (6*q)
    let L := 3*H/q + 1
    let ms := progression q L H
    (ms.map label).Nodup ∧ (ms.map label).length = 2*(H-L) ∧
    ∀ m ∈ ms, Eligible m ∧ (∀ p ∈ ps, p ∣ m) ∧ m ≤ M ∧
      Squarefree (label m) ∧ label m % 4 = 3 ∧ label m < 823543 * M^6 := by
  intro q H L ms
  have hq := eligible_prod hp
  refine ⟨progression_nodup hq (Nat.le_of_lt (Nat.lt_mul_div_succ (3*H) hq.pos)),
    progression_length _ _ _, ?_⟩
  intro m hm
  obtain ⟨he, hd, _, hu⟩ := progression_mem hq hm
  have ht := Nat.le_trans hu (Nat.mul_div_le M (6*q))
  exact ⟨he, fun _ h => Nat.dvd_trans (dvd_prod h) hd, ht, label_squarefree he.pos,
    (label_bound he ht).2⟩

/-! ## An elementary primorial estimate and a finite target count -/

/-- Primality in terms of proper divisors. -/
def Prime (p : Nat) : Prop := 1 < p ∧ ∀ d : Nat, d < p → d ∣ p → d = 1

instance (p : Nat) : Decidable (Prime p) := by unfold Prime; infer_instance

private theorem Prime.coprime {p n : Nat} (hp : Prime p) (h : ¬p ∣ n) :
    Nat.Coprime p n := by
  have hd := Nat.gcd_dvd_left p n
  have ht : p.gcd n ≠ p := by
    intro he
    exact h (he ▸ Nat.gcd_dvd_right p n)
  exact hp.2 _ (Nat.lt_of_le_of_ne (Nat.le_of_dvd (by have := hp.1; omega) hd) ht) hd

private theorem Prime.coprime_small {p n : Nat} (hp : Prime p) (hn : 0 < n) (hlt : n < p) :
    Nat.Coprime p n := hp.coprime fun hd => Nat.not_le_of_gt hlt (Nat.le_of_dvd hn hd)

private def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fac n

private def binom : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | a+1, b+1 => binom a (b+1) + binom (a+1) b

private theorem fac_pos (a : Nat) : 0 < fac a := by
  induction a with
  | zero => exact Nat.zero_lt_one
  | succ a ih => exact Nat.mul_pos (Nat.succ_pos _) ih

private theorem binom_fac (a b : Nat) :
    binom a b * (fac a * fac b) = fac (a+b) := by
  induction a generalizing b with
  | zero => simp [binom, fac]
  | succ a ih =>
    induction b with
    | zero => simp [binom, fac]
    | succ b jh =>
      rw [binom, Nat.add_mul]
      calc
        _ = (a+1) * (binom a (b+1) * (fac a * fac (b+1))) +
            (b+1) * (binom (a+1) b * (fac (a+1) * fac b)) := by
              simp only [fac]; ac_rfl
        _ = (a+1) * fac (a+1+b) + (b+1) * fac (a+1+b) := by
              rw [ih, jh, show a+(b+1) = a+1+b by omega]
        _ = _ := by rw [← Nat.add_mul, ← Nat.add_assoc (a+1) b 1, fac]

private theorem binom_upper (a b : Nat) (h : 0 < a+b) :
    2 * binom a b ≤ 2^(a+b) := by
  induction a generalizing b with
  | zero =>
    rw [binom]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ 0+b from h)
  | succ a ih =>
    induction b with
    | zero =>
      rw [binom]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ a+1+0 from h)
    | succ b jh =>
      have h₁ := ih (b+1) (by omega)
      have h₂ := jh (by omega)
      rw [show a+(b+1) = a+1+b by omega] at h₁
      rw [binom, Nat.mul_add, ← Nat.add_assoc (a+1) b 1, Nat.two_pow_succ]
      exact Nat.add_le_add h₁ h₂

private theorem dvd_fac {p n : Nat} (hp : 0 < p) (hn : p ≤ n) : p ∣ fac n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fac]
    rcases Nat.eq_or_lt_of_le hn with he | ht
    · rw [he]; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (ih (by omega)) _

private theorem Prime.coprime_fac {p n : Nat} (hp : Prime p) (hn : n < p) :
    Nat.Coprime p (fac n) := by
  induction n with
  | zero => exact Nat.coprime_one_right _
  | succ n ih =>
    exact (hp.coprime_small (Nat.succ_pos _) hn).mul_right (ih (by omega))

private theorem Prime.dvd_binom {p a b : Nat} (hp : Prime p) (ha : a < p) (hb : b < p)
    (h : p ≤ a+b) : p ∣ binom a b := by
  apply ((hp.coprime_fac ha).mul_right (hp.coprime_fac hb)).dvd_of_dvd_mul_right
  rw [binom_fac]
  exact dvd_fac (by omega) h

private theorem prod_dvd {xs : List Nat} {n : Nat} (h : xs.Nodup)
    (hp : ∀ p ∈ xs, Prime p ∧ p ∣ n) : xs.prod ∣ n := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    have ⟨hne, ht⟩ := List.nodup_cons.mp h
    have ⟨hp₁, hp₂⟩ := hp p (by simp)
    have hr (q) (hq : q ∈ ps) := hp q (by simp [hq])
    have hc : Nat.Coprime p ps.prod := by
      clear h ht ih hp
      induction ps with
      | nil => exact Nat.coprime_one_right _
      | cons q qs jh =>
        have hne₁ : p ≠ q := fun he => hne (by simp [he])
        have hne₂ : p ∉ qs := fun hm => hne (by simp [hm])
        have hq := (hr q (by simp)).1
        refine Nat.Coprime.mul_right (hp₁.coprime ?_) (jh hne₂ (fun r h => hr r (by simp [h])))
        intro hd
        have hlt := Nat.lt_of_le_of_ne (Nat.le_of_dvd (by have := hq.1; omega) hd) hne₁
        have := hq.2 p hlt hd
        exact Nat.ne_of_gt hp₁.1 this
    exact hc.mul_dvd_of_dvd_of_dvd hp₂ (ih ht hr)

private theorem split_prod (f : Nat → Bool) (xs : List Nat) :
    xs.prod = (xs.filter f).prod * (xs.filter fun p => !f p).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hx : f x <;> simp only [List.filter_cons, hx, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ite_false, ite_true, List.prod_cons, ih] <;> ac_rfl

/-- Chebyshev's elementary upper bound, for any subcollection of primes. -/
theorem primorial_bound (y : Nat) (ps : List Nat) (h : ps.Nodup)
    (hp : ∀ p ∈ ps, Prime p ∧ p ≤ y) : ps.prod ≤ 4^y := by
  induction y using Nat.strongRecOn generalizing ps with
  | ind y ih =>
    by_cases he : ps = []
    · rw [he]; exact Nat.one_le_pow _ _ (by decide)
    have hy : 2 ≤ y := by
      obtain ⟨p, hm⟩ := List.exists_mem_of_ne_nil ps he
      exact Nat.le_trans (hp p hm).1.1 (hp p hm).2
    let a := (y+1)/2
    let b := y/2
    have hab : a+b = y ∧ b ≤ a ∧ a < y ∧ 2*a ≤ y+1 := by unfold a b; omega
    let f := fun p => decide (p ≤ a)
    have hl : (ps.filter f).prod ≤ 4^a := by
      apply ih a hab.2.2.1 _ (List.filter_sublist.nodup h)
      intro p hm
      obtain ⟨hx, hf⟩ := List.mem_filter.mp hm
      exact ⟨(hp p hx).1, of_decide_eq_true hf⟩
    have hr : (ps.filter fun p => !f p).prod ∣ binom a b := by
      apply prod_dvd (List.filter_sublist.nodup h)
      intro p hm
      obtain ⟨hx, hf⟩ := List.mem_filter.mp hm
      have ⟨hp₁, hp₂⟩ := hp p hx
      simp [f] at hf
      exact ⟨hp₁, hp₁.dvd_binom hf (by omega) (by omega)⟩
    have hb : 0 < binom a b := by
      have := fac_pos (a+b)
      rw [← binom_fac] at this
      exact Nat.pos_of_mul_pos_right this
    rw [split_prod f ps]
    apply Nat.le_of_mul_le_mul_left (c := 2) _ (by decide)
    calc
      _ ≤ 2 * (4^a * binom a b) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hl (Nat.le_of_dvd hb hr))
      _ = 4^a * (2 * binom a b) := Nat.mul_left_comm _ _ _
      _ ≤ 4^a * 2^(a+b) := Nat.mul_le_mul_left _ (binom_upper a b (by omega))
      _ = 2^(2*a+y) := by rw [hab.1, Nat.pow_add, Nat.pow_mul]
      _ ≤ 2^(2*y+1) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := by rw [Nat.pow_succ, Nat.pow_mul, Nat.mul_comm]

/-- All primes between 5 and y, inclusive. We can impose 7 as well. -/
def forcedPrimes (y : Nat) :=
  (List.range (y+1)).filter fun p => decide (5 ≤ p ∧ Prime p)

theorem mem_forced {p y : Nat} :
    p ∈ forcedPrimes y ↔ p ≤ y ∧ 5 ≤ p ∧ Prime p := by
  simp [forcedPrimes, Nat.lt_succ_iff]

theorem forced_bound (y : Nat) (hy : 3 ≤ y) : 6 * (forcedPrimes y).prod ≤ 4^y := by
  have h : (2 :: 3 :: forcedPrimes y).Nodup := by
    rw [List.nodup_cons, List.nodup_cons, List.mem_cons, mem_forced, mem_forced]
    exact ⟨by omega, by omega, List.filter_sublist.nodup List.nodup_range⟩
  have hp (p : Nat) (hm : p ∈ 2 :: 3 :: forcedPrimes y) : Prime p ∧ p ≤ y := by
    simp only [List.mem_cons, mem_forced] at hm
    rcases hm with rfl|rfl|⟨ha, _, hb⟩
    · exact ⟨by decide, by omega⟩
    · exact ⟨by decide, by omega⟩
    · exact ⟨hb, ha⟩
  have := primorial_bound y _ h hp
  rw [List.prod_cons, List.prod_cons, ← Nat.mul_assoc] at this
  exact this

private theorem Prime.eligible {p : Nat} (hp : Prime p) (hl : 5 ≤ p) : Eligible p := by
  have h₂ : ¬2 ∣ p := fun hd => (by decide : 2 ≠ 1) (hp.2 2 (by omega) hd)
  have h₃ : ¬3 ∣ p := fun hd => (by decide : 3 ≠ 1) (hp.2 3 (by omega) hd)
  unfold Eligible
  omega

/-- A finite lower bound with the prime cutoff and target count as inputs.
    The output lists representatives, and the labels have no repetitions. -/
theorem delayed_labels (y M N : Nat) (hy : 7 ≤ y) (hM : 4^y * (N+2) ≤ M) :
    ∃ ms : List Nat, (ms.map label).Nodup ∧ N ≤ (ms.map label).length ∧
      ∀ m ∈ ms, Eligible m ∧ (∀ p, Prime p → 5 ≤ p → p ≤ y → p ∣ m) ∧
        m ≤ M ∧ Squarefree (label m) ∧ label m % 4 = 3 ∧ label m < 823543 * M^6 := by
  let ps := forcedPrimes y
  let q := ps.prod
  let H := M / (6*q)
  let L := 3*H/q + 1
  have hp (p : Nat) (hm : p ∈ ps) : Eligible p := by
    have ⟨_, hl, hpr⟩ := mem_forced.mp hm
    exact hpr.eligible hl
  have hq : 7 ≤ q := Nat.le_of_dvd (eligible_prod hp).pos
    (dvd_prod (mem_forced.mpr ⟨hy, by decide, by decide⟩))
  have hb : 6*q ≤ 4^y := forced_bound y (by omega)
  have hH : N+2 ≤ H := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 6*q)).mpr
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_right _ hb) hM
  have hL : 2*L ≤ H+2 := by
    have h₁ := Nat.mul_le_mul_right (3*H/q) hq
    have h₂ := Nat.mul_div_le (3*H) q
    unfold L
    omega
  have ⟨hd, he, hr⟩ := progression_up_to ps M hp
  refine ⟨progression q L H, hd, ?_, ?_⟩
  · change ((progression q L H).map label).length = 2*(H-L) at he
    omega
  · intro m hm
    have ⟨ha, hdiv, ht⟩ := hr m hm
    exact ⟨ha, fun p hpr hl hu => hdiv p (mem_forced.mpr ⟨hu, hl, hpr⟩), ht⟩

end DelayedMismatch
