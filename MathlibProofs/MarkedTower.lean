import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Schreier
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Imposing splitting on a pro-2 tower

The arguments use actual subgroups and continuous homomorphisms. We keep
continuity explicit on unbundled group homomorphisms. All groups live in Type.
The final arithmetic and presentation hypotheses are propositions, with no axioms.
-/

namespace MarkedTower

open Function Subgroup

variable {G H D : Type} [Group G] [Group H] [Group D]
variable [TopologicalSpace G] [IsTopologicalGroup G]
variable [TopologicalSpace H] [IsTopologicalGroup H]
variable {ι : Type} {n d r k : ℕ}

/-! ## Closed normal generation and splitting -/

/-- Topological normal generation, allowing arbitrary index sets. -/
def relations (a : ι → G) : Subgroup G :=
  (normalClosure (Set.range a)).topologicalClosure

instance relations_normal (a : ι → G) : (relations a).Normal :=
  is_normal_topologicalClosure _

instance relations_closed (a : ι → G) : IsClosed (relations a : Set G) :=
  isClosed_topologicalClosure _

theorem mem_relations (a : ι → G) (i : ι) : a i ∈ relations a :=
  le_topologicalClosure _ (subset_normalClosure (Set.mem_range_self i))

theorem relations_le_iff (a : ι → G) {K : Subgroup G} [K.Normal]
    (hK : IsClosed (K : Set G)) :
    relations a ≤ K ↔ ∀ i, a i ∈ K := by
  refine ⟨fun h i => h (mem_relations a i), fun h => ?_⟩
  apply topologicalClosure_minimal _ _ hK
  exact normalClosure_le_normal (Set.range_subset_iff.mpr h)

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem closed_ker [T1Space H] {f : G →* H} (hf : Continuous f) :
    IsClosed (f.ker : Set G) :=
  isClosed_singleton.preimage hf

omit [IsTopologicalGroup H] in
theorem kill_iff [T1Space H] (a : ι → G) {f : G →* H} (hf : Continuous f) :
    relations a ≤ f.ker ↔ ∀ i, f (a i) = 1 :=
  relations_le_iff a (closed_ker hf)

abbrev Marked (a : ι → G) := G ⧸ relations a

/-- The quotient map killing the specified Frobenius representatives. -/
def project (a : ι → G) : G →* Marked a := QuotientGroup.mk' _

theorem project_continuous (a : ι → G) : Continuous (project a) :=
  QuotientGroup.continuous_mk

theorem project_surjective (a : ι → G) : Surjective (project a) :=
  QuotientGroup.mk'_surjective _

@[simp] theorem project_ker (a : ι → G) : (project a).ker = relations a :=
  QuotientGroup.ker_mk' _

@[simp] theorem project_kills (a : ι → G) (i : ι) : project a (a i) = 1 := by
  change a i ∈ (project a).ker
  rw [project_ker]
  exact mem_relations a i

/-- The whole topologically cyclic decomposition group dies. -/
theorem splits (a : ι → G) (i : ι) :
    (zpowers (a i)).topologicalClosure ≤ (project a).ker := by
  rw [project_ker]
  exact topologicalClosure_minimal _ (zpowers_le.mpr (mem_relations a i)) (relations_closed a)

omit [IsTopologicalGroup H] in
/-- The universal property with the quotient topology. -/
theorem descends_iff [T1Space H] (a : ι → G) {f : G →* H} (hf : Continuous f) :
    (∃! u : Marked a →* H, Continuous u ∧ u.comp (project a) = f) ↔
      ∀ i, f (a i) = 1 := by
  constructor
  · rintro ⟨u, ⟨_, rfl⟩, _⟩ i
    simp
  · intro h
    let u := QuotientGroup.lift _ f ((kill_iff a hf).mpr h)
    refine ⟨u, ⟨?_, rfl⟩, ?_⟩
    · exact (QuotientGroup.isQuotientMap_mk (relations a)).continuous_iff.mpr hf
    · rintro v ⟨_, hv⟩
      apply QuotientGroup.monoidHom_ext
      exact hv

omit [IsTopologicalGroup H] in
theorem survives [T1Space H] (a : ι → G) {f : G →* H} (hf : Continuous f)
    (hs : Surjective f) (h : ∀ i, f (a i) = 1) :
    ∃ u : Marked a →* H, Continuous u ∧ Surjective u ∧ u.comp (project a) = f := by
  obtain ⟨u, ⟨hu, e⟩, _⟩ := (descends_iff a hf).mpr h
  refine ⟨u, hu, ?_, e⟩
  intro y
  obtain ⟨x, rfl⟩ := hs y
  exact ⟨project a x, DFunLike.congr_fun e x⟩

/-- Conjugating any number of representatives has no effect on the relations. -/
theorem relations_conjugate (a t : ι → G) :
    relations (fun i => t i * a i * (t i)⁻¹) = relations a := by
  let b := fun i => t i * a i * (t i)⁻¹
  apply le_antisymm
  · exact (relations_le_iff _ (relations_closed a)).mpr fun i =>
      Normal.conj_mem (relations_normal a) _ (mem_relations a i) (t i)
  · apply (relations_le_iff a (relations_closed b)).mpr
    intro i
    have h := Normal.conj_mem (relations_normal b) _ (mem_relations b i) (t i)⁻¹
    simpa [b, mul_assoc] using h

/-! ## The elementary quotient at 2 -/

/-- A group of exponent dividing two, including the trivial group. -/
def Elementary (D : Type) [Group D] : Prop := ∀ x : D, x ^ 2 = 1

theorem Elementary.comm (h : Elementary D) (x y : D) : x * y = y * x := by
  have hi (z : D) : z⁻¹ = z := inv_eq_of_mul_eq_one_right (by simpa [sq] using h z)
  calc
    x * y = (x * y)⁻¹ := (hi _).symm
    _ = y * x := by rw [mul_inv_rev, hi y, hi x]

/-- The closed mod-2 Frattini subgroup. Squares suffice since groups of
exponent dividing two are abelian. The pro-2 generator criterion is proved below. -/
abbrev phi (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :=
  relations (fun g : G => g ^ 2)

abbrev ElementaryQuotient (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :=
  G ⧸ phi G

abbrev reduce (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :=
  project (fun g : G => g ^ 2)

theorem elementary_reduce (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Elementary (ElementaryQuotient G) := by
  intro x
  obtain ⟨g, rfl⟩ := project_surjective _ x
  rw [← map_pow]
  exact project_kills _ _

omit [IsTopologicalGroup H] in
theorem phi_le_ker [T1Space H] {f : G →* H} (hf : Continuous f) (he : Elementary H) :
    phi G ≤ f.ker := by
  apply (kill_iff _ hf).mpr
  intro g
  rw [map_pow]
  exact he _

theorem commutator_le_phi (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    _root_.commutator G ≤ phi G := by
  rw [← show (reduce G).ker = phi G from project_ker _]
  rw [_root_.commutator_def, Subgroup.commutator_le]
  intro x _ y _
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  exact (elementary_reduce G).comm _ _

omit [IsTopologicalGroup H] in
theorem elementary_survives [T1Space H] {a : ι → G} (ha : ∀ i, a i ∈ phi G)
    {f : G →* H} (hf : Continuous f) (he : Elementary H) (hs : Surjective f) :
    ∃ u : Marked a →* H, Continuous u ∧ Surjective u ∧ u.comp (project a) = f :=
  survives a hf hs fun i => phi_le_ker hf he (ha i)

omit [IsTopologicalGroup H] in
/-- Pullback is a bijection on continuous homomorphisms into any Hausdorff
elementary group, in particular on quadratic characters. -/
theorem character_bijective [T1Space H] {a : ι → G} (ha : ∀ i, a i ∈ phi G)
    (he : Elementary H) :
    Bijective (fun u : {u : Marked a →* H // Continuous u} =>
      (⟨u.val.comp (project a), u.property.comp (project_continuous a)⟩ :
        {f : G →* H // Continuous f})) := by
  constructor
  · intro u v huv
    apply Subtype.ext
    apply QuotientGroup.monoidHom_ext
    exact congrArg Subtype.val huv
  · rintro ⟨f, hf⟩
    obtain ⟨u, ⟨hu, e⟩, _⟩ :=
      (descends_iff a hf).mpr fun i => phi_le_ker hf he (ha i)
    exact ⟨⟨u, hu⟩, Subtype.ext e⟩

/-- Closed normal generation commutes with a continuous surjection from
a compact group to a Hausdorff group. -/
theorem map_relations [CompactSpace G] [T2Space H] (a : ι → G)
    {f : G →* H} (hf : Continuous f) (hs : Surjective f) :
    (relations a).map f = relations (f ∘ a) := by
  have := (relations_normal a).map f hs
  apply le_antisymm
  · rw [map_le_iff_le_comap]
    apply (relations_le_iff a ((relations_closed (f ∘ a)).preimage hf)).mpr
    exact fun i => mem_relations (f ∘ a) i
  · have hc : IsClosed ((relations a).map f : Set H) :=
      ((relations_closed a).isCompact.image hf).isClosed
    exact (relations_le_iff _ hc).mpr fun i => ⟨a i, mem_relations a i, rfl⟩

theorem map_phi [CompactSpace G] [T2Space H] {f : G →* H}
    (hf : Continuous f) (hs : Surjective f) : (phi G).map f = phi H := by
  rw [phi, map_relations _ hf hs]
  have e : Set.range (f ∘ fun x : G => x ^ 2) = Set.range (fun x : H => x ^ 2) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨f x, (map_pow f x 2).symm⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨x, rfl⟩ := hs z
      exact ⟨x, map_pow f x 2⟩
  unfold phi relations
  rw [e]

theorem comap_phi_marked [CompactSpace G] {a : ι → G} (ha : ∀ i, a i ∈ phi G) :
    (phi (Marked a)).comap (project a) = phi G := by
  rw [← map_phi (project_continuous a) (project_surjective a)]
  apply comap_map_eq_self
  rw [project_ker]
  exact (relations_le_iff a (relations_closed _)).mpr ha

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
/-- A quotient map with kernel K identifies the quotient by K with its target.
Continuity in both directions can be tested on the original group. -/
theorem quotient_equiv_of_ker {f : G →* H} (hf : Topology.IsQuotientMap f)
    {K : Subgroup G} [K.Normal] (hk : K = f.ker) :
    ∃ e : G ⧸ K ≃* H, Continuous e ∧ Continuous e.symm ∧
      ∀ g, e (QuotientGroup.mk' K g) = f g := by
  let e := QuotientGroup.liftEquiv K hf.surjective hk
  refine ⟨e, (QuotientGroup.isQuotientMap_mk K).continuous_iff.mpr hf.continuous,
    hf.continuous_iff.mpr ?_, fun _ => rfl⟩
  have eq : e.symm ∘ f = QuotientGroup.mk' K :=
    funext fun g => e.symm_apply_apply (QuotientGroup.mk' K g)
  rw [eq]
  exact QuotientGroup.continuous_mk

/-- The natural homomorphism on elementary quotients is an isomorphism.
Its value on a reduced representative is fixed by the commuting square. -/
theorem elementary_equiv [CompactSpace G] {a : ι → G} (ha : ∀ i, a i ∈ phi G) :
    ∃ e : ElementaryQuotient G ≃* ElementaryQuotient (Marked a),
      Continuous e ∧ Continuous e.symm ∧
      ∀ g, e (reduce G g) = reduce (Marked a) (project a g) := by
  let f := (reduce (Marked a)).comp (project a)
  have hq : Topology.IsQuotientMap f :=
    (QuotientGroup.isQuotientMap_mk (phi (Marked a))).comp
      (QuotientGroup.isQuotientMap_mk (relations a))
  have hk : phi G = f.ker := by
    change phi G = ((reduce (Marked a)).ker).comap (project a)
    rw [show (reduce (Marked a)).ker = phi (Marked a) from project_ker _, comap_phi_marked ha]
  exact quotient_equiv_of_ker hq hk

/-! ## Finite continuous quotients and the pro-2 generator criterion -/

/-- For a profinite group, all finite continuous quotients are 2-groups.
Open kernel expresses continuity to a finite discrete group. -/
def TwoQuotients (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ {D : Type} [Group D] [Finite D] (f : G →* D),
    IsOpen (f.ker : Set G) → Surjective f → IsPGroup 2 D

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem TwoQuotients.of_surjective (h : TwoQuotients G) {f : G →* H}
    (hf : Continuous f) (hs : Surjective f) : TwoQuotients H :=
  fun {_} _ _ u hu su => h (u.comp f) (hu.preimage hf) (su.comp hs)

omit [IsTopologicalGroup G] in
theorem TwoQuotients.finite [T1Space G] [Finite G] (h : TwoQuotients G) : IsPGroup 2 G :=
  h (MonoidHom.id G) (isOpen_discrete _) surjective_id

theorem TwoQuotients.marked (h : TwoQuotients G) (a : ι → G) :
    TwoQuotients (Marked a) :=
  h.of_surjective (project_continuous a) (project_surjective a)

/-- The closed normal quotient is again totally disconnected. -/
theorem quotient_totallyDisconnected [CompactSpace G] [TotallyDisconnectedSpace G]
    (M : Subgroup G) [M.Normal] [IsClosed (M : Set G)] :
    TotallyDisconnectedSpace (G ⧸ M) := by
  let q := QuotientGroup.mk' M
  have hq : Continuous q := QuotientGroup.continuous_mk
  suffices TotallySeparatedSpace (G ⧸ M) from inferInstance
  rw [totallySeparatedSpace_iff_exists_isClopen]
  intro x y hxy
  let V := ({x⁻¹ * y} : Set (G ⧸ M))ᶜ
  have ho : IsOpen V := isClosed_singleton.isOpen_compl
  have h1 : q 1 ∈ V := by
    rw [map_one]
    change 1 ≠ x⁻¹ * y
    exact fun he => hxy (inv_mul_eq_one.mp he.symm)
  obtain ⟨N, hn⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (ho.preimage hq) h1
  let K := N.toSubgroup.map q
  have hK : IsOpen (K : Set (G ⧸ M)) :=
    QuotientGroup.isOpenMap_coe _ N.toOpenSubgroup.isOpen
  have hcl : IsClopen (K : Set (G ⧸ M)) := ⟨K.isClosed_of_isOpen hK, hK⟩
  refine ⟨_, hcl.preimage (continuous_const.mul continuous_id : Continuous
    (fun z : G ⧸ M => x⁻¹ * z)), ?_, ?_⟩
  · change x⁻¹ * x ∈ K
    rw [inv_mul_cancel]
    exact K.one_mem
  · rintro ⟨z, hz, he⟩
    exact hn hz he

theorem marked_totallyDisconnected [CompactSpace G] [TotallyDisconnectedSpace G]
    (a : ι → G) : TotallyDisconnectedSpace (Marked a) :=
  quotient_totallyDisconnected (relations a)

theorem coatom_index_two [Finite D] (hD : IsPGroup 2 D) {M : Subgroup D}
    (hM : IsCoatom M) : M.index = 2 := by
  have := hD.isNilpotent
  have : M.Normal :=
    NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
  have hQ := hD.to_quotient M
  have := hQ.isNilpotent
  have dv : 2 ∣ Nat.card (D ⧸ M) := hQ.card_eq_or_dvd.resolve_left (by
    rw [← index_eq_card, index_eq_one]
    exact hM.1)
  obtain ⟨J, hJ, _⟩ := Group.IsNilpotent.exists_normal_index_eq_of_dvd_card dv
  let p := QuotientGroup.mk' M
  have hi : (J.comap p).index = 2 :=
    (index_comap_of_surjective J (QuotientGroup.mk'_surjective M)).trans hJ
  have le : M ≤ J.comap p := by
    intro x hx
    change p x ∈ J
    rw [show p x = 1 from (QuotientGroup.eq_one_iff _).mpr hx]
    exact J.one_mem
  rcases le.eq_or_lt with e | lt
  · exact congrArg Subgroup.index e |>.trans hi
  · rw [hM.2 _ lt, index_top] at hi
    contradiction

theorem coatom_sq [Finite D] (hD : IsPGroup 2 D) {M : Subgroup D}
    (hM : IsCoatom M) (x : D) : x ^ 2 ∈ M := by
  have := hD.isNilpotent
  have : M.Normal :=
    NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
  have hc : Nat.card (D ⧸ M) = 2 := M.index_eq_card.symm.trans (coatom_index_two hD hM)
  have hp := pow_card_eq_one' (x := QuotientGroup.mk' M x)
  rw [hc, ← map_pow] at hp
  exact (QuotientGroup.eq_one_iff _).mp hp

/-- A proper open subgroup is contained in the inverse image of a maximal
subgroup of a finite 2-group. This inverse image contains all squares. -/
theorem open_nongenerating [CompactSpace G] (hG : TwoQuotients G)
    (U : Subgroup G) (ho : IsOpen (U : Set G)) (hu : U ⊔ phi G = ⊤) :
    U = ⊤ := by
  have : Finite (G ⧸ U) := U.quotient_finite_of_isOpen ho
  have : U.FiniteIndex := U.finiteIndex_of_finite_quotient
  let N := U.normalCore
  have hn : IsOpen (N : Set G) :=
    N.isOpen_of_isClosed_of_finiteIndex (U.normalCore_isClosed (U.isClosed_of_isOpen ho))
  let p := QuotientGroup.mk' N
  have : Finite (G ⧸ N) := N.quotient_finite_of_isOpen hn
  have ps : Surjective p := QuotientGroup.mk'_surjective _
  have pk : p.ker = N := QuotientGroup.ker_mk' _
  have p2 := hG p (by rwa [pk]) ps
  rcases eq_top_or_exists_le_coatom (U.map p) with ht | ⟨M, hm, le⟩
  · have := comap_map_eq_self (show p.ker ≤ U from pk.le.trans U.normalCore_le)
    rwa [ht, comap_top, eq_comm] at this
  · have : Group.IsNilpotent (G ⧸ N) := p2.isNilpotent
    have : M.Normal := NormalizerCondition.normal_of_coatom M
      Group.normalizerCondition_of_isNilpotent hm
    have hc : IsClosed (M.comap p : Set G) := by
      apply isClosed_of_isOpen
      exact isOpen_mono (show p.ker ≤ M.comap p from M.ker_le_comap p) (by rwa [pk])
    have sub : phi G ≤ M.comap p := by
      apply (relations_le_iff _ hc).mpr
      intro x
      change p (x ^ 2) ∈ M
      rw [map_pow]
      exact coatom_sq p2 hm _
    have htop : ⊤ ≤ M.comap p := hu.ge.trans (sup_le (map_le_iff_le_comap.mp le) sub)
    have e := map_comap_eq_self_of_surjective ps M
    rw [top_unique htop, map_top_of_surjective p ps] at e
    exact (hm.1 e.symm).elim

/-- The pro-2 Frattini argument for closed subgroups. -/
theorem phi_nongenerating [CompactSpace G] [TotallyDisconnectedSpace G]
    (hG : TwoQuotients G) (K : Subgroup G) (hc : IsClosed (K : Set G))
    (h : K ⊔ phi G = ⊤) : K = ⊤ := by
  apply top_unique
  have e := ProfiniteGrp.closedSubgroup_eq_sInf_open (⟨K, hc⟩ : ClosedSubgroup G)
  change K = _ at e
  rw [e]
  refine le_sInf fun U hU => ?_
  have hu : U ⊔ phi G = ⊤ := top_unique (h.ge.trans (sup_le_sup_right hU.2 (phi G)))
  exact (open_nongenerating hG U hU.1 hu).ge

/-- Topological generation by a family, with its indexing retained. -/
def Generates (a : ι → G) : Prop :=
  (Subgroup.closure (Set.range a)).topologicalClosure = ⊤

/-- A minimum among sizes of finite topologically generating tuples. -/
def ExactRank (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (d : ℕ) : Prop :=
  (∃ a : Fin d → G, Generates a) ∧
  ∀ {m : ℕ} (a : Fin m → G), Generates a → d ≤ m

theorem Generates.map {a : ι → G} (ha : Generates a)
    {f : G →* H} (hf : Continuous f) (hs : Surjective f) : Generates (f ∘ a) := by
  unfold Generates
  rw [Set.range_comp, ← MonoidHom.map_closure]
  exact DenseRange.topologicalClosure_map_subgroup hf hs.denseRange ha

theorem Generates.finite_map [Finite H] [T1Space H] {a : ι → G} (ha : Generates a)
    {f : G →* H} (hf : Continuous f) (hs : Surjective f) :
    Subgroup.closure (Set.range (f ∘ a)) = ⊤ := by
  let L := Subgroup.closure (Set.range (f ∘ a))
  have h : L.topologicalClosure = ⊤ := ha.map hf hs
  exact top_unique (h.ge.trans (L.topologicalClosure_minimal le_rfl
    (Set.toFinite (L : Set H)).isClosed))

/-- Burnside's basis criterion using any realization of the elementary quotient. -/
theorem generates_iff [CompactSpace G] [TotallyDisconnectedSpace G] [Finite H] [T1Space H]
    (hG : TwoQuotients G) {f : G →* H} (hf : Continuous f) (hs : Surjective f)
    (hk : f.ker = phi G) (a : ι → G) :
    Generates a ↔ Subgroup.closure (Set.range (f ∘ a)) = ⊤ := by
  refine ⟨fun ha => ha.finite_map hf hs, fun h => ?_⟩
  rw [Set.range_comp, ← MonoidHom.map_closure] at h
  let K := Subgroup.closure (Set.range a)
  have e : K ⊔ phi G = ⊤ := by
    rw [← hk, ← comap_map_eq, h, comap_top]
  exact phi_nongenerating hG K.topologicalClosure (isClosed_topologicalClosure _)
    (top_unique (e.ge.trans (sup_le_sup_right K.le_topologicalClosure _)))

/-! ## Counting generators without an assumed rank for the marked group -/

/-- Starting at any subgroup of index at most $2^n$, one can reach the
whole finite group by adding at most $n$ elements, padding with identities. -/
theorem extend_generators [Finite D] (K : Subgroup D) (hi : K.index ≤ 2 ^ n) :
    ∃ a : Fin n → D, K ⊔ Subgroup.closure (Set.range a) = ⊤ := by
  induction n generalizing K with
  | zero =>
    have hp : 0 < K.index := Nat.pos_of_ne_zero FiniteIndex.index_ne_zero
    have ht : K = ⊤ := index_eq_one.mp (by
      rw [pow_zero] at hi
      omega)
    exact ⟨fun _ => 1, by rw [ht, top_sup_eq]⟩
  | succ n ih =>
    by_cases ht : K = ⊤
    · exact ⟨fun _ => 1, by rw [ht, top_sup_eq]⟩
    obtain ⟨x, hx⟩ : ∃ x : D, x ∉ K := by
      by_contra! h
      exact ht ((Subgroup.eq_top_iff' K).mpr h)
    let L := K ⊔ Subgroup.closure {x}
    have hxL : x ∈ L := Subgroup.mem_sup_right (subset_closure (Set.mem_singleton x))
    have hkl : K ≤ L := le_sup_left
    have he := relIndex_mul_index hkl
    have hr : K.relIndex L ≠ 1 := fun e => hx (relIndex_eq_one.mp e hxL)
    have hk : K.index ≠ 0 := FiniteIndex.index_ne_zero
    have hp : K.relIndex L ≠ 0 := fun e => hk (by rw [← he, e, zero_mul])
    have hb := Nat.mul_le_mul_right L.index (show 2 ≤ K.relIndex L by omega)
    rw [he] at hb
    rw [pow_succ] at hi
    obtain ⟨a, ha⟩ := ih L (by omega)
    refine ⟨Fin.cons x a, top_unique (ha.ge.trans (sup_le (sup_le le_sup_left ?_) ?_))⟩
    · apply le_trans _ le_sup_right
      apply Subgroup.closure_mono
      exact Set.singleton_subset_iff.mpr ⟨0, by simp⟩
    · apply le_trans _ le_sup_right
      apply Subgroup.closure_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨i.succ, by simp⟩

theorem small_generating_tuple [Finite D] (hc : Nat.card D ≤ 2 ^ n) :
    ∃ a : Fin n → D, Subgroup.closure (Set.range a) = ⊤ := by
  obtain ⟨a, h⟩ := extend_generators (n := n) (⊥ : Subgroup D) (by simpa using hc)
  exact ⟨a, by simpa using h⟩

theorem elementary_card_bound [Finite D] (he : Elementary D) (a : Fin n → D)
    (ha : Subgroup.closure (Set.range a) = ⊤) : Nat.card D ≤ 2 ^ n := by
  classical
  let : CommGroup D := { ‹Group D› with mul_comm := he.comm }
  have hr : Group.rank D ≤ n := by
    have h : Subgroup.closure (↑(Finset.univ.image a) : Set D) = ⊤ := by
      simpa using ha
    exact (Group.rank_le h).trans (Finset.card_image_le.trans (by simp))
  exact (Nat.le_of_dvd (by positivity) (card_dvd_exponent_pow_rank' D he)).trans
    (Nat.pow_le_pow_right (by decide) hr)

/-- Both a lower bound against *all* generating tuples and a lifted tuple. -/
theorem rank_from_elementary [CompactSpace G] [TotallyDisconnectedSpace G]
    [Finite H] [T1Space H] (hG : TwoQuotients G) {f : G →* H}
    (hf : Continuous f) (hs : Surjective f) (hk : f.ker = phi G)
    (he : Elementary H) (hc : Nat.card H = 2 ^ d) : ExactRank G d := by
  constructor
  · obtain ⟨a, ha⟩ := small_generating_tuple hc.le
    choose t ht using fun i => hs (a i)
    refine ⟨t, (generates_iff hG hf hs hk _).mpr ?_⟩
    rwa [show f ∘ t = a from funext ht]
  · intro m a ha
    have hb := elementary_card_bound he _ (ha.finite_map hf hs)
    rw [hc] at hb
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hb

/-- This preservation statement does not require counting the elementary quotient.
Any lift of generators of the marked group generates the original group. -/
theorem generates_marked_iff [CompactSpace G] [TotallyDisconnectedSpace G]
    (hG : TwoQuotients G) {a : ι → G} (ha : ∀ i, a i ∈ phi G)
    {κ : Type} (t : κ → G) :
    Generates (project a ∘ t) ↔ Generates t := by
  refine ⟨fun ht => ?_, fun ht => ht.map (project_continuous a) (project_surjective a)⟩
  let K := (Subgroup.closure (Set.range t)).topologicalClosure
  have hc : IsClosed (K : Set G) := isClosed_topologicalClosure _
  have hi : IsClosed (K.map (project a) : Set (Marked a)) :=
    (hc.isCompact.image (project_continuous a)).isClosed
  have htop : K.map (project a) = ⊤ := by
    unfold Generates at ht
    rw [Set.range_comp, ← MonoidHom.map_closure] at ht
    exact top_unique (ht.ge.trans (topologicalClosure_minimal _
      (map_mono (le_topologicalClosure _)) hi))
  have hu : K ⊔ (project a).ker = ⊤ := by rw [← comap_map_eq, htop, comap_top]
  have hk : (project a).ker ≤ phi G := by
    rw [project_ker]
    exact (relations_le_iff _ (relations_closed _)).mpr ha
  exact phi_nongenerating hG K hc (top_unique (hu.ge.trans (sup_le_sup_left hk _)))

theorem ExactRank.marked [CompactSpace G] [TotallyDisconnectedSpace G]
    (hd : ExactRank G d) (hG : TwoQuotients G) {a : ι → G} (ha : ∀ i, a i ∈ phi G) :
    ExactRank (Marked a) d := by
  obtain ⟨⟨t, ht⟩, hmin⟩ := hd
  refine ⟨⟨_, ht.map (project_continuous a) (project_surjective a)⟩, ?_⟩
  intro m v hv
  choose u hu using fun i => project_surjective a (v i)
  apply hmin u
  apply (generates_marked_iff hG ha u).mp
  rwa [show project a ∘ u = v from funext hu]

/-! ## Class group and genus field comparison -/

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem index_of_epi {f : G →* D} (hs : Surjective f) : f.ker.index = Nat.card D := by
  rw [index_ker, MonoidHom.range_eq_top.mpr hs, card_top]

section ClassGroup

variable {C : Type} [CommGroup C] [Finite C]

abbrev squares (C : Type) [CommGroup C] := powMonoidHom (α := C) 2

/-- The quotient by squares and the kernel of squaring have equal size. -/
theorem square_index (C : Type) [CommGroup C] [Finite C] :
    (squares C).range.index = Nat.card (squares C).ker := by
  let s := squares C
  have h := s.ker.card_mul_index
  rw [index_ker] at h
  exact Nat.eq_of_mul_eq_mul_left (show 0 < Nat.card s.range from Nat.card_pos)
    (s.range.card_mul_index.trans ((mul_comm _ _).trans h).symm)

/-- Every elementary quotient of a finite abelian group is bounded by its
two-torsion. The target need not have been declared finite. -/
theorem class_bound {v : C →* D} (hv : Surjective v) (he : Elementary D) :
    Nat.card D ≤ Nat.card (squares C).ker := by
  have h : (squares C).range ≤ v.ker := by
    rintro _ ⟨c, rfl⟩
    change v (c ^ 2) = 1
    rw [map_pow]
    exact he _
  rw [← index_of_epi hv, ← square_index]
  exact index_antitone h

/-- One can supply ramified classes instead of the numerical two-torsion
bound. Here the last class is redundant by the principal product relation. -/
theorem ramified_bound (c : Fin d → C) (last : C)
    (ht : ∀ i, c i ^ 2 = 1) (hp : (∏ i, c i) * last = 1)
    (hg : ∀ x : C, x ^ 2 = 1 → x ∈ Subgroup.closure (insert last (Set.range c))) :
    Nat.card (squares C).ker ≤ 2 ^ d := by
  let K := (squares C).ker
  let a : Fin d → K := fun i => ⟨c i, ht i⟩
  have he : Elementary K := fun x => Subtype.ext (show (x : C) ^ 2 = 1 from x.property)
  apply elementary_card_bound he a
  let L := Subgroup.closure (Set.range a)
  have hl : ∀ i, c i ∈ L.map K.subtype :=
    fun i => ⟨a i, subset_closure (Set.mem_range_self i), rfl⟩
  have hlast : last ∈ L.map K.subtype := by
    rw [← inv_eq_of_mul_eq_one_right hp]
    exact inv_mem (prod_mem fun i _ => hl i)
  have hsub : Subgroup.closure (insert last (Set.range c)) ≤ L.map K.subtype := by
    rw [Subgroup.closure_le]
    exact Set.insert_subset hlast (Set.range_subset_iff.mpr hl)
  apply (Subgroup.eq_top_iff' L).mpr
  intro x
  obtain ⟨y, hy, e⟩ := hsub (hg x x.property)
  exact (show y = x from Subtype.ext e) ▸ hy

omit [IsTopologicalGroup H] in
/-- The class field theory input used here is an epimorphism from the
finite class group to the universal elementary quotient. The genus field
supplies a separate continuous elementary quotient of the claimed size. -/
theorem genus_kernel [Finite H] [T1Space H] {v : C →* ElementaryQuotient G}
    (hv : Surjective v) (ht : Nat.card (squares C).ker ≤ 2 ^ d)
    {f : G →* H} (hf : Continuous f) (hs : Surjective f)
    (he : Elementary H) (hc : Nat.card H = 2 ^ d) : f.ker = phi G := by
  have : Finite (ElementaryQuotient G) := Finite.of_surjective v hv
  have : (phi G).FiniteIndex := (phi G).finiteIndex_of_finite_quotient
  have hb : (phi G).index ≤ f.ker.index := by
    rw [index_eq_card, index_of_epi hs, hc]
    exact (class_bound hv (elementary_reduce G)).trans ht
  exact ((phi_le_ker hf he).eq_or_lt.resolve_right
    (fun lt => (index_strictAnti lt).not_ge hb)).symm

/-- Class field theory can instead be used only for finite elementary
extensions. The epimorphism is allowed to depend on the open subgroup. -/
def FiniteClassInput (G C : Type) [Group G] [TopologicalSpace G] [CommGroup C] : Prop :=
  ∀ (K : Subgroup G) [K.Normal], IsOpen (K : Set G) → Elementary (G ⧸ K) →
    ∃ v : C →* G ⧸ K, Surjective v

theorem elementary_quotient_iff (K : Subgroup G) [K.Normal] (hc : IsClosed (K : Set G)) :
    Elementary (G ⧸ K) ↔ phi G ≤ K := by
  constructor
  · intro he
    apply (relations_le_iff _ hc).mpr
    intro x
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' K (x ^ 2) = 1
    rw [map_pow]
    exact he _
  · intro h x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective K x
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (h (mem_relations _ y))

theorem normal_of_phi_le {K : Subgroup G} (h : phi G ≤ K) : K.Normal := by
  constructor
  intro x hx y
  have hcomm := (Subgroup.commutator_le.mp
    (show ⁅(⊤ : Subgroup G), ⊤⁆ ≤ K from (commutator_le_phi G).trans h)) y
    (mem_top _) x (mem_top _)
  simpa [commutatorElement_def, mul_assoc] using K.mul_mem hcomm hx

omit [IsTopologicalGroup H] in
/-- Comparing the genus field against *finite* elementary quotients is enough,
even without knowing in advance that the universal elementary quotient is finite. -/
theorem genus_kernel_finite [CompactSpace G] [TotallyDisconnectedSpace G]
    [Finite H] [T1Space H] (cl : FiniteClassInput G C)
    (ht : Nat.card (squares C).ker ≤ 2 ^ d)
    {f : G →* H} (hf : Continuous f) (hs : Surjective f)
    (he : Elementary H) (hc : Nat.card H = 2 ^ d) : f.ker = phi G := by
  have hle := phi_le_ker hf he
  refine le_antisymm ?_ hle
  have e := ProfiniteGrp.closedSubgroup_eq_sInf_open
    (⟨phi G, relations_closed _⟩ : ClosedSubgroup G)
  change phi G = _ at e
  rw [e]
  apply le_sInf
  intro U hU
  let K := U ⊓ f.ker
  have hK : phi G ≤ K := le_inf hU.2 hle
  have : K.Normal := normal_of_phi_le hK
  have ho : IsOpen (K : Set G) :=
    hU.1.inter ((isOpen_discrete ({1} : Set H)).preimage hf)
  have : Finite (G ⧸ K) := K.quotient_finite_of_isOpen ho
  have := K.finiteIndex_of_finite_quotient
  have hel := (elementary_quotient_iff K (K.isClosed_of_isOpen ho)).mpr hK
  obtain ⟨v, hv⟩ := cl K ho hel
  have hi : K.index ≤ f.ker.index := by
    rw [index_eq_card, index_of_epi hs, hc]
    exact (class_bound hv hel).trans ht
  have hk : K = f.ker := (show K ≤ f.ker from inf_le_right).eq_or_lt.resolve_right
    (fun h => (index_strictAnti h).not_ge hi)
  exact hk.ge.trans (show K ≤ U from inf_le_left)

omit [Finite C] in
/-- The single universal reciprocity map also suffices for the finite test. -/
theorem finiteClassInput_of_surjective {v : C →* ElementaryQuotient G}
    (hv : Surjective v) : FiniteClassInput G C := by
  intro K _ ho he
  have h := (elementary_quotient_iff K (K.isClosed_of_isOpen ho)).mp he
  have hk : phi G ≤ (QuotientGroup.mk' K).ker := by rwa [QuotientGroup.ker_mk']
  let u := QuotientGroup.lift _ (QuotientGroup.mk' K) hk
  have hu : Surjective u := QuotientGroup.lift_surjective_of_surjective _ _
    (QuotientGroup.mk'_surjective K) hk
  exact ⟨u.comp v, hu.comp hv⟩

end ClassGroup

/-! ## Presentations

Use a free pro-2 source with specified generators, a continuous epimorphism
and a finite family generating its kernel as a closed normal subgroup.
The extension property is tested on finite 2-groups with the discrete topology.
-/

/-- A finite test for freeness, including density of the basis. -/
def FreeBasis (x : Fin d → G) : Prop :=
  TwoQuotients G ∧ Generates x ∧
  ∀ {D : Type} [Group D] [Finite D], IsPGroup 2 D → ∀ t : Fin d → D,
    ∃! u : G →* D, IsOpen (u.ker : Set G) ∧ ∀ i, u (x i) = t i

/-- The specified map is a presentation with these particular relators.
Redundant relators are permitted. -/
structure Presents (x : Fin d → G) (p : G →* H) (w : Fin r → G) : Prop where
  free : FreeBasis x
  continuous : Continuous p
  onto : Surjective p
  kernel : p.ker = relations w

/-- Lifting a family of additional relations to the presentation source.
The reverse inclusion uses closedness of the image of a compact subgroup. -/
theorem kernel_append [CompactSpace G] [T2Space H] {p : G →* H}
    (hp : Continuous p) (hs : Surjective p) {w : Fin r → G} (hw : p.ker = relations w)
    (a : Fin k → H) {l : Fin k → G} (hl : ∀ i, p (l i) = a i) :
    ((project a).comp p).ker = relations (Fin.append w l) := by
  let L := relations (Fin.append w l)
  have hwL : relations w ≤ L := by
    apply (relations_le_iff _ (relations_closed _)).mpr
    intro i
    simpa using mem_relations (Fin.append w l) (Fin.castAdd k i)
  have hlL : relations l ≤ L := by
    apply (relations_le_iff _ (relations_closed _)).mpr
    intro i
    simpa using mem_relations (Fin.append w l) (Fin.natAdd r i)
  have hmap : relations a ≤ L.map p := by
    have e := map_relations l hp hs
    rw [show p ∘ l = a from funext hl] at e
    exact e.ge.trans (map_mono hlL)
  apply le_antisymm
  · change ((project a).ker).comap p ≤ L
    rw [project_ker, ← comap_map_eq_self (hw.le.trans hwL : p.ker ≤ L)]
    exact comap_mono hmap
  · apply (kill_iff (Fin.append w l) (f := (project a).comp p)
      ((project_continuous a).comp hp)).mpr
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have h : p (w j) = 1 := hw.ge (mem_relations w j)
      simp [h]
    · simp [hl]

theorem Presents.mark [CompactSpace G] [T2Space H]
    {x : Fin d → G} {p : G →* H} {w : Fin r → G}
    (P : Presents x p w) (a : Fin k → H) :
    ∃ l : Fin k → G, (∀ i, p (l i) = a i) ∧
      Presents x ((project a).comp p) (Fin.append w l) := by
  choose l hl using fun i => P.onto (a i)
  exact ⟨l, hl, P.free, (project_continuous a).comp P.continuous,
    (project_surjective a).comp P.onto, kernel_append P.continuous P.onto P.kernel a hl⟩

/-- The only finite-group inequality assumed. It is quantified over arbitrary
finite 2-groups and presentations, with no reference to markings or fields. -/
def FiniteGS : Prop :=
  ∀ {F Q : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    [Finite Q] [Nontrivial Q], IsPGroup 2 Q →
    ∀ {d r : ℕ} {x : Fin d → F} {p : F →* Q} {w : Fin r → F},
    Presents x p w → Group.rank Q = d → d ^ 2 < 4 * r

/-- On finite Hausdorff groups the generator count used here agrees with
Mathlib's group rank, even if the minimal tuple contains no generators. -/
theorem ExactRank.rank [Finite G] [T1Space G] (h : ExactRank G d) : Group.rank G = d := by
  classical
  apply le_antisymm
  · obtain ⟨t, ht⟩ := h.1
    have he := ht.finite_map (f := MonoidHom.id G) continuous_id surjective_id
    have hs : Subgroup.closure (↑(Finset.univ.image t) : Set G) = ⊤ := by
      simpa using he
    exact (Group.rank_le hs).trans (Finset.card_image_le.trans (by simp))
  · obtain ⟨S, hS, hgen⟩ := Group.rank_spec G
    let e : Fin (Group.rank G) ≃ S := (Fintype.equivFinOfCardEq (by simp [hS])).symm
    let t : Fin (Group.rank G) → G := fun i => e i
    have hr : Set.range t = (S : Set G) := by
      ext g
      constructor
      · rintro ⟨i, rfl⟩
        exact (e i).property
      · intro hg
        exact ⟨e.symm ⟨g, hg⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
    apply h.2 t
    unfold Generates
    rw [hr, hgen]
    exact top_unique (le_topologicalClosure _)

theorem infinite_of_presentation [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [T2Space H] (gs : FiniteGS) {x : Fin d → G} {p : G →* H} {w : Fin r → G}
    (P : Presents x p w) (hd : ExactRank H d) (hm : 4 * r ≤ d ^ 2) (hp : 0 < d) :
    Infinite H := by
  constructor
  intro h
  have : Finite H := h
  have : Nontrivial H := by
    by_contra hn
    have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hn
    exact hp.ne (hd.rank.symm.trans (Group.rank_eq_zero H)).symm
  have htwo : TwoQuotients H := TwoQuotients.of_surjective P.free.1 P.continuous P.onto
  exact (gs htwo.finite P hd.rank).not_ge hm

/-- General criterion for adding any number of Frattini relations. -/
theorem marked_criterion [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    (gs : FiniteGS) {x : Fin d → G} {p : G →* H} {w : Fin r → G}
    (P : Presents x p w) (hd : ExactRank H d)
    {a : Fin k → H} (ha : ∀ i, a i ∈ phi H) (hm : 4 * (r + k) ≤ d ^ 2)
    (hp : 0 < d) :
    ExactRank (Marked a) d ∧
    (∃ l : Fin k → G, (∀ i, p (l i) = a i) ∧
      Presents x ((project a).comp p) (Fin.append w l)) ∧
    Infinite (Marked a) := by
  have htwo : TwoQuotients H := TwoQuotients.of_surjective P.free.1 P.continuous P.onto
  have hY := hd.marked htwo ha
  obtain ⟨l, hl, PY⟩ := P.mark a
  exact ⟨hY, ⟨l, hl, PY⟩, infinite_of_presentation gs PY hY hm hp⟩

/-! ## Section 2 -/

/-- With two places over each marked rational prime the budget is $9b$.
The same strict numerical margin works starting at $b=38$. -/
theorem budget {b : ℕ} (hb : 38 ≤ b) (hr : r ≤ b) (hk : k ≤ 2 * (4 * b)) :
    r + k ≤ 9 * b ∧ 4 * (r + k) < (b - 1) ^ 2 := by
  have h := Nat.mul_le_mul_right (b - 1) (show 37 ≤ b - 1 by omega)
  rw [Nat.pow_two]
  constructor
  · omega
  · omega

/-- The input about the original presentation is stated conditional on the
original rank. It need not supply a proof of that rank. -/
def TowerBound (G F : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group F] [TopologicalSpace F] [IsTopologicalGroup F] : Prop :=
  ∀ d : ℕ, ExactRank G d → ∃ (r : ℕ) (x : Fin d → F) (p : F →* G) (w : Fin r → F),
    r ≤ d + 1 ∧ Presents x p w

section Arithmetic

variable {X E C F : Type}
variable [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
variable [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
variable [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T1Space E] [Finite E]
variable [CommGroup C] [Finite C]
variable [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
variable {b : ℕ}

/-- The conclusion exhibits a concrete presentation on a minimal generating
tuple with at most $9b$ relators. No minimality of the relator tuple is needed. -/
theorem section_two (hb : 64 ≤ b)
    (hX : TwoQuotients X)
    (cl : FiniteClassInput X C)
    (ht : Nat.card (squares C).ker ≤ 2 ^ (b - 1))
    (f : X →* E) (hf : Continuous f) (hs : Surjective f)
    (he : Elementary E) (hc : Nat.card E = 2 ^ (b - 1))
    (a : Fin k → X) (hk : k ≤ 2 * (4 * b)) (split : ∀ i, f (a i) = 1)
    (bound : TowerBound X F) (gs : FiniteGS) :
    f.ker = phi X ∧
    relations a ≤ phi X ∧
    (∃ u : Marked a →* E, Continuous u ∧ Surjective u ∧ u.comp (project a) = f) ∧
    ExactRank X (b - 1) ∧ ExactRank (Marked a) (b - 1) ∧
    (∃ (r : ℕ) (x : Fin (b - 1) → F) (p : F →* X) (w : Fin r → F) (l : Fin k → F),
      r ≤ b ∧ r + k ≤ 9 * b ∧ Presents x p w ∧ (∀ i, p (l i) = a i) ∧
      Presents x ((project a).comp p) (Fin.append w l)) ∧
    Infinite (Marked a) := by
  have hker := genus_kernel_finite cl ht hf hs he hc
  have ha : ∀ i, a i ∈ phi X := fun i => hker.le (show a i ∈ f.ker from split i)
  have hrel : relations a ≤ phi X := ((kill_iff a hf).mpr split).trans hker.le
  have hd := rank_from_elementary hX hf hs hker he hc
  obtain ⟨r, x, p, w, hr, P⟩ := bound _ hd
  have hr' : r ≤ b := by omega
  obtain ⟨hcost, hm⟩ := budget (by omega : 38 ≤ b) hr' hk
  obtain ⟨hY, ⟨l, hl, PY⟩, hi⟩ := marked_criterion gs P hd ha hm.le (by omega)
  exact ⟨hker, hrel, survives a hf hs split, hd, hY,
    ⟨r, x, p, w, l, hr', hcost, P, hl, PY⟩, hi⟩

end Arithmetic

/-! ## Normal levels

We work in the whole ambient group, so every subgroup produced is normal
there, even if the starting level is a proper subgroup.
-/

/-- A nonzero normal subgroup of a finite 2-group contains a central subgroup
of order two. -/
theorem central_pair [Finite D] (hD : IsPGroup 2 D) {J : Subgroup D} [J.Normal]
    (hj : J ≠ ⊥) :
    ∃ K : Subgroup D, K ≤ J ∧ K ≤ center D ∧ Nat.card K = 2 := by
  have := hD.isNilpotent
  let M := J ⊓ center D
  have hn : M ≠ ⊥ := Group.IsNilpotent.inf_center_ne_bot_of_normal hj
  have hd := (hD.to_subgroup M).card_eq_or_dvd.resolve_left
    (fun e => hn (Subgroup.card_eq_one.mp e))
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 hd
  refine ⟨zpowers (x : D), zpowers_le.mpr x.property.1, zpowers_le.mpr x.property.2, ?_⟩
  rw [Nat.card_zpowers, Subgroup.orderOf_coe, hx]

section Levels

variable [CompactSpace G] [TotallyDisconnectedSpace G] [Infinite G]

theorem smaller_normal (N : Subgroup G) [N.Normal] (ho : IsOpen (N : Set G)) :
    ∃ M : Subgroup G, M.Normal ∧ IsOpen (M : Set G) ∧ M < N := by
  have : Finite (G ⧸ N) := N.quotient_finite_of_isOpen ho
  have := N.finiteIndex_of_finite_quotient
  have hn : N ≠ ⊥ := by
    intro e
    have h : N.index ≠ 0 := FiniteIndex.index_ne_zero
    rw [e, index_bot, Nat.card_eq_zero_of_infinite] at h
    contradiction
  obtain ⟨x, hx, hx1⟩ := N.bot_or_exists_ne_one.resolve_left hn
  obtain ⟨U, hu⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isClosed_singleton (x := x)).isOpen_compl (show 1 ≠ x from hx1.symm)
  refine ⟨N ⊓ U.toSubgroup, inferInstance, ho.inter U.toOpenSubgroup.isOpen,
    lt_of_le_not_ge inf_le_left ?_⟩
  intro bad
  exact hu (bad hx).2 rfl

/-- Choose the smallest possible index of a proper open normal refinement.
An intermediate central pair in the finite quotient forces the desired step. -/
theorem normal_step (hG : TwoQuotients G) (N : Subgroup G) [N.Normal]
    (ho : IsOpen (N : Set G)) :
    ∃ M : Subgroup G, M.Normal ∧ IsOpen (M : Set G) ∧ M < N ∧
      M.relIndex N = 2 ∧ M.index = 2 * N.index := by
  classical
  let P (i : ℕ) := ∃ M : Subgroup G, M.Normal ∧ IsOpen (M : Set G) ∧ M < N ∧ M.index = i
  have ex : ∃ i, P i := by
    obtain ⟨M, hm, hop, lt⟩ := smaller_normal N ho
    exact ⟨_, M, hm, hop, lt, rfl⟩
  obtain ⟨M, hm, hop, lt, hi⟩ := Nat.find_spec ex
  have : M.Normal := hm
  have : Finite (G ⧸ M) := M.quotient_finite_of_isOpen hop
  have := M.finiteIndex_of_finite_quotient
  let p := QuotientGroup.mk' M
  have hs : Surjective p := QuotientGroup.mk'_surjective _
  have hk : p.ker = M := QuotientGroup.ker_mk' _
  have hp : IsPGroup 2 (G ⧸ M) := hG p (by rwa [hk]) hs
  have : (N.map p).Normal := (show N.Normal from inferInstance).map p hs
  have hn : N.map p ≠ ⊥ := by
    rw [Ne, Subgroup.map_eq_bot_iff, hk]
    exact lt.not_ge
  obtain ⟨K, hj, hz, hc⟩ := central_pair hp hn
  have : K.Normal := normal_of_le_center hz
  let L := K.comap p
  have hmL : M ≤ L := hk.ge.trans (K.ker_le_comap p)
  have hLN : L ≤ N :=
    (comap_mono hj).trans (comap_map_eq_self (hk.le.trans lt.le : p.ker ≤ N)).le
  have hL : L.map p = K := map_comap_eq_self_of_surjective hs _
  have hLtop : L = N := by
    by_contra h
    have hML : M < L := lt_of_le_of_ne hmL (by
      intro e
      have hbot : L.map p = ⊥ := (Subgroup.map_eq_bot_iff L).mpr (e.ge.trans hk.ge)
      rw [hL] at hbot
      exact (by decide : (2 : ℕ) ≠ 1) (hc.symm.trans (Subgroup.card_eq_one.mpr hbot)))
    have hoL := isOpen_mono hmL hop
    have hmin := Nat.find_min' ex (show P L.index from ⟨L, inferInstance, hoL, lt_of_le_of_ne hLN h, rfl⟩)
    exact (index_strictAnti hML).not_ge (hi.le.trans hmin)
  have hr : M.relIndex N = 2 := by
    rw [← hk, relIndex_ker, ← hLtop, hL, hc]
  exact ⟨M, hm, hop, lt, hr, by rw [← hr, relIndex_mul_index lt.le]⟩

/-- Nested open subgroups, all normal in the original group. -/
theorem nested_levels (hG : TwoQuotients G) (N : Subgroup G) [N.Normal]
    (ho : IsOpen (N : Set G)) :
    ∃ T : ℕ → Subgroup G, T 0 = N ∧
      (∀ i, (T i).Normal ∧ IsOpen (T i : Set G) ∧ (T i).index = 2 ^ i * N.index) ∧
      ∀ i, T (i + 1) < T i ∧ (T (i + 1)).relIndex (T i) = 2 := by
  let A := {M : Subgroup G // M.Normal ∧ IsOpen (M : Set G)}
  have ex (a : A) : ∃ b : A, b.val < a.val ∧ b.val.relIndex a.val = 2 ∧
      b.val.index = 2 * a.val.index := by
    have := a.property.1
    obtain ⟨M, hm, hmo, hlt, hr, he⟩ := normal_step hG a.val a.property.2
    exact ⟨⟨M, hm, hmo⟩, hlt, hr, he⟩
  choose step spec using ex
  let t : ℕ → A := Nat.rec ⟨N, inferInstance, ho⟩ (fun _ a => step a)
  refine ⟨fun i => (t i).val, rfl, ?_, fun i => ⟨(spec (t i)).1, (spec (t i)).2.1⟩⟩
  intro i
  refine ⟨(t i).property.1, (t i).property.2, ?_⟩
  induction i with
  | zero => exact (one_mul N.index).symm
  | succ i ih =>
    exact (spec (t i)).2.2.trans (by rw [ih, pow_succ', mul_assoc])

end Levels

/-- In particular the marked group itself admits normal levels of all
2-power indices over its base. -/
theorem marked_levels [CompactSpace G] [TotallyDisconnectedSpace G] {a : ι → G}
    (hG : TwoQuotients G) (hi : Infinite (Marked a)) :
    ∃ T : ℕ → Subgroup (Marked a), T 0 = ⊤ ∧
      (∀ i, (T i).Normal ∧ IsOpen (T i : Set (Marked a)) ∧ (T i).index = 2 ^ i) ∧
      ∀ i, T (i + 1) < T i ∧ (T (i + 1)).relIndex (T i) = 2 := by
  have := marked_totallyDisconnected a
  simpa using nested_levels (hG.marked a) ⊤ (by simp)

/-! ## Passing from the quadratic base to the ambient group -/

/-- It suffices that conjugation preserve the marked classes. No permutation
of all group elements or of the indexing set needs to be chosen. -/
def StableMarks (p : G →* H) (a : ι → G) : Prop :=
  ∀ (h : H) i, ∃ j t, h * p (a i) * h⁻¹ = p (t * a j * t⁻¹)

theorem relations_ambient [CompactSpace G] [T2Space H] {p : G →* H}
    (hp : Continuous p) {a : ι → G} (st : StableMarks p a) :
    relations (p ∘ a) = (relations a).map p := by
  let L := (relations a).map p
  have hc : IsClosed (L : Set H) := ((relations_closed a).isCompact.image hp).isClosed
  apply le_antisymm
  · apply le_trans _ L.normalCore_le
    apply (relations_le_iff _ (L.normalCore_isClosed hc)).mpr
    intro i h
    obtain ⟨j, t, e⟩ := st h i
    exact ⟨_, Normal.conj_mem (relations_normal a) _ (mem_relations a j) t, e.symm⟩
  · rw [map_le_iff_le_comap]
    apply (relations_le_iff _ ((relations_closed (p ∘ a)).preimage hp)).mpr
    exact fun i => mem_relations (p ∘ a) i

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
/-- Every finite continuous quotient of the ambient group is a 2-group
when the image of the given pro-2 group has index two. -/
theorem TwoQuotients.index_two (hG : TwoQuotients G) {p : G →* H}
    (hp : Continuous p) (hi : p.range.index = 2) : TwoQuotients H := by
  have := normal_of_index_eq_two hi
  intro D _ _ f ho hs
  let v := f.comp p
  have hv : IsOpen (v.rangeRestrict.ker : Set G) := by
    rw [MonoidHom.ker_rangeRestrict]
    exact ho.preimage hp
  have h2 := hG v.rangeRestrict hv v.rangeRestrict_surjective
  intro d
  obtain ⟨y, rfl⟩ := hs d
  have hy : y ^ 2 ∈ p.range := by
    have h := pow_card_eq_one' (x := QuotientGroup.mk' p.range y)
    rw [← index_eq_card, hi, ← map_pow] at h
    exact (QuotientGroup.eq_one_iff _).mp h
  obtain ⟨x, hx⟩ := hy
  obtain ⟨n, hn⟩ := h2 (v.rangeRestrict x)
  have he : f (p x) ^ 2 ^ n = 1 := congrArg (fun z : v.range => (z : D)) hn
  refine ⟨n + 1, ?_⟩
  rw [pow_succ', pow_mul, ← map_pow, ← hx]
  exact he

/-- The same index-two embedding after imposing splitting. -/
theorem marked_embedding [CompactSpace G] [T2Space H] {p : G →* H}
    (hp : Continuous p) (hin : Injective p) (hi : p.range.index = 2)
    {a : ι → G} (st : StableMarks p a) :
    ∃ u : Marked a →* Marked (p ∘ a), Continuous u ∧ Injective u ∧
      u.comp (project a) = (project (p ∘ a)).comp p ∧ u.range.index = 2 := by
  let q := project (p ∘ a)
  have hk : (q.comp p).ker = relations a := by
    change q.ker.comap p = relations a
    rw [show q.ker = relations (p ∘ a) from project_ker _, relations_ambient hp st,
      comap_map_eq_self_of_injective hin]
  let u := QuotientGroup.lift (relations a) (q.comp p) hk.ge
  have hu : Continuous u :=
    (QuotientGroup.isQuotientMap_mk (relations a)).continuous_iff.mpr
      ((project_continuous _).comp hp)
  refine ⟨u, hu, (QuotientGroup.injective_lift_iff _ _ hk.ge).mpr hk.symm, rfl, ?_⟩
  have he : u.range = p.range.map q := by
    rw [← MonoidHom.range_comp]
    change u.range = (u.comp (project a)).range
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr (project_surjective a),
      Subgroup.map_top]
  have hle : q.ker ≤ p.range := by
    rw [show q.ker = relations (p ∘ a) from project_ker _, relations_ambient hp st]
    exact fun _ ⟨g, _, e⟩ => ⟨g, e⟩
  rw [he, index_map_eq _ (show Surjective q from project_surjective _) hle, hi]

/-- Normal levels in the marked ambient group, starting with the image of
the tower group. Level i has ambient index $2^{i+1}$. -/
theorem ambient_levels [CompactSpace G] [CompactSpace H] [T2Space H]
    [TotallyDisconnectedSpace H] {p : G →* H}
    (hp : Continuous p) (hin : Injective p) (hi : p.range.index = 2)
    (hG : TwoQuotients G) {a : ι → G} (st : StableMarks p a) (inf : Infinite (Marked a)) :
    TwoQuotients (Marked (p ∘ a)) ∧ Infinite (Marked (p ∘ a)) ∧
    ∃ T : ℕ → Subgroup (Marked (p ∘ a)),
      T 0 = p.range.map (project (p ∘ a)) ∧
      (∀ i, (T i).Normal ∧ IsOpen (T i : Set (Marked (p ∘ a))) ∧ (T i).index = 2 ^ (i + 1)) ∧
      ∀ i, T (i + 1) < T i ∧ (T (i + 1)).relIndex (T i) = 2 := by
  obtain ⟨u, hu, hui, he, hiu⟩ := marked_embedding hp hin hi st
  have : Infinite (Marked (p ∘ a)) := Infinite.of_injective u hui
  have := marked_totallyDisconnected (p ∘ a)
  have h2 : TwoQuotients (Marked (p ∘ a)) :=
    TwoQuotients.marked (hG.index_two hp hi) (p ∘ a)
  have := normal_of_index_eq_two hiu
  have : u.range.FiniteIndex := ⟨by
    rw [hiu]
    decide⟩
  have ho := u.range.isOpen_of_isClosed_of_finiteIndex (isCompact_range hu).isClosed
  obtain ⟨T, hT, hlev, step⟩ := nested_levels h2 u.range ho
  refine ⟨h2, inferInstance, T, ?_, ?_, step⟩
  · rw [hT, ← MonoidHom.range_comp, ← he, MonoidHom.range_comp,
      MonoidHom.range_eq_top.mpr (project_surjective a), Subgroup.map_top]
  · intro i
    exact ⟨(hlev i).1, (hlev i).2.1, by rw [(hlev i).2.2, hiu, pow_succ]⟩

end MarkedTower
