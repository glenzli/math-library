import Mathlib.Topology.Covering.Basic

namespace MathLibrary.AlgebraicTopology

open Set Topology

universe u v

variable {E : Type u} {X : Type v} [TopologicalSpace E] [TopologicalSpace X]

/-- A family of pairwise disjoint open sheets above `U`, with each local homeomorphism
induced by the covering projection. -/
structure CoveringSheets (p : E → X) (U : Set X) (ι : Type*) where
  sheet : ι → Set E
  isOpen_sheet : ∀ i, IsOpen (sheet i)
  pairwise_disjoint : Pairwise (fun i j => Disjoint (sheet i) (sheet j))
  iUnion_eq_preimage : (⋃ i, sheet i) = p ⁻¹' U
  homeomorph : ∀ i, sheet i ≃ₜ U
  projects : ∀ i (e : sheet i), (homeomorph i e : X) = p e

namespace CoveringSheets

variable {p : E → X} {U : Set X} {ι : Type*}

theorem sheet_subset_preimage (S : CoveringSheets p U ι) (i : ι) : S.sheet i ⊆ p ⁻¹' U := by
  rw [← S.iUnion_eq_preimage]
  exact subset_iUnion S.sheet i

/-- There is exactly one point in each sheet over a given point of the base neighborhood. -/
theorem existsUnique_point (S : CoveringSheets p U ι) (i : ι) (x : U) :
    ∃! e : S.sheet i, p e = x := by
  refine ⟨(S.homeomorph i).symm x, ?_, ?_⟩
  · change p ((S.homeomorph i).symm x) = (x : X)
    rw [← S.projects, Homeomorph.apply_symm_apply]
  · intro e he
    apply (S.homeomorph i).injective
    apply Subtype.ext
    simpa only [Homeomorph.apply_symm_apply, S.projects] using he

/-- A product trivialization over an open set splits into open sheets indexed by its
(discrete) second coordinate. -/
def ofProductHomeomorph [TopologicalSpace ι] [DiscreteTopology ι]
    (h_open : IsOpen (p ⁻¹' U)) (H : ↥(p ⁻¹' U) ≃ₜ U × ι)
    (h_proj : ∀ e : ↥(p ⁻¹' U), ((H e).1 : X) = p e) : CoveringSheets p U ι := by
  let A (i : ι) := (Prod.snd ∘ H) ⁻¹' {i}
  let V (i : ι) : Set E := Subtype.val '' A i
  have mem_preimage (i : ι) (e : V i) : (e : E) ∈ p ⁻¹' U := by
    rcases e.property with ⟨z, _, hz⟩
    exact hz ▸ z.property
  have index_eq (i : ι) (e : V i) : (H ⟨e, mem_preimage i e⟩).2 = i := by
    rcases e.property with ⟨z, hz, he⟩
    have same : (⟨e, mem_preimage i e⟩ : ↥(p ⁻¹' U)) = z := Subtype.ext he.symm
    rw [same]
    exact hz
  let sectionAt (i : ι) (x : U) : V i :=
    ⟨H.symm (x, i), H.symm (x, i), by
      change (H (H.symm (x, i))).2 = i
      simp, rfl⟩
  refine {
    sheet := V
    isOpen_sheet := fun i => h_open.isOpenMap_subtype_val _
      ((continuous_snd.comp H.continuous).isOpen_preimage _ (isOpen_discrete _))
    pairwise_disjoint := ?_
    iUnion_eq_preimage := ?_
    homeomorph := ?_
    projects := ?_
  }
  · intro i j hij
    apply disjoint_left.mpr
    intro e hi hj
    exact hij ((index_eq i ⟨e, hi⟩).symm.trans (index_eq j ⟨e, hj⟩))
  · ext e
    constructor
    · rintro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact mem_preimage i ⟨e, hi⟩
    · intro he
      exact mem_iUnion.mpr ⟨(H ⟨e, he⟩).2, ⟨⟨e, he⟩, rfl, rfl⟩⟩
  · intro i
    refine {
      toFun := fun e => (H ⟨e, mem_preimage i e⟩).1
      invFun := sectionAt i
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := continuous_fst.comp
        (H.continuous.comp (continuous_subtype_val.subtype_mk (mem_preimage i)))
      continuous_invFun := (continuous_subtype_val.comp
        (H.symm.continuous.comp (continuous_id.prodMk continuous_const))).subtype_mk _
    }
    · intro e
      apply Subtype.ext
      change ((H.symm ((H ⟨e, mem_preimage i e⟩).1, i) : ↥(p ⁻¹' U)) : E) = e
      have coords : ((H ⟨e, mem_preimage i e⟩).1, i) = H ⟨e, mem_preimage i e⟩ :=
        Prod.ext rfl (index_eq i e).symm
      rw [coords, H.symm_apply_apply]
    · intro x
      change (H (H.symm (x, i))).1 = x
      rw [H.apply_symm_apply]
  · intro i e
    exact h_proj ⟨e, mem_preimage i e⟩

/-- A bijective change of the sheet labels leaves the local homeomorphisms in place. -/
def reindex (S : CoveringSheets p U ι) {κ : Type*} (e : κ ≃ ι) : CoveringSheets p U κ where
  sheet k := S.sheet (e k)
  isOpen_sheet k := S.isOpen_sheet (e k)
  pairwise_disjoint := fun _ _ h => S.pairwise_disjoint (e.injective.ne h)
  iUnion_eq_preimage := by
    rw [← S.iUnion_eq_preimage]
    ext z
    constructor
    · rintro hz
      obtain ⟨k, hk⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨e k, hk⟩
    · rintro hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨e.symm i, by simpa only [Equiv.apply_symm_apply] using hi⟩
  homeomorph k := S.homeomorph (e k)
  projects k := S.projects (e k)

/-- A family of open disjoint sheets gives a local product with the discrete index set. -/
noncomputable def productHomeomorph (S : CoveringSheets p U ι)
    [TopologicalSpace ι] [DiscreteTopology ι] :
    U × ι ≃ₜ p ⁻¹' U := by
  let assemble : U × ι → ↥(p ⁻¹' U) := fun a =>
    Set.inclusion (S.sheet_subset_preimage a.2) ((S.homeomorph a.2).symm a.1)
  have bijective : Function.Bijective assemble := by
    constructor
    · rintro ⟨x, i⟩ ⟨y, j⟩ h
      have same : (((S.homeomorph i).symm x : S.sheet i) : E) = (S.homeomorph j).symm y :=
        congrArg Subtype.val h
      have same_index : i = j := by
        by_contra hij
        exact (disjoint_left.mp (S.pairwise_disjoint hij)) ((S.homeomorph i).symm x).property
          (same.symm ▸ ((S.homeomorph j).symm y).property)
      subst j
      exact Prod.ext ((S.homeomorph i).symm.injective (Subtype.ext same)) rfl
    · intro e
      have h_mem : (e : E) ∈ ⋃ i, S.sheet i := by rw [S.iUnion_eq_preimage]; exact e.property
      obtain ⟨i, hi⟩ := mem_iUnion.mp h_mem
      refine ⟨(S.homeomorph i ⟨e, hi⟩, i), Subtype.ext ?_⟩
      change ((S.homeomorph i).symm (S.homeomorph i ⟨e, hi⟩) : E) = e
      rw [Homeomorph.symm_apply_apply]
  refine (Equiv.ofBijective assemble bijective).toHomeomorphOfContinuousOpen ?_ ?_
  · apply continuous_prod_of_discrete_right.mpr
    intro i
    exact (continuous_inclusion (S.sheet_subset_preimage i)).comp (S.homeomorph i).symm.continuous
  · apply isOpenMap_prod_of_discrete_right.mpr
    intro i
    exact ((S.isOpen_sheet i).isOpenMap_inclusion (S.sheet_subset_preimage i)).comp
      (S.homeomorph i).symm.isOpenMap

theorem productHomeomorph_projects (S : CoveringSheets p U ι)
    [TopologicalSpace ι] [DiscreteTopology ι] (a : U × ι) :
    p (S.productHomeomorph a) = a.1 := by
  change p ((S.homeomorph a.2).symm a.1) = a.1
  rw [← S.projects, Homeomorph.apply_symm_apply]

/-- Open disjoint homeomorphic sheets certify an evenly covered point. -/
theorem isEvenlyCovered (S : CoveringSheets p U ι) (hU : IsOpen U) {x : X} (hx : x ∈ U)
    [TopologicalSpace ι] [DiscreteTopology ι] : IsEvenlyCovered p x ι := by
  refine ⟨inferInstance, U, hx, hU, ?_, S.productHomeomorph.symm, ?_⟩
  · rw [← S.iUnion_eq_preimage]
    exact isOpen_iUnion S.isOpen_sheet
  · intro e
    exact (S.productHomeomorph_projects (S.productHomeomorph.symm e)).symm.trans
      (congrArg (fun a : ↥(p ⁻¹' U) => p a) (S.productHomeomorph.apply_symm_apply e))

end CoveringSheets

/-- The textbook definition of a covering map using a disjoint union of open sheets. -/
def IsCoveringBySheets (p : E → X) : Prop :=
  Continuous p ∧ Function.Surjective p ∧ ∀ x : X,
    ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ ∃ ι : Type u, Nonempty (CoveringSheets p U ι)

/-- Math Workspace anchor: h-3078dd3a06058fed. The local-sheet definition is equivalent to
the surjective version of Mathlib's covering map predicate. -/
theorem isCoveringBySheets_iff (p : E → X) :
    IsCoveringBySheets p ↔ IsCoveringMap p ∧ Function.Surjective p := by
  constructor
  · rintro ⟨_, surj, local_sheet⟩
    refine ⟨fun x => ?_, surj⟩
    obtain ⟨U, hx, hU, ι, ⟨S⟩⟩ := local_sheet x
    letI : TopologicalSpace ι := ⊥
    letI : DiscreteTopology ι := ⟨rfl⟩
    exact (S.isEvenlyCovered hU hx).to_isEvenlyCovered_preimage
  · rintro ⟨cover, surj⟩
    refine ⟨cover.continuous, surj, fun x => ?_⟩
    obtain ⟨h_discrete, U, hx, hU, h_pre, H, h_proj⟩ := cover x
    letI : DiscreteTopology ↥(p ⁻¹' {x}) := h_discrete
    exact ⟨U, hx, hU, ↥(p ⁻¹' {x}), ⟨CoveringSheets.ofProductHomeomorph h_pre H h_proj⟩⟩

/-- The fibre over any point of a covering has the discrete subspace topology. -/
theorem IsCoveringBySheets.discrete_fibre {p : E → X} (h : IsCoveringBySheets p) (x : X) :
    DiscreteTopology ↥(p ⁻¹' {x}) :=
  (((isCoveringBySheets_iff p).mp h).1 x).1

end MathLibrary.AlgebraicTopology
