import Mathlib.Topology.Homotopy.Lifting

namespace MathLibrary.AlgebraicTopology

open Set Filter unitInterval
open scoped Topology

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- Deck transformations are the permutations that are continuous in both directions and
commute with the projection. The group operation is composition. -/
def deckTransformationSubgroup (p : E → X) : Subgroup (Equiv.Perm E) where
  carrier := {T | Continuous T ∧ Continuous T.symm ∧ p ∘ T = p}
  one_mem' := ⟨continuous_id, continuous_id, rfl⟩
  mul_mem' := by
    rintro S T ⟨cS, cSi, pS⟩ ⟨cT, cTi, pT⟩
    refine ⟨cS.comp cT, cTi.comp cSi, ?_⟩
    funext e
    exact (congrFun pS (T e)).trans (congrFun pT e)
  inv_mem' := by
    rintro T ⟨cT, cTi, pT⟩
    refine ⟨cTi, cT, ?_⟩
    funext e
    change p (T.symm e) = p e
    have h := congrFun pT (T.symm e)
    change p (T (T.symm e)) = p (T.symm e) at h
    simpa only [Equiv.apply_symm_apply] using h.symm

abbrev DeckTransformations (p : E → X) := ↥(deckTransformationSubgroup p)

/-- A deck transformation considered as a homeomorphism of the covering space. -/
def deckHomeomorph (T : DeckTransformations p) : E ≃ₜ E :=
  ⟨T.1, T.2.1, T.2.2.1⟩

/-- A homeomorphism commuting with the projection is a deck transformation. -/
def deckOfHomeomorph (T : E ≃ₜ E) (h : p ∘ T = p) : DeckTransformations p :=
  ⟨T.toEquiv, T.continuous, T.symm.continuous, h⟩

omit [TopologicalSpace X] in
theorem deck_projects (T : DeckTransformations p) (e : E) : p (T.1 e) = p e :=
  congrFun T.2.2.2 e

/-- Math Workspace anchor: h-84ce9c1831121ed9. A deck transformation of a path-connected
covering is determined by its value at one point. -/
theorem deck_eval_injective [PathConnectedSpace E] (cover : IsCoveringMap p) (e : E) :
    Function.Injective (fun T : DeckTransformations p => T.1 e) := by
  intro S T same
  apply Subtype.ext
  apply Equiv.ext
  exact congrFun (cover.eq_of_comp_eq S.2.1 T.2.1 (S.2.2.2.trans T.2.2.2.symm) e same)

/-- A deck transformation restricts to a map on each fibre. -/
def deck_on_fibre (T : DeckTransformations p) {x : X} (a : ↥(p ⁻¹' {x})) : ↥(p ⁻¹' {x}) :=
  ⟨T.1 a, (deck_projects T a).trans a.2⟩

theorem deck_fibre_eval_injective [PathConnectedSpace E] (cover : IsCoveringMap p)
    {x : X} (a : ↥(p ⁻¹' {x})) : Function.Injective (fun T : DeckTransformations p => deck_on_fibre T a) :=
  fun _ _ h => deck_eval_injective cover (a : E) (congrArg Subtype.val h)

/-- Deck transformations commute with every path's monodromy, including paths between
distinct fibres. -/
theorem deck_commutes_monodromy (cover : IsCoveringMap p) (T : DeckTransformations p)
    {x y : X} (γ : Path.Homotopic.Quotient x y) (a : ↥(p ⁻¹' {x})) :
    deck_on_fibre T (cover.monodromy γ a) = cover.monodromy γ (deck_on_fibre T a) := by
  obtain ⟨α, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
  let F : C(E, E) := ⟨T.1, T.2.1⟩
  let lifted := cover.liftPath α.toContinuousMap a (α.source.trans a.2.symm)
  have h_comp : F.comp lifted = cover.liftPath α.toContinuousMap (deck_on_fibre T a)
      (α.source.trans (deck_on_fibre T a).2.symm) := by
    apply (cover.eq_liftPath_iff' _).mpr
    constructor
    · funext t
      exact (deck_projects T (lifted t)).trans (congrFun (cover.liftPath_lifts ..) t)
    · change T.1 (lifted 0) = T.1 a
      exact congrArg T.1 (cover.liftPath_zero ..)
  exact Subtype.ext (DFunLike.congr_fun h_comp 1)

/-- The total space of a covering of a locally path-connected space is locally path connected. -/
theorem covering_locPathConnectedSpace [LocPathConnectedSpace X] (cover : IsCoveringMap p) :
    LocPathConnectedSpace E := by
  constructor
  intro e
  rw [hasBasis_self]
  intro V hV
  obtain ⟨chart, he, _⟩ := cover.isLocalHomeomorph e
  let e' : chart.source := ⟨e, he⟩
  letI : LocPathConnectedSpace chart.source := chart.isOpenEmbedding_restrict.locPathConnectedSpace
  have hV' : ((↑) : chart.source → E) ⁻¹' V ∈ 𝓝 e' :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hV
  obtain ⟨W, ⟨hWopen, heW, hWpath⟩, hWV⟩ := (isOpen_isPathConnected_basis e').mem_iff.mp hV'
  refine ⟨Subtype.val '' W, ?_, hWpath.image continuous_subtype_val, ?_⟩
  · exact (chart.open_source.isOpenMap_subtype_val _ hWopen).mem_nhds ⟨e', heW, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact hWV hw

end MathLibrary.AlgebraicTopology
