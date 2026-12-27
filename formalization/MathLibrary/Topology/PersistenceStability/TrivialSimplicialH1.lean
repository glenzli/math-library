import MathLibrary.Topology.SimplicialNormalization.ChainComparison
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.SetTheory.Cardinal.Order

/-!
# Ordinary first homology of vertex-only complexes and full simplices
-/

set_option autoImplicit false
set_option warningAsError true

open CategoryTheory CategoryTheory.Limits

namespace MathLibrary.Topology.Persistence.Stability

open SimplicialPrism SimplicialNormalization

universe u

variable {V F : Type u} [eqV : DecidableEq V] [Field F]

private theorem oriented_face_chains_two_eq_bot (K : PreAbstractSimplicialComplex V)
    (vertices_only : ∀ σ ∈ K.faces, σ.card ≤ 1) :
    orientedFaceChains K 2 = ⊥ := by
  apply le_antisymm _ bot_le
  apply (AddSubgroup.closure_le _).2
  rintro _ ⟨xs, length, support, rfl⟩
  change xs = [] ∨ xs.toFinset ∈ K.faces at support
  have repeats : ¬ xs.Nodup := by
    intro distinct
    have nonempty_word : xs ≠ [] := by
      intro empty
      simp [empty] at length
    have bound := vertices_only _ (support.resolve_left nonempty_word)
    rw [List.toFinset_card_of_nodup distinct, length] at bound
    exact (by decide : ¬ ((2 : ℕ) ≤ 1)) bound
  exact AddSubgroup.mem_bot.mpr (normalize_word_repeated xs repeats)

/-- If every face has at most one vertex, the actual ordinary first homology is zero
over any coefficient field.

Math Workspace anchor: h-323bace5dc33a385 -/
theorem oriented_h1_isZero_of_vertex_faces (K : PreAbstractSimplicialComplex V)
    (vertices_only : ∀ σ ∈ K.faces, σ.card ≤ 1) :
    IsZero ((((coefficients F).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (orientedComplex K)).homology 1) := by
  letI : Subsingleton (orientedFaceChains K 2) := ⟨by
    intro a b
    apply Subtype.ext
    have zero (x : orientedFaceChains K 2) : x.val = 0 := by
      apply AddSubgroup.mem_bot.mp
      rw [← oriented_face_chains_two_eq_bot K vertices_only]
      exact x.property
    exact (zero a).trans (zero b).symm⟩
  have integral_zero : IsZero ((orientedComplex K).X 1) := by
    change IsZero (ModuleCat.of ℤ (orientedFaceChains K 2))
    exact ModuleCat.isZero_of_subsingleton _
  let C := ((coefficients F).mapHomologicalComplex (ComplexShape.down ℕ)).obj (orientedComplex K)
  have field_zero : IsZero (C.X 1) := (coefficients F).map_isZero integral_zero
  exact ShortComplex.isZero_homology_of_isZero_X₂ (C.sc 1) field_zero

private theorem oriented_h1_isZero_top_ordered {W : Type u} [LinearOrder W] [Nonempty W] :
    IsZero ((((coefficients F).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (orientedComplex (⊤ : PreAbstractSimplicialComplex W))).homology 1) := by
  obtain ⟨v⟩ := ‹Nonempty W›
  let simplex : PreAbstractSimplicialComplex W := ⊤
  let point : PreAbstractSimplicialComplex PUnit.{u + 1} := ⊤
  let collapse : W → PUnit.{u + 1} := fun _ => PUnit.unit
  let include_point : PUnit.{u + 1} → W := fun _ => v
  have collapse_faces : ∀ σ ∈ simplex.faces, σ.image collapse ∈ point.faces := by
    intro σ face
    change (σ.image collapse).Nonempty
    exact Finset.image_nonempty.mpr (simplex.isRelLowerSet_faces face).1
  have include_faces : ∀ σ ∈ point.faces, σ.image include_point ∈ simplex.faces := by
    intro σ face
    change (σ.image include_point).Nonempty
    exact Finset.image_nonempty.mpr (point.isRelLowerSet_faces face).1
  have contiguous : Rips.Contiguous simplex simplex (include_point ∘ collapse) id := by
    intro σ face
    change (σ.image (include_point ∘ collapse) ∪ σ.image id).Nonempty
    have image_nonempty : (σ.image (include_point ∘ collapse)).Nonempty :=
      Finset.image_nonempty.mpr (simplex.isRelLowerSet_faces face).1
    exact image_nonempty.mono Finset.subset_union_left
  let to_point := oriented_chain_map collapse collapse_faces
  let from_point := oriented_chain_map include_point include_faces
  have homotopy : Homotopy (𝟙 (orientedComplex simplex)) (to_point ≫ from_point) := by
    dsimp only [to_point, from_point]
    rw [oriented_chain_map_comp, ← oriented_chain_map_id simplex]
    exact oriented_contiguous_homotopy contiguous
      (composition_simplicial collapse_faces include_faces) (identity_simplicial simplex)
  let H := (coefficients F).mapHomologicalComplex (ComplexShape.down ℕ) ⋙
    HomologicalComplex.homologyFunctor (ModuleCat F) (ComplexShape.down ℕ) 1
  have homology_equal : H.map (𝟙 (orientedComplex simplex)) = H.map (to_point ≫ from_point) :=
    ((coefficients F).mapHomotopy homotopy).homologyMap_eq 1
  have point_zero : IsZero (H.obj (orientedComplex point)) := by
    apply oriented_h1_isZero_of_vertex_faces
    intro σ _
    simpa using Finset.card_le_univ σ
  change IsZero (H.obj (orientedComplex simplex))
  rw [IsZero.iff_id_eq_zero, ← H.map_id, homology_equal, H.map_comp,
    point_zero.eq_of_tgt (H.map to_point) 0, zero_comp]

/-- The full simplex on any nonempty vertex type has zero ordinary first homology.
The identity is contiguous to a constant map through the single-vertex complex.

Math Workspace anchor: h-323bace5dc33a385 -/
theorem oriented_h1_isZero_top [Nonempty V] :
    IsZero ((((coefficients F).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (orientedComplex (⊤ : PreAbstractSimplicialComplex V))).homology 1) := by
  classical
  letI : LinearOrder V := linearOrderOfSTO (WellOrderingRel : V → V → Prop)
  let vanishes (vertex_eq : DecidableEq V) : Prop :=
    IsZero ((((coefficients F).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (@orientedComplex V vertex_eq (⊤ : PreAbstractSimplicialComplex V))).homology 1)
  let order_eq : DecidableEq V := fun a b => LinearOrder.toDecidableEq a b
  have known : vanishes order_eq := oriented_h1_isZero_top_ordered (W := V) (F := F)
  have same_decision : order_eq = eqV := Subsingleton.elim _ _
  exact (congrArg vanishes same_decision).mp known

end MathLibrary.Topology.Persistence.Stability
