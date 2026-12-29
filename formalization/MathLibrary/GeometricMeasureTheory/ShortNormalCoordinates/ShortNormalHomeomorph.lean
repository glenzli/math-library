import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Logic.Equiv.Set

/-! # Gluing local homeomorphisms on an open domain -/

open Set

namespace MathLibrary.GeometricMeasureTheory

/-- A bijection on an open domain that agrees locally with open partial
homeomorphisms induces the actual homeomorphism between the two subspaces. -/
theorem exists_homeomorph_of_bijOn_local_homeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : X → Y) {D : Set X} {T : Set Y} (hD : IsOpen D) (hbij : BijOn F D T)
    (hlocal : ∀ x ∈ D, ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ EqOn F e e.source) :
    ∃ h : D ≃ₜ T, ∀ x : D, ((h x : T) : Y) = F x := by
  have hF := IsLocalHomeomorphOn.mk F D hlocal
  have hSource : IsLocalHomeomorphOn ((↑) : D → X) univ :=
    hD.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
  have hRestrict : IsLocalHomeomorph (D.restrict F) :=
    isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
      (hF.comp hSource fun x _ => x.property)
  have hInto (x : D) : D.restrict F x ∈ T := hbij.mapsTo x.property
  exact ⟨(Set.BijOn.equiv F hbij).toHomeomorphOfContinuousOpen
    (hRestrict.continuous.codRestrict hInto) (hRestrict.isOpenMap.codRestrict hInto), fun _ => rfl⟩

end MathLibrary.GeometricMeasureTheory
