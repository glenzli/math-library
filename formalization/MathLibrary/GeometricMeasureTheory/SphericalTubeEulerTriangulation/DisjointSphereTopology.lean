import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Logic.Equiv.Set
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # The actual disjoint union underneath two disjoint sphere tubes -/

open Metric Set

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

/-- The canonical disjoint-sum parametrization of the union of two disjoint
compact sets in a Hausdorff space is a homeomorphism. -/
def compactDisjointUnionHomeomorph {X : Type*} [TopologicalSpace X] [T2Space X]
    {S T : Set X} (hS : IsCompact S) (hT : IsCompact T) (hd : Disjoint S T) :
    (S ⊕ T) ≃ₜ (S ∪ T : Set X) := by
  classical
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hT
  let e := (Equiv.Set.union hd).symm
  have hleft : Continuous (fun x : S => (⟨(x : X), Or.inl x.property⟩ : ↑(S ∪ T : Set X))) :=
    continuous_subtype_val.subtype_mk _
  have hright : Continuous (fun x : T => (⟨(x : X), Or.inr x.property⟩ : ↑(S ∪ T : Set X))) :=
    continuous_subtype_val.subtype_mk _
  have he : Continuous e := continuous_sum_dom.mpr
    ⟨by simpa [e, Function.comp_def] using hleft,
     by simpa [e, Function.comp_def] using hright⟩
  exact e.toHomeomorphOfContinuousClosed he he.isClosedMap

/-- Disjoint positive-thickness distance tubes give the actual topological
sum decomposition of their two underlying sphere boundaries. -/
def disjointSphericalTubesHomeomorphSum
    (c₁ c₂ : EuclideanSpace ℝ (Fin 3)) (R₁ R₂ ε : ℝ) (hε : 0 < ε)
    (hd : Disjoint {y | infDist y (sphere c₁ R₁) < ε}
      {y | infDist y (sphere c₂ R₂) < ε}) :
    (sphere c₁ R₁ ⊕ sphere c₂ R₂) ≃ₜ
      (sphere c₁ R₁ ∪ sphere c₂ R₂ : Set (EuclideanSpace ℝ (Fin 3))) := by
  have hsubset (c : EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
      sphere c R ⊆ {y | infDist y (sphere c R) < ε} := by
    intro y hy
    change infDist y (sphere c R) < ε
    rwa [infDist_zero_of_mem hy]
  exact compactDisjointUnionHomeomorph (isCompact_sphere _ _) (isCompact_sphere _ _)
    (hd.mono (hsubset c₁ R₁) (hsubset c₂ R₂))

end MathLibrary.GeometricMeasureTheory
