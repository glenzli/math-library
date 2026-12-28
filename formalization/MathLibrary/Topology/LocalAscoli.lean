import MathLibrary.Topology.LocalAscoliNecessity
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Local Arzelà–Ascoli for the actual compact-open function space

Mathlib's general Ascoli theorem is formulated for a closed embedding in
the topology of uniform convergence on a family of sets. Continuous maps
have such an embedding for all compact subsets when the source is locally
compact (hence compactly coherent). We combine this existing result with
the preceding independently proved necessity.
-/

open Set Filter Topology
open scoped UniformConvergence

namespace MathLibrary.Topology.LocalAscoli

open CompactOpenSeriesMetric LocalAscoliNecessity

variable {X Y : Type*} [TopologicalSpace X] [MetricSpace Y] [LocallyCompactSpace X]

theorem closedEmbedding_compactConvergence :
    IsClosedEmbedding
      (ContinuousMap.toUniformOnFunIsCompact :
        C(X,Y) → (X →ᵤ[{K : Set X | IsCompact K}] Y)) := by
  refine ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding, ?_⟩
  rw [ContinuousMap.range_toUniformOnFunIsCompact]
  exact UniformOnFun.isClosed_setOf_continuous CompactlyCoherentSpace.isCoherentWith

theorem compactClosure_of_conditions (A : Set C(X,Y))
    (hE : Equicontinuous ((↑) : A → X → Y))
    (hP : ∀ x : X, IsCompact (closure ((fun f : C(X,Y) => f x) '' A))) :
    IsCompact (closure A) := by
  apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (F := fun f : C(X,Y) => (f : X → Y))
    (𝔖 := {K : Set X | IsCompact K})
    (fun _ hK => hK) (closedEmbedding_compactConvergence (X := X) (Y := Y))
  · intro K hK
    exact hE.equicontinuousOn K
  · intro K hK x hx
    exact ⟨closure ((fun f : C(X,Y) => f x) '' A), hP x,
      fun f hf => subset_closure ⟨f, hf, rfl⟩⟩

/-- Math Workspace anchor: h-8ef40e08b970d4e2

 relative compactness in the original compact-open topology
is equivalent to equicontinuity and pointwise relative compactness. -/
theorem compactClosure_iff (A : Set C(X,Y)) :
    IsCompact (closure A) ↔
      Equicontinuous ((↑) : A → X → Y) ∧
        ∀ x : X, IsCompact (closure ((fun f : C(X,Y) => f x) '' A)) :=
  ⟨compactClosure_necessary A, fun h => compactClosure_of_conditions A h.1 h.2⟩

/-- Math Workspace anchor: h-8ef40e08b970d4e2

 in particular the same criterion holds for the explicitly
constructed compact-open series metric of the preceding chapter. -/
theorem seriesMetric_compactClosure_iff (K : CompactExhaustion X) (A : Set C(X,Y)) :
    @IsCompact _ (seriesMetric (Y := Y) K).toUniformSpace.toTopologicalSpace
      (@closure _ (seriesMetric (Y := Y) K).toUniformSpace.toTopologicalSpace A) ↔
      Equicontinuous ((↑) : A → X → Y) ∧
        ∀ x : X, IsCompact (closure ((fun f : C(X,Y) => f x) '' A)) :=
  compactClosure_iff A

end MathLibrary.Topology.LocalAscoli
