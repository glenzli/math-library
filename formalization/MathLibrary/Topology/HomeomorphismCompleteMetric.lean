import MathLibrary.Topology.HomeomorphismUniformGroup
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Polish

/-!
# The compatible complete bidirectional metric on a homeomorphism group

The sum of the uniform distances of the forward and inverse maps is
realized by the genuine L1 product metric. The graph of homeomorphism
pairs is exactly the closed set of mutually inverse continuous maps.
-/

open Set Topology TopologicalSpace
open MathLibrary.Topology.HomeomorphismUniformGroup

namespace MathLibrary.Topology.HomeomorphismCompleteMetric

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- The pair of a homeomorphism and its inverse in the actual L1 product. -/
def pairMap (h : X ≃ₜ X) : WithLp 1 (C(X, X) × C(X, X)) :=
  WithLp.toLp 1 (homeoMap h, homeoMap h.symm)

omit [CompactSpace X] in
theorem pairMap_injective : Function.Injective (pairMap (X := X)) := by
  intro h g e
  apply homeoMap_injective
  exact congrArg (fun p : WithLp 1 (C(X, X) × C(X, X)) => p.fst) e

/-- The exact bidirectional sum metric; no global instance is added. -/
noncomputable abbrev bidirectionalMetric : MetricSpace (X ≃ₜ X) :=
  MetricSpace.induced pairMap pairMap_injective inferInstance

noncomputable local instance : MetricSpace (X ≃ₜ X) := bidirectionalMetric

/-- The induced metric is precisely the source's two uniform distances.
Math Workspace anchor: h-d45ede5c2259fe9d
-/
theorem bidirectional_dist_eq (h g : X ≃ₜ X) :
    dist h g = dist (homeoMap h) (homeoMap g) +
      dist (homeoMap h.symm) (homeoMap g.symm) := by
  change dist (pairMap h) (pairMap g) = _
  rw [WithLp.prod_dist_eq_add (by simp : 0 < (1 : ENNReal).toReal)]
  simp [pairMap]

theorem pairMap_isometry : Isometry (pairMap (X := X)) :=
  Isometry.of_dist_eq fun _ _ => rfl

/-- The actual mutually inverse continuous pairs. -/
def inversePairs : Set (WithLp 1 (C(X, X) × C(X, X))) :=
  {p | p.fst.comp p.snd = ContinuousMap.id X ∧
    p.snd.comp p.fst = ContinuousMap.id X}

omit [CompactSpace X] in
theorem range_pairMap : range (pairMap (X := X)) = inversePairs := by
  ext p
  constructor
  · rintro ⟨h, rfl⟩
    constructor
    · ext x
      exact h.apply_symm_apply x
    · ext x
      exact h.symm_apply_apply x
  · rintro ⟨h₁, h₂⟩
    let f := p.fst
    let g := p.snd
    let h : X ≃ₜ X :=
      { toFun := f
        invFun := g
        left_inv := fun x => congrArg (fun k : C(X, X) => k x) h₂
        right_inv := fun x => congrArg (fun k : C(X, X) => k x) h₁
        continuous_toFun := f.continuous
        continuous_invFun := g.continuous }
    refine ⟨h, ?_⟩
    apply WithLp.ofLp_injective 1
    apply Prod.ext
    · ext x
      rfl
    · ext x
      rfl

theorem isClosed_inversePairs : IsClosed (inversePairs (X := X)) := by
  exact (isClosed_eq
    (ContinuousMap.continuous_comp'.comp
      (Continuous.prodMk (WithLp.continuous_snd 1 C(X, X) C(X, X)) (WithLp.continuous_fst 1 C(X, X) C(X, X)))) continuous_const).inter
    (isClosed_eq
      (ContinuousMap.continuous_comp'.comp
        (Continuous.prodMk (WithLp.continuous_fst 1 C(X, X) C(X, X)) (WithLp.continuous_snd 1 C(X, X) C(X, X)))) continuous_const)

/-- The bidirectional metric is complete.
Math Workspace anchor: h-d45ede5c2259fe9d
-/
theorem bidirectional_complete : CompleteSpace (X ≃ₜ X) := by
  rw [completeSpace_iff_isComplete_range pairMap_isometry.isUniformInducing, range_pairMap]
  exact isClosed_inversePairs.isComplete

theorem bidirectional_secondCountable : SecondCountableTopology (X ≃ₜ X) :=
  pairMap_isometry.isEmbedding.secondCountableTopology

/-- The bidirectional metric is separable.
Math Workspace anchor: h-d45ede5c2259fe9d
-/
theorem bidirectional_separable : SeparableSpace (X ≃ₜ X) := by
  letI := bidirectional_secondCountable (X := X)
  infer_instance

section Original

noncomputable local instance : MetricSpace (X ≃ₜ X) := uniformMetric

variable [Nonempty X]

theorem old_pair_continuous : Continuous (pairMap (X := X)) :=
  WithLp.prod_continuous_toLp _ _ _ |>.comp
    (homeoMap_isometry.continuous.prodMk
      (homeoMap_isometry.continuous.comp continuous_inverse))

end Original

variable [Nonempty X]

/-- The bidirectional and original uniform metrics induce the same topology.
Math Workspace anchor: h-d45ede5c2259fe9d
-/
theorem bidirectional_topology_eq :
    (bidirectionalMetric (X := X)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (uniformMetric (X := X)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
  change TopologicalSpace.induced pairMap _ = TopologicalSpace.induced homeoMap _
  apply le_antisymm
  · have hp : Continuous[TopologicalSpace.induced (pairMap (X := X)) inferInstance, inferInstance]
        (pairMap (X := X)) := continuous_induced_dom
    exact ((WithLp.continuous_fst 1 C(X, X) C(X, X)).comp hp).le_induced
  · exact old_pair_continuous.le_induced

/-- Polish topological group for the original uniform topology.
Math Workspace anchor: h-d45ede5c2259fe9d
-/
theorem original_polish_group :
    letI : MetricSpace (X ≃ₜ X) := uniformMetric
    letI : Group (X ≃ₜ X) := homeoGroup
    PolishSpace (X ≃ₜ X) ∧ IsTopologicalGroup (X ≃ₜ X) := by
  refine ⟨?_, uniform_topological_group⟩
  change @PolishSpace (X ≃ₜ X) (uniformMetric (X := X)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  rw [← bidirectional_topology_eq]
  letI : CompleteSpace (X ≃ₜ X) := bidirectional_complete
  letI : SecondCountableTopology (X ≃ₜ X) := bidirectional_secondCountable
  infer_instance

end MathLibrary.Topology.HomeomorphismCompleteMetric
