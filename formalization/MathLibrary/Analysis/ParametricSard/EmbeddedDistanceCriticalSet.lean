import MathLibrary.Analysis.ParametricSard.SardEmbeddedChart
import MathLibrary.Analysis.ParametricSard.DistanceGradientJoint
import Mathlib.Topology.DiscreteSubset

namespace MathLibrary.Analysis.ParametricSard

open Set
open scoped ContDiff Topology

local notation "Space[" n "]" => EuclideanSpace ℝ (Fin n)

variable {p : ℕ} {D B : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {M : Set Space[p]}

/-- The actual critical set of half the squared distance on an embedded set,
tested in all ambient smooth charts which flatten the embedded set. -/
def embeddedDistanceCriticalSet (M : Set Space[p]) (D B : Type*)
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (b : Space[p]) : Set M :=
  {q | ∀ C : SmoothEmbeddedChart M D B, q.val ∈ C.coordinates.source →
    gradient (fun x => (1 / 2 : ℝ) * ‖C.parametrization x - b‖ ^ 2) (C.parameters q) = 0}

/-- The gradient read in a fixed embedded chart is continuous on the part of
the embedded set belonging to that chart. -/
theorem SmoothEmbeddedChart.continuousOn_distance_gradient_parameters
    (C : SmoothEmbeddedChart M D B) (b : Space[p]) :
    ContinuousOn (fun q : M =>
      gradient (fun x => (1 / 2 : ℝ) * ‖C.parametrization x - b‖ ^ 2) (C.parameters q))
      ((Subtype.val : M → Space[p]) ⁻¹' C.coordinates.source) := by
  let G := fun z : D × Space[p] =>
    gradient (fun y => (1 / 2 : ℝ) * ‖C.parametrization y - z.2‖ ^ 2) z.1
  let W := (Subtype.val : M → Space[p]) ⁻¹' C.coordinates.source
  have hG : ContinuousOn G (C.parameterDomain ×ˢ (univ : Set Space[p])) :=
    (contDiffOn_joint_distance_gradient C.parameterDomain_open C.contDiffOn_parametrization).continuousOn
  have hParams : ContinuousOn (fun q : M => C.parameters q) W :=
    C.contDiffOn_parameters.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hq => hq)
  change ContinuousOn (G ∘ fun q : M => (C.parameters q, b)) W
  exact hG.comp (hParams.prodMk continuousOn_const) (fun q hq =>
    ⟨C.parameters_mem ⟨q.property, hq⟩, mem_univ b⟩)

/-- The critical set is closed in the embedded set. -/
theorem isClosed_embeddedDistanceCriticalSet (b : Space[p]) :
    IsClosed (embeddedDistanceCriticalSet M D B b) := by
  let W : SmoothEmbeddedChart M D B → Set M := fun C => Subtype.val ⁻¹' C.coordinates.source
  let g : SmoothEmbeddedChart M D B → M → D := fun C q =>
    gradient (fun x => (1 / 2 : ℝ) * ‖C.parametrization x - b‖ ^ 2) (C.parameters q)
  have hEq : (embeddedDistanceCriticalSet M D B b)ᶜ = ⋃ C, W C ∩ g C ⁻¹' ({0} : Set D)ᶜ := by
    ext q
    simp only [embeddedDistanceCriticalSet, mem_compl_iff, mem_setOf_eq, mem_iUnion,
      mem_inter_iff, mem_preimage, mem_singleton_iff, W, g]
    push Not
    rfl
  apply isOpen_compl_iff.mp
  rw [hEq]
  apply isOpen_iUnion
  intro C
  exact (C.continuousOn_distance_gradient_parameters b).isOpen_inter_preimage
    (C.coordinates.open_source.preimage continuous_subtype_val) isOpen_compl_singleton

end MathLibrary.Analysis.ParametricSard
