import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.MetricSpace.Polish

/-!
# Polish spaces of continuous maps with the compact-open topology

Equip the Polish target with a compatible complete metric. The actual
compact-convergence uniformity on the function space is complete and
countably generated, and its topology is definitionally the compact-open
topology. Uniform metrization then provides a genuine compatible complete
metric. The standard second-countability result completes the proof.
-/

open Set Topology Filter UniformSpace
open scoped Uniformity

namespace MathLibrary.Topology.CompactOpenPolish

/-- Math Workspace anchor: h-b6c12e763b1fe1bd

The compact-open space of continuous maps into a Polish space
is Polish when the source is locally compact Hausdorff and second countable. -/
theorem compactOpen_isPolish {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X] [PolishSpace Y] :
    PolishSpace C(X, Y) := by
  letI := TopologicalSpace.upgradeIsCompletelyMetrizable Y
  letI : CompleteSpace C(X, Y) := inferInstance
  letI : IsCountablyGenerated (𝓤 C(X, Y)) := inferInstance
  haveI : T0Space C(X, Y) := inferInstance
  haveI : TopologicalSpace.IsCompletelyMetrizableSpace C(X, Y) :=
    ⟨⟨UniformSpace.metricSpace C(X, Y), rfl, inferInstance⟩⟩
  haveI : SecondCountableTopology C(X, Y) := ContinuousMap.instSecondCountableTopology
  constructor

end MathLibrary.Topology.CompactOpenPolish
