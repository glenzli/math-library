import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Mathlib reuse: second countability of the compact-open topology

The source and target are second countable, and the source is locally compact
Hausdorff. Mathlib proves the stronger theorem without the Hausdorff assumption.
The anonymous examples use the standard compact-open topology and its actual
countable basis, not a separately chosen topology or metric.
-/

open Set Topology TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
  [SecondCountableTopology Y]

example : SecondCountableTopology C(X, Y) :=
  ContinuousMap.instSecondCountableTopology

example :
    ∃ B : Set (Set C(X, Y)), B.Countable ∧ IsTopologicalBasis B :=
  ⟨countableBasis C(X, Y), countable_countableBasis _, isBasis_countableBasis _⟩

example (f : C(X, Y)) (O : Set C(X, Y)) (hO : IsOpen O) (hf : f ∈ O) :
    ∃ B ∈ countableBasis C(X, Y), f ∈ B ∧ B ⊆ O :=
  (isBasis_countableBasis _).mem_nhds_iff.mp (hO.mem_nhds hf)

example : SeparableSpace C(X, Y) :=
  ContinuousMap.instSeparableSpace

example (K : Set X) (hK : IsCompact K) (U : Set Y) (hU : IsOpen U)
    (f : C(X, Y)) (hf : MapsTo f K U) :
    ∃ B ∈ countableBasis C(X, Y), f ∈ B ∧ B ⊆ {g : C(X, Y) | MapsTo g K U} :=
  (isBasis_countableBasis _).mem_nhds_iff.mp
    ((ContinuousMap.isOpen_setOf_mapsTo hK hU).mem_nhds hf)
