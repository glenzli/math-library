import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Bases

/-!
# Mathlib reuse: basic consequences of a proper metric

All four mathematical properties are already standard Mathlib instances.
These anonymous examples replay the textbook semantics without creating
new named theorems.
-/

open Set Filter Topology TopologicalSpace Metric

variable {X : Type*} [MetricSpace X] [ProperSpace X]

-- The precise four textbook properties, using the existing instances.
example : LocallyCompactSpace X ∧ SigmaCompactSpace X ∧ CompleteSpace X ∧ SeparableSpace X :=
  ⟨locallyCompact_of_proper, sigmaCompactSpace_of_locallyCompact_secondCountable,
    complete_of_proper, SecondCountableTopology.to_separableSpace⟩

-- The textbook definition of properness and its explicit compact-ball covering.
example (o : X) : (∀ n : ℕ, IsCompact (closedBall o n)) ∧
    (⋃ n : ℕ, closedBall o n) = (univ : Set X) :=
  ⟨fun n => isCompact_closedBall o n, iUnion_closedBall_nat o⟩

-- Sigma compactness unfolded as the existence of a compact countable cover.
example : ∃ K : ℕ → Set X, (∀ n, IsCompact (K n)) ∧ (⋃ n, K n) = univ :=
  SigmaCompactSpace.exists_compact_covering

-- Actual sequential completeness.
example (u : ℕ → X) (hu : CauchySeq u) : ∃ x, Tendsto u atTop (𝓝 x) :=
  cauchySeq_tendsto_of_complete hu

-- Actual separability, with a countable dense set.
example : ∃ s : Set X, s.Countable ∧ Dense s :=
  exists_countable_dense X
