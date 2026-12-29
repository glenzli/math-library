import MathLibrary.NetworkFlow.ParametricCutEnvelope
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Actual independent two-arc branches from source to sink -/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace MathLibrary.NetworkFlow.ParametricBranches

/-- Math Workspace anchor: h-be8d25fdc9c78aec -/
abbrev Vertex (I : Type*) := Sum Bool I
/-- Math Workspace anchor: h-be8d25fdc9c78aec -/
abbrev Arc (I : Type*) := Sum I I

variable {I : Type*}

/-- Math Workspace anchor: h-be8d25fdc9c78aec -/
abbrev source : Vertex I := Sum.inl false
/-- Math Workspace anchor: h-be8d25fdc9c78aec -/
abbrev sink : Vertex I := Sum.inl true
/-- Math Workspace anchor: h-be8d25fdc9c78aec -/
abbrev internal (i : I) : Vertex I := Sum.inr i

/-- Each given internal vertex has exactly one incoming source arc and one
outgoing sink arc. The two copies of the label type distinguish those arcs.

Math Workspace anchor: h-be8d25fdc9c78aec -/
def network (I : Type*) : Network (Vertex I) (Arc I) :=
  ⟨Sum.elim (fun _ => source) internal, Sum.elim internal (fun _ => sink)⟩

/-- The actual capacity of each branch's incoming and outgoing label.

Math Workspace anchor: h-be8d25fdc9c78aec -/
def capacities (incoming outgoing : I → ℝ) : Arc I → ℝ := Sum.elim incoming outgoing

/-- Math Workspace anchor: h-be8d25fdc9c78aec -/
theorem source_ne_sink : (source : Vertex I) ≠ sink := by simp [source, sink]

/-- Two legal source sides are equal once they make the same internal choices.

Math Workspace anchor: h-be8d25fdc9c78aec -/
theorem legalSides_ext {S U : Finset (Vertex I)}
    (sS : source ∈ S) (tS : sink ∉ S) (sU : source ∈ U) (tU : sink ∉ U)
    (internal_iff : ∀ i : I, internal i ∈ S ↔ internal i ∈ U) : S = U := by
  ext v
  rcases v with b | i
  · cases b <;> simp only [show (Sum.inl false : Vertex I) = source from rfl,
      show (Sum.inl true : Vertex I) = sink from rfl, sS, tS, sU, tU]
  · exact internal_iff i

variable [DecidableEq I] [Fintype I]

/-- Every genuine cut counts exactly one of the two labelled arcs on each branch.

Math Workspace anchor: h-be8d25fdc9c78aec -/
theorem cut_capacity_eq (incoming outgoing : I → ℝ) {S : Finset (Vertex I)}
    (hs : source ∈ S) (ht : sink ∉ S) :
    (network I).cut_capacity (capacities incoming outgoing) S =
      ∑ i, if internal i ∈ S then outgoing i else incoming i := by
  simp only [Network.cut_capacity, Network.leaving, Finset.sum_filter, Fintype.sum_sum_type]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (if source ∈ S ∧ internal i ∉ S then incoming i else 0) +
    (if internal i ∈ S ∧ sink ∉ S then outgoing i else 0) =
      if internal i ∈ S then outgoing i else incoming i
  by_cases hi : internal i ∈ S <;> simp [hs, ht, hi]

/-- On a tied branch the least minimum cut excludes its internal vertex.

Math Workspace anchor: h-be8d25fdc9c78aec -/
noncomputable def leastSide (incoming outgoing : I → ℝ) : Finset (Vertex I) := by
  classical
  exact insert source ((Finset.univ.filter fun i => outgoing i < incoming i).image internal)

/-- Math Workspace anchor: h-be8d25fdc9c78aec -/
theorem source_mem_leastSide (incoming outgoing : I → ℝ) : source ∈ leastSide incoming outgoing := by
  classical
  simp [leastSide]

/-- Math Workspace anchor: h-be8d25fdc9c78aec -/
theorem sink_not_mem_leastSide (incoming outgoing : I → ℝ) :
    sink ∉ leastSide incoming outgoing := by
  classical
  simp [leastSide, source, sink, internal]

/-- Math Workspace anchor: h-be8d25fdc9c78aec -/
theorem internal_mem_leastSide (incoming outgoing : I → ℝ) (i : I) :
    internal i ∈ leastSide incoming outgoing ↔ outgoing i < incoming i := by
  classical
  simp [leastSide, source, internal]

/-- Math Workspace anchor: h-be8d25fdc9c78aec -/
theorem leastSide_capacity_eq (incoming outgoing : I → ℝ) :
    (network I).cut_capacity (capacities incoming outgoing) (leastSide incoming outgoing) =
      ∑ i, min (incoming i) (outgoing i) := by
  rw [cut_capacity_eq incoming outgoing (source_mem_leastSide incoming outgoing)
    (sink_not_mem_leastSide incoming outgoing)]
  apply Finset.sum_congr rfl
  intro i _
  rw [if_congr (internal_mem_leastSide incoming outgoing i) rfl rfl]
  split_ifs with lower
  · exact (min_eq_right lower.le).symm
  · exact (min_eq_left (le_of_not_gt lower)).symm

omit [Fintype I] in
private theorem branch_min_le (incoming outgoing : I → ℝ) (S : Finset (Vertex I)) (i : I) :
    min (incoming i) (outgoing i) ≤ (if internal i ∈ S then outgoing i else incoming i) := by
  split_ifs
  · exact min_le_right _ _
  · exact min_le_left _ _

/-- The least source side is a minimum cut of the actual labelled network.

Math Workspace anchor: h-be8d25fdc9c78aec -/
theorem leastSide_isLeast (incoming outgoing : I → ℝ) :
    IsLeast {S | (network I).IsMinimumCut source sink (capacities incoming outgoing) S}
      (leastSide incoming outgoing) := by
  have minimal : (network I).IsMinimumCut source sink (capacities incoming outgoing)
      (leastSide incoming outgoing) := by
    refine ⟨source_mem_leastSide incoming outgoing, sink_not_mem_leastSide incoming outgoing,
      fun S hs ht => ?_⟩
    rw [leastSide_capacity_eq, cut_capacity_eq incoming outgoing hs ht]
    exact Finset.sum_le_sum fun i _ => branch_min_le incoming outgoing S i
  refine ⟨minimal, ?_⟩
  intro S minimum v hv
  change (network I).IsMinimumCut source sink (capacities incoming outgoing) S at minimum
  have equal : (network I).cut_capacity (capacities incoming outgoing) (leastSide incoming outgoing) =
      (network I).cut_capacity (capacities incoming outgoing) S :=
    le_antisymm (minimal.2.2 _ minimum.1 minimum.2.1) (minimum.2.2 _ minimal.1 minimal.2.1)
  rw [leastSide_capacity_eq, cut_capacity_eq incoming outgoing minimum.1 minimum.2.1] at equal
  rcases v with b | i
  · cases b
    · exact minimum.1
    · exact False.elim (sink_not_mem_leastSide incoming outgoing hv)
  · have lower := (internal_mem_leastSide incoming outgoing i).mp hv
    by_contra excludes
    have each := (Finset.sum_eq_sum_iff_of_le
      (fun j _ => branch_min_le incoming outgoing S j)).mp equal i (Finset.mem_univ i)
    rw [if_neg excludes, min_eq_right lower.le] at each
    exact lower.ne each

omit [DecidableEq I] [Fintype I] in
/-- When incoming slopes are nonnegative and outgoing slopes nonpositive,
the exact terminal slope profile of Chapter 10 holds for the branch network.

Math Workspace anchor: h-b603fd04909e49da -/
theorem terminal_profile (incoming outgoing : I → ℝ)
    (hi : ∀ i, 0 ≤ incoming i) (ho : ∀ i, outgoing i ≤ 0) :
    (network I).TerminalSlopeProfile source sink (capacities incoming outgoing) := by
  constructor
  · rintro (i | i) h
    · exact hi i
    · simp [Network.sourceParametricArc, network, source, internal] at h
  · rintro (i | i) h
    · simp [Network.sinkParametricArc, network, sink, internal] at h
    · exact ho i
  · rintro (i | i) h k
    · exact (h (by simp [Network.sourceParametricArc, network, source, sink, internal])).elim
    · exact (k (by simp [Network.sinkParametricArc, network, source, sink, internal])).elim

omit [DecidableEq I] [Fintype I] in
/-- The branch expressions are precisely the capacities at the chosen parameter.

Math Workspace anchor: h-b603fd04909e49da -/
theorem parametricCapacity_eq (inBase outBase inSlope outSlope : I → ℝ) (origin x : ℝ) :
    Network.parametricCapacity (capacities inBase outBase) (capacities inSlope outSlope) origin x =
      capacities (fun i => inBase i + (x - origin) * inSlope i)
        (fun i => outBase i + (x - origin) * outSlope i) := by
  funext e
  cases e <;> rfl

/-- Math Workspace anchor: h-b603fd04909e49da -/
theorem parametricMinimumValue_eq_sum_min (inBase outBase inSlope outSlope : I → ℝ) (origin x : ℝ) :
    (network I).parametricMinimumValue source_ne_sink (capacities inBase outBase)
      (capacities inSlope outSlope) origin x =
    ∑ i, min (inBase i + (x - origin) * inSlope i) (outBase i + (x - origin) * outSlope i) := by
  let incoming := fun i => inBase i + (x - origin) * inSlope i
  let outgoing := fun i => outBase i + (x - origin) * outSlope i
  have actual : Network.parametricCapacity (capacities inBase outBase) (capacities inSlope outSlope) origin x =
      capacities incoming outgoing := parametricCapacity_eq inBase outBase inSlope outSlope origin x
  have minimal : (network I).IsMinimumCut source sink
      (Network.parametricCapacity (capacities inBase outBase) (capacities inSlope outSlope) origin x)
      (leastSide incoming outgoing) := by
    rw [actual]
    exact (leastSide_isLeast incoming outgoing).1
  have h := ((network I).minimum_cut_iff_line_attains source_ne_sink
    (capacities inBase outBase) (capacities inSlope outSlope) origin x minimal.1 minimal.2.1).mp minimal
  rw [← h, Network.cutLine_eq_capacity, actual]
  exact leastSide_capacity_eq incoming outgoing

end MathLibrary.NetworkFlow.ParametricBranches
