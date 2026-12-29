import MathLibrary.NetworkFlow.MinimumCutSourceSides
import Mathlib.Order.Sublattice
import Mathlib.Tactic.Linarith

/-! # Invariant minimum-cut extremes and directed weighted cut submodularity -/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace MathLibrary.NetworkFlow.Network

variable {V E : Type*} [Fintype E] [DecidableEq V] (G : Network V E)

/-- The weighted sum of all original arcs with tail in one vertex set and
head in the other. Parallel original arcs are distinct summands.

Math Workspace anchor: h-c526057245cb2608 -/
def capacity_between (cap : E → ℝ) (A B : Finset V) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e => G.tail e ∈ A ∧ G.head e ∈ B), cap e

/-- Math Workspace anchor: h-c526057245cb2608 -/
theorem capacity_between_nonneg {cap : E → ℝ} (nonnegative : ∀ e, 0 ≤ cap e) (A B : Finset V) :
    0 ≤ G.capacity_between cap A B :=
  Finset.sum_nonneg fun e _ => nonnegative e

/-- The exact correction term in the directed cut intersection-union identity.

Math Workspace anchor: h-c526057245cb2608 -/
theorem cut_capacity_uncrossing_identity (cap : E → ℝ) (S U : Finset V) :
    G.cut_capacity cap S + G.cut_capacity cap U -
        G.cut_capacity cap (S ∩ U) - G.cut_capacity cap (S ∪ U) =
      G.capacity_between cap (S \ U) (U \ S) + G.capacity_between cap (U \ S) (S \ U) := by
  classical
  simp only [cut_capacity, leaving, capacity_between, Finset.sum_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases tailS : G.tail e ∈ S <;> by_cases tailU : G.tail e ∈ U <;>
    by_cases headS : G.head e ∈ S <;> by_cases headU : G.head e ∈ U <;>
    simp [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, tailS, tailU, headS, headU]

/-- Math Workspace anchor: h-c526057245cb2608 -/
theorem cut_capacity_submodular {cap : E → ℝ} (nonnegative : ∀ e, 0 ≤ cap e) (S U : Finset V) :
    G.cut_capacity cap (S ∩ U) + G.cut_capacity cap (S ∪ U) ≤
      G.cut_capacity cap S + G.cut_capacity cap U := by
  have equal := G.cut_capacity_uncrossing_identity cap S U
  have h₁ := G.capacity_between_nonneg nonnegative (S \ U) (U \ S)
  have h₂ := G.capacity_between_nonneg nonnegative (U \ S) (S \ U)
  linarith

/-- Intersecting or uniting two minimum source sides gives minimum source sides,
and the capacities between both pairs of disagreement blocks vanish.

Math Workspace anchor: h-d5942b7bdcc2e39e -/
theorem minimum_cuts_uncross {cap : E → ℝ} (nonnegative : ∀ e, 0 ≤ cap e)
    {s t : V} {S U : Finset V} (first : G.IsMinimumCut s t cap S) (second : G.IsMinimumCut s t cap U) :
    G.IsMinimumCut s t cap (S ∩ U) ∧ G.IsMinimumCut s t cap (S ∪ U) ∧
      G.capacity_between cap (S \ U) (U \ S) = 0 ∧ G.capacity_between cap (U \ S) (S \ U) = 0 := by
  have interSource : s ∈ S ∩ U := Finset.mem_inter.mpr ⟨first.1, second.1⟩
  have interSink : t ∉ S ∩ U := fun h => first.2.1 (Finset.mem_inter.mp h).1
  have unionSource : s ∈ S ∪ U := Finset.mem_union.mpr (.inl first.1)
  have unionSink : t ∉ S ∪ U := fun h => (Finset.mem_union.mp h).elim first.2.1 second.2.1
  have two : G.cut_capacity cap S = G.cut_capacity cap U :=
    (first.2.2 U second.1 second.2.1).antisymm (second.2.2 S first.1 first.2.1)
  have interBound := first.2.2 _ interSource interSink
  have unionBound := first.2.2 _ unionSource unionSink
  have together := G.cut_capacity_submodular nonnegative S U
  have interValue : G.cut_capacity cap (S ∩ U) = G.cut_capacity cap S := by linarith
  have unionValue : G.cut_capacity cap (S ∪ U) = G.cut_capacity cap S := by linarith
  have difference := G.cut_capacity_uncrossing_identity cap S U
  have positiveLeft := G.capacity_between_nonneg nonnegative (S \ U) (U \ S)
  have positiveRight := G.capacity_between_nonneg nonnegative (U \ S) (S \ U)
  refine ⟨⟨interSource, interSink, fun W ws wt => interValue ▸ first.2.2 W ws wt⟩,
    ⟨unionSource, unionSink, fun W ws wt => unionValue ▸ first.2.2 W ws wt⟩, ?_, ?_⟩ <;> linarith

/-- The absence of any positive-capacity crossing between the two disagreement
blocks, for each individual original label and both orientations.

Math Workspace anchor: h-d5942b7bdcc2e39e -/
theorem minimum_cut_disagreement_arc_zero {cap : E → ℝ} (nonnegative : ∀ e, 0 ≤ cap e)
    {s t : V} {S U : Finset V} (first : G.IsMinimumCut s t cap S) (second : G.IsMinimumCut s t cap U)
    {e : E} (crossing :
      (G.tail e ∈ S \ U ∧ G.head e ∈ U \ S) ∨ (G.tail e ∈ U \ S ∧ G.head e ∈ S \ U)) :
    cap e = 0 := by
  have crossing_zero {A B : Finset V} (zero : G.capacity_between cap A B = 0)
      (he : G.tail e ∈ A ∧ G.head e ∈ B) : cap e = 0 := by
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => nonnegative a)).mp zero e
      (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩)
  have h := G.minimum_cuts_uncross nonnegative first second
  exact crossing.elim (crossing_zero h.2.2.1) (crossing_zero h.2.2.2)

/-- The minimum-cut source sides are a sublattice of the inclusion lattice,
with intersection and union as its inherited binary operations.

Math Workspace anchor: h-d5942b7bdcc2e39e -/
def minimumCutSublattice (cap : E → ℝ) (s t : V) (nonnegative : ∀ e, 0 ≤ cap e) :
    Sublattice (Finset V) where
  carrier := {S | G.IsMinimumCut s t cap S}
  supClosed' := by
    intro S first U second
    exact (G.minimum_cuts_uncross nonnegative first second).2.1
  infClosed' := by
    intro S first U second
    exact (G.minimum_cuts_uncross nonnegative first second).1

variable [Fintype V]

/-- Math Workspace anchor: h-d5942b7bdcc2e39e -/
theorem minimumCutSublattice_finite_nonempty (cap : E → ℝ) {s t : V} (distinct : s ≠ t)
    (nonnegative : ∀ e, 0 ≤ cap e) :
    Finite (G.minimumCutSublattice cap s t nonnegative) ∧
      Nonempty (G.minimumCutSublattice cap s t nonnegative) := by
  obtain ⟨_, cut, _, minimal, _⟩ := G.max_flow_min_cut_real distinct cap nonnegative
  exact ⟨inferInstance, ⟨⟨cut, minimal⟩⟩⟩

/-- The sink-reaching set, and therefore its complementary greatest minimum
source side, is independent of which maximum flow is used.

Math Workspace anchor: h-94e0cdc6a7975065 -/
theorem residual_sink_set_eq_of_maxima {cap f g : E → ℝ} {s t : V}
    (distinct : s ≠ t) (first : G.IsMaximumFlow s t cap f) (second : G.IsMaximumFlow s t cap g) :
    G.residual_sink_set cap f t = G.residual_sink_set cap g t := by
  have h₁ := G.minimum_cut_source_extremes distinct first
  have h₂ := G.minimum_cut_source_extremes distinct second
  have greatest :
      Finset.univ \ G.residual_sink_set cap f t = Finset.univ \ G.residual_sink_set cap g t :=
    Finset.Subset.antisymm (h₂.2.2 _ h₁.2.1).2 (h₁.2.2 _ h₂.2.1).2
  ext v
  have equivalent := Iff.of_eq (congrArg (fun S : Finset V => v ∈ S) greatest)
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at equivalent
  exact not_iff_not.mp equivalent

end MathLibrary.NetworkFlow.Network
