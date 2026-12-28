import Mathlib.Topology.Separation.Regular

/-!
# Countable relatively compact basis with closure refinement

A locally compact Hausdorff second-countable space has a single countable
basis of open sets with compact closures, from which one can refine every
point-open-neighborhood pair while keeping the selected closure inside the
original open neighborhood.
-/

open Set Topology TopologicalSpace

namespace MathLibrary.Topology.CountableRelativelyCompactBasis

/-- Math Workspace anchor: h-b91eecc9e044586e

The countable relatively compact basis is obtained by retaining
all members of the standard countable basis having compact closure. -/
theorem exists_countable_basis {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X] :
    ∃ B : Set (Set X), B.Countable ∧ IsTopologicalBasis B ∧
      (∀ U ∈ B, IsCompact (closure U)) ∧
      ∀ (x : X) (O : Set X), x ∈ O → IsOpen O →
        ∃ U ∈ B, x ∈ U ∧ U ⊆ closure U ∧ closure U ⊆ O := by
  let B : Set (Set X) := {U ∈ countableBasis X | IsCompact (closure U)}
  have hB_count : B.Countable :=
    (countable_countableBasis X).mono (fun _ hU => hU.1)
  have hB_refine (x : X) (O : Set X) (hxO : x ∈ O) (hO : IsOpen O) :
      ∃ U ∈ B, x ∈ U ∧ U ⊆ closure U ∧ closure U ⊆ O := by
    obtain ⟨V, hVo, hxV, hVclO, hVc⟩ :=
      exists_open_between_and_isCompact_closure isCompact_singleton hO
        (singleton_subset_iff.mpr hxO)
    obtain ⟨U, hU0, hxU, hUV⟩ :=
      (isBasis_countableBasis X).mem_nhds_iff.mp (hVo.mem_nhds (hxV (mem_singleton x)))
    have hcl : closure U ⊆ closure V := closure_mono hUV
    have hUc : IsCompact (closure U) := hVc.of_isClosed_subset isClosed_closure hcl
    exact ⟨U, ⟨hU0, hUc⟩, hxU, subset_closure, hcl.trans hVclO⟩
  refine ⟨B, hB_count, ?_, (fun _ hU => hU.2), hB_refine⟩
  refine isTopologicalBasis_of_isOpen_of_nhds
    (fun U hU => (isBasis_countableBasis X).isOpen hU.1) ?_
  intro x O hxO hO
  obtain ⟨U, hU, hxU, hUcl, hclO⟩ := hB_refine x O hxO hO
  exact ⟨U, hU, hxU, hUcl.trans hclO⟩

end MathLibrary.Topology.CountableRelativelyCompactBasis
