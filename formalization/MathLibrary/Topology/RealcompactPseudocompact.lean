import MathLibrary.Topology.PseudocompactHewitt
import MathLibrary.Topology.LindelofRealcompact

/-!
# A pseudocompact realcompact space is compact
-/

open Set Topology TopologicalSpace
open MathLibrary.Topology.HewittRealcompactification
open MathLibrary.Topology.PseudocompactGDelta
open MathLibrary.Topology.PseudocompactHewitt
open MathLibrary.Topology.LindelofRealcompact

namespace MathLibrary.Topology.RealcompactPseudocompact

/-- Math Workspace anchor: h-8df4e7697b6566fb
A realcompact space (witnessed by a closed embedding in a real product) is
pseudocompact if and only if it is compact. -/
theorem realcompact_pseudocompact_iff_compact {X I : Type*}
    [TopologicalSpace X] {i : X → I → ℝ} (hi : IsClosedEmbedding i) :
    Pseudocompact X ↔ CompactSpace X := by
  constructor
  · intro hp
    letI : T35Space X := hi.isEmbedding.t35Space
    letI : CompactSpace (Hewitt X) := pseudocompact_iff_compact_hewitt.mp hp
    obtain ⟨q, ⟨hq, he⟩, -⟩ := hewitt_extension_unique hi (id : X → X) continuous_id
    have hh : (hewittUnit : X → Hewitt X) ∘ q = id := by
      apply hewittUnit_isDenseEmbedding.dense.equalizer (continuous_hewittUnit.comp hq) continuous_id
      funext x
      change hewittUnit (q (hewittUnit x)) = hewittUnit x
      rw [he]
      rfl
    let e : X ≃ₜ Hewitt X :=
      ⟨⟨hewittUnit, q, he, fun z => congrFun hh z⟩, continuous_hewittUnit, hq⟩
    exact e.symm.compactSpace
  · intro hc
    letI := hc
    intro f hf
    obtain ⟨M, hM⟩ := (isCompact_range hf.abs).bddAbove
    exact ⟨M, fun x => hM ⟨x, rfl⟩⟩

/-- Math Workspace anchor: h-8df4e7697b6566fb
A Lindelöf completely regular Hausdorff pseudocompact space is compact. -/
theorem compact_of_lindelof_pseudocompact {X : Type*} [TopologicalSpace X]
    [T35Space X] [LindelofSpace X] (hp : Pseudocompact X) : CompactSpace X :=
  (realcompact_pseudocompact_iff_compact
    (lindelof_realcompact (X := X))).mp hp

end MathLibrary.Topology.RealcompactPseudocompact
