import MathLibrary.Topology.HewittRealcompactification
import MathLibrary.Topology.PseudocompactGDelta

/-!
# Compactness of the Hewitt realcompactification characterizes pseudocompactness
-/

open Set Topology TopologicalSpace
open MathLibrary.Topology.HewittRealcompactification
open MathLibrary.Topology.PseudocompactGDelta

namespace MathLibrary.Topology.PseudocompactHewitt

/-- Math Workspace anchor: h-23dc076ebeb66c00
The actual Hewitt realcompactification is compact exactly when every
continuous real-valued function on the original space is bounded. -/
theorem pseudocompact_iff_compact_hewitt {X : Type*} [TopologicalSpace X] :
    Pseudocompact X ↔ CompactSpace (Hewitt X) := by
  constructor
  · intro hp
    classical
    choose M hM using fun f : C(X, ℝ) => hp f f.continuous
    let K : Set (C(X, ℝ) → ℝ) := Set.pi univ (fun f => Icc (-M f) (M f))
    have hKc : IsCompact K := isCompact_univ_pi (fun f => isCompact_Icc)
    have hKcl : IsClosed K := hKc.isClosed
    have hsubset : range (evaluation : X → C(X, ℝ) → ℝ) ⊆ K := by
      rintro _ ⟨x, rfl⟩ f _
      exact abs_le.mp (hM f x)
    exact isCompact_iff_compactSpace.mp
      (hKc.of_isClosed_subset isClosed_closure (closure_minimal hsubset hKcl))
  · intro h
    letI := h
    intro f hf
    let F : C(X, ℝ) := ⟨f, hf⟩
    have hproj : Continuous (fun z : Hewitt X => z.val F) :=
      (continuous_apply F).comp continuous_subtype_val
    obtain ⟨M, hM⟩ := (isCompact_range hproj.abs).bddAbove
    exact ⟨M, fun x => hM ⟨hewittUnit x, rfl⟩⟩

end MathLibrary.Topology.PseudocompactHewitt
