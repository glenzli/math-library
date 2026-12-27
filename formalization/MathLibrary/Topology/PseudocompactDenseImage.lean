import MathLibrary.Topology.PseudocompactGDelta

/-!
# Preservation of pseudocompactness under dense maps and finite covers
-/

open Set Topology TopologicalSpace
open MathLibrary.Topology.PseudocompactGDelta

namespace MathLibrary.Topology.PseudocompactDenseImage

/-- Math Workspace anchor: h-29f592ade1dac04f
A continuous map from a pseudocompact space with dense range has
pseudocompact target. No separation hypothesis is needed. -/
theorem pseudocompact_of_continuous_denseRange {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (hp : Pseudocompact X)
    {e : X → Y} (he : Continuous e) (hd : DenseRange e) : Pseudocompact Y := by
  intro f hf
  obtain ⟨M, hM⟩ := hp (f ∘ e) (hf.comp he)
  let S : Set Y := {y | |f y| ≤ M}
  have hs : IsClosed S := isClosed_le hf.abs continuous_const
  have hsub : range e ⊆ S := by
    rintro _ ⟨x, rfl⟩
    exact hM x
  have hc : closure (range e) ⊆ S := closure_minimal hsub hs
  rw [hd.closure_range] at hc
  exact ⟨M, fun y => hc (mem_univ y)⟩

/-- Math Workspace anchor: h-29f592ade1dac04f
Pseudocompactness is preserved under continuous surjections. -/
theorem pseudocompact_of_continuous_surjective {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (hp : Pseudocompact X)
    {e : X → Y} (he : Continuous e) (hs : Function.Surjective e) :
    Pseudocompact Y :=
  pseudocompact_of_continuous_denseRange hp he hs.denseRange

/-- Math Workspace anchor: h-29f592ade1dac04f
A space with a pseudocompact dense subspace is pseudocompact. -/
theorem pseudocompact_of_dense_subspace {Y : Type*} [TopologicalSpace Y]
    {S : Set Y} (hs : Dense S) (hp : Pseudocompact (↥S)) : Pseudocompact Y := by
  apply pseudocompact_of_continuous_denseRange hp continuous_subtype_val
  simpa [DenseRange, Subtype.range_coe] using hs

/-- Math Workspace anchor: h-29f592ade1dac04f
The adjacent finite-union consequence holds for arbitrary finite covers
by pseudocompact subspaces, without open or closed hypotheses. -/
theorem pseudocompact_of_finite_cover {Y ι : Type*} [TopologicalSpace Y] [Finite ι]
    {S : ι → Set Y} (hS : ∀ i, Pseudocompact (↥(S i))) (hc : ⋃ i, S i = univ) :
    Pseudocompact Y := by
  classical
  intro f hf
  have h (i : ι) := hS i (f ∘ Subtype.val) (hf.comp continuous_subtype_val)
  choose M hM using h
  obtain ⟨B, hB⟩ := (Set.finite_range M).bddAbove
  refine ⟨B, fun y => ?_⟩
  obtain ⟨i, hy⟩ := mem_iUnion.mp (show y ∈ ⋃ i, S i by rw [hc]; exact mem_univ _)
  exact (hM i ⟨y, hy⟩).trans (hB (mem_range_self i))

end MathLibrary.Topology.PseudocompactDenseImage
