import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.GDelta.Basic

/-!
# Gδ and closed subspaces of a Čech-complete space are Čech complete

The original space is given by a dense embedding onto a Gδ subset of
a compact Hausdorff space. The actual closure of the image of the
subspace is its Gδ compactification. No compactification-independence
theorem is needed.
-/

open Set Topology

namespace MathLibrary.Topology.CechCompleteSubspaces

universe u v
variable {X : Type u} {K : Type v} [TopologicalSpace X] [TopologicalSpace K]
    {e : X → K}

omit [TopologicalSpace X] in
private theorem range_subtypeEmb (Y : Set X) :
    range (IsDenseEmbedding.subtypeEmb (· ∈ Y) e) =
      ((↑) : closure (e '' Y) → K) ⁻¹' (e '' Y) := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    exact mem_image_of_mem e y.property
  · rintro ⟨y, hy, hyz⟩
    exact ⟨⟨y, hy⟩, Subtype.ext hyz⟩

private theorem gd_image (he : IsDenseEmbedding e) (hX : IsGδ (range e))
    {Y : Set X} (hY : IsGδ Y) : IsGδ (e '' Y) := by
  obtain ⟨V, hVo, hV⟩ := hY.eq_iInter_nat
  choose W hWo hWV using fun n => he.isInducing.isOpen_iff.mp (hVo n)
  have hEq : e '' Y = range e ∩ ⋂ n, W n := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨mem_range_self _, mem_iInter.mpr fun n => by
        rw [hV] at hy
        have h := mem_iInter.mp hy n
        rw [← hWV] at h
        exact h⟩
    · rintro ⟨⟨y, rfl⟩, hy⟩
      refine ⟨y, ?_, rfl⟩
      rw [hV]
      exact mem_iInter.mpr fun n => by rw [← hWV]; exact mem_iInter.mp hy n
  rw [hEq]
  exact hX.inter (IsGδ.iInter_of_isOpen hWo)

variable [CompactSpace K] [T2Space K]

/-- Math Workspace anchor: h-bc76b75db10641e9
A Gδ subspace has the actual Gδ compactification given by the closure
of its image in the given compact Hausdorff compactification. -/
theorem gdelta_subspace_compactification (he : IsDenseEmbedding e)
    (hX : IsGδ (range e)) {Y : Set X} (hY : IsGδ Y) :
    CompactSpace (closure (e '' Y)) ∧ T2Space (closure (e '' Y)) ∧
      IsDenseEmbedding (IsDenseEmbedding.subtypeEmb (· ∈ Y) e) ∧
      IsGδ (range (IsDenseEmbedding.subtypeEmb (· ∈ Y) e)) := by
  refine ⟨isCompact_iff_compactSpace.mp isClosed_closure.isCompact, inferInstance,
    he.subtype _, ?_⟩
  rw [range_subtypeEmb]
  exact isGδ_induced continuous_subtype_val (gd_image he hX hY)

/-- Math Workspace anchor: h-bc76b75db10641e9
A closed subspace is Čech complete even if it is not Gδ in the
original space. The compactification is the closure of its image. -/
theorem closed_subspace_compactification (he : IsDenseEmbedding e)
    (hX : IsGδ (range e)) {Y : Set X} (hY : IsClosed Y) :
    CompactSpace (closure (e '' Y)) ∧ T2Space (closure (e '' Y)) ∧
      IsDenseEmbedding (IsDenseEmbedding.subtypeEmb (· ∈ Y) e) ∧
      IsGδ (range (IsDenseEmbedding.subtypeEmb (· ∈ Y) e)) := by
  refine ⟨isCompact_iff_compactSpace.mp isClosed_closure.isCompact, inferInstance,
    he.subtype _, ?_⟩
  have hEq : ((↑) : closure (e '' Y) → K) ⁻¹' (e '' Y) =
      ((↑) : closure (e '' Y) → K) ⁻¹' range e := by
    ext z
    constructor
    · rintro ⟨y, _, hy⟩
      exact ⟨y, hy⟩
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_, hy⟩
      rw [← hY.closure_eq, he.isEmbedding.closure_eq_preimage_closure_image]
      simpa only [mem_preimage, hy] using z.property
  rw [range_subtypeEmb, hEq]
  exact isGδ_induced continuous_subtype_val hX

end MathLibrary.Topology.CechCompleteSubspaces
