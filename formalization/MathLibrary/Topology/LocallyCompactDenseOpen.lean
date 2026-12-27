import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.DenseEmbedding

/-!
# A locally compact dense subspace is open in a Hausdorff ambient space
-/

open Set Filter Topology TopologicalSpace

namespace MathLibrary.Topology.LocallyCompactDenseOpen

/-- Math Workspace anchor: h-44dd3d270cab47c8
A dense embedding of a locally compact space into a Hausdorff space is
an open embedding, without requiring compactness of the ambient space. -/
theorem locallyCompact_dense_isOpenEmbedding {X K : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] [TopologicalSpace K] [T2Space K]
    {e : X → K} (he : IsDenseEmbedding e) : IsOpenEmbedding e := by
  refine ⟨he.isEmbedding, isOpen_iff_mem_nhds.mpr ?_⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨C, hC, hx, _⟩ := exists_compact_subset (x := x) isOpen_univ (mem_univ x)
  obtain ⟨O, hO, heq⟩ := he.isEmbedding.isInducing.isOpen_iff.mp (isOpen_interior (s := C))
  have hxO : e x ∈ O := by
    change x ∈ e ⁻¹' O
    rwa [heq]
  have hCe : IsClosed (e '' C) := (hC.image he.continuous).isClosed
  have hsub : O ⊆ e '' C := by
    intro z hz
    by_contra hn
    obtain ⟨w, hw, hwR⟩ := he.dense.inter_open_nonempty
      (O ∩ (e '' C)ᶜ) (hO.inter hCe.isOpen_compl) ⟨z, hz, hn⟩
    obtain ⟨y, rfl⟩ := hwR
    have hy : y ∈ interior C := by
      rw [← heq]
      exact hw.1
    exact hw.2 ⟨y, interior_subset hy, rfl⟩
  exact mem_of_superset (hO.mem_nhds hxO) (hsub.trans (image_subset_range _ _))

/-- Math Workspace anchor: h-44dd3d270cab47c8
The remainder of a compact Hausdorff compactification of a locally compact
noncompact space is a nonempty compact closed set. -/
theorem compactification_remainder {X K : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {e : X → K} (he : IsDenseEmbedding e) (hn : ¬ CompactSpace X) :
    IsClosed ((range e)ᶜ) ∧ IsCompact ((range e)ᶜ) ∧ ((range e)ᶜ).Nonempty := by
  have hc : IsClosed ((range e)ᶜ) := (locallyCompact_dense_isOpenEmbedding he).isOpen_range.isClosed_compl
  refine ⟨hc, hc.isCompact, ?_⟩
  by_contra h
  have heq : range e = univ := by
    rw [← compl_empty_iff]
    exact Set.not_nonempty_iff_eq_empty.mp h
  apply hn
  refine ⟨he.isEmbedding.isCompact_iff.mpr ?_⟩
  rw [image_univ, heq]
  exact isCompact_univ

end MathLibrary.Topology.LocallyCompactDenseOpen
