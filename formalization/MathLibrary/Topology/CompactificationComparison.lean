import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.Compact

/-!
# Comparison maps between compactifications preserve the original space
-/

open Set Filter Topology TopologicalSpace

namespace MathLibrary.Topology.CompactificationComparison

variable {X K L : Type*} [TopologicalSpace X] [TopologicalSpace K] [TopologicalSpace L]
variable {i : X → K} {j : X → L} {p : K → L}

/-- Math Workspace anchor: h-fd9ef7b0c6026d8a
A continuous map agreeing with the two dense embeddings on the original
space has singleton fibers over original points. In fact only Hausdorffness
of the source compactification is needed for this assertion. -/
theorem comparison_fiber [T2Space K]
    (hi : IsDenseEmbedding i) (hj : IsDenseEmbedding j)
    (hp : Continuous p) (hcomp : ∀ x, p (i x) = j x) (x : X) :
    p ⁻¹' {j x} = {i x} := by
  ext z
  constructor
  · intro hz
    by_contra hn
    have hne : z ≠ i x := hn
    obtain ⟨O, P, hO, hP, hzO, hxP, hOP⟩ := t2_separation hne
    obtain ⟨V, hV, hVeq⟩ :=
      hj.isInducing.isOpen_iff.mp (hP.preimage hi.continuous)
    have hxV : j x ∈ V := by
      change x ∈ j ⁻¹' V
      rw [hVeq]
      exact hxP
    have hW : IsOpen (p ⁻¹' V ∩ O) := (hV.preimage hp).inter hO
    have hzW : z ∈ p ⁻¹' V ∩ O := by
      refine ⟨?_, hzO⟩
      change p z ∈ V
      have hz' : p z = j x := hz
      rwa [hz']
    obtain ⟨y, hy⟩ := hi.dense.exists_mem_open hW ⟨z, hzW⟩
    have hyV : j y ∈ V := by
      rw [← hcomp]
      exact hy.1
    have hyP : i y ∈ P := by
      change y ∈ i ⁻¹' P
      rw [← hVeq]
      exact hyV
    exact (Set.disjoint_left.mp hOP) hy.2 hyP
  · rintro ⟨rfl⟩
    exact hcomp x

/-- Math Workspace anchor: h-fd9ef7b0c6026d8a
The full inverse image of the canonical target subspace is the canonical
source subspace. -/
theorem comparison_preimage_range [T2Space K]
    (hi : IsDenseEmbedding i) (hj : IsDenseEmbedding j)
    (hp : Continuous p) (hcomp : ∀ x, p (i x) = j x) :
    p ⁻¹' range j = range i := by
  ext z
  constructor
  · rintro ⟨x, hx⟩
    have h : z ∈ p ⁻¹' {j x} := hx.symm
    rw [comparison_fiber hi hj hp hcomp x] at h
    exact ⟨x, h.symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, (hcomp x).symm⟩

/-- Math Workspace anchor: h-fd9ef7b0c6026d8a
A comparison map from a compact space to a Hausdorff space is surjective
when its image contains a dense subspace of the target. -/
theorem comparison_surjective [CompactSpace K] [T2Space L]
    (hj : IsDenseEmbedding j) (hp : Continuous p) (hcomp : ∀ x, p (i x) = j x) :
    Function.Surjective p := by
  have hsub : range j ⊆ range p := by
    rintro _ ⟨x, rfl⟩
    exact ⟨i x, hcomp x⟩
  have hd : Dense (range p) := hj.dense.mono hsub
  have hc : IsClosed (range p) := (isCompact_range hp).isClosed
  rw [← range_eq_univ, ← hc.closure_eq, hd.closure_eq]

/-- Math Workspace anchor: h-fd9ef7b0c6026d8a
A comparison map between compact Hausdorff compactifications maps the
remainder onto exactly the remainder. -/
theorem comparison_remainder [CompactSpace K] [T2Space K] [T2Space L]
    (hi : IsDenseEmbedding i) (hj : IsDenseEmbedding j)
    (hp : Continuous p) (hcomp : ∀ x, p (i x) = j x) :
    p '' (range i)ᶜ = (range j)ᶜ := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    intro hjz
    have h : z ∈ p ⁻¹' range j := hjz
    rw [comparison_preimage_range hi hj hp hcomp] at h
    exact hz h
  · intro hy
    obtain ⟨z, rfl⟩ := comparison_surjective (i := i) hj hp hcomp y
    refine ⟨z, ?_, rfl⟩
    intro hz
    apply hy
    obtain ⟨x, rfl⟩ := hz
    exact ⟨x, (hcomp x).symm⟩

end MathLibrary.Topology.CompactificationComparison
