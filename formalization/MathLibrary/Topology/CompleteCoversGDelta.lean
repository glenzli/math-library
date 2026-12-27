import MathLibrary.Topology.CompleteBallCovers
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.DenseEmbedding

/-!
# Complete open cover sequences recover Gδ images in compactifications
-/

open Set Filter Topology TopologicalSpace

namespace MathLibrary.Topology.CompleteCoversGDelta

open CompleteBallCovers

/-- Math Workspace anchor: h-f704f54231987764
A complete open cover sequence forces the image of any dense embedding
in a compact Hausdorff space to be Gδ. -/
theorem isGdelta_range_of_complete_open_covers
    {X K : Type*} [TopologicalSpace X] [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {e : X → K} (he : IsDenseEmbedding e)
    {U : ℕ → Set (Set X)} (hU : CompleteOpenCoverSequence U) :
    IsGδ (range e) := by
  classical
  let G (n : ℕ) : Set K :=
    ⋃₀ {V : Set K | IsOpen V ∧ ∃ W ∈ U n, e ⁻¹' V ⊆ W}
  have hGo (n : ℕ) : IsOpen (G n) :=
    isOpen_sUnion (fun V hV => hV.1)
  have hEq : range e = ⋂ n, G n := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      apply mem_iInter.mpr
      intro n
      have hcover : x ∈ ⋃₀ U n := by rw [(hU.1 n).2]; exact mem_univ _
      obtain ⟨W, hW, hxW⟩ := mem_sUnion.mp hcover
      obtain ⟨V, hVo, hVeq⟩ := he.isInducing.isOpen_iff.mp ((hU.1 n).1 W hW)
      refine mem_sUnion.mpr ⟨V, ⟨hVo, W, hW, ?_⟩, ?_⟩
      · rw [hVeq]
      · change x ∈ e ⁻¹' V
        rwa [hVeq]
    · intro z hz
      let A : Set (Set X) :=
        (fun V : Set K => closure (e ⁻¹' V)) '' {V : Set K | IsOpen V ∧ z ∈ V}
      let l : Filter X := comap e (𝓝 z)
      haveI : NeBot l := he.isDenseInducing.comap_nhds_neBot z
      have hAclosed : ∀ F ∈ A, IsClosed F := by
        rintro _ ⟨V, -, rfl⟩
        exact isClosed_closure
      have hAmem : ∀ F ∈ A, F ∈ l := by
        rintro _ ⟨V, ⟨hVo, hzV⟩, rfl⟩
        exact mem_of_superset (preimage_mem_comap (hVo.mem_nhds hzV)) subset_closure
      have hFIP : ∀ T : Set (Set X), T ⊆ A → T.Finite → (⋂₀ T).Nonempty := by
        intro T hTA hTf
        exact (inferInstance : NeBot l).nonempty_of_mem
          ((sInter_mem hTf).mpr (fun F hF => hAmem F (hTA hF)))
      have hAcov : ∀ n, ∃ F ∈ A, ∃ W ∈ U n, F ⊆ W := by
        intro n
        obtain ⟨V, ⟨hVo, W, hW, hsub⟩, hzV⟩ := mem_sUnion.mp (mem_iInter.mp hz n)
        obtain ⟨C, hC, hCc, hCV⟩ := exists_mem_nhds_isClosed_subset (hVo.mem_nhds hzV)
        let V' := interior C
        have hzV' : z ∈ V' := mem_interior_iff_mem_nhds.mpr hC
        have hcl : closure V' ⊆ V := (closure_minimal interior_subset hCc).trans hCV
        refine ⟨closure (e ⁻¹' V'), ⟨V', ⟨isOpen_interior, hzV'⟩, rfl⟩,
          W, hW, ?_⟩
        exact (he.continuous.closure_preimage_subset V').trans
          ((preimage_mono hcl).trans hsub)
      obtain ⟨x, hx⟩ := hU.2 A hAclosed hFIP hAcov
      have heq : e x = z := by
        by_contra hne
        obtain ⟨W, V, hWo, hVo, hxW, hzV, hWV⟩ := t2_separation hne
        have hF : closure (e ⁻¹' V) ∈ A := ⟨V, ⟨hVo, hzV⟩, rfl⟩
        have hxcl : x ∈ closure (e ⁻¹' V) := mem_sInter.mp hx _ hF
        have hexcl : e x ∈ closure V := he.continuous.closure_preimage_subset V hxcl
        have hsub : V ⊆ Wᶜ := fun y hy hw => (Set.disjoint_left.mp hWV) hw hy
        exact (closure_minimal hsub hWo.isClosed_compl hexcl) hxW
      exact ⟨x, heq⟩
  rw [hEq]
  exact IsGδ.iInter_of_isOpen hGo

/-- Math Workspace anchor: h-f704f54231987764
A completely regular Hausdorff space with a complete open cover sequence
has Gδ image in its actual Stone–Čech compactification, providing the
witness required for Čech completeness. -/
theorem stoneCech_isGdelta_of_complete_open_covers
    {X : Type*} [TopologicalSpace X] [T35Space X]
    {U : ℕ → Set (Set X)} (hU : CompleteOpenCoverSequence U) :
    IsGδ (range (stoneCechUnit : X → StoneCech X)) :=
  isGdelta_range_of_complete_open_covers isDenseEmbedding_stoneCechUnit hU

end MathLibrary.Topology.CompleteCoversGDelta
