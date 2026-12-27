import MathLibrary.Topology.CompleteBallCovers
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Compactness.Compact

/-!
# Complete open cover sequences from a Gδ compactification witness
-/

open Set Filter Topology TopologicalSpace

namespace MathLibrary.Topology.GDeltaCompleteCovers

open CompleteBallCovers

/-- Math Workspace anchor: h-11394546a9974ded
A space admitting a compact Hausdorff compactification in which its
embedded image is Gδ (the defining witness of Čech completeness)
has a complete sequence of open covers. -/
theorem exists_complete_open_covers_of_gdelta_compactification
    {X K : Type*} [TopologicalSpace X] [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {e : X → K}
    (he : IsDenseEmbedding e) (hG : IsGδ (range e)) :
    ∃ U : ℕ → Set (Set X), CompleteOpenCoverSequence U := by
  classical
  obtain ⟨G, hGo, hGeq⟩ := hG.eq_iInter_nat
  have hV (n : ℕ) (x : X) :
      ∃ V : Set K, IsOpen V ∧ e x ∈ V ∧ closure V ⊆ G n := by
    have hxG : e x ∈ G n := by
      have hh : e x ∈ range e := mem_range_self x
      rw [hGeq] at hh
      exact mem_iInter.mp hh n
    obtain ⟨C, hCn, hCc, hCsub⟩ :=
      exists_mem_nhds_isClosed_subset ((hGo n).mem_nhds hxG)
    exact ⟨interior C, isOpen_interior, mem_interior_iff_mem_nhds.mpr hCn,
      (closure_minimal interior_subset hCc).trans hCsub⟩
  choose V hVo hxV hVcl using hV
  let U : ℕ → Set (Set X) := fun n => range (fun x : X => e ⁻¹' V n x)
  refine ⟨U, ?_, ?_⟩
  · intro n
    refine ⟨?_, eq_univ_of_forall ?_⟩
    · rintro W ⟨x, rfl⟩
      exact (hVo n x).preimage he.continuous
    · intro x
      exact mem_sUnion.mpr ⟨e ⁻¹' V n x, ⟨x, rfl⟩, hxV n x⟩
  · intro A hAc hAFIP hAcov
    let l : Filter X := generate A
    haveI : NeBot l := generate_neBot_iff.mpr hAFIP
    haveI : NeBot (map e l) := inferInstance
    obtain ⟨z, hz⟩ := exists_clusterPt_of_compactSpace (map e l)
    have hFcl (F : Set X) (hF : F ∈ A) : z ∈ closure (e '' F) :=
      hz.mem_closure_of_mem (e '' F) (image_mem_map (mem_generate_of_mem hF))
    have hzrange : z ∈ range e := by
      rw [hGeq]
      apply mem_iInter.mpr
      intro n
      obtain ⟨F, hF, _, ⟨x, rfl⟩, hsub⟩ := hAcov n
      have hsub' : e '' F ⊆ V n x := image_subset_iff.mpr hsub
      exact hVcl n x (closure_mono hsub' (hFcl F hF))
    obtain ⟨x, rfl⟩ := hzrange
    refine ⟨x, mem_sInter.mpr ?_⟩
    intro F hF
    have hxcl : x ∈ e ⁻¹' closure (e '' F) := hFcl F hF
    rw [← he.isInducing.closure_eq_preimage_closure_image, (hAc F hF).closure_eq] at hxcl
    exact hxcl

end MathLibrary.Topology.GDeltaCompleteCovers
