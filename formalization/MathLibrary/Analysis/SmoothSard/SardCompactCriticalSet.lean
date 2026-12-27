import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.ContinuousInverse

open Filter Set
open scoped Topology

namespace MathLibrary.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Surjectivity is open in the operator norm when the real target is
finite-dimensional. Composition with a right inverse reduces the local
statement to openness of the units in the target endomorphism algebra. -/
theorem isOpen_surjective_continuousLinearMap :
    IsOpen {A : E →L[ℝ] F | Function.Surjective A} := by
  letI := FiniteDimensional.complete ℝ F
  apply isOpen_iff_mem_nhds.mpr
  intro A hA
  obtain ⟨S, hS⟩ := ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional hA
  have hOpen : IsOpen {B : E →L[ℝ] F | IsUnit (B.comp S)} :=
    Units.isOpen.preimage ((ContinuousLinearMap.compL ℝ F E F).flip S).continuous
  have hIdentity : A.comp S = (1 : F →L[ℝ] F) := ContinuousLinearMap.ext hS
  have hNear : {B : E →L[ℝ] F | IsUnit (B.comp S)} ∈ 𝓝 A := hOpen.mem_nhds (by
    change IsUnit (A.comp S)
    rw [hIdentity]
    exact isUnit_one)
  refine Filter.mem_of_superset hNear ?_
  intro B hB
  have hSurj : Function.Surjective (B.comp S) := (ContinuousLinearMap.isUnit_iff_bijective.mp hB).2
  intro y
  obtain ⟨z, hz⟩ := hSurj y
  exact ⟨S z, hz⟩

/-- The points in a compact set where the actual derivative is not onto form
a compact set, provided the map is `C¹` on an open neighborhood. -/
theorem isCompact_nonsurjective_fderiv_on {U K : Set E} {f : E → F} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (hK : IsCompact K) (hKU : K ⊆ U) :
    IsCompact {x ∈ K | ¬ Function.Surjective (fderiv ℝ f x)} := by
  let S := {A : E →L[ℝ] F | Function.Surjective A}
  have hClosed : IsClosed Sᶜ := (isOpen_surjective_continuousLinearMap (E := E) (F := F)).isClosed_compl
  have hContinuous := (hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU
  change IsCompact (K ∩ fderiv ℝ f ⁻¹' Sᶜ)
  exact hK.of_isClosed_subset
    (hContinuous.preimage_isClosed_of_isClosed hK.isClosed hClosed) inter_subset_left

end MathLibrary.Analysis
