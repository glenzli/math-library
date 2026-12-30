import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Normed.Operator.FredholmAlternative

set_option autoImplicit false
noncomputable section
open Set RCLike Module End
namespace MathLibrary.FunctionalAnalysis
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Both endpoint gaps would contradict the standard Rayleigh norm theorem. -/
theorem selfAdjoint_norm_or_neg_mem_spectrum (T : H →L[𝕜] H) [Nontrivial H]
    (hT : T.IsSymmetric) :
    ((‖T‖:ℝ):𝕜) ∈ spectrum 𝕜 T ∨ ((-‖T‖:ℝ):𝕜) ∈ spectrum 𝕜 T := by
  by_contra! hh
  rcases hh with ⟨hp,hm⟩
  have hp' : algebraMap ℝ 𝕜 ‖T‖ ∈ resolventSet 𝕜 T := by
    simpa [spectrum,Set.mem_compl_iff] using hp
  have hm' : -algebraMap ℝ 𝕜 ‖T‖ ∈ resolventSet 𝕜 T := by
    simpa [spectrum,Set.mem_compl_iff,map_neg] using hm
  obtain ⟨ε,hε,hgap⟩ := T.abs_rayleighQuotient_le_of_norm_mem_resolventSet hp' hm'
  have hM : (⨆ x, |T.rayleighQuotient x|) ≤ ‖T‖-ε := ciSup_le hgap
  rw [← T.norm_eq_iSup_rayleighQuotient hT] at hM
  linarith

omit [CompleteSpace H] in
/-- Normalize a genuine eigenvector in the same Hilbert space. -/
theorem normalized_eigenvector_of_hasEigenvalue (T : H →L[𝕜] H) {r : ℝ}
    (hr : HasEigenvalue T.toLinearMap (r:𝕜)) :
    ∃ u : H, ‖u‖=1 ∧ T u = (r:𝕜) • u := by
  obtain ⟨x,hx,hne⟩ := hr.exists_hasEigenvector
  have he : T x = (r:𝕜) • x := mem_eigenspace_iff.mp hx
  let a : 𝕜 := (‖x‖⁻¹ : ℝ)
  refine ⟨a • x,?_,?_⟩
  · rw [norm_smul]
    change ‖((‖x‖⁻¹:ℝ):𝕜)‖*‖x‖=1
    rw [RCLike.norm_ofReal,abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  · rw [map_smul,he,smul_comm]

/-- Exact source: a nonzero compact selfadjoint Hilbert operator has a unit
eigenvector with real eigenvalue whose modulus equals the operator norm.
Math Workspace anchor: h-2b2517b349146a1c 最大模特征值 -/
theorem compactSelfAdjoint_extremal_eigenvalue (T : H →L[𝕜] H)
    (hc : IsCompactOperator T) (hs : T.IsSymmetric) (hne : T ≠ 0) :
    ∃ (u : H) (r : ℝ), ‖u‖=1 ∧ T u = (r:𝕜) • u ∧ |r|=‖T‖ := by
  haveI : Nontrivial H := by
    apply not_subsingleton_iff_nontrivial.mp
    intro h
    letI := h
    apply hne
    ext x
    exact Subsingleton.elim _ _
  have hnorm : ‖T‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  rcases selfAdjoint_norm_or_neg_mem_spectrum T hs with hp|hm
  · have hμ : ((‖T‖:ℝ):𝕜) ≠ 0 := by exact_mod_cast hnorm
    obtain ⟨u,hu,he⟩ := normalized_eigenvector_of_hasEigenvalue T
      ((hc.hasEigenvalue_iff_mem_spectrum hμ).mpr hp)
    exact ⟨u,‖T‖,hu,he,abs_of_nonneg (norm_nonneg _)⟩
  · have hμ : ((-‖T‖:ℝ):𝕜) ≠ 0 := by exact_mod_cast neg_ne_zero.mpr hnorm
    obtain ⟨u,hu,he⟩ := normalized_eigenvector_of_hasEigenvalue T
      ((hc.hasEigenvalue_iff_mem_spectrum hμ).mpr hm)
    exact ⟨u,-‖T‖,hu,he,by simp⟩

end MathLibrary.FunctionalAnalysis
