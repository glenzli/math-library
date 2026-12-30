import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.FredholmAlternative
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false
noncomputable section
open Set Module End Function
namespace MathLibrary.FunctionalAnalysis
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H

/-- Source T-zI rather than Mathlib zI-T; actual two-sided bounded inverse.
No new named definition duplicates Mathlib's spectrum. -/
example (T : Op) (z : ℂ) :
    z ∈ spectrum ℂ T ↔ ¬ ∃ S : Op,
      (T-z • (1 : Op))*S = 1 ∧ S*(T-z • (1 : Op)) = 1 := by
  rw [spectrum.mem_iff,Algebra.algebraMap_eq_smul_one,← IsUnit.neg_iff,neg_sub,isUnit_iff_exists]

omit [CompleteSpace H] in
/-- Zero is an eigenvalue precisely when the actual kernel is nontrivial. -/
theorem compactSpectrum_zero_eigenvalue_iff_kernel (T : Op) :
    HasEigenvalue T.toLinearMap 0 ↔ LinearMap.ker T.toLinearMap ≠ ⊥ := by
  rw [hasEigenvalue_iff,eigenspace_zero]

omit [CompleteSpace H] in
/-- Infinite-dimensional compact operators cannot be units: otherwise their
bounded inverse composed with them would make the identity compact. -/
theorem compactSpectrum_zero_mem_of_infinite (T : Op) (hc : IsCompactOperator T)
    (hinf : ¬FiniteDimensional ℂ H) : 0 ∈ spectrum ℂ T := by
  rw [spectrum.zero_mem_iff]
  intro hu
  obtain ⟨S,_,hST⟩ := isUnit_iff_exists.mp hu
  have h := hc.clm_comp S
  have he : (S ∘ T : H → H) = id := by
    funext x
    change (S*T) x = (1 : Op) x
    rw [hST]
  rw [he] at h
  exact hinf (isCompactOperator_id_iff_finiteDimensional.mp h)

/-- In finite dimension invertibility and zero kernel agree, including the zero space. -/
theorem compactSpectrum_zero_mem_of_finite (T : Op) [FiniteDimensional ℂ H] :
    0 ∈ spectrum ℂ T ↔ LinearMap.ker T.toLinearMap ≠ ⊥ := by
  rw [ContinuousLinearMap.spectrum_eq,← Module.End.hasEigenvalue_iff_mem_spectrum,
    compactSpectrum_zero_eigenvalue_iff_kernel]

/-- Source corollary: all nonzero spectral points are genuine eigenvalues,
zero always occurs in infinite dimension but is a root only for nonzero kernel,
and finite dimensional zero spectrum agrees with nonzero kernel.
Math Workspace anchor: h-b7e6bce476d3c443 紧自伴非零谱与零 -/
theorem compactSpectrum_zero_distinction (T : Op) (hc : IsCompactOperator T)
    (_hs : T.IsSymmetric) :
    (∀ z : ℂ, z ≠ 0 → (z ∈ spectrum ℂ T ↔ HasEigenvalue T.toLinearMap z)) ∧
    ((¬FiniteDimensional ℂ H) → 0 ∈ spectrum ℂ T) ∧
    (HasEigenvalue T.toLinearMap 0 ↔ LinearMap.ker T.toLinearMap ≠ ⊥) ∧
    (FiniteDimensional ℂ H → (0 ∈ spectrum ℂ T ↔ LinearMap.ker T.toLinearMap ≠ ⊥)) := by
  refine ⟨fun z hz => (hc.hasEigenvalue_iff_mem_spectrum hz).symm,
    compactSpectrum_zero_mem_of_infinite T hc,compactSpectrum_zero_eigenvalue_iff_kernel T,?_⟩
  intro h
  letI := h
  exact compactSpectrum_zero_mem_of_finite T

end MathLibrary.FunctionalAnalysis
