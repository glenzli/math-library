-- Chapter 16.1 and 16.3: real spectrum, approximate eigenvectors and exact polynomial norm.
import MathLibrary.FunctionalAnalysis.ResolventBoundaryApproximation
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Topology.Algebra.Polynomial

set_option autoImplicit false
noncomputable section
open Set Filter Polynomial
open scoped Topology
namespace MathLibrary.FunctionalAnalysis
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
local notation "Op" => H →L[ℂ] H

omit [Nontrivial H] in
/-- Each actual selfadjoint spectral point is a boundary point, since the
complex spectrum is real and a real slice has empty planar interior. -/
theorem selfadjoint_spectrum_mem_frontier (A:Op) (hA:IsSelfAdjoint A) (z:ℂ)
    (hz:z∈spectrum ℂ A) : z∈frontier (spectrum ℂ A) := by
  apply (mem_frontier_iff_notMem_interior hz).mpr
  intro hi
  have hsub : spectrum ℂ A⊆{w:ℂ|w.im≤0} := by
    intro w hw
    exact (hA.im_eq_zero_of_mem_spectrum hw).le
  have h := interior_mono hsub hi
  rw [Complex.interior_setOf_im_le] at h
  have hlt:z.im<0 := h
  rw [hA.im_eq_zero_of_mem_spectrum hz] at hlt
  exact (lt_irrefl _ hlt)

/-- Full Proposition 16.1. Use exact standard spectral reality, closed compact
nonempty complex spectrum, and the independently verified general boundary
theorem rather than reproducing the C-star spectral reality theorem. -/
theorem selfadjoint_spectrum_source_16_1 (A:Op) (hA:IsSelfAdjoint A) :
    (spectrum ℂ A).Nonempty ∧ IsCompact (spectrum ℂ A) ∧
    (∀ z∈spectrum ℂ A,z.im=0) ∧
    (∀ z∈spectrum ℂ A,∃ x:ℕ→H,(∀ n,‖x n‖=1) ∧
      Tendsto (fun n=>(A-algebraMap ℂ Op z) (x n)) atTop (𝓝 0)) := by
  refine ⟨spectrum.nonempty A,spectrum.isCompact A,fun _ hz=>hA.im_eq_zero_of_mem_spectrum hz,?_⟩
  intro z hz
  obtain ⟨x,hx,ht⟩:=boundaryResolvent_approximate A z (selfadjoint_spectrum_mem_frontier A hA z hz)
  refine ⟨x,hx,?_⟩
  have he : A-algebraMap ℂ Op z=-(algebraMap ℂ Op z-A) := by rw [neg_sub]
  rw [he]
  simpa only [ContinuousLinearMap.neg_apply,neg_zero] using ht.neg

/-- Exact Mathlib reuse for Proposition 16.3. IsGreatest is literally the
attained maximum of the norm values over the actual complex (real) spectrum. -/
example (A:Op) (hA:IsSelfAdjoint A) (p:Polynomial ℂ) :
    IsGreatest ((fun z:ℂ=>‖p.eval z‖) '' spectrum ℂ A) ‖Polynomial.aeval A p‖ := by
  have hnormal : IsStarNormal A := hA.isStarNormal
  rw [←cfc_polynomial p A hnormal]
  exact IsGreatest.norm_cfc p.eval A p.continuousOn hnormal

end MathLibrary.FunctionalAnalysis
