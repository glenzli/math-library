import MathLibrary.OpticalCoherence.CactusCycleReversal
import MathLibrary.OpticalCoherence.DisplacedGaussianExposureCumulants
import MathLibrary.OpticalCoherence.BackgroundPhotocountTransform

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ComplexOrder ProbabilityTheory BigOperators

noncomputable section
namespace MathLibrary.OpticalCoherence

/-- The centered two-mode spectrum matching the first two displaced exposure moments. -/
def matchedCenteredTwoModeSpectrum (i : Fin 2) : ℝ :=
  if i = 0 then (5 + Real.sqrt 7) / 2 else (5 - Real.sqrt 7) / 2

private theorem matched_spectrum_pos (i : Fin 2) : 0 < matchedCenteredTwoModeSpectrum i := by
  have hUpper : Real.sqrt 7 < 5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  unfold matchedCenteredTwoModeSpectrum
  split_ifs <;> linarith [Real.sqrt_nonneg 7]

private theorem matched_spectrum_sums : (∑ i, matchedCenteredTwoModeSpectrum i) = 5 ∧
    (∑ i, matchedCenteredTwoModeSpectrum i ^ 2) = 16 ∧
    2 * (∑ i, matchedCenteredTwoModeSpectrum i ^ 3) = 115 := by
  have hSq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  simp only [Fin.sum_univ_two, matchedCenteredTwoModeSpectrum, if_true,
    if_neg (show (1 : Fin 2) ≠ 0 by decide)]
  exact ⟨by ring, by nlinarith [hSq], by nlinarith [hSq]⟩

/-- Math Workspace anchor: h-f21c6eabe11f8c75.
Math Workspace anchor: h-157530a42e3dd638.
The selected positive spectrum is attained by an actual centered proper Gaussian field. -/
theorem matched_centered_two_mode_realization :
    let E := EuclideanSpace ℂ (Fin 2)
    let ν := stdGaussian E
    let b := (EuclideanSpace.basisFun (Fin 2) ℂ).toHilbertBasis
    (∀ i, 0 < matchedCenteredTwoModeSpectrum i) ∧
    ∃ B : E → E, ProperHilbertGaussian ν B ∧
      ∀ i, covariance ν B (b i) = (matchedCenteredTwoModeSpectrum i : ℂ) • b i := by
  let E := EuclideanSpace ℂ (Fin 2)
  let ν := stdGaussian E
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  let D := Matrix.diagonal fun i => (matchedCenteredTwoModeSpectrum i : ℂ)
  have hD : D.PosSemidef := Matrix.PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (matched_spectrum_pos i).le
  obtain ⟨B, hB, hCov⟩ := gaussian_realizes_every_psd D hD
  refine ⟨matched_spectrum_pos, B, hB, fun i => ?_⟩
  simp only [OrthonormalBasis.coe_toHilbertBasis]
  change covariance ν B (e i) = (matchedCenteredTwoModeSpectrum i : ℂ) • e i
  ext j
  have hEntry := finite_row_cov_eq_inner B hB.memLp i j
  rw [hCov] at hEntry
  change (covariance ν B (e i)).ofLp j = ((matchedCenteredTwoModeSpectrum i : ℂ) • e i).ofLp j
  calc
    (covariance ν B (e i)).ofLp j = D i j :=
      (EuclideanSpace.basisFun_inner (Fin 2) ℂ (covariance ν B (e i)) j).symm.trans hEntry.symm
    _ = ((matchedCenteredTwoModeSpectrum i : ℂ) • e i).ofLp j := by
      rw [← EuclideanSpace.basisFun_inner, inner_smul_right]
      change D i j = (matchedCenteredTwoModeSpectrum i : ℂ) * inner ℂ (e j) (e i)
      rw [orthonormal_iff_ite.mp e.orthonormal]
      by_cases hj : i = j
      · subst j
        simp [D]
      · simp [D, hj, Ne.symm hj]

variable {Ω Ω' H G : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [NormedAddCommGroup H] [NormedAddCommGroup G] [InnerProductSpace ℂ H] [InnerProductSpace ℂ G]
  [CompleteSpace H] [CompleteSpace G] {μ : Measure Ω} {ν : Measure Ω'}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Math Workspace anchor: h-f21c6eabe11f8c75.
Math Workspace anchor: h-157530a42e3dd638.
Exercise 16.4. The two actual exposures have equal means and variances but
different third cumulants and hence different probability laws. -/
theorem displaced_matched_centered_two_mode_cumulants_exercise
    (b : HilbertBasis Unit ℂ H) (b' : HilbertBasis (Fin 2) ℂ G) {A : Ω → H} {B : Ω' → G}
    (hA : ProperHilbertGaussian μ A) (hB : ProperHilbertGaussian ν B)
    (he : ∀ i, covariance μ A (b i) = (2 : ℂ) • b i)
    (he' : ∀ i, covariance ν B (b' i) = (matchedCenteredTwoModeSpectrum i : ℂ) • b' i)
    (m : H) (hm : ‖m‖ ^ 2 = 3) :
    let Q := fun ω => ‖m + A ω‖ ^ 2
    let Q' := fun ω => ‖B ω‖ ^ 2
    (∫ ω, Q ω ∂μ) = 5 ∧ (∫ ω, Q' ω ∂ν) = 5 ∧ Var[Q; μ] = 16 ∧ Var[Q'; ν] = 16 ∧
    iteratedDeriv 3 (cgf Q μ) 0 = 88 ∧ iteratedDeriv 3 (cgf Q' ν) 0 = 115 ∧ μ.map Q ≠ ν.map Q' := by
  let Q := fun ω => ‖m + A ω‖ ^ 2
  let Q' := fun ω => ‖B ω‖ ^ 2
  have hLeft := displaced_single_mode_cumulants_exercise b hA he m hm
  have hMean : (∫ ω, Q ω ∂μ) = 5 := by
    have h := (displaced_gaussian_exposure_mean_variance b hA (fun _ => 2) (by simpa using he) m).1
    norm_num [Fintype.sum_unique, hm] at h
    exact h
  obtain ⟨hs₁, hs₂, hs₃⟩ := matched_spectrum_sums
  have hRight := displaced_gaussian_exposure_mean_variance b' hB matchedCenteredTwoModeSpectrum he' 0
  have hRightMoments : (∫ ω, Q' ω ∂ν) = 5 ∧ Var[Q'; ν] = 16 := by simpa [Q', hs₁, hs₂] using hRight
  have hThird : iteratedDeriv 3 (cgf Q' ν) 0 = 115 := by
    have h := displaced_gaussian_exposure_cumulant_spectral b' hB matchedCenteredTwoModeSpectrum he' 0 2
    have h' : iteratedDeriv 3 (cgf Q' ν) 0 = 2 * (∑ i, matchedCenteredTwoModeSpectrum i ^ 3) := by
      simpa [Q'] using h
    exact h'.trans hs₃
  have hThird₁ : iteratedDeriv 3 (cgf Q μ) 0 = 88 := hLeft.2.2.1
  refine ⟨hMean, hRightMoments.1, hLeft.2.2.2.1, hRightMoments.2, hThird₁, hThird, ?_⟩
  intro hLaw
  change μ.map Q = ν.map Q' at hLaw
  have hMeas : AEMeasurable Q μ := displaced_exposure_aeMeasurable hA m
  have hMeas' : AEMeasurable Q' ν := by simpa [Q'] using displaced_exposure_aeMeasurable hB 0
  have hMGF : mgf Q μ = mgf Q' ν := by
    calc
      mgf Q μ = mgf id (μ.map Q) := (mgf_id_map hMeas).symm
      _ = mgf id (ν.map Q') := congrArg (mgf id) hLaw
      _ = mgf Q' ν := mgf_id_map hMeas'
  have hCGF : cgf Q μ = cgf Q' ν := by
    funext t
    unfold cgf
    rw [hMGF]
  have hDeriv := congrArg (fun f : ℝ → ℝ => iteratedDeriv 3 f 0) hCGF
  change iteratedDeriv 3 (cgf Q μ) 0 = iteratedDeriv 3 (cgf Q' ν) 0 at hDeriv
  rw [hThird₁, hThird] at hDeriv
  norm_num at hDeriv

end MathLibrary.OpticalCoherence
