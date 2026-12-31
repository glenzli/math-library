import MathLibrary.OpticalCoherence.NormalizedTriangleClosure
import MathLibrary.OpticalCoherence.BowtiePhaseClassification

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexConjugate Matrix

noncomputable section
namespace MathLibrary.OpticalCoherence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem intensity_finiteFieldConj (A : Ω → EuclideanSpace ℂ (Fin 3)) (i : Fin 3) :
    intensity μ (fun p => (finiteFieldConjCLM (A p)).ofLp i) =
      intensity μ (fun p => (A p).ofLp i) := by
  simp only [intensity, finiteFieldConj_coord, Complex.norm_conj]

/-- Conjugating the actual field conjugates its normalized covariance. -/
theorem normalizedOpticalTriangle_conj (A : Ω → EuclideanSpace ℂ (Fin 3)) :
    normalizedOpticalTriangle μ (fun p => finiteFieldConjCLM (A p)) =
      finiteEntryConjugate (normalizedOpticalTriangle μ A) := by
  ext i j
  have hc := congrArg (fun K : Matrix (Fin 3) (Fin 3) ℂ => K i j) (finiteField_conj_covariance (μ := μ) A)
  change cross μ (fun p => (finiteFieldConjCLM (A p)).ofLp i) (fun p => (finiteFieldConjCLM (A p)).ofLp j) =
    conj (cross μ (fun p => (A p).ofLp i) (fun p => (A p).ofLp j)) at hc
  simp only [normalizedOpticalTriangle, finiteEntryConjugate, Matrix.of_apply, normalizedOpticalCoherence,
    intensity_finiteFieldConj, hc, map_div₀, Complex.conj_ofReal]

/-- Math Workspace anchor: h-b7b38aff3db1ef07.
Conjugating a centered proper Gaussian field preserves the three actual intensities
sample by sample and sends the normalized closure to its conjugate. -/
theorem opticalTriangle_intensity_conjugation_ambiguity
    (A : Ω → EuclideanSpace ℂ (Fin 3)) (hA : HasGaussianLaw A μ)
    (hm : ∀ i, (∫ p, (A p).ofLp i ∂μ) = 0)
    (hp : ∀ i j, (∫ p, (A p).ofLp i * (A p).ofLp j ∂μ) = 0) :
    let A' := fun p => finiteFieldConjCLM (A p)
    let B := triangleLoopProduct (normalizedOpticalTriangle μ A)
    let B' := triangleLoopProduct (normalizedOpticalTriangle μ A')
    ProperHilbertGaussian μ A' ∧
      (∀ p, finiteIntensityVector (A' p) = finiteIntensityVector (A p)) ∧
      finiteIntensityLaw μ A' = finiteIntensityLaw μ A ∧
      B' = conj B ∧
      (Complex.arg B' : Real.Angle) = -(Complex.arg B : Real.Angle) := by
  let A' := fun p => finiteFieldConjCLM (A p)
  let B := triangleLoopProduct (normalizedOpticalTriangle μ A)
  let B' := triangleLoopProduct (normalizedOpticalTriangle μ A')
  have hInt (p : Ω) : finiteIntensityVector (A' p) = finiteIntensityVector (A p) := by
    funext i
    simp only [A', finiteIntensityVector, finiteFieldConj_coord, Complex.norm_conj]
  have hLaw : finiteIntensityLaw μ A' = finiteIntensityLaw μ A := by
    unfold finiteIntensityLaw
    congr 1
    funext p
    exact hInt p
  have hB : B' = conj B := by
    unfold B' B A'
    rw [normalizedOpticalTriangle_conj, triangle_loop_conj]
  refine ⟨finiteField_source_conj_proper A hA hm hp, hInt, hLaw, hB, ?_⟩
  change (Complex.arg B' : Real.Angle) = -(Complex.arg B : Real.Angle)
  rw [hB, Complex.arg_conj_coe_angle]

/-- Math Workspace anchor: h-b7b38aff3db1ef07.
The cosine is read by dividing the real closure by its nonzero modulus;
one zero baseline makes the product vanish. -/
theorem opticalTriangle_closure_cosine (Γ : Matrix (Fin 3) (Fin 3) ℂ) :
    let B := triangleLoopProduct Γ
    (B ≠ 0 → Real.cos (Complex.arg B) = B.re / ‖B‖) ∧
    (Γ 0 1 = 0 ∨ Γ 1 2 = 0 ∨ Γ 2 0 = 0 → B = 0) := by
  let B := triangleLoopProduct Γ
  constructor
  · intro hB
    apply (eq_div_iff (norm_ne_zero_iff.mpr hB)).mpr
    rw [mul_comm]
    exact Complex.norm_mul_cos_arg B
  · intro h
    rcases h with h | h | h <;> simp [triangleLoopProduct, *]

end MathLibrary.OpticalCoherence
