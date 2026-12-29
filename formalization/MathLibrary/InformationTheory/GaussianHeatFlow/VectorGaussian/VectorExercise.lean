import MathLibrary.InformationTheory.GaussianHeatFlow.VectorGaussian.VectorConditional

/-!
# Exercise 19.5: conditional Gaussian score and the Fisher equality
-/

open scoped MeasureTheory ProbabilityTheory
open MeasureTheory ProbabilityTheory Matrix
open MathLibrary.InformationTheory.RateDistortion.VectorGaussian

namespace MathLibrary.InformationTheory.GaussianHeatFlow

noncomputable section

theorem vectorNormal_fisher_equal_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) :
    vectorFisher (vectorNormalDensity 0 (A+A) (hA.add hA)) = Matrix.trace (A+A)⁻¹ ∧
    Matrix.trace (A+A)⁻¹ = Matrix.trace A⁻¹ / 2 ∧
    vectorFisher (vectorNormalDensity 0 (A+A) (hA.add hA)) =
      (1/2 : ℝ)^2 * vectorFisher (vectorNormalDensity 0 A hA) +
      (1/2 : ℝ)^2 * vectorFisher (vectorNormalDensity 0 A hA) := by
  have hInv : (A+A)⁻¹ = (1/2 : ℝ) • A⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_smul, Matrix.add_mul, A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hA.det_pos.ne'),
      ← two_smul ℝ (1 : Matrix (Fin n) (Fin n) ℝ), smul_smul]
    norm_num
  refine ⟨vectorNormal_fisher_trace 0 (A+A) (hA.add hA), ?_, ?_⟩
  · rw [hInv, Matrix.trace_smul, smul_eq_mul]
    ring
  · rw [vectorNormal_fisher_trace 0 (A+A) (hA.add hA), vectorNormal_fisher_trace 0 A hA, hInv,
      Matrix.trace_smul, smul_eq_mul]
    ring

/-- Math Workspace anchor: #h-b36229d674d7968a

For independent centered Gaussian vectors with arbitrary positive-definite covariances,
the actual score of the first vector projects onto the score of the sum. Equal covariances
give the stated Fisher equality at the two half weights. -/
theorem vector_gaussian_projection_exercise_19_5 {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → GaussianSpace n} (hXm : Measurable X) (hYm : Measurable Y)
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hX : HasLaw X (multivariateGaussian 0 A) μ) (hY : HasLaw Y (multivariateGaussian 0 B) μ)
    (hXY : IndepFun X Y μ) :
    HasLaw (X+Y) (multivariateGaussian 0 (A+B)) μ ∧
    (μ[fun ω => vectorScore (vectorNormalDensity 0 A hA) (X ω) |
      (inferInstance : MeasurableSpace (GaussianSpace n)).comap (X+Y)] =ᵐ[μ]
      fun ω => -(matrixAction (A+B)⁻¹ ((X+Y) ω))) ∧
    (∀ z, vectorScore (vectorNormalDensity 0 (A+B) (hA.add hB)) z = -(matrixAction (A+B)⁻¹ z)) ∧
    (A = B →
      vectorFisher (vectorNormalDensity 0 (A+B) (hA.add hB)) = Matrix.trace (A+B)⁻¹ ∧
      Matrix.trace (A+B)⁻¹ = Matrix.trace A⁻¹ / 2 ∧
      vectorFisher (vectorNormalDensity 0 (A+B) (hA.add hB)) =
        (1/2 : ℝ)^2 * vectorFisher (vectorNormalDensity 0 A hA) +
        (1/2 : ℝ)^2 * vectorFisher (vectorNormalDensity 0 B hB)) := by
  refine ⟨centeredMultivariateGaussian_sum_hasLaw hX hY hXY hA.posSemidef hB.posSemidef,
    centeredMultivariateGaussian_condExp_score hXm hYm hX hY hXY hA hB, ?_, ?_⟩
  · intro z
    rw [vectorNormal_score, sub_zero]
  · intro h
    subst B
    exact vectorNormal_fisher_equal_sum A hA

end

end MathLibrary.InformationTheory.GaussianHeatFlow
