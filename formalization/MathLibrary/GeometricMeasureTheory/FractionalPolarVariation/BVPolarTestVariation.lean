import MathLibrary.GeometricMeasureTheory.FractionalPolarVariation.BVSignedTestIntegral
import MathLibrary.GeometricMeasureTheory.BVDirectionalTranslation.BVDirectionalTranslationCore
import MathLibrary.GeometricMeasureTheory.BVDirectionalTranslation.BVL1TestDuality

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

local notation "Space[" d "]" => EuclideanSpace ℝ (Fin d)

/-- When the distributional directional derivative is represented by a real
integrable density, its actual compact test variation is the Lebesgue `L¹`
norm of that density. The input is the signed distributional pairing. -/
theorem bv_directional_variation_eq_of_density_pairings {d : ℕ} {μ : Measure Space[d]}
    [IsFiniteMeasureOnCompacts μ] {u g : Space[d] → ℝ} {θ : Space[d]}
    (hg : Integrable g μ)
    (hPair : ∀ φ : Space[d] → ℝ, BVDirectionalTest φ →
      (∫ x, u x * (fderiv ℝ φ x) θ) = -(∫ x, φ x * g x ∂μ)) :
    bvDirectionalVariation u θ = ENNReal.ofReal (∫ x, |g x| ∂μ) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun φ => ENNReal.ofReal_le_ofReal ?_
    rw [hPair φ.val φ.property, abs_neg]
    have hInt : Integrable (fun x => φ.val x * g x) μ :=
      hg.bdd_mul φ.property.1.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using φ.property.2.2 x)
    apply abs_integral_le_integral_abs.trans (integral_mono hInt.abs hg.abs ?_)
    intro x
    change |φ.val x * g x| ≤ |g x|
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (φ.property.2.2 x)
  · rw [← bv_l1_norm_eq_test_sup hg]
    refine iSup_le fun φ => ?_
    have hφ : BVDirectionalTest φ.val := ⟨φ.property.1.of_le (by norm_num), φ.property.2⟩
    let test : {φ : Space[d] → ℝ // BVDirectionalTest φ} := ⟨φ.val, hφ⟩
    have hReal : (∫ x, g x * φ.val x ∂μ) ≤ |∫ x, u x * (fderiv ℝ test.val x) θ| := by
      change (∫ x, g x * φ.val x ∂μ) ≤ |∫ x, u x * (fderiv ℝ φ.val x) θ|
      rw [hPair φ.val hφ, abs_neg]
      calc
        _ = ∫ x, φ.val x * g x ∂μ := integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
        _ ≤ _ := le_abs_self _
    exact (ENNReal.ofReal_le_ofReal hReal).trans
      (le_iSup (fun ψ : {φ : Space[d] → ℝ // BVDirectionalTest φ} =>
        ENNReal.ofReal |∫ x, u x * (fderiv ℝ ψ.val x) θ|) test)

/-- The same variation formula using the actual signed-measure test integral. -/
theorem bv_directional_variation_eq_of_signed_density_pairings {d : ℕ} {μ : Measure Space[d]}
    [IsFiniteMeasureOnCompacts μ] {u g : Space[d] → ℝ} {θ : Space[d]}
    (hg : Integrable g μ)
    (hPair : ∀ φ : Space[d] → ℝ, BVDirectionalTest φ →
      (∫ x, u x * (fderiv ℝ φ x) θ) = -bvSignedTestIntegral (μ.withDensityᵥ g) φ) :
    bvDirectionalVariation u θ = ENNReal.ofReal (∫ x, |g x| ∂μ) := by
  apply bv_directional_variation_eq_of_density_pairings hg
  intro φ hφ
  rw [hPair φ hφ, bv_signed_test_integral_withDensity hg hφ.1.continuous.aestronglyMeasurable
    (Eventually.of_forall hφ.2.2)]

/-- The actual distributional test variation is the total mass of the true
signed total variation whenever that signed measure has an integrable density. -/
theorem bv_directional_variation_eq_signed_totalVariation_univ {d : ℕ} {μ : Measure Space[d]}
    [IsFiniteMeasureOnCompacts μ] {u g : Space[d] → ℝ} {θ : Space[d]}
    (hg : Integrable g μ)
    (hPair : ∀ φ : Space[d] → ℝ, BVDirectionalTest φ →
      (∫ x, u x * (fderiv ℝ φ x) θ) = -bvSignedTestIntegral (μ.withDensityᵥ g) φ) :
    bvDirectionalVariation u θ = SignedMeasure.totalVariation (μ.withDensityᵥ g) univ := by
  rw [bv_signed_totalVariation_withDensity_univ hg]
  exact bv_directional_variation_eq_of_signed_density_pairings hg hPair

end MathLibrary.GeometricMeasureTheory
