import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

/-- Scalar integration against a finite signed measure, using its genuine
Jordan positive and negative measures. -/
def bvSignedTestIntegral {α : Type*} [MeasurableSpace α] (s : SignedMeasure α) (φ : α → ℝ) : ℝ :=
  (∫ x, φ x ∂s.toJordanDecomposition.posPart) - (∫ x, φ x ∂s.toJordanDecomposition.negPart)

section SignedDensity

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}

/-- The Jordan measures of the true signed density are its positive and
negative densities, even when the function is only a.e. measurable. -/
theorem bv_signed_jordan_parts_withDensity (hg : Integrable g μ) :
    (SignedMeasure.toJordanDecomposition (μ.withDensityᵥ g)).posPart = μ.withDensity (fun x => ENNReal.ofReal (g x)) ∧
      (SignedMeasure.toJordanDecomposition (μ.withDensityᵥ g)).negPart = μ.withDensity (fun x => ENNReal.ofReal (-g x)) := by
  letI hp := isFiniteMeasure_withDensity_ofReal hg.2
  letI hn := isFiniteMeasure_withDensity_ofReal hg.neg.2
  let m := hg.aemeasurable.mk g
  have hEq : g =ᵐ[μ] m := hg.aemeasurable.ae_eq_mk
  have hPos : μ.withDensity (fun x => ENNReal.ofReal (g x)) = μ.withDensity (fun x => ENNReal.ofReal (m x)) :=
    withDensity_congr_ae (hEq.mono fun _ hx => congrArg ENNReal.ofReal hx)
  have hNeg : μ.withDensity (fun x => ENNReal.ofReal (-g x)) = μ.withDensity (fun x => ENNReal.ofReal (-m x)) :=
    withDensity_congr_ae (hEq.mono fun _ hx => congrArg (fun t => ENNReal.ofReal (-t)) hx)
  have hSing : (μ.withDensity fun x => ENNReal.ofReal (g x)) ⟂ₘ (μ.withDensity fun x => ENNReal.ofReal (-g x)) := by
    rw [hPos, hNeg]
    exact withDensity_ofReal_mutuallySingular hg.aemeasurable.measurable_mk
  let j : JordanDecomposition α :=
    ⟨μ.withDensity (fun x => ENNReal.ofReal (g x)), μ.withDensity (fun x => ENNReal.ofReal (-g x)), hSing⟩
  have hJordan : SignedMeasure.toJordanDecomposition (μ.withDensityᵥ g) = j := by
    apply SignedMeasure.toJordanDecomposition_eq
    change μ.withDensityᵥ g = (μ.withDensity fun x => ENNReal.ofReal (g x)).toSignedMeasure -
      (μ.withDensity fun x => ENNReal.ofReal (-g x)).toSignedMeasure
    exact withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hg
  rw [hJordan]
  exact ⟨rfl, rfl⟩

/-- A bounded measurable test integrated against the actual signed density
has the ordinary Lebesgue integral of its product with the density. -/
theorem bv_signed_test_integral_withDensity {φ : α → ℝ} {C : ℝ} (hg : Integrable g μ)
    (hφ : AEStronglyMeasurable φ μ) (hBound : ∀ᵐ x ∂μ, |φ x| ≤ C) :
    bvSignedTestIntegral (μ.withDensityᵥ g) φ = ∫ x, φ x * g x ∂μ := by
  obtain ⟨hp, hn⟩ := bv_signed_jordan_parts_withDensity hg
  unfold bvSignedTestIntegral
  rw [hp, hn]
  rw [integral_withDensity_eq_integral_toReal_smul₀ hg.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [integral_withDensity_eq_integral_toReal_smul₀ (f := fun x => ENNReal.ofReal (-g x))
    hg.aemeasurable.neg.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal', smul_eq_mul]
  have hPos : Integrable (fun x => max (g x) 0) μ := hg.sup (integrable_zero α ℝ μ)
  have hNeg : Integrable (fun x => max (-g x) 0) μ := hg.neg.sup (integrable_zero α ℝ μ)
  have hNormBound : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C := by simpa only [Real.norm_eq_abs] using hBound
  rw [← integral_sub (hPos.mul_bdd hφ hNormBound) (hNeg.mul_bdd hφ hNormBound)]
  apply integral_congr_ae (Eventually.of_forall fun x => ?_)
  rcases le_total (g x) 0 with hx | hx
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_mul, neg_mul, zero_sub, neg_neg, mul_comm]
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), zero_mul, sub_zero, mul_comm]

/-- The actual signed total variation is the measure with density `|g|`. -/
theorem bv_signed_totalVariation_withDensity (hg : Integrable g μ) :
    SignedMeasure.totalVariation (μ.withDensityᵥ g) = μ.withDensity (fun x => ENNReal.ofReal |g x|) := by
  obtain ⟨hp, hn⟩ := bv_signed_jordan_parts_withDensity hg
  rw [SignedMeasure.totalVariation, hp, hn]
  ext s hs
  rw [Measure.add_apply, withDensity_apply _ hs, withDensity_apply _ hs, withDensity_apply _ hs,
    ← lintegral_add_left' hg.aemeasurable.ennreal_ofReal.restrict]
  apply lintegral_congr
  intro x
  rcases le_total (g x) 0 with hx | hx
  · rw [abs_of_nonpos hx, ENNReal.ofReal_eq_zero.mpr hx, zero_add]
  · rw [abs_of_nonneg hx, ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hx), add_zero]

theorem bv_signed_totalVariation_withDensity_univ (hg : Integrable g μ) :
    SignedMeasure.totalVariation (μ.withDensityᵥ g) univ = ENNReal.ofReal (∫ x, |g x| ∂μ) := by
  rw [bv_signed_totalVariation_withDensity hg, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ofReal_integral_eq_lintegral_ofReal hg.abs (Eventually.of_forall fun _ => abs_nonneg _)]

end SignedDensity

/-- The actual pointwise linear projection of a vector measure with density
is the signed measure with the projected density. -/
theorem bv_mapRange_withDensity {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure α} {G : α → E} (hG : Integrable G μ)
    (F : E →L[ℝ] ℝ) :
    (μ.withDensityᵥ G).mapRange F.toAddMonoidHom F.continuous = μ.withDensityᵥ (fun x => F (G x)) := by
  ext s hs
  rw [VectorMeasure.mapRange_apply, withDensityᵥ_apply hG hs,
    withDensityᵥ_apply (F.integrable_comp hG) hs]
  exact (F.integral_comp_comm hG.integrableOn).symm

end MathLibrary.GeometricMeasureTheory
