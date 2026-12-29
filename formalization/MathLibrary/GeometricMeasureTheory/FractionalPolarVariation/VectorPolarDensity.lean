import MathLibrary.GeometricMeasureTheory.FractionalPolarVariation.VectorDensityVariation
import MathLibrary.GeometricMeasureTheory.FractionalPolarVariation.VectorRadonNikodym

/-! # The polar density of a finite-variation Euclidean vector measure -/

open Filter MeasureTheory Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- A finite-variation Euclidean vector measure has a genuine Bochner density
of unit norm almost everywhere for its own variation measure. -/
theorem exists_euclidean_vector_measure_polar_density {X : Type*} [MeasurableSpace X] {n : ℕ}
    (D : VectorMeasure X 𝔼[n]) (hFinite : D.variation univ ≠ ∞) :
    ∃ G : X → 𝔼[n], Measurable G ∧ Integrable G D.variation ∧
      D.variation.withDensityᵥ G = D ∧ (fun x => ‖G x‖) =ᵐ[D.variation] fun _ => (1 : ℝ) := by
  letI : IsFiniteMeasure D.variation := ⟨hFinite.lt_top⟩
  obtain ⟨G, hMeas, hG, hDensity⟩ := exists_euclidean_vector_measure_rnDeriv D hFinite
  let μ := D.variation
  have hMeasure : μ.withDensity (fun x => ‖G x‖ₑ) = μ :=
    (vector_density_variation_eq hG hMeas).symm.trans (congrArg VectorMeasure.variation hDensity)
  have hRN := Measure.rnDeriv_withDensity μ hMeas.enorm
  rw [hMeasure] at hRN
  refine ⟨G, hMeas, hG, hDensity, ?_⟩
  filter_upwards [hRN.symm.trans (Measure.rnDeriv_self μ)] with x hx
  have h := congrArg ENNReal.toReal hx
  change (‖G x‖ₑ : ℝ≥0∞).toReal = (1 : ℝ≥0∞).toReal at h
  simpa only [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_one] using h

end MathLibrary.GeometricMeasureTheory
