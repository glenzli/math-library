import MathLibrary.GeometricMeasureTheory.RegularScalarCoarea.CountableRegularCoarea
import MathLibrary.GeometricMeasureTheory.SmoothScalarCoarea.ScalarCoareaCriticalContribution

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Set
open scoped ENNReal Gradient

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- The weighted scalar C¹ coarea formula, for the full actual fibers.
The profile is measurable in the completion of Lebesgue measure.

Math Workspace anchor: h-11406662d1783b3c
-/
theorem smoothScalar_coarea {m : ℕ} (hm : 1 ≤ m)
    {u : 𝔼[m+1] → ℝ} {U : Set 𝔼[m+1]} (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    {g : 𝔼[m+1] → ℝ≥0∞} (hg : Measurable g) :
    AEMeasurable (fun t : ℝ => ∫⁻ x in U ∩ u ⁻¹' {t}, g x
      ∂(normalizedHausdorffMeasure m : Measure 𝔼[m+1])) (volume : Measure ℝ) ∧
    (∫⁻ x in U, g x * ENNReal.ofReal ‖∇ u x‖ ∂volume) =
      ∫⁻ t : ℝ, (∫⁻ x in U ∩ u ⁻¹' {t}, g x
        ∂(normalizedHausdorffMeasure m : Measure 𝔼[m+1])) ∂volume := by
  obtain ⟨hMeas, hRegular⟩ := scalarCoarea_regular hU hu hg
  have hLevels := scalarCoarea_fiber_integral_ae_eq_regular hm hU hu g
  refine ⟨hMeas.aemeasurable.congr hLevels.symm, ?_⟩
  calc
    _ = ∫⁻ x in scalarRegularPoints u U, g x * ENNReal.ofReal ‖∇ u x‖ ∂volume :=
      scalarCoarea_volume_eq_regular hU hu g
    _ = ∫⁻ t : ℝ, (∫⁻ x in scalarRegularPoints u U ∩ u ⁻¹' {t}, g x
      ∂(normalizedHausdorffMeasure m : Measure 𝔼[m+1])) ∂volume := hRegular
    _ = _ := (lintegral_congr_ae hLevels).symm

end MathLibrary.GeometricMeasureTheory
