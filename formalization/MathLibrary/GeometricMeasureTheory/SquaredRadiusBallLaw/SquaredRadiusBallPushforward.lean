import MathLibrary.GeometricMeasureTheory.SquaredRadiusBallLaw.SquaredRadiusDensityIntegral
import MathLibrary.GeometricMeasureTheory.ScalarCoareaPushforward.ScalarRegularPushforward
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Metric Set
open scoped ENNReal

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- Pushforward of the original unscaled Lebesgue volume on the open ball.
Removing the critical point at the center preserves the measure.

Math Workspace anchor: h-09d8575ed450bfc4
-/
theorem squaredRadiusBall_map_volume {m : ℕ} {R : ℝ} (hR : 0 < R) :
    Measure.map (@euclideanSquaredRadius (m+1)) ((volume : Measure 𝔼[m+1]).restrict (ball 0 R)) =
      (volume : Measure ℝ).withDensity (fun t =>
        normalizedHausdorffMeasure m (sphere (0 : 𝔼[m+1]) 1) *
          squaredRadiusDensityShape (m+1) R t) := by
  have hNoOrigin : (ball (0 : 𝔼[m+1]) R \ ({0} : Set 𝔼[m+1])) =ᵐ[volume] ball 0 R := by
    have hNull : ∀ᵐ x : 𝔼[m+1] ∂volume, x ∉ ({0} : Set 𝔼[m+1]) :=
      measure_eq_zero_iff_ae_notMem.mp (measure_singleton (0 : 𝔼[m+1]))
    filter_upwards [hNull] with x hx
    exact propext (and_iff_left hx)
  have hRestrict :
      (volume : Measure 𝔼[m+1]).restrict (ball 0 R \ {0}) =
        (volume : Measure 𝔼[m+1]).restrict (ball 0 R) :=
    Measure.restrict_congr_set hNoOrigin
  have hDensity := (scalarRegularPushforward_withDensity (m := m) (U := ball (0 : 𝔼[m+1]) R)
    (a := fun _ => 1) isOpen_ball
    (euclideanSquaredRadius_contDiff (m+1)).contDiffOn measurable_const).2
  change Measure.map (@euclideanSquaredRadius (m+1))
    (((volume : Measure 𝔼[m+1]).withDensity (1 : 𝔼[m+1] → ℝ≥0∞)).restrict
      (scalarRegularPoints (@euclideanSquaredRadius (m+1)) (ball 0 R))) = _ at hDensity
  rw [withDensity_one, euclideanSquaredRadius_regular_ball] at hDensity
  have hProfile : scalarRegularPushforwardDensity (@euclideanSquaredRadius (m+1)) (ball 0 R)
      (fun _ => 1) = fun t => normalizedHausdorffMeasure m (sphere (0 : 𝔼[m+1]) 1) *
        squaredRadiusDensityShape (m+1) R t := by
    funext t
    exact squaredRadius_regularFiber_density hR t
  rw [hProfile] at hDensity
  exact (congrArg (Measure.map (@euclideanSquaredRadius (m+1))) hRestrict).symm.trans hDensity

/-- Comparing the unit-ball mass with its density gives the area of the
actual unit sphere in normalized codimension-one measure.

Math Workspace anchor: h-09d8575ed450bfc4
-/
theorem normalizedHausdorffMeasure_unitSphere_eq_volume (m : ℕ) :
    normalizedHausdorffMeasure m (sphere (0 : 𝔼[m+1]) 1) =
      ((m+1 : ℕ) : ℝ≥0∞) * (volume : Measure 𝔼[m+1]) (ball 0 1) := by
  let ω := (volume : Measure 𝔼[m+1]) (ball 0 1)
  let σ := normalizedHausdorffMeasure m (sphere (0 : 𝔼[m+1]) 1)
  let d := m+1
  have hDpos : 0 < (d : ℝ) := by dsimp [d]; positivity
  have hDzero : (d : ℝ≥0∞) ≠ 0 := by dsimp [d]; positivity
  have hDtop : (d : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top d
  have hMass : ω = σ * ((d : ℝ≥0∞)⁻¹) := by
    calc
      ω = Measure.map (@euclideanSquaredRadius (m+1))
          ((volume : Measure 𝔼[m+1]).restrict (ball 0 1)) univ := by
         rw [Measure.map_apply (euclideanSquaredRadius_contDiff (m+1)).continuous.measurable
           MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
      _ = σ * ∫⁻ t, squaredRadiusDensityShape d 1 t := by
        rw [squaredRadiusBall_map_volume (m := m) (by norm_num : (0 : ℝ) < 1),
          withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          lintegral_const_mul _ (measurable_squaredRadiusDensityShape d 1)]
      _ = σ * ((d : ℝ≥0∞)⁻¹) := by
        rw [squaredRadius_densityShape_mass (by dsimp [d]; omega) (by norm_num : (0 : ℝ) < 1),
          one_pow, ENNReal.ofReal_div_of_pos hDpos, ENNReal.ofReal_one, ENNReal.ofReal_natCast, one_div]
  calc
    σ = σ * ((d : ℝ≥0∞)⁻¹ * (d : ℝ≥0∞)) := by rw [ENNReal.inv_mul_cancel hDzero hDtop, mul_one]
    _ = (d : ℝ≥0∞) * ω := by rw [← mul_assoc, ← hMass, mul_comm]

end MathLibrary.GeometricMeasureTheory
