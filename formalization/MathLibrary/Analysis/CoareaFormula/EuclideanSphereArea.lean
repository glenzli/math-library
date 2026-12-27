import MathLibrary.Analysis.CoareaFormula.LipschitzScalarCoarea
import MathLibrary.Analysis.CoareaFormula.RadialSphereArea

namespace MathLibrary.Analysis

open MeasureTheory Metric Set
open scoped ENNReal NNReal

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- Applying scalar coarea to the norm on the open ball expresses its volume
as the integral of the normalized surface measures at the positive radii. -/
theorem radial_ball_volume_eq_surface_lintegral {d : ℕ} (R : ℝ) :
    volume (ball (0 : 𝔼[d + 1]) R) =
      ∫⁻ t in Ioo (0 : ℝ) R, μHE[d] (sphere (0 : 𝔼[d + 1]) t) := by
  have hu : LipschitzOnWith 1 (fun x : 𝔼[d + 1] => ‖x‖) (ball 0 R) :=
    lipschitzWith_one_norm.lipschitzOnWith
  have h := (lipschitz_scalar_coarea (w := fun _ => (1 : ℝ≥0∞)) isOpen_ball hu measurable_const).2
  apply radial_ball_volume_eq_surface_lintegral_of_coarea
  simpa only [one_mul] using h

/-- A sphere of radius `r` in `d+1` Euclidean dimensions has dimension `d`
normalized Hausdorff measure equal to `(d+1)` times the unit ball volume times `r^d`.

Math Workspace anchor: h-b3807e9232cb46e6
-/
theorem euclidean_sphere_surface_area {d : ℕ} {r : ℝ} (hr : 0 < r) :
    μHE[d] (sphere (0 : 𝔼[d + 1]) r) =
      (↑(d + 1 : ℕ) : ℝ≥0∞) * volume (ball (0 : 𝔼[d + 1]) 1) * ENNReal.ofReal (r ^ d) :=
  radial_sphere_measure_of_unit_ball_coarea (radial_ball_volume_eq_surface_lintegral 1) hr

/-- The normalized sphere area formula in terms of the real unit ball volume.

Math Workspace anchor: h-b3807e9232cb46e6
-/
theorem euclidean_sphere_real_surface_area {d : ℕ} {r : ℝ} (hr : 0 < r) :
    (μHE[d] : Measure 𝔼[d + 1]).real (sphere 0 r) =
      (↑(d + 1 : ℕ) : ℝ) * (volume : Measure 𝔼[d + 1]).real (ball 0 1) * r ^ d := by
  simp only [measureReal_def, euclidean_sphere_surface_area hr, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal (pow_nonneg hr.le d)]

end MathLibrary.Analysis
