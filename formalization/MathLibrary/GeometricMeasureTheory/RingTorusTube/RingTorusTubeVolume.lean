import MathLibrary.GeometricMeasureTheory.RingTorusTube.RingTorusSets
import MathLibrary.GeometricMeasureTheory.RingTorusTube.RingTorusDistance
import MathLibrary.GeometricMeasureTheory.RingTorusTube.RingTorusCylindrical
import MathLibrary.GeometricMeasureTheory.RingTorusTube.RingTorusMeridianIntegral

/-! # Actual tube volume of a ring torus from the meridian annulus -/

open MeasureTheory Metric Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

/-- The volume of the distance tube follows from the real meridian annulus
and the cylindrical weight, with the tube contained away from the axis.

Math Workspace anchor: h-479cc7351d3210ed
-/
theorem ring_torus_tube_volume {R r ε : ℝ} (hε : 0 < ε)
    (hThin : ε < min r (R - r)) :
    (volume : Measure TorusAmbient) {p | infDist p (ringTorus R r) < ε} =
      ENNReal.ofReal (8 * Real.pi ^ 2 * R * r * ε) := by
  have hεr : ε < r := hThin.trans_le (min_le_left _ _)
  have hεR : ε < R - r := hThin.trans_le (min_le_right _ _)
  have hr : 0 < r := hε.trans hεr
  have hrR : r < R := by linarith
  have hS : MeasurableSet (torusMeridianAnnulus R r ε) :=
    measurableSet_ball.diff measurableSet_closedBall
  rw [ring_torus_tube_eq_meridianAnnulus_preimage hr hrR ε,
    torus_meridian_preimage_volume hS, volume_cylindrical_section _ hS]
  have hWeighted :
      (∫⁻ p in torusMeridianAnnulus R r ε, ENNReal.ofReal p.re) =
        ENNReal.ofReal (4 * Real.pi * R * r * ε) :=
    ring_torus_meridian_shell_re_lintegral hε hεr hεR
  rw [hWeighted, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi)]
  congr 1
  ring

/-- In the coordinates of the textbook parametrization, the real
Lebesgue volume of the actual tube is 8π²Rrε.

Math Workspace anchor: h-c345258e708ec2fd
-/
theorem rotating_ring_torus_tube_volume_real {R r ε : ℝ} (hε : 0 < ε)
    (hThin : ε < min r (R - r)) :
    (volume : Measure TorusAmbient).real
      {p | infDist p (Set.range (fun a : ℝ × ℝ => ringTorusParam R r a.1 a.2)) < ε} =
        8 * Real.pi ^ 2 * R * r * ε := by
  have hr : 0 < r := hε.trans (hThin.trans_le (min_le_left _ _))
  have hrR : r < R := by linarith [hThin.trans_le (min_le_right r (R - r))]
  have hR : 0 < R := hr.trans hrR
  rw [← ring_torus_eq_range_param hr hrR, measureReal_def, ring_torus_tube_volume hε hThin,
    ENNReal.toReal_ofReal (by positivity)]

end MathLibrary.GeometricMeasureTheory
