import MathLibrary.GeometricMeasureTheory.SemicubicalCusp.CuspGeometry
import Mathlib.Topology.Order.IntermediateValue

namespace MathLibrary.GeometricMeasureTheory

open Set

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The physical radius of the cusp has a parameter in the original
horizontal interval for every positive radius below one.

Math Workspace anchor: h-d2b4c517e8086ac4
-/
theorem cusp_exists_radial_parameter {r : ℝ} (hr : 0 < r) (hsmall : r < 1) :
    ∃ s ∈ Icc (0 : ℝ) 1, s * Real.sqrt (1 + s) = r := by
  let radial (s : ℝ) := s * Real.sqrt (1 + s)
  have hContinuous : Continuous radial :=
    continuous_id.mul (Real.continuous_sqrt.comp (continuous_const.add continuous_id))
  have hLower : radial 0 ≤ r := by simpa [radial] using hr.le
  have hUpper : r ≤ radial 1 := by
    have hRoot : (1 : ℝ) ≤ Real.sqrt (1 + 1) := by
      simpa only [Real.sqrt_one] using (Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 1 + 1))
    simpa only [radial, one_mul] using hsmall.le.trans hRoot
  exact intermediate_value_Icc zero_le_one hContinuous.continuousOn ⟨hLower, hUpper⟩

/-- The entire true horizontal line is the parametrized axis over the real line. -/
theorem cuspHorizontalLine_eq_range :
    (cuspHorizontalLine : Set Plane) = Set.range (fun s : ℝ => (WithLp.toLp 2 ![s, 0] : Plane)) := by
  have hScalar (s : ℝ) : s • (WithLp.toLp 2 ![1, 0] : Plane) = WithLp.toLp 2 ![s, 0] := by
    ext i
    fin_cases i <;> simp
  ext z
  change z ∈ Submodule.span ℝ ({WithLp.toLp 2 ![1, 0]} : Set Plane) ↔ _
  simp only [Submodule.mem_span_singleton, hScalar, mem_range]

end MathLibrary.GeometricMeasureTheory
