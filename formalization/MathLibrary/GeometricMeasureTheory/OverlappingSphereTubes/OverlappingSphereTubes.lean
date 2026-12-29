import MathLibrary.GeometricMeasureTheory.OverlappingSphereTubes.OverlappingSphereTubeSingleVolume
import MathLibrary.GeometricMeasureTheory.OverlappingSphereTubes.OverlappingSphereTubesGeometry
import MathLibrary.GeometricMeasureTheory.OverlappingSphereTubes.OverlappingSphereTubesMeasure

/-! # Two individually valid spherical tube formulas with a positive overlap -/

open MeasureTheory Metric Set

namespace MathLibrary.GeometricMeasureTheory

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Tube[" c "," R "," ε "]" => setOf (fun y : E => infDist y (sphere c R) < ε)

/-- At thickness 3R/4, the midpoint belongs to both tubes and the actual
tube of the union has strictly smaller volume than the sum of the volumes
given by the two individual sphere formulas.

Math Workspace anchor: h-a31197c9d8567005
-/
theorem two_sphere_tubes_overlap_at_three_quarters {R : ℝ} (hR : 0 < R)
    {c₁ c₂ : E} (hCenters : dist c₁ c₂ = 3 * R) :
    let ε := 3 * R / 4
    let W := 8 * Real.pi * R ^ 2 * ε + (8 * Real.pi / 3) * ε ^ 3
    0 < ε ∧ ε < R ∧
      midpoint ℝ c₁ c₂ ∈ Tube[c₁, R, ε] ∩ Tube[c₂, R, ε] ∧
      volume.real Tube[c₁, R, ε] = W ∧ volume.real Tube[c₂, R, ε] = W ∧
      (volume : Measure E).real {y | infDist y (sphere c₁ R ∪ sphere c₂ R) < ε} <
        volume.real Tube[c₁, R, ε] + volume.real Tube[c₂, R, ε] := by
  let ε := 3 * R / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hεR : ε < R := by dsimp [ε]; linarith
  have hBall := overlapping_sphere_tube_contains_midpoint_ball hR hCenters
  have hr : 0 < R / 4 := by positivity
  refine ⟨hε, hεR, hBall (mem_ball_self hr),
    sphere_normal_tube_volume_real_eq_polynomial_at_center c₁ hε hεR,
    sphere_normal_tube_volume_real_eq_polynomial_at_center c₂ hε hεR, ?_⟩
  rw [two_sphere_tube_of_union hR hR]
  exact sphere_normal_tube_union_volume_real_lt_add hR hR hr c₁ c₂ (midpoint ℝ c₁ c₂) hBall

end MathLibrary.GeometricMeasureTheory
