import MathLibrary.GeometricMeasureTheory.SphericalNormalTube.SphereTubeDistance
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.MetricSpace.Thickening

/-! # A genuine ball in the overlap of two spherical metric tubes -/

open Metric Set

namespace MathLibrary.GeometricMeasureTheory

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Tube[" c "," R "," ε "]" => setOf (fun y : E => infDist y (sphere c R) < ε)

private theorem sphere_normal_tube_contains_ball_of_center_dist {R : ℝ} (hR : 0 < R)
    {c x : E} (hDist : dist x c = 3 * R / 2) :
    ball x (R / 4) ⊆ Tube[c, R, 3 * R / 4] := by
  intro y hy
  have hyDist := mem_ball.mp hy
  have hUpper := dist_triangle y x c
  have hLower := dist_triangle x y c
  rw [hDist] at hUpper
  rw [dist_comm x y, hDist] at hLower
  change infDist y (sphere c R) < 3 * R / 4
  rw [sphere_tube_infDist_eq_abs hR, abs_lt]
  exact ⟨by linarith, by linarith⟩

private theorem midpoint_center_distances {R : ℝ} {c₁ c₂ : E}
    (hCenters : dist c₁ c₂ = 3 * R) :
    dist (midpoint ℝ c₁ c₂) c₁ = 3 * R / 2 ∧
      dist (midpoint ℝ c₁ c₂) c₂ = 3 * R / 2 := by
  constructor
  · rw [dist_midpoint_left, Real.norm_two, hCenters]
    ring
  · rw [dist_midpoint_right, Real.norm_two, hCenters]
    ring

/-- The midpoint is at distance R/2 from each sphere. -/
theorem overlapping_sphere_tube_midpoint_infDist {R : ℝ} (hR : 0 < R)
    {c₁ c₂ : E} (hCenters : dist c₁ c₂ = 3 * R) :
    infDist (midpoint ℝ c₁ c₂) (sphere c₁ R) = R / 2 ∧
      infDist (midpoint ℝ c₁ c₂) (sphere c₂ R) = R / 2 := by
  obtain ⟨hLeft, hRight⟩ := midpoint_center_distances hCenters
  rw [sphere_tube_infDist_eq_abs hR, sphere_tube_infDist_eq_abs hR, hLeft, hRight]
  rw [abs_of_nonneg (show 0 ≤ 3 * R / 2 - R by linarith)]
  constructor <;> ring

/-- If the centers are three radii apart, the open ball of radius R/4
around their midpoint lies in both true tubes of thickness 3R/4.

Math Workspace anchor: h-82d7dd398c5f0a48
-/
theorem overlapping_sphere_tube_contains_midpoint_ball {R : ℝ} (hR : 0 < R)
    {c₁ c₂ : E} (hCenters : dist c₁ c₂ = 3 * R) :
    ball (midpoint ℝ c₁ c₂) (R / 4) ⊆
      Tube[c₁, R, 3 * R / 4] ∩ Tube[c₂, R, 3 * R / 4] := by
  obtain ⟨hLeft, hRight⟩ := midpoint_center_distances hCenters
  exact subset_inter (sphere_normal_tube_contains_ball_of_center_dist hR hLeft)
    (sphere_normal_tube_contains_ball_of_center_dist hR hRight)

/-- For positive-radius spheres, the actual distance tube of their union
is the union of the two actual distance tubes. -/
theorem two_sphere_tube_of_union {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (c₁ c₂ : E) (ε : ℝ) :
    {y | infDist y (sphere c₁ R₁ ∪ sphere c₂ R₂) < ε} =
      Tube[c₁, R₁, ε] ∪ Tube[c₂, R₂, ε] := by
  have hLeft : (sphere c₁ R₁).Nonempty := NormedSpace.sphere_nonempty.mpr hR₁.le
  have hRight : (sphere c₂ R₂).Nonempty := NormedSpace.sphere_nonempty.mpr hR₂.le
  have hTube (s : Set E) (hs : s.Nonempty) :
      thickening ε s = {y | infDist y s < ε} :=
    Set.ext fun _ => mem_thickening_iff_infDist_lt hs
  rw [← hTube (sphere c₁ R₁ ∪ sphere c₂ R₂) (hLeft.mono subset_union_left),
    ← hTube (sphere c₁ R₁) hLeft, ← hTube (sphere c₂ R₂) hRight]
  exact thickening_union ε _ _

end MathLibrary.GeometricMeasureTheory
