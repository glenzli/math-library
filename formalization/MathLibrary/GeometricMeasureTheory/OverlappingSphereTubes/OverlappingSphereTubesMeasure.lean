import MathLibrary.GeometricMeasureTheory.SphericalNormalTube.SphereTubeVolume
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Strict subadditivity for spherical tubes with positive overlap -/

open MeasureTheory Metric Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- If a positive-radius ball lies in the intersection of the two actual
metric tubes, their union has strictly less volume than the sum of the
individual tube volumes. Each tube is contained in a finite-volume ball. -/
theorem sphere_normal_tube_union_volume_real_lt_add
    {R₁ R₂ ε r : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hr : 0 < r)
    (c₁ c₂ x : E)
    (hBall : ball x r ⊆
      ({y | infDist y (sphere c₁ R₁) < ε} ∩ {y | infDist y (sphere c₂ R₂) < ε})) :
    (volume : Measure E).real
        ({y | infDist y (sphere c₁ R₁) < ε} ∪ {y | infDist y (sphere c₂ R₂) < ε}) <
      volume.real {y | infDist y (sphere c₁ R₁) < ε} +
        volume.real {y | infDist y (sphere c₂ R₂) < ε} := by
  let A : Set E := {y | infDist y (sphere c₁ R₁) < ε}
  let B : Set E := {y | infDist y (sphere c₂ R₂) < ε}
  change volume.real (A ∪ B) < volume.real A + volume.real B
  have hShell (c : E) (R : ℝ) (hR : 0 < R) :
      MeasurableSet {y | infDist y (sphere c R) < ε} ∧
        (volume : Measure E) {y | infDist y (sphere c R) < ε} < ∞ := by
    rw [sphere_normal_tube_eq_shell hR]
    refine ⟨measurableSet_ball.diff measurableSet_closedBall, ?_⟩
    exact (measure_mono (show ball c (R + ε) \ closedBall c (R - ε) ⊆ ball c (R + ε)
      from fun _ hy => hy.1)).trans_lt measure_ball_lt_top
  have hAFinite : volume A < ∞ := (hShell c₁ R₁ hR₁).2
  have hB : MeasurableSet B ∧ volume B < ∞ := hShell c₂ R₂ hR₂
  have hInterFinite : volume (A ∩ B) < ∞ :=
    (measure_mono inter_subset_left).trans_lt hAFinite
  have hInterPositive : 0 < volume.real (A ∩ B) :=
    ENNReal.toReal_pos
      ((measure_ball_pos volume x hr).trans_le (measure_mono hBall)).ne' hInterFinite.ne
  have hUnion := measureReal_union_add_inter (μ := (volume : Measure E))
    (s := A) hB.1 hAFinite.ne hB.2.ne
  linarith only [hUnion, hInterPositive]

end MathLibrary.GeometricMeasureTheory
