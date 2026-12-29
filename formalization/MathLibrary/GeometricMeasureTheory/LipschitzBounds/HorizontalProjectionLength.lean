import Mathlib.Geometry.Euclidean.Volume.Measure

open MeasureTheory Set
open scoped ENNReal NNReal

namespace MathLibrary.GeometricMeasureTheory

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
local notation "O" => (WithLp.toLp 2 ![(0 : ℝ), 0] : Plane)
local notation "XUnit" => (WithLp.toLp 2 ![(1 : ℝ), 0] : Plane)
local notation "YUnit" => (WithLp.toLp 2 ![(0 : ℝ), 1] : Plane)
local notation "V" => segment ℝ O YUnit
local notation "projX" => (fun z : Plane => z 0)

/-- Horizontal projection of the true Euclidean plane has least Lipschitz constant one.

Math Workspace anchor: h-c462f8745a0afd54
-/
theorem horizontal_projection_isLeast_lipschitzWith :
    IsLeast {K : ℝ≥0 | LipschitzWith K (fun z : EuclideanSpace ℝ (Fin 2) => z 0)} 1 := by
  constructor
  · change LipschitzWith 1 projX
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [NNReal.coe_one, one_mul] using PiLp.dist_apply_le x y (0 : Fin 2)
  · intro K hK
    have h : LipschitzWith K projX := hK
    have hdist := h.dist_le_mul XUnit O
    have hFull : dist XUnit O = 1 := by
      rw [PiLp.dist_eq_of_L2, Fin.sum_univ_two]
      norm_num [Real.dist_eq]
    have hCoord : dist (projX XUnit) (projX O) = 1 := by
      change dist (1 : ℝ) 0 = 1
      norm_num [Real.dist_eq]
    rw [hFull, hCoord, mul_one] at hdist
    exact_mod_cast hdist

/-- Horizontal projection maps the actual vertical unit segment to the singleton at zero.

Math Workspace anchor: h-c462f8745a0afd54
-/
theorem horizontal_projection_image_vertical_unit_segment : projX '' V = ({0} : Set ℝ) := by
  let P : Plane →ᵃ[ℝ] ℝ := (PiLp.projₗ (𝕜 := ℝ) (β := fun _ : Fin 2 => ℝ) 2 0).toAffineMap
  change P '' V = _
  rw [image_segment]
  change segment ℝ (0 : ℝ) 0 = _
  exact segment_same ℝ (0 : ℝ)

/-- The vertical segment has Hausdorff length one, while its horizontal image has length zero.

Math Workspace anchor: h-c462f8745a0afd54
-/
theorem hausdorffMeasure_vertical_unit_segment_and_projection : μH[1] V = 1 ∧ μH[1] (projX '' V) = 0 := by
  constructor
  · rw [MeasureTheory.hausdorffMeasure_segment, edist_dist, PiLp.dist_eq_of_L2, Fin.sum_univ_two]
    norm_num [Real.dist_eq]
  · letI : NoAtoms (μH[1] : Measure ℝ) := Measure.noAtoms_hausdorff ℝ zero_lt_one
    rw [horizontal_projection_image_vertical_unit_segment, measure_singleton]

/-- Even this fixed least-constant-one projection admits no uniform positive
lower factor for the one-dimensional Hausdorff measure of its images.

Math Workspace anchor: h-c462f8745a0afd54
-/
theorem horizontal_projection_has_no_positive_hausdorffMeasure_lower_factor :
    ¬ ∃ c : ℝ≥0∞, 0 < c ∧ ∀ E : Set (EuclideanSpace ℝ (Fin 2)),
        c * μH[1] E ≤ μH[1] (projX '' E) := by
  rintro ⟨c, hc, h⟩
  have hV := h V
  rw [hausdorffMeasure_vertical_unit_segment_and_projection.1,
    hausdorffMeasure_vertical_unit_segment_and_projection.2, mul_one] at hV
  exact hc.not_ge hV

end MathLibrary.GeometricMeasureTheory
