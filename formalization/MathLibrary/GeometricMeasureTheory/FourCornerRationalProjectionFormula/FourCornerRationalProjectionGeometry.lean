import MathLibrary.GeometricMeasureTheory.FourCornerCantorDust.FourCornerCantorDust
import MathLibrary.GeometricMeasureTheory.CantorProductDirections.CantorSquareGeometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! # Actual unit projections of the four-corner dust at rational slopes -/

open Set
open scoped Pointwise

namespace MathLibrary.GeometricMeasureTheory

private theorem sqrt_one_add_ratio_sq (p q : ℝ) (hq : 0 < q) :
    Real.sqrt (1 + (p / q) ^ 2) = Real.sqrt (p ^ 2 + q ^ 2) / q := by
  have hArg : 1 + (p / q) ^ 2 = (p ^ 2 + q ^ 2) / q ^ 2 := by
    field_simp [hq.ne']
    ring
  rw [hArg, Real.sqrt_div (by positivity : 0 ≤ p ^ 2 + q ^ 2), Real.sqrt_sq hq.le]

private theorem cos_sin_arctan_ratio (p q : ℝ) (hq : 0 < q) :
    Real.cos (Real.arctan (p / q)) = q / Real.sqrt (p ^ 2 + q ^ 2) ∧
      Real.sin (Real.arctan (p / q)) = p / Real.sqrt (p ^ 2 + q ^ 2) := by
  have hRoot : Real.sqrt (p ^ 2 + q ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  constructor
  · rw [Real.cos_arctan, sqrt_one_add_ratio_sq p q hq]
    field_simp [hq.ne', hRoot]
  · rw [Real.sin_arctan, sqrt_one_add_ratio_sq p q hq]
    field_simp [hq.ne', hRoot]

/-- The canonical Euclidean unit direction at slope p/q is the vector
with coordinates q and p divided by its Euclidean norm. -/
theorem planeUnitDirection_arctan_ratio (p q : ℝ) (hq : 0 < q) :
    planeUnitDirection (Real.arctan (p / q)) =
      euclideanPlaneOfPair (q / Real.sqrt (p ^ 2 + q ^ 2), p / Real.sqrt (p ^ 2 + q ^ 2)) := by
  obtain ⟨hCos, hSin⟩ := cos_sin_arctan_ratio p q hq
  apply PiLp.ext
  intro i
  fin_cases i
  · exact hCos
  · exact hSin

/-- The scalar coordinate of the actual unit projection is the weighted
coordinate sum divided by the norm of the direction vector. -/
theorem planeScalarProjection_arctan_ratio (p q : ℝ) (hq : 0 < q)
    (w : EuclideanSpace ℝ (Fin 2)) :
    planeScalarProjection (Real.arctan (p / q)) w =
      (Real.sqrt (p ^ 2 + q ^ 2))⁻¹ * (q * w 0 + p * w 1) := by
  obtain ⟨hCos, hSin⟩ := cos_sin_arctan_ratio p q hq
  rw [planeScalarProjection_eq_coordinates, hCos, hSin]
  simp only [div_eq_mul_inv]
  ring

/-- The actual unit projection of the literal four-corner set is the
correctly normalized sum of its two independent coordinate sets. -/
theorem four_corner_rational_projection_eq_scaled_sum (p q : ℕ) (hq : 0 < q) :
    planeScalarProjection (Real.arctan ((p : ℝ) / (q : ℝ))) '' fourCornerCantorDust =
      (Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))⁻¹ •
        ((q : ℝ) • fourCornerCantorSet + (p : ℝ) • fourCornerCantorSet) := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [planeScalarProjection_arctan_ratio _ _ hq']
    exact smul_mem_smul_set (add_mem_add (smul_mem_smul_set hw.1) (smul_mem_smul_set hw.2))
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    refine ⟨euclideanPlaneOfPair (x, y), ⟨hx, hy⟩, ?_⟩
    rw [planeScalarProjection_arctan_ratio _ _ hq']
    rfl

end MathLibrary.GeometricMeasureTheory
