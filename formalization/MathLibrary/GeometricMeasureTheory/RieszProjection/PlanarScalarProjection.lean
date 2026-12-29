import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

open scoped InnerProductSpace

namespace MathLibrary.GeometricMeasureTheory

noncomputable section

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The actual unit vector with the given angular coordinate in the Euclidean plane.

Math Workspace anchor: h-9e3eddde9d581b15
-/
def planeUnitDirection (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

/-- The scalar coordinate of Euclidean orthogonal projection onto the line with this unit direction.

Math Workspace anchor: h-9e3eddde9d581b15
-/
def planeScalarProjection (θ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : ℝ := ⟪w, planeUnitDirection θ⟫_ℝ

/-- The direction vector has Euclidean norm one.

Math Workspace anchor: h-9e3eddde9d581b15
-/
theorem norm_planeUnitDirection (θ : ℝ) : ‖planeUnitDirection θ‖ = 1 := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  change Real.sqrt (‖Real.cos θ‖^2 + ‖Real.sin θ‖^2) = 1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, add_comm, Real.sin_sq_add_cos_sq, Real.sqrt_one]

theorem planeScalarProjection_eq_coordinates (θ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    planeScalarProjection θ w = w 0 * Real.cos θ + w 1 * Real.sin θ := by
  rw [planeScalarProjection, PiLp.inner_apply, Fin.sum_univ_two]
  change ⟪w (0 : Fin 2), Real.cos θ⟫_ℝ + ⟪w (1 : Fin 2), Real.sin θ⟫_ℝ = _
  change Real.cos θ * w 0 + Real.sin θ * w 1 = _
  ring

theorem planeScalarProjection_sub (θ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    planeScalarProjection θ (x-y) = planeScalarProjection θ x - planeScalarProjection θ y := by
  exact inner_sub_left x y (planeUnitDirection θ)

/-- The scalar projection is jointly continuous in the angle and the Euclidean point. -/
theorem continuous_planeScalarProjection : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
    planeScalarProjection p.1 p.2 := by
  have hc (i : Fin 2) : Continuous fun p : ℝ × Plane => p.2 i :=
    (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) i).comp continuous_snd
  simp_rw [planeScalarProjection_eq_coordinates]
  exact ((hc 0).mul (Real.continuous_cos.comp continuous_fst)).add
    ((hc 1).mul (Real.continuous_sin.comp continuous_fst))

/-- Taking the complex argument of the actual coordinate pair gives a polar
angle and the exact shifted-cosine projection formula in the Euclidean plane.

Math Workspace anchor: h-9e3eddde9d581b15
-/
theorem exists_planeScalarProjection_polar (w : EuclideanSpace ℝ (Fin 2)) :
    ∃ φ : ℝ, w = ‖w‖ • planeUnitDirection φ ∧
      ∀ θ : ℝ, planeScalarProjection θ w = ‖w‖ * Real.cos (θ - φ) := by
  let z : ℂ := ⟨w 0, w 1⟩
  have hNorm : ‖z‖ = ‖w‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    change Real.sqrt ((w 0)^2 + (w 1)^2) = Real.sqrt (‖w 0‖^2 + ‖w 1‖^2)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have hCos : ‖w‖ * Real.cos z.arg = w 0 := by simpa only [hNorm] using Complex.norm_mul_cos_arg z
  have hSin : ‖w‖ * Real.sin z.arg = w 1 := by simpa only [hNorm] using Complex.norm_mul_sin_arg z
  refine ⟨z.arg, ?_, ?_⟩
  · apply PiLp.ext
    intro i
    fin_cases i
    · exact hCos.symm
    · exact hSin.symm
  · intro θ
    rw [planeScalarProjection_eq_coordinates, ← hCos, ← hSin, Real.cos_sub]
    ring

end

end MathLibrary.GeometricMeasureTheory
