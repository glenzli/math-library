import MathLibrary.GeometricMeasureTheory.RieszProjection.PlanarScalarProjection
import MathLibrary.GeometricMeasureTheory.RadialBarycenterFirstMode.RadialSphereAntipodal
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # The actual planar quadrupole radius -/

open Metric

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev UnitCircle := sphere (0 : Plane) 1

/-- The restriction of the quadratic polynomial (x_0^2-x_1^2) to the actual unit circle. -/
def planarQuadrupoleMode (θ : UnitCircle) : ℝ := θ.val 0 ^ 2 - θ.val 1 ^ 2

/-- The positive normalization factor in the planar exercise. -/
def planarQuadrupoleNormalization (t : ℝ) : ℝ := (Real.sqrt (1 + t ^ 2 / 2))⁻¹

def planarQuadrupoleRadius (a t : ℝ) (θ : UnitCircle) : ℝ :=
  a * (1 + t * planarQuadrupoleMode θ)

def normalizedPlanarQuadrupoleRadius (t : ℝ) : UnitCircle → ℝ :=
  planarQuadrupoleRadius (planarQuadrupoleNormalization t) t

/-- On a real angular direction the mode is exactly the cosine of twice the angle. -/
theorem planar_quadrupole_mode_at_angle (θ : ℝ) :
    planarQuadrupoleMode ⟨planeUnitDirection θ, mem_sphere_zero_iff_norm.mpr
      (norm_planeUnitDirection θ)⟩ = Real.cos (2 * θ) := by
  exact (Real.cos_two_mul' θ).symm

theorem normalized_planar_quadrupole_radius_at_angle (t θ : ℝ) :
    normalizedPlanarQuadrupoleRadius t
      ⟨planeUnitDirection θ, mem_sphere_zero_iff_norm.mpr (norm_planeUnitDirection θ)⟩ =
      planarQuadrupoleNormalization t * (1 + t * Real.cos (2 * θ)) := by
  rw [normalizedPlanarQuadrupoleRadius, planarQuadrupoleRadius, planar_quadrupole_mode_at_angle]

/-- The radius is smooth as the restriction of a polynomial in Euclidean coordinates. -/
theorem contDiff_planar_quadrupole_radius_extension (a t : ℝ) :
    ContDiff ℝ ⊤ (fun x : Plane => a * (1 + t * (x 0 ^ 2 - x 1 ^ 2))) := by
  have hCoord (i : Fin 2) : ContDiff ℝ ⊤ (fun x : Plane => x i) :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Plane →L[ℝ] ℝ).contDiff
  fun_prop

theorem continuous_planar_quadrupole_mode : Continuous planarQuadrupoleMode := by
  have hCoord (i : Fin 2) : Continuous (fun θ : UnitCircle => θ.val i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).comp continuous_subtype_val
  unfold planarQuadrupoleMode
  fun_prop

theorem continuous_planar_quadrupole_radius (a t : ℝ) : Continuous (planarQuadrupoleRadius a t) := by
  exact continuous_const.mul (continuous_const.add (continuous_const.mul continuous_planar_quadrupole_mode))

theorem planar_quadrupole_circle_coordinate_sq_sum (θ : UnitCircle) :
    θ.val 0 ^ 2 + θ.val 1 ^ 2 = 1 := by
  calc
    _ = ∑ i : Fin 2, θ.val i ^ 2 := (Fin.sum_univ_two _).symm
    _ = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, mem_sphere_zero_iff_norm.mp θ.property, one_pow]

theorem abs_planar_quadrupole_mode_le_one (θ : UnitCircle) : |planarQuadrupoleMode θ| ≤ 1 := by
  rw [abs_le, planarQuadrupoleMode]
  have h := planar_quadrupole_circle_coordinate_sq_sum θ
  constructor <;> nlinarith only [h, sq_nonneg (θ.val 0), sq_nonneg (θ.val 1)]

theorem planar_quadrupole_radius_pos {a t : ℝ} (ha : 0 < a) (ht : |t| < 1)
    (θ : UnitCircle) : 0 < planarQuadrupoleRadius a t θ := by
  have hProduct : |t * planarQuadrupoleMode θ| < 1 := calc
    _ = |t| * |planarQuadrupoleMode θ| := abs_mul _ _
    _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left (abs_planar_quadrupole_mode_le_one θ) (abs_nonneg _)
    _ < 1 := by simpa only [mul_one] using ht
  apply mul_pos ha
  linarith only [(abs_lt.mp hProduct).1]

theorem planar_quadrupole_normalization_pos (t : ℝ) : 0 < planarQuadrupoleNormalization t := by
  unfold planarQuadrupoleNormalization
  positivity

theorem normalized_planar_quadrupole_radius_pos {t : ℝ} (ht : |t| < 1) (θ : UnitCircle) :
    0 < normalizedPlanarQuadrupoleRadius t θ :=
  planar_quadrupole_radius_pos (planar_quadrupole_normalization_pos t) ht θ

theorem planar_quadrupole_radius_antipodal (a t : ℝ) (θ : UnitCircle) :
    planarQuadrupoleRadius a t (radialSphereAntipodal θ) = planarQuadrupoleRadius a t θ := by
  simp [planarQuadrupoleRadius, planarQuadrupoleMode, radialSphereAntipodal]

end MathLibrary.GeometricMeasureTheory
