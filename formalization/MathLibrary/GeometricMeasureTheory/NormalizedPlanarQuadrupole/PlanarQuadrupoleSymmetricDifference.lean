import MathLibrary.GeometricMeasureTheory.NormalizedPlanarQuadrupole.PlanarQuadrupoleRadius
import MathLibrary.GeometricMeasureTheory.NormalizedPlanarQuadrupole.PlanarQuadrupoleAngularIntegral
import MathLibrary.GeometricMeasureTheory.RadialGraphSymmetricDifference.RadialGraphSymmetricDifference

/-! # The symmetric difference of the area-normalized planar quadrupole -/

open Filter MeasureTheory Metric Set
open scoped Topology symmDiff

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Circle" => sphere (0 : Plane) 1

private theorem normalized_radius_sq_error (t : ℝ) (θ : Circle) :
    let m := planarQuadrupoleMode θ
    normalizedPlanarQuadrupoleRadius t θ ^ 2 - 1 - 2 * t * m =
      (t ^ 2 * (m ^ 2 - 1 / 2) - t ^ 3 * m) / (1 + t ^ 2 / 2) := by
  dsimp only
  have hDen : 0 < 1 + t ^ 2 / 2 := by positivity
  unfold normalizedPlanarQuadrupoleRadius planarQuadrupoleRadius planarQuadrupoleNormalization
  rw [mul_pow, inv_pow, Real.sq_sqrt hDen.le]
  field_simp
  ring

private theorem normalized_radius_sq_error_bound {t : ℝ} (ht : |t| ≤ 1) (θ : Circle) :
    |normalizedPlanarQuadrupoleRadius t θ ^ 2 - 1 - 2 * t * planarQuadrupoleMode θ| ≤ 2 * t ^ 2 := by
  let m := planarQuadrupoleMode θ
  have hm : |m| ≤ 1 := abs_planar_quadrupole_mode_le_one θ
  have hmSq : m ^ 2 ≤ 1 := by
    have hm' := mul_self_le_mul_self (abs_nonneg m) hm
    nlinarith only [hm', sq_abs m]
  have hCenter : |m ^ 2 - 1 / 2| ≤ 1 / 2 := by
    apply abs_le.mpr
    constructor <;> linarith [sq_nonneg m]
  have hCubic : |t ^ 3 * m| ≤ t ^ 2 := by
    calc
      |t ^ 3 * m| = t ^ 2 * (|t| * |m|) := by
        rw [show t ^ 3 * m = t ^ 2 * (t * m) by ring, abs_mul, abs_mul,
          abs_of_nonneg (sq_nonneg t)]
      _ ≤ t ^ 2 * (1 * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul ht hm (abs_nonneg m) zero_le_one) (sq_nonneg t)
      _ = t ^ 2 := by simp
  have hDen : 0 < 1 + t ^ 2 / 2 := by positivity
  rw [normalized_radius_sq_error]
  change |(t ^ 2 * (m ^ 2 - 1 / 2) - t ^ 3 * m) / (1 + t ^ 2 / 2)| ≤ 2 * t ^ 2
  rw [abs_div, abs_of_pos hDen, div_le_iff₀ hDen]
  calc
    _ ≤ |t ^ 2 * (m ^ 2 - 1 / 2)| + |t ^ 3 * m| := abs_sub _ _
    _ ≤ t ^ 2 * (1 / 2) + t ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
      exact add_le_add (mul_le_mul_of_nonneg_left hCenter (sq_nonneg t)) hCubic
    _ ≤ 2 * t ^ 2 := by nlinarith [sq_nonneg t]
    _ ≤ 2 * t ^ 2 * (1 + t ^ 2 / 2) :=
      le_mul_of_one_le_right (by positivity) (by linarith [sq_nonneg t])

/-- The actual Euclidean symmetric-difference area has leading term `4 * |t|`,
with a quadratic remainder bound on the whole positive-radius range `|t| < 1`. -/
theorem normalized_planar_quadrupole_symmetric_difference_error {t : ℝ} (ht : |t| < 1) :
    abs ((volume : Measure Plane).real
      (radial_graph_domain (normalizedPlanarQuadrupoleRadius t) ∆ ball 0 1) - 4 * |t|) ≤
        2 * Real.pi * t ^ 2 := by
  let μ := radialSphereArea 1
  let f (θ : Circle) := |normalizedPlanarQuadrupoleRadius t θ ^ 2 - 1|
  let g (θ : Circle) := |2 * t * planarQuadrupoleMode θ|
  have hRadius : Continuous (normalizedPlanarQuadrupoleRadius t) :=
    continuous_planar_quadrupole_radius _ _
  have hf : Integrable f μ :=
    ((hRadius.pow 2).sub continuous_const).abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hg : Integrable g μ :=
    (continuous_const.mul continuous_planar_quadrupole_mode).abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hgValue : (∫ θ, g θ ∂μ) = 8 * |t| := by
    have hMode : (∫ θ : Circle, |planarQuadrupoleMode θ| ∂μ) = 4 :=
      integral_radial_circle_abs_quadratic_mode
    simp only [g, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [integral_const_mul, hMode]
    ring
  have hBound (θ : Circle) : |f θ - g θ| ≤ 2 * t ^ 2 :=
    (abs_abs_sub_abs_le_abs_sub _ _).trans (normalized_radius_sq_error_bound ht.le θ)
  have hInt :
      |∫ θ, f θ - g θ ∂μ| ≤ (2 * Real.pi) * (2 * t ^ 2) := by
    calc
      _ ≤ ∫ θ, |f θ - g θ| ∂μ := by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (μ := μ) (f := fun θ => f θ - g θ))
      _ ≤ ∫ _ : Circle, 2 * t ^ 2 ∂μ :=
        integral_mono (hf.sub hg).abs (integrable_const _) hBound
      _ = _ := by simp [integral_const, smul_eq_mul, μ, radial_circle_real_area]
  rw [volume_real_radial_graph_symmDiff_unit_ball hRadius (normalized_planar_quadrupole_radius_pos ht)]
  change abs ((1 / 2 : ℝ) * (∫ θ, f θ ∂μ) - 4 * |t|) ≤ _
  rw [show 4 * |t| = (1 / 2 : ℝ) * (∫ θ, g θ ∂μ) by rw [hgValue]; ring,
    ← mul_sub, ← integral_sub hf hg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact (mul_le_mul_of_nonneg_left hInt (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (by ring)

end MathLibrary.GeometricMeasureTheory
