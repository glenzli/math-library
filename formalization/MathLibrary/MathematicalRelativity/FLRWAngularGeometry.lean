import MathLibrary.MathematicalRelativity.OpticalConstantCurvature
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Angular area readouts of the FLRW wavefront geometry. -/

open Matrix Set MeasureTheory
open scoped Matrix.Norms.Frobenius Interval

namespace MathLibrary.MathematicalRelativity

/-- The three normalized signs of constant spatial curvature.
Math Workspace anchor: h-84a16199c29a130f -/
inductive FLRWCurvatureSign where
  | positive
  | zero
  | negative

/-- The numerical value of the normalized spatial curvature.
Math Workspace anchor: h-84a16199c29a130f -/
def flrwCurvatureValue : FLRWCurvatureSign → ℝ
  | .positive => 1
  | .zero => 0
  | .negative => -1

/-- The radial profile on the constant-curvature spatial slice, with the common vertex data.
Math Workspace anchor: h-84a16199c29a130f -/
noncomputable def flrwSpatialRadius (K : FLRWCurvatureSign) : ℝ → ℝ :=
  opticalCurvatureSine (flrwCurvatureValue K)

/-- In the original normalization the three profiles are sine, the coordinate, and hyperbolic sine.
Math Workspace anchor: h-84a16199c29a130f -/
theorem flrw_spatial_profiles (χ : ℝ) :
    flrwSpatialRadius .positive χ = Real.sin χ ∧
    flrwSpatialRadius .zero χ = χ ∧ flrwSpatialRadius .negative χ = Real.sinh χ := by
  norm_num [flrwSpatialRadius, opticalCurvatureSine, flrwCurvatureValue]

/-- The actual choice of a positive radius, on the pre-antipodal branch for positive curvature.
Math Workspace anchor: h-84a16199c29a130f -/
theorem flrw_spatial_radius_pos {K : FLRWCurvatureSign} {χ : ℝ} (hχ : 0 < χ)
    (hBranch : K = .positive → χ < Real.pi) : 0 < flrwSpatialRadius K χ := by
  cases K with
  | positive =>
    rw [(flrw_spatial_profiles χ).1]
    exact Real.sin_pos_of_pos_of_lt_pi hχ (hBranch rfl)
  | zero => simpa [(flrw_spatial_profiles χ).2.1] using hχ
  | negative =>
    rw [(flrw_spatial_profiles χ).2.2]
    exact Real.sinh_pos_iff.mpr hχ

/-- The observed small-area density of a spherical angular metric with positive radial scale `r`.
Math Workspace anchor: h-84a16199c29a130f -/
noncomputable def flrwAngularAreaDensity (r : ℝ) (sky : OpticalScreenMatrix) : ℝ :=
  Real.sqrt |((r^2) • sky).det|

/-- The actual spatial screen density is the sky solid-angle density multiplied by `r²`.
Math Workspace anchor: h-84a16199c29a130f -/
theorem flrw_angular_area_density_scale (r : ℝ) (sky : OpticalScreenMatrix) :
    flrwAngularAreaDensity r sky = r^2 * Real.sqrt |sky.det| := by
  unfold flrwAngularAreaDensity
  rw [Matrix.det_smul, Fintype.card_fin, abs_mul, abs_of_nonneg (sq_nonneg (r^2)),
    Real.sqrt_mul (sq_nonneg (r^2)), Real.sqrt_sq (sq_nonneg r)]

/-- Angular-diameter distance defined from actual area density per unit solid-angle density.
Math Workspace anchor: h-84a16199c29a130f -/
noncomputable def flrwAngularDiameterDistance (r : ℝ) (sky : OpticalScreenMatrix) : ℝ :=
  Real.sqrt (flrwAngularAreaDensity r sky / Real.sqrt |sky.det|)

/-- The sky area ratio gives the actual angular-diameter distance at a regular source.
Math Workspace anchor: h-84a16199c29a130f -/
theorem flrw_angular_diameter_distance_eq {r : ℝ} (hr : 0 < r) {sky : OpticalScreenMatrix}
    (hsky : sky.det ≠ 0) : flrwAngularDiameterDistance r sky = r := by
  have hden := (Real.sqrt_pos.mpr (abs_pos.mpr hsky)).ne'
  rw [flrwAngularDiameterDistance, flrw_angular_area_density_scale, mul_div_cancel_right₀ _ hden,
    Real.sqrt_sq hr.le]

/-- The coordinate area integral for the wavefront metric `r²(dθ² + sin²θ dφ²)`.
Math Workspace anchor: h-84a16199c29a130f -/
noncomputable def flrwSphericalWavefrontArea (r : ℝ) : ℝ :=
  ∫ θ in 0..Real.pi, ∫ _ in 0..(2 * Real.pi), r^2 * Real.sin θ

/-- The physical receiving wavefront has the computed full area `4πr²`.
Math Workspace anchor: h-84a16199c29a130f -/
theorem flrw_spherical_wavefront_area (r : ℝ) : flrwSphericalWavefrontArea r = 4*Real.pi*r^2 := by
  unfold flrwSphericalWavefrontArea
  conv_lhs =>
    arg 1
    ext θ
    rw [intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  have hEq : (fun θ : ℝ => (2*Real.pi)*(r^2 * Real.sin θ)) =
      fun θ => (2*Real.pi*r^2)*Real.sin θ := by
    funext θ
    ring
  rw [hEq, intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi]
  ring

end MathLibrary.MathematicalRelativity
