import MathLibrary.MathematicalRelativity.PointLensExternalShear
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The regular critical curve and its axis images under a subcritical external shear. -/

namespace MathLibrary.MathematicalRelativity

/-- The positive inverse squared radius in the polar critical equation.
Math Workspace anchor: h-a4c8d99c70c8ab35 -/
noncomputable def pointLensCriticalS (γ φ : ℝ) : ℝ :=
  γ * Real.cos (2 * φ) + Real.sqrt (1 - γ ^ 2 * Real.sin (2 * φ) ^ 2)

/-- The radius of the critical point, measured in the image plane.
Math Workspace anchor: h-a4c8d99c70c8ab35 -/
noncomputable def pointLensCriticalRadius (γ φ : ℝ) : ℝ := (Real.sqrt (pointLensCriticalS γ φ))⁻¹

/-- One point of the critical curve, parametrized by its actual radial direction.
Math Workspace anchor: h-a4c8d99c70c8ab35 -/
noncomputable def pointLensCriticalPoint (γ φ : ℝ) : ThinLensScreen :=
  pointLensCriticalRadius γ φ • pointLensDirection φ

private theorem critical_discriminant_eq (γ φ : ℝ) :
    1 - γ ^ 2 * Real.sin (2 * φ) ^ 2 = (γ * Real.cos (2 * φ)) ^ 2 + (1 - γ) * (1 + γ) := by
  linear_combination -(γ ^ 2) * Real.sin_sq_add_cos_sq (2 * φ)

private theorem critical_discriminant_pos {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) (φ : ℝ) :
    0 < 1 - γ ^ 2 * Real.sin (2 * φ) ^ 2 := by
  rw [critical_discriminant_eq]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sub_pos.mpr hγ₁) (by positivity))

/-- The other root is negative; the two roots exhaust the determinant quadratic.
Math Workspace anchor: h-a4c8d99c70c8ab35 -/
theorem point_lens_critical_s_roots {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) (φ : ℝ) :
    let p := pointLensCriticalS γ φ
    let m := γ * Real.cos (2 * φ) - Real.sqrt (1 - γ ^ 2 * Real.sin (2 * φ) ^ 2)
    0 < p ∧ m < 0 ∧ ∀ s : ℝ,
      (1 - γ) * (1 + γ) - s ^ 2 + 2 * γ * s * Real.cos (2 * φ) = 0 ↔ s = p ∨ s = m := by
  let t := γ * Real.cos (2 * φ)
  let d := Real.sqrt (1 - γ ^ 2 * Real.sin (2 * φ) ^ 2)
  have hSq : d ^ 2 = t ^ 2 + (1 - γ) * (1 + γ) := by
    exact (Real.sq_sqrt (critical_discriminant_pos hγ hγ₁ φ).le).trans (critical_discriminant_eq γ φ)
  have hlt : |t| < d := by
    apply (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs, hSq]
    exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hγ₁) (by positivity))
  change 0 < t + d ∧ t - d < 0 ∧ ∀ s : ℝ,
    (1 - γ) * (1 + γ) - s ^ 2 + 2 * γ * s * Real.cos (2 * φ) = 0 ↔ s = t + d ∨ s = t - d
  refine ⟨by linarith only [neg_le_abs t, hlt], by linarith only [le_abs_self t, hlt], ?_⟩
  intro s
  have hFactor : (s - (t + d)) * (s - (t - d)) =
      -((1 - γ) * (1 + γ) - s ^ 2 + 2 * γ * s * Real.cos (2 * φ)) := by
    dsimp [t] at hSq ⊢
    linear_combination -hSq
  rw [← neg_eq_zero, ← hFactor, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The radius is strictly positive in every image direction.
Math Workspace anchor: h-a4c8d99c70c8ab35 -/
theorem point_lens_critical_radius_pos {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) (φ : ℝ) :
    0 < pointLensCriticalRadius γ φ :=
  inv_pos.mpr (Real.sqrt_pos.mpr (point_lens_critical_s_roots hγ hγ₁ φ).1)

/-- Exactly the radius given by the positive root makes the actual Jacobian singular.
Math Workspace anchor: h-a4c8d99c70c8ab35 -/
theorem point_lens_critical_radius_iff {γ r : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) (hr : 0 < r)
    (φ : ℝ) :
    (pointLensShearJacobian γ (r • pointLensDirection φ)).det = 0 ↔ r = pointLensCriticalRadius γ φ := by
  rw [point_lens_shear_det_polar γ r φ hr]
  obtain ⟨hp, hm, hroots⟩ := point_lens_critical_s_roots hγ hγ₁ φ
  have hPositive : 0 < (r ^ 2)⁻¹ := by positivity
  have hOnly : (r ^ 2)⁻¹ ≠ γ * Real.cos (2 * φ) - Real.sqrt (1 - γ ^ 2 * Real.sin (2 * φ) ^ 2) :=
    (hm.trans hPositive).ne'
  rw [hroots, or_iff_left hOnly]
  have hRadiusSq : pointLensCriticalRadius γ φ ^ 2 = (pointLensCriticalS γ φ)⁻¹ := by
    rw [pointLensCriticalRadius, inv_pow, Real.sq_sqrt hp.le]
  constructor
  · intro h
    apply (sq_eq_sq₀ hr.le (point_lens_critical_radius_pos hγ hγ₁ φ).le).mp
    simpa only [hRadiusSq, inv_inv] using congrArg Inv.inv h
  · intro h
    rw [h, hRadiusSq, inv_inv]

/-- The square-root discriminant is positive, so the radius is smooth at every angle.
Math Workspace anchor: h-a4c8d99c70c8ab35 -/
theorem point_lens_critical_radius_smooth {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) :
    ContDiff ℝ ⊤ (pointLensCriticalRadius γ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro φ
  have hInner : ContDiffAt ℝ ⊤ (fun t : ℝ => 1 - γ ^ 2 * Real.sin (2 * t) ^ 2) φ := by fun_prop
  have hCos : ContDiffAt ℝ ⊤ (fun t : ℝ => γ * Real.cos (2 * t)) φ := by fun_prop
  have hSqrt := (Real.contDiffAt_sqrt (critical_discriminant_pos hγ hγ₁ φ).ne').comp φ hInner
  have hS : ContDiffAt ℝ ⊤ (pointLensCriticalS γ) φ := hCos.add hSqrt
  have hp := (point_lens_critical_s_roots hγ hγ₁ φ).1
  have hRadiusDen := (Real.contDiffAt_sqrt hp.ne').comp φ hS
  exact (contDiffAt_inv ℝ (Real.sqrt_pos.mpr hp).ne').comp φ hRadiusDen

/-- The radius is periodic and hence has no seam at a full turn of the image plane.
Math Workspace anchor: h-a4c8d99c70c8ab35 -/
theorem point_lens_critical_radius_periodic (γ : ℝ) : Function.Periodic (pointLensCriticalRadius γ) Real.pi := by
  intro φ
  unfold pointLensCriticalRadius pointLensCriticalS
  rw [show 2 * (φ + Real.pi) = 2 * φ + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The tangential component of the curve velocity is the positive radius itself. In
particular the image-plane curve is regular even at angles mapping to caustic cusps.
Math Workspace anchor: h-a4c8d99c70c8ab35 -/
theorem point_lens_critical_curve_tangential_deriv {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) (φ : ℝ) :
    -Real.sin φ * deriv (fun t => pointLensCriticalPoint γ t 0) φ +
      Real.cos φ * deriv (fun t => pointLensCriticalPoint γ t 1) φ = pointLensCriticalRadius γ φ := by
  have h := ((point_lens_critical_radius_smooth hγ hγ₁).differentiable (by simp) φ).hasDerivAt
  change -Real.sin φ * deriv (fun t => pointLensCriticalRadius γ t * Real.cos t) φ +
    Real.cos φ * deriv (fun t => pointLensCriticalRadius γ t * Real.sin t) φ = _
  have hCos := (h.mul (Real.hasDerivAt_cos φ)).deriv
  have hSin := (h.mul (Real.hasDerivAt_sin φ)).deriv
  change deriv (fun t => pointLensCriticalRadius γ t * Real.cos t) φ = _ at hCos
  change deriv (fun t => pointLensCriticalRadius γ t * Real.sin t) φ = _ at hSin
  rw [hCos, hSin]
  linear_combination (pointLensCriticalRadius γ φ) * Real.sin_sq_add_cos_sq φ

private theorem point_left_nonzero {u : ℝ} (hu : u ≠ 0) : pointLensPlane u 0 ≠ 0 := by
  intro h
  exact hu (congrArg (fun x : ThinLensScreen => x 0) h)

private theorem point_right_nonzero {v : ℝ} (hv : v ≠ 0) : pointLensPlane 0 v ≠ 0 := by
  intro h
  exact hv (congrArg (fun x : ThinLensScreen => x 1) h)

private theorem norm_left_sq (u : ℝ) : ‖pointLensPlane u 0‖ ^ 2 = u ^ 2 := by
  rw [point_lens_plane_norm_sq, (point_lens_plane_coordinates u 0).1, (point_lens_plane_coordinates u 0).2]
  ring

private theorem norm_right_sq (v : ℝ) : ‖pointLensPlane 0 v‖ ^ 2 = v ^ 2 := by
  rw [point_lens_plane_norm_sq, (point_lens_plane_coordinates 0 v).1, (point_lens_plane_coordinates 0 v).2]
  ring

/-- The horizontal-axis determinant separates the radial and transverse eigenvalues.
Math Workspace anchor: h-a4c8d99c70c8ab35 -/
theorem point_lens_shear_det_horizontal (γ : ℝ) {u : ℝ} (hu : u ≠ 0) :
    (pointLensShearJacobian γ (pointLensPlane u 0)).det =
      (1 - γ + (u ^ 2)⁻¹) * (1 + γ - (u ^ 2)⁻¹) := by
  rw [point_lens_shear_det γ (point_left_nonzero hu)]
  have hE : (((‖pointLensPlane u 0‖)⁻¹ • pointLensPlane u 0) 0) ^ 2 = 1 := by
    change ((‖pointLensPlane u 0‖)⁻¹ * u) ^ 2 = 1
    rw [mul_pow, inv_pow, norm_left_sq, inv_mul_cancel₀ (pow_ne_zero _ hu)]
  have h0 : ((‖pointLensPlane u 0‖)⁻¹ • pointLensPlane u 0) 1 = 0 := by
    change (‖pointLensPlane u 0‖)⁻¹ * 0 = 0
    exact mul_zero _
  rw [hE, h0, norm_left_sq]
  ring

/-- The vertical-axis determinant separates the transverse and radial eigenvalues.
Math Workspace anchor: h-a4c8d99c70c8ab35 -/
theorem point_lens_shear_det_vertical (γ : ℝ) {v : ℝ} (hv : v ≠ 0) :
    (pointLensShearJacobian γ (pointLensPlane 0 v)).det =
      (1 - γ - (v ^ 2)⁻¹) * (1 + γ + (v ^ 2)⁻¹) := by
  rw [point_lens_shear_det γ (point_right_nonzero hv)]
  have hE : (((‖pointLensPlane 0 v‖)⁻¹ • pointLensPlane 0 v) 1) ^ 2 = 1 := by
    change ((‖pointLensPlane 0 v‖)⁻¹ * v) ^ 2 = 1
    rw [mul_pow, inv_pow, norm_right_sq, inv_mul_cancel₀ (pow_ne_zero _ hv)]
  have h0 : ((‖pointLensPlane 0 v‖)⁻¹ • pointLensPlane 0 v) 0 = 0 := by
    change (‖pointLensPlane 0 v‖)⁻¹ * 0 = 0
    exact mul_zero _
  rw [hE, h0, norm_right_sq]
  ring

/-- The horizontal critical intercepts have squared radius `1/(1+γ)`.
Math Workspace anchor: h-a4c8d99c70c8ab35 -/
theorem point_lens_critical_horizontal_iff {γ u : ℝ} (hγ₁ : γ < 1) (hu : u ≠ 0) :
    (pointLensShearJacobian γ (pointLensPlane u 0)).det = 0 ↔ u ^ 2 = (1 + γ)⁻¹ := by
  have ha : 0 < 1 - γ + (u ^ 2)⁻¹ := add_pos_of_pos_of_nonneg (sub_pos.mpr hγ₁) (by positivity)
  rw [point_lens_shear_det_horizontal γ hu, mul_eq_zero, or_iff_right ha.ne', sub_eq_zero]
  constructor
  · intro h
    simpa only [inv_inv] using (congrArg Inv.inv h).symm
  · intro h
    simpa only [inv_inv] using (congrArg Inv.inv h).symm

/-- The vertical critical intercepts have squared radius `1/(1−γ)`.
Math Workspace anchor: h-a4c8d99c70c8ab35 -/
theorem point_lens_critical_vertical_iff {γ v : ℝ} (hγ : 0 < γ) (hv : v ≠ 0) :
    (pointLensShearJacobian γ (pointLensPlane 0 v)).det = 0 ↔ v ^ 2 = (1 - γ)⁻¹ := by
  have hb : 0 < 1 + γ + (v ^ 2)⁻¹ := by positivity
  rw [point_lens_shear_det_vertical γ hv, mul_eq_zero, or_iff_left hb.ne', sub_eq_zero]
  constructor
  · intro h
    simpa only [inv_inv] using (congrArg Inv.inv h).symm
  · intro h
    simpa only [inv_inv] using (congrArg Inv.inv h).symm

/-- Map a true horizontal-axis critical image to its source-plane caustic intercept.
Math Workspace anchor: h-a4c8d99c70c8ab35 -/
theorem point_lens_critical_horizontal_image {γ u : ℝ} (hγ₁ : γ < 1) (hu : u ≠ 0)
    (hDet : (pointLensShearJacobian γ (pointLensPlane u 0)).det = 0) :
    pointLensShearMap γ (pointLensPlane u 0) = pointLensPlane (-2 * γ * u) 0 := by
  have hs := (point_lens_critical_horizontal_iff hγ₁ hu).mp hDet
  rw [point_lens_shear_map_coordinates γ (point_left_nonzero hu), norm_left_sq, hs, inv_inv,
    (point_lens_plane_coordinates u 0).1, (point_lens_plane_coordinates u 0).2, mul_zero]
  congr 1
  ring

/-- Map a true vertical-axis critical image to its source-plane caustic intercept.
Math Workspace anchor: h-a4c8d99c70c8ab35 -/
theorem point_lens_critical_vertical_image {γ v : ℝ} (hγ : 0 < γ) (hv : v ≠ 0)
    (hDet : (pointLensShearJacobian γ (pointLensPlane 0 v)).det = 0) :
    pointLensShearMap γ (pointLensPlane 0 v) = pointLensPlane 0 (2 * γ * v) := by
  have hs := (point_lens_critical_vertical_iff hγ hv).mp hDet
  rw [point_lens_shear_map_coordinates γ (point_right_nonzero hv), norm_right_sq, hs, inv_inv,
    (point_lens_plane_coordinates 0 v).1, (point_lens_plane_coordinates 0 v).2, mul_zero]
  congr 1
  ring

/-- At shear one third the stated image-plane radii exhaust the nonzero critical axis points.
Math Workspace anchor: h-33b41f5bea7d34fa -/
theorem point_lens_example_critical_axis_radii {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    ((pointLensShearJacobian (1 / 3) (pointLensPlane u 0)).det = 0 ↔ |u| = Real.sqrt 3 / 2) ∧
    ((pointLensShearJacobian (1 / 3) (pointLensPlane 0 v)).det = 0 ↔ |v| = Real.sqrt (3 / 2)) := by
  have hH : (Real.sqrt 3 / 2) ^ 2 = (1 + (1 / 3 : ℝ))⁻¹ := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hV : (Real.sqrt (3 / 2)) ^ 2 = (1 - (1 / 3 : ℝ))⁻¹ := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  rw [point_lens_critical_horizontal_iff (by norm_num : (1 / 3 : ℝ) < 1) hu,
    point_lens_critical_vertical_iff (by norm_num : 0 < (1 / 3 : ℝ)) hv, ← hH, ← hV,
    ← sq_abs u, ← sq_abs v]
  exact ⟨sq_eq_sq₀ (abs_nonneg _) (by positivity), sq_eq_sq₀ (abs_nonneg _) (by positivity)⟩

/-- Both signs give the true axis intercepts in the source plane at the example shear.
Math Workspace anchor: h-33b41f5bea7d34fa -/
theorem point_lens_example_critical_axis_sources (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    let x := pointLensPlane (ε * (Real.sqrt 3 / 2)) 0
    let z := pointLensPlane 0 (ε * Real.sqrt (3 / 2))
    (pointLensShearJacobian (1 / 3) x).det = 0 ∧ (pointLensShearJacobian (1 / 3) z).det = 0 ∧
      pointLensShearMap (1 / 3) x = pointLensPlane (-ε / Real.sqrt 3) 0 ∧
      pointLensShearMap (1 / 3) z = pointLensPlane 0 (ε * Real.sqrt (2 / 3)) := by
  let u := ε * (Real.sqrt 3 / 2)
  let v := ε * Real.sqrt (3 / 2)
  have hAbs : |ε| = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have hε₀ : ε ≠ 0 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have hu : u ≠ 0 := mul_ne_zero hε₀ (by positivity)
  have hv : v ≠ 0 := mul_ne_zero hε₀ (by positivity)
  have hU : |u| = Real.sqrt 3 / 2 := by dsimp [u]; rw [abs_mul, hAbs, one_mul, abs_of_nonneg (by positivity)]
  have hV : |v| = Real.sqrt (3 / 2) := by dsimp [v]; rw [abs_mul, hAbs, one_mul, abs_of_nonneg (by positivity)]
  obtain ⟨hDetU, hDetV⟩ := point_lens_example_critical_axis_radii hu hv
  have hK := hDetU.mpr hU
  have hL := hDetV.mpr hV
  change _ ∧ _ ∧ pointLensShearMap (1 / 3) (pointLensPlane u 0) = _ ∧
    pointLensShearMap (1 / 3) (pointLensPlane 0 v) = _
  refine ⟨hK, hL, ?_, ?_⟩
  · rw [point_lens_critical_horizontal_image (by norm_num) hu hK]
    congr 1
    dsimp [u]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · rw [point_lens_critical_vertical_image (by norm_num) hv hL]
    have hFactor : (2 / 3 : ℝ) * Real.sqrt (3 / 2) = Real.sqrt (2 / 3) := by
      apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    congr 1
    calc
      _ = ε * ((2 / 3 : ℝ) * Real.sqrt (3 / 2)) := by dsimp [v]; ring
      _ = _ := by rw [hFactor]

end MathLibrary.MathematicalRelativity
