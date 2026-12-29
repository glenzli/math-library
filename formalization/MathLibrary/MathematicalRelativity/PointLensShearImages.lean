import MathLibrary.MathematicalRelativity.PointLensShearCriticalCurve
import MathLibrary.MathematicalRelativity.ThinLensMassSheet
import Mathlib.Analysis.Calculus.DerivativeTest

/-! Exact stationary images and area magnifications for two sheared point-lens sources. -/

open Filter InnerProductSpace Set
open scoped Gradient RealInnerProductSpace Topology

namespace MathLibrary.MathematicalRelativity

private theorem screen_as_plane (x : ThinLensScreen) : x = pointLensPlane (x 0) (x 1) := by
  ext i
  fin_cases i <;> rfl

private theorem plane_zero_iff (u v : ℝ) : pointLensPlane u v = 0 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    exact ⟨congrArg (fun x : ThinLensScreen => x 0) h, congrArg (fun x : ThinLensScreen => x 1) h⟩
  · rintro ⟨rfl, rfl⟩
    exact (screen_as_plane 0).symm

private theorem plane_map_iff (γ u v a b : ℝ) (hx : pointLensPlane u v ≠ 0) :
    pointLensShearMap γ (pointLensPlane u v) = pointLensPlane a b ↔
      (1 - γ - (u ^ 2 + v ^ 2)⁻¹) * u = a ∧ (1 + γ - (u ^ 2 + v ^ 2)⁻¹) * v = b := by
  rw [point_lens_shear_map_coordinates γ hx, point_lens_plane_norm_sq,
    (point_lens_plane_coordinates u v).1, (point_lens_plane_coordinates u v).2]
  constructor
  · intro h
    exact ⟨congrArg (fun x : ThinLensScreen => x 0) h, congrArg (fun x : ThinLensScreen => x 1) h⟩
  · rintro ⟨h₀, h₁⟩
    rw [h₀, h₁]

private theorem inverse_sqrt_sq {a : ℝ} (ha : 0 < a) : ((Real.sqrt a)⁻¹) ^ 2 = a⁻¹ := by
  rw [inv_pow, Real.sq_sqrt ha.le]

private theorem example_offaxis_size : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
  rw [inverse_sqrt_sq (by norm_num : (0 : ℝ) < 2)]
  norm_num

private theorem example_axis_root {u : ℝ} (hu : u ≠ 0)
    (h : (2 / 3 - (u ^ 2)⁻¹) * u = 1 / 3) : u = 3 / 2 ∨ u = -1 := by
  have hRecip : (2 / 3 - (u ^ 2)⁻¹) * u = 2 / 3 * u - u⁻¹ := by
    field_simp
  rw [hRecip] at h
  field_simp [hu] at h
  have hProduct : (2 * u - 3) * (u + 1) = 0 := by nlinarith only [h]
  rcases mul_eq_zero.mp hProduct with hh | hh
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

private theorem example_coord_forward {u v : ℝ} (hx : pointLensPlane u v ≠ 0)
    (h : pointLensShearMap (1 / 3) (pointLensPlane u v) = pointLensPlane (1 / 3) 0) :
    (u = 3 / 2 ∧ v = 0) ∨ (u = -1 ∧ v = 0) ∨
      (u = -1 / 2 ∧ (v = (Real.sqrt 2)⁻¹ ∨ v = -(Real.sqrt 2)⁻¹)) := by
  obtain ⟨h₀, h₁⟩ := (plane_map_iff _ _ _ _ _ hx).mp h
  rcases mul_eq_zero.mp h₁ with hS | hv
  · have hInv : (u ^ 2 + v ^ 2)⁻¹ = (4 / 3 : ℝ) := by linarith
    have hRad : u ^ 2 + v ^ 2 = (3 / 4 : ℝ) := by
      simpa only [inv_inv, inv_div, one_div] using congrArg Inv.inv hInv
    rw [hInv] at h₀
    have hu : u = -1 / 2 := by norm_num at h₀; linarith
    have hvSq : v ^ 2 = ((Real.sqrt 2)⁻¹) ^ 2 := by
      rw [example_offaxis_size]
      rw [hu] at hRad
      norm_num at hRad
      linarith
    exact Or.inr (Or.inr ⟨hu, eq_or_eq_neg_of_sq_eq_sq _ _ hvSq⟩)
  · have hu : u ≠ 0 := fun hU => hx ((plane_zero_iff _ _).mpr ⟨hU, hv⟩)
    have hAxis : (2 / 3 - (u ^ 2)⁻¹) * u = (1 / 3 : ℝ) := by
      rw [hv, zero_pow two_ne_zero, add_zero, show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at h₀
      exact h₀
    rcases example_axis_root hu hAxis with hU | hU
    · exact Or.inl ⟨hU, hv⟩
    · exact Or.inr (Or.inl ⟨hU, hv⟩)

private theorem example_offaxis_maps {v : ℝ} (hv : v ^ 2 = 1 / 2) :
    pointLensPlane (-1 / 2) v ≠ 0 ∧
      pointLensShearMap (1 / 3) (pointLensPlane (-1 / 2) v) = pointLensPlane (1 / 3) 0 := by
  have hx : pointLensPlane (-1 / 2) v ≠ 0 := by simp [plane_zero_iff]
  refine ⟨hx, (plane_map_iff _ _ _ _ _ hx).mpr ?_⟩
  rw [hv]
  norm_num

/-- The two rational axial points and the two irrational off-axis points exhaust the actual images.
Math Workspace anchor: h-aa1c1da7f5c08ef0 -/
theorem point_lens_shear_example_images (x : ThinLensScreen) :
    (x ≠ 0 ∧ pointLensShearMap (1 / 3) x = pointLensPlane (1 / 3) 0) ↔
      x = pointLensPlane (3 / 2) 0 ∨ x = pointLensPlane (-1) 0 ∨
      x = pointLensPlane (-1 / 2) (Real.sqrt 2)⁻¹ ∨ x = pointLensPlane (-1 / 2) (-(Real.sqrt 2)⁻¹) := by
  constructor
  · rintro ⟨hx, hMap⟩
    rw [screen_as_plane x] at hx hMap
    rcases example_coord_forward hx hMap with h | h | ⟨hu, hv⟩
    · exact Or.inl ((screen_as_plane x).trans (by rw [h.1, h.2]))
    · exact Or.inr (Or.inl ((screen_as_plane x).trans (by rw [h.1, h.2])))
    · rcases hv with hv | hv
      · exact Or.inr (Or.inr (Or.inl ((screen_as_plane x).trans (by rw [hu, hv]))))
      · exact Or.inr (Or.inr (Or.inr ((screen_as_plane x).trans (by rw [hu, hv]))))
  · rintro (rfl | rfl | rfl | rfl)
    · have hx : pointLensPlane (3 / 2) 0 ≠ 0 := by simp [plane_zero_iff]
      exact ⟨hx, (plane_map_iff _ _ _ _ _ hx).mpr (by norm_num)⟩
    · have hx : pointLensPlane (-1) 0 ≠ 0 := by simp [plane_zero_iff]
      exact ⟨hx, (plane_map_iff _ _ _ _ _ hx).mpr (by norm_num)⟩
    · exact example_offaxis_maps example_offaxis_size
    · exact example_offaxis_maps (by rw [neg_sq, example_offaxis_size])

/-- The actual Fermat Hessian as a quadratic form in a displacement on the image screen.
Math Workspace anchor: h-aa1c1da7f5c08ef0 -/
noncomputable def pointLensShearSecondVariation (γ : ℝ) (y x v : ThinLensScreen) : ℝ :=
  ⟪v, fderiv ℝ (∇ (thinLensAngularFermat (pointLensShearedPotential γ) y)) x v⟫_ℝ

/-- The symmetric second variation has both the diagonal and the rank-one radial contribution.
Math Workspace anchor: h-aa1c1da7f5c08ef0 -/
theorem point_lens_shear_second_variation_eq (γ : ℝ) (y : ThinLensScreen) {x : ThinLensScreen}
    (hx : x ≠ 0) (v : ThinLensScreen) :
    let s := (‖x‖ ^ 2)⁻¹
    let e := (‖x‖)⁻¹ • x
    pointLensShearSecondVariation γ y x v = (1 - γ - s) * v 0 ^ 2 +
      (1 + γ - s) * v 1 ^ 2 + 2 * s * (e 0 * v 0 + e 1 * v 1) ^ 2 := by
  unfold pointLensShearSecondVariation
  rw [point_lens_shear_fermat_hessian γ hx y]
  let J := fderiv ℝ (pointLensShearMap γ) x
  have hV : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp
  have hEval (i : Fin 2) : J v i = v 0 * pointLensShearJacobian γ x i 0 + v 1 * pointLensShearJacobian γ x i 1 := by
    conv_lhs => rw [hV]
    rw [map_add, map_smul, map_smul]
    rfl
  change ⟪v, J v⟫_ℝ = _
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  change J v 0 * v 0 + J v 1 * v 1 = _
  simp only [hEval, point_lens_shear_jacobian_entries γ hx]
  norm_num
  ring

/-- At a horizontal point with positive radial and transverse eigenvalues the Hessian is positive definite.
Math Workspace anchor: h-aa1c1da7f5c08ef0 -/
theorem point_lens_shear_horizontal_positive {γ t : ℝ} (ht : t ≠ 0)
    (hRadial : 0 < 1 - γ + (t ^ 2)⁻¹) (hTransverse : 0 < 1 + γ - (t ^ 2)⁻¹)
    (y : ThinLensScreen) {v : ThinLensScreen} (hv : v ≠ 0) :
    0 < pointLensShearSecondVariation γ y (pointLensPlane t 0) v := by
  let x := pointLensPlane t 0
  have hx : x ≠ 0 := fun h => ht ((plane_zero_iff _ _).mp h).1
  have hR : ‖x‖ ^ 2 = t ^ 2 := by rw [point_lens_plane_norm_sq]; change t ^ 2 + (0 : ℝ) ^ 2 = _; ring
  let e : ThinLensScreen := (‖x‖)⁻¹ • x
  have hE₀ : e 0 ^ 2 = 1 := by
    change (‖x‖⁻¹ * t) ^ 2 = 1
    rw [mul_pow, inv_pow, hR, inv_mul_cancel₀ (pow_ne_zero _ ht)]
  have hE₁ : e 1 = 0 := by
    change ‖x‖⁻¹ * 0 = 0
    exact mul_zero _
  change 0 < pointLensShearSecondVariation γ y x v
  rw [point_lens_shear_second_variation_eq γ y hx]
  change 0 < (1 - γ - (‖x‖ ^ 2)⁻¹) * v 0 ^ 2 + (1 + γ - (‖x‖ ^ 2)⁻¹) * v 1 ^ 2 +
    2 * (‖x‖ ^ 2)⁻¹ * (e 0 * v 0 + e 1 * v 1) ^ 2
  rw [hR, hE₁, zero_mul, add_zero, mul_pow, hE₀, one_mul]
  have hRewrite : (1 - γ - (t ^ 2)⁻¹) * v 0 ^ 2 + (1 + γ - (t ^ 2)⁻¹) * v 1 ^ 2 +
      2 * (t ^ 2)⁻¹ * v 0 ^ 2 = (1 - γ + (t ^ 2)⁻¹) * v 0 ^ 2 + (1 + γ - (t ^ 2)⁻¹) * v 1 ^ 2 := by ring
  rw [hRewrite]
  by_cases hV₀ : v 0 = 0
  · have hV₁ : v 1 ≠ 0 := fun hV => hv ((screen_as_plane v).trans ((plane_zero_iff _ _).mpr ⟨hV₀, hV⟩))
    exact add_pos_of_nonneg_of_pos (mul_nonneg hRadial.le (sq_nonneg _)) (mul_pos hTransverse (sq_pos_of_ne_zero hV₁))
  · exact add_pos_of_pos_of_nonneg (mul_pos hRadial (sq_pos_of_ne_zero hV₀)) (mul_nonneg hTransverse.le (sq_nonneg _))

/-- Both axial stationary images of the example have positive definite Fermat Hessians.
Math Workspace anchor: h-aa1c1da7f5c08ef0 -/
theorem point_lens_shear_example_axial_minimum (v : ThinLensScreen) (hv : v ≠ 0) :
    0 < pointLensShearSecondVariation (1 / 3) (pointLensPlane (1 / 3) 0) (pointLensPlane (3 / 2) 0) v ∧
      0 < pointLensShearSecondVariation (1 / 3) (pointLensPlane (1 / 3) 0) (pointLensPlane (-1) 0) v :=
  ⟨point_lens_shear_horizontal_positive (by norm_num) (by norm_num) (by norm_num) _ hv,
    point_lens_shear_horizontal_positive (by norm_num) (by norm_num) (by norm_num) _ hv⟩

/-- At either off-axis image the actual Hessian has a positive radial variation and a negative
orthogonal variation, giving the saddle classification of the two stationary points.
Math Workspace anchor: h-aa1c1da7f5c08ef0 -/
theorem point_lens_shear_example_offaxis_saddle {t : ℝ} (ht : t ^ 2 = 1 / 2) :
    let x := pointLensPlane (-1 / 2) t
    let v := pointLensPlane t (1 / 2)
    pointLensShearSecondVariation (1 / 3) (pointLensPlane (1 / 3) 0) x x = 11 / 6 ∧
      pointLensShearSecondVariation (1 / 3) (pointLensPlane (1 / 3) 0) x v = -1 / 3 := by
  let x := pointLensPlane (-1 / 2) t
  let v := pointLensPlane t (1 / 2)
  have hx : x ≠ 0 := (example_offaxis_maps ht).1
  have hR : ‖x‖ ^ 2 = (3 / 4 : ℝ) := by
    rw [point_lens_plane_norm_sq]
    change (-1 / 2 : ℝ) ^ 2 + t ^ 2 = _
    rw [ht]
    norm_num
  let e : ThinLensScreen := ‖x‖⁻¹ • x
  have hRad : e 0 * x 0 + e 1 * x 1 = ‖x‖ := by
    change ‖x‖⁻¹ * x 0 * x 0 + ‖x‖⁻¹ * x 1 * x 1 = _
    calc
      _ = ‖x‖⁻¹ * (x 0 ^ 2 + x 1 ^ 2) := by ring
      _ = _ := by rw [← point_lens_plane_norm_sq]; field_simp [norm_ne_zero_iff.mpr hx]
  have hTan : e 0 * v 0 + e 1 * v 1 = 0 := by
    change ‖x‖⁻¹ * (-1 / 2) * t + ‖x‖⁻¹ * t * (1 / 2) = _
    ring
  change pointLensShearSecondVariation _ _ x x = _ ∧ pointLensShearSecondVariation _ _ x v = _
  rw [point_lens_shear_second_variation_eq _ _ hx x, point_lens_shear_second_variation_eq _ _ hx v]
  change (1 - 1 / 3 - (‖x‖ ^ 2)⁻¹) * (-1 / 2) ^ 2 + (1 + 1 / 3 - (‖x‖ ^ 2)⁻¹) * t ^ 2 +
      2 * (‖x‖ ^ 2)⁻¹ * (e 0 * x 0 + e 1 * x 1) ^ 2 = _ ∧
    (1 - 1 / 3 - (‖x‖ ^ 2)⁻¹) * t ^ 2 + (1 + 1 / 3 - (‖x‖ ^ 2)⁻¹) * (1 / 2) ^ 2 +
      2 * (‖x‖ ^ 2)⁻¹ * (e 0 * v 0 + e 1 * v 1) ^ 2 = _
  rw [hRad, hTan, hR, ht]
  norm_num

private theorem shear_fermat_value_on_plane (γ q u v : ℝ) (hu : u ≠ 0) :
    thinLensAngularFermat (pointLensShearedPotential γ) (pointLensPlane q 0) (pointLensPlane u v) =
      (1 - γ) * u ^ 2 / 2 + (1 + γ) * v ^ 2 / 2 - q * u + q ^ 2 / 2 -
        Real.log |u| - Real.log (1 + (v / u) ^ 2) / 2 := by
  have hGeom : ‖pointLensPlane u v - pointLensPlane q 0‖ ^ 2 = (u - q) ^ 2 + v ^ 2 := by
    rw [point_lens_plane_norm_sq]
    change (u - q) ^ 2 + (v - 0) ^ 2 = _
    rw [sub_zero]
  have hNorm : ‖pointLensPlane u v‖ ^ 2 = |u| ^ 2 * (1 + (v / u) ^ 2) := by
    rw [point_lens_plane_norm_sq, (point_lens_plane_coordinates u v).1, (point_lens_plane_coordinates u v).2,
      sq_abs]
    field_simp [hu]
  have hLog := congrArg Real.log hNorm
  rw [Real.log_pow, Real.log_mul (pow_ne_zero _ (abs_ne_zero.mpr hu)) (by positivity), Real.log_pow] at hLog
  unfold thinLensAngularFermat pointLensShearedPotential pointLensShearTerm
  rw [hGeom, (point_lens_plane_coordinates u v).1, (point_lens_plane_coordinates u v).2]
  linarith only [hLog]

/-- The horizontal positive-Hessian images are local minima of the actual Fermat potential.
Math Workspace anchor: h-aa1c1da7f5c08ef0 -/
theorem point_lens_shear_horizontal_isLocalMin {γ q t : ℝ} (hγ₁ : γ < 1) (ht : t ≠ 0)
    (hq : q = (1 - γ) * t - t⁻¹) (hTrans : (t ^ 2)⁻¹ < 1 + γ) :
    IsLocalMin (thinLensAngularFermat (pointLensShearedPotential γ) (pointLensPlane q 0))
      (pointLensPlane t 0) := by
  let p := pointLensPlane t 0
  let f := thinLensAngularFermat (pointLensShearedPotential γ) (pointLensPlane q 0)
  have hc : ContinuousAt (fun z : ThinLensScreen => z 0) p :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : ThinLensScreen →L[ℝ] ℝ).continuous.continuousAt
  have hPos : 0 < p 0 / t := by change 0 < t / t; rw [div_self ht]; exact zero_lt_one
  have hInv : ContinuousAt (fun z : ThinLensScreen => (z 0 ^ 2)⁻¹) p :=
    (hc.pow 2).inv₀ (pow_ne_zero 2 ht)
  have hSmall : (p 0 ^ 2)⁻¹ < 1 + γ := hTrans
  change ∀ᶠ z in 𝓝 p, f p ≤ f z
  filter_upwards [(hc.div_const t).eventually_mem (Ioi_mem_nhds hPos),
    hInv.eventually_mem (Iio_mem_nhds hSmall)] with z hzPos hzTrans
  let u := z 0
  let v := z 1
  change 0 < u / t at hzPos
  change (u ^ 2)⁻¹ < 1 + γ at hzTrans
  have hu : u ≠ 0 := by intro h; rw [h, zero_div] at hzPos; exact (lt_irrefl _ hzPos)
  have hScreen : z = pointLensPlane u v := screen_as_plane z
  rw [hScreen]
  dsimp only [f, p]
  rw [shear_fermat_value_on_plane γ q t 0 ht, shear_fermat_value_on_plane γ q u v hu,
    zero_div, zero_pow two_ne_zero, add_zero, Real.log_one]
  have hRatio : Real.log |u| - Real.log |t| ≤ u / t - 1 := by
    rw [← Real.log_div (abs_ne_zero.mpr hu) (abs_ne_zero.mpr ht), ← abs_div, abs_of_pos hzPos]
    exact Real.log_le_sub_one_of_pos hzPos
  have hLog : Real.log (1 + (v / u) ^ 2) ≤ (v / u) ^ 2 := by
    linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (v / u) ^ 2)]
  have hAxis : (1 - γ) * u ^ 2 / 2 - q * u - ((1 - γ) * t ^ 2 / 2 - q * t) =
      (1 - γ) * (u - t) ^ 2 / 2 + (u / t - 1) := by
    rw [hq]
    field_simp [ht]
    ring
  have hV : (v / u) ^ 2 ≤ (1 + γ) * v ^ 2 := by
    rw [div_pow, div_eq_mul_inv, mul_comm (v ^ 2)]
    exact mul_le_mul_of_nonneg_right hzTrans.le (sq_nonneg _)
  nlinarith only [hRatio, hLog, hAxis, hV, mul_nonneg (sub_pos.mpr hγ₁).le (sq_nonneg (u - t))]

/-- The two actual axial stationary images are local minima, in addition to the Hessian test.
Math Workspace anchor: h-aa1c1da7f5c08ef0 -/
theorem point_lens_shear_example_axial_local_minima :
    IsLocalMin (thinLensAngularFermat (pointLensShearedPotential (1 / 3)) (pointLensPlane (1 / 3) 0))
      (pointLensPlane (3 / 2) 0) ∧
    IsLocalMin (thinLensAngularFermat (pointLensShearedPotential (1 / 3)) (pointLensPlane (1 / 3) 0))
      (pointLensPlane (-1) 0) :=
  ⟨point_lens_shear_horizontal_isLocalMin (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    point_lens_shear_horizontal_isLocalMin (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

private theorem shear_fermat_differentiable {γ : ℝ} (y : ThinLensScreen) {x : ThinLensScreen}
    (hx : x ≠ 0) : DifferentiableAt ℝ (thinLensAngularFermat (pointLensShearedPotential γ) y) x := by
  have h₀ : DifferentiableAt ℝ (fun z : ThinLensScreen => z 0) x := (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).differentiableAt
  have h₁ : DifferentiableAt ℝ (fun z : ThinLensScreen => z 1) x := (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).differentiableAt
  have hQ : DifferentiableAt ℝ (pointLensShearTerm γ) x := ((h₀.pow 2).sub (h₁.pow 2)).const_mul (γ / 2)
  exact (thin_lens_angular_fermat_gradient ((point_lens_log_norm_gradient hx).differentiableAt.add hQ) y).differentiableAt

private theorem hasDerivAt_displacement (x v : ThinLensScreen) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • v) v t := by
  simpa only [one_smul] using ((hasDerivAt_id t).smul_const v).const_add x

private theorem shear_fermat_line_derivatives (γ : ℝ) (y : ThinLensScreen) {x : ThinLensScreen}
    (hx : x ≠ 0) (hStationary : pointLensShearMap γ x = y) (v : ThinLensScreen)
    (hVar : pointLensShearSecondVariation γ y x v ≠ 0) :
    let f := fun t : ℝ => thinLensAngularFermat (pointLensShearedPotential γ) y (x + t • v)
    ContinuousAt f 0 ∧ deriv f 0 = 0 ∧ deriv (deriv f) 0 = pointLensShearSecondVariation γ y x v := by
  let φ := thinLensAngularFermat (pointLensShearedPotential γ) y
  let ℓ := fun t : ℝ => x + t • v
  have hℓ : ℓ 0 = x := by simp [ℓ]
  have h₀ : HasDerivAt ℓ v 0 := hasDerivAt_displacement x v 0
  have hGrad : DifferentiableAt ℝ (∇ φ) x := by
    by_contra hNot
    apply hVar
    change ⟪v, fderiv ℝ (∇ φ) x v⟫_ℝ = 0
    rw [fderiv_zero_of_not_differentiableAt hNot, ContinuousLinearMap.zero_apply, inner_zero_right]
  have hStationary' : fderiv ℝ φ x = 0 := (point_lens_shear_stationary_iff γ hx y).mpr hStationary
  have hF : HasDerivAt (φ ∘ ℓ) 0 0 := by
    have h := (shear_fermat_differentiable (γ := γ) y hx).hasFDerivAt
    change HasFDerivAt φ (fderiv ℝ φ x) x at h
    rw [hStationary', ← hℓ] at h
    simpa only [ContinuousLinearMap.zero_apply] using h.comp_hasDerivAt 0 h₀
  have hF' : deriv (φ ∘ ℓ) =ᶠ[𝓝 0] fun t => ⟪v, ∇ φ (ℓ t)⟫_ℝ := by
    filter_upwards [h₀.continuousAt.eventually_ne (show ℓ 0 ≠ 0 by rwa [hℓ])] with t hT
    have h := (shear_fermat_differentiable (γ := γ) y hT).hasGradientAt.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_displacement x v t)
    have hDerivative : deriv (φ ∘ ℓ) t = (toDual ℝ ThinLensScreen (∇ φ (ℓ t))) v := h.deriv
    rw [hDerivative, toDual_apply_apply, real_inner_comm]
  have hGradAt : HasFDerivAt (∇ φ) (fderiv ℝ (∇ φ) x) (ℓ 0) := by
    rw [hℓ]
    exact hGrad.hasFDerivAt
  have hAlong := hGradAt.comp_hasDerivAt 0 h₀
  have hSecond := ((innerSL ℝ v).hasFDerivAt (x := (∇ φ) (ℓ 0))).comp_hasDerivAt 0 hAlong
  exact ⟨hF.continuousAt, hF.deriv, hF'.deriv_eq.trans hSecond.deriv⟩

private theorem stationary_line_both_extrema_second_zero {f : ℝ → ℝ}
    (hMin : IsLocalMin f 0) (hMax : IsLocalMax f 0) : deriv (deriv f) 0 = 0 := by
  have he : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [show ∀ᶠ t in 𝓝 0, f 0 ≤ f t from hMin, show ∀ᶠ t in 𝓝 0, f t ≤ f 0 from hMax] with _ hm hM
    exact hM.antisymm hm
  simpa using he.deriv.deriv_eq

/-- At either example off-axis image the true Fermat arrival time has neither a local minimum
nor a local maximum. The opposite one-dimensional tests use its calculated Hessian directions.
Math Workspace anchor: h-aa1c1da7f5c08ef0 -/
theorem point_lens_shear_example_offaxis_no_local_extremum {t : ℝ} (ht : t ^ 2 = 1 / 2) :
    ¬ IsLocalExtr (thinLensAngularFermat (pointLensShearedPotential (1 / 3)) (pointLensPlane (1 / 3) 0))
      (pointLensPlane (-1 / 2) t) := by
  let x := pointLensPlane (-1 / 2) t
  let v := pointLensPlane t (1 / 2)
  let φ := thinLensAngularFermat (pointLensShearedPotential (1 / 3)) (pointLensPlane (1 / 3) 0)
  obtain ⟨hx, hImage⟩ := example_offaxis_maps ht
  obtain ⟨hP, hN⟩ := point_lens_shear_example_offaxis_saddle ht
  obtain ⟨hContP, hZeroP, hPositive⟩ := shear_fermat_line_derivatives _ _ hx hImage x (by rw [hP]; norm_num)
  obtain ⟨hContN, hZeroN, hNegative⟩ := shear_fermat_line_derivatives _ _ hx hImage v (by rw [hN]; norm_num)
  have hMinP := isLocalMin_of_deriv_deriv_pos (by rw [hPositive, hP]; norm_num) hZeroP hContP
  have hMaxN := isLocalMax_of_deriv_deriv_neg (by rw [hNegative, hN]; norm_num) hZeroN hContN
  change ¬ (IsLocalMin φ x ∨ IsLocalMax φ x)
  rintro (hMin | hMax)
  · have hCont := (hasDerivAt_displacement x v 0).continuousAt
    have hMin' : IsLocalMin (φ ∘ fun t : ℝ => x + t • v) 0 :=
      IsLocalMin.comp_continuous (by simpa only [zero_smul, add_zero] using hMin) hCont
    have h := stationary_line_both_extrema_second_zero hMin' hMaxN
    exact (by norm_num : (-1 / 3 : ℝ) ≠ 0) ((hNegative.trans hN).symm.trans h)
  · have hCont := (hasDerivAt_displacement x x 0).continuousAt
    have hMax' : IsLocalMax (φ ∘ fun t : ℝ => x + t • x) 0 :=
      IsLocalMax.comp_continuous (by simpa only [zero_smul, add_zero] using hMax) hCont
    have h := stationary_line_both_extrema_second_zero hMinP hMax'
    exact (by norm_num : (11 / 6 : ℝ) ≠ 0) ((hPositive.trans hP).symm.trans h)

private theorem aligned_plane_iff {γ u v : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) :
    (pointLensPlane u v ≠ 0 ∧ pointLensShearMap γ (pointLensPlane u v) = 0) ↔
    (v = 0 ∧ u ^ 2 = (1 - γ)⁻¹) ∨ (u = 0 ∧ v ^ 2 = (1 + γ)⁻¹) := by
  have hZero := (screen_as_plane 0).symm
  change pointLensPlane 0 0 = 0 at hZero
  constructor
  · rintro ⟨hx, hMap⟩
    have hh := (plane_map_iff γ u v 0 0 hx).mp (hMap.trans hZero.symm)
    by_cases hu : u = 0
    · have hv : v ≠ 0 := fun hV => hx ((plane_zero_iff _ _).mpr ⟨hu, hV⟩)
      have hInv : (v ^ 2)⁻¹ = 1 + γ := by
        have h := (mul_eq_zero.mp hh.2).resolve_right hv
        simpa only [hu, zero_pow two_ne_zero, zero_add] using (sub_eq_zero.mp h).symm
      exact Or.inr ⟨hu, by simpa only [inv_inv] using congrArg Inv.inv hInv⟩
    · have hu' : (u ^ 2 + v ^ 2)⁻¹ = 1 - γ := (sub_eq_zero.mp ((mul_eq_zero.mp hh.1).resolve_right hu)).symm
      have hv : v = 0 := by
        rcases mul_eq_zero.mp hh.2 with h | h
        · rw [hu'] at h; linarith
        · exact h
      have hInv : (u ^ 2)⁻¹ = 1 - γ := by simpa [hv] using hu'
      exact Or.inl ⟨hv, by simpa only [inv_inv] using congrArg Inv.inv hInv⟩
  · rintro (⟨rfl, hu⟩ | ⟨rfl, hv⟩)
    · have hu₀ : u ≠ 0 := by intro h; rw [h, zero_pow two_ne_zero] at hu; exact (inv_pos.mpr (sub_pos.mpr hγ₁)).ne' hu.symm
      have hx : pointLensPlane u 0 ≠ 0 := fun h => hu₀ ((plane_zero_iff _ _).mp h).1
      refine ⟨hx, ((plane_map_iff γ u 0 0 0 hx).mpr ?_).trans hZero⟩
      simp [hu]
    · have hv₀ : v ≠ 0 := by intro h; rw [h, zero_pow two_ne_zero] at hv; exact (inv_pos.mpr (by positivity : 0 < 1 + γ)).ne' hv.symm
      have hx : pointLensPlane 0 v ≠ 0 := fun h => hv₀ ((plane_zero_iff _ _).mp h).2
      refine ⟨hx, ((plane_map_iff γ 0 v 0 0 hx).mpr ?_).trans hZero⟩
      simp [hv]

/-- The four displayed axis positions are all the aligned images, for every subcritical shear.
Math Workspace anchor: h-b73715002cb7d7c8 -/
theorem point_lens_shear_aligned_images {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) (x : ThinLensScreen) :
    let a := (Real.sqrt (1 - γ))⁻¹
    let b := (Real.sqrt (1 + γ))⁻¹
    (x ≠ 0 ∧ pointLensShearMap γ x = 0) ↔
      x = pointLensPlane a 0 ∨ x = pointLensPlane (-a) 0 ∨
      x = pointLensPlane 0 b ∨ x = pointLensPlane 0 (-b) := by
  let a := (Real.sqrt (1 - γ))⁻¹
  let b := (Real.sqrt (1 + γ))⁻¹
  have ha : a ^ 2 = (1 - γ)⁻¹ := inverse_sqrt_sq (sub_pos.mpr hγ₁)
  have hb : b ^ 2 = (1 + γ)⁻¹ := inverse_sqrt_sq (by positivity)
  change (x ≠ 0 ∧ pointLensShearMap γ x = 0) ↔ x = pointLensPlane a 0 ∨ x = pointLensPlane (-a) 0 ∨
    x = pointLensPlane 0 b ∨ x = pointLensPlane 0 (-b)
  constructor
  · intro h
    rw [screen_as_plane x, aligned_plane_iff hγ hγ₁, ← ha, ← hb] at h
    rcases h with ⟨hv, hu⟩ | ⟨hu, hv⟩
    · rcases eq_or_eq_neg_of_sq_eq_sq _ _ hu with hU | hU
      · exact Or.inl ((screen_as_plane x).trans (by rw [hU, hv]))
      · exact Or.inr (Or.inl ((screen_as_plane x).trans (by rw [hU, hv])))
    · rcases eq_or_eq_neg_of_sq_eq_sq _ _ hv with hV | hV
      · exact Or.inr (Or.inr (Or.inl ((screen_as_plane x).trans (by rw [hu, hV]))))
      · exact Or.inr (Or.inr (Or.inr ((screen_as_plane x).trans (by rw [hu, hV]))))
  · rintro (rfl | rfl | rfl | rfl) <;> rw [aligned_plane_iff hγ hγ₁] <;> simp [ha, hb]

/-- The matrix determinant agrees with the existing signed area magnification of the actual map.
Math Workspace anchor: h-b73715002cb7d7c8 -/
theorem point_lens_shear_signed_magnification_eq (γ : ℝ) (x : ThinLensScreen) :
    thinLensSignedMagnification (pointLensShearedPotential γ) x = (pointLensShearJacobian γ x).det⁻¹ := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let L := (fderiv ℝ (pointLensShearMap γ) x).toLinearMap
  have hMat : LinearMap.toMatrix b b L = pointLensShearJacobian γ x := by
    ext i j
    simp [b, L, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, pointLensShearJacobian]
  unfold thinLensSignedMagnification thinLensSignedJacobian
  change (LinearMap.det L)⁻¹ = _
  rw [← LinearMap.det_toMatrix b, hMat]

/-- At the two horizontal images the magnification is positive, and at both vertical images it
is negative. The sum counts each sign of the two axis coordinates exactly once.
Math Workspace anchor: h-b73715002cb7d7c8 -/
theorem point_lens_shear_aligned_magnifications {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1)
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    let a := 1 - γ
    let b := 1 + γ
    let μH := thinLensSignedMagnification (pointLensShearedPotential γ) (pointLensPlane (ε * (Real.sqrt a)⁻¹) 0)
    let μV := thinLensSignedMagnification (pointLensShearedPotential γ) (pointLensPlane 0 (ε * (Real.sqrt b)⁻¹))
    μH = (4 * a * γ)⁻¹ ∧ μV = (-4 * b * γ)⁻¹ ∧ 2 * μH + 2 * μV = (1 - γ ^ 2)⁻¹ ∧
      2 * μH + 2 * μV < 2 * |μH| + 2 * |μV| := by
  let a := 1 - γ
  let b := 1 + γ
  have hA : 0 < a := sub_pos.mpr hγ₁
  have hB : 0 < b := by dsimp [b]; positivity
  have hE₀ : ε ≠ 0 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have hE₂ : ε ^ 2 = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  let u := ε * (Real.sqrt a)⁻¹
  let v := ε * (Real.sqrt b)⁻¹
  have hu : u ≠ 0 := mul_ne_zero hE₀ (by positivity)
  have hv : v ≠ 0 := mul_ne_zero hE₀ (by positivity)
  have huSq : u ^ 2 = a⁻¹ := by dsimp only [u]; rw [mul_pow, hE₂, one_mul, inverse_sqrt_sq hA]
  have hvSq : v ^ 2 = b⁻¹ := by dsimp only [v]; rw [mul_pow, hE₂, one_mul, inverse_sqrt_sq hB]
  have hH : thinLensSignedMagnification (pointLensShearedPotential γ) (pointLensPlane u 0) = (4 * a * γ)⁻¹ := by
    rw [point_lens_shear_signed_magnification_eq, point_lens_shear_det_horizontal γ hu, huSq, inv_inv]
    congr 1
    dsimp [a]
    ring
  have hV : thinLensSignedMagnification (pointLensShearedPotential γ) (pointLensPlane 0 v) = (-4 * b * γ)⁻¹ := by
    rw [point_lens_shear_signed_magnification_eq, point_lens_shear_det_vertical γ hv, hvSq, inv_inv]
    congr 1
    dsimp [b]
    ring
  dsimp only
  rw [hH, hV]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [show 1 - γ ^ 2 = a * b by dsimp [a, b]; ring]
    field_simp [hA.ne', hB.ne', hγ.ne']
    dsimp [a, b]
    ring
  · have hpos : 0 < (4 * a * γ)⁻¹ := by positivity
    have hneg : (-4 * b * γ)⁻¹ < 0 := inv_lt_zero.mpr (by nlinarith only [mul_pos hB hγ])
    rw [abs_of_pos hpos, abs_of_neg hneg]
    linarith

end MathLibrary.MathematicalRelativity
