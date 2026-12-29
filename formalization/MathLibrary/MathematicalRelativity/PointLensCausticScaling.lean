import MathLibrary.MathematicalRelativity.PointLensShearCriticalCurve

/-! Exact caustic coordinates and their uniform small-shear limit. -/

open Filter Set
open scoped Topology

namespace MathLibrary.MathematicalRelativity

/-- The corresponding point of the source-plane caustic, obtained by actual lens mapping.
Math Workspace anchor: h-90f77f41258b84bd -/
noncomputable def pointLensCausticPoint (γ φ : ℝ) : ThinLensScreen :=
  pointLensShearMap γ (pointLensCriticalPoint γ φ)

/-- Caustic coordinates in the magnification used for the small-shear limit.
Math Workspace anchor: h-90f77f41258b84bd -/
noncomputable def pointLensCausticScaled (γ φ : ℝ) : ThinLensScreen := (2 * γ)⁻¹ • pointLensCausticPoint γ φ

/-- The limiting astroid, with the sign of the horizontal source-plane coordinate.
Math Workspace anchor: h-90f77f41258b84bd -/
noncomputable def pointLensCausticLimit (φ : ℝ) : ThinLensScreen :=
  pointLensPlane (-(Real.cos φ) ^ 3) ((Real.sin φ) ^ 3)

private theorem radius_sq_inv {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) (φ : ℝ) :
    pointLensCriticalRadius γ φ ^ 2 = (pointLensCriticalS γ φ)⁻¹ := by
  rw [pointLensCriticalRadius, inv_pow, Real.sq_sqrt (point_lens_critical_s_roots hγ hγ₁ φ).1.le]

/-- Squared trigonometric coordinates on the real critical curve, in terms of its inverse radius.
Math Workspace anchor: h-90f77f41258b84bd -/
theorem point_lens_caustic_radius_equations {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) (φ : ℝ) :
    let s := pointLensCriticalS γ φ
    (s - (1 - γ)) * (s + (1 + γ)) = 4 * γ * s * (Real.cos φ) ^ 2 ∧
      ((1 + γ) - s) * (s + (1 - γ)) = 4 * γ * s * (Real.sin φ) ^ 2 := by
  let r := pointLensCriticalRadius γ φ
  have hr := point_lens_critical_radius_pos hγ hγ₁ φ
  have hDet := (point_lens_critical_radius_iff hγ hγ₁ hr φ).mpr rfl
  rw [point_lens_shear_det_polar γ r φ hr, radius_sq_inv hγ hγ₁ φ, inv_inv,
    show 2 * φ = φ + φ by ring, Real.cos_add] at hDet
  constructor
  · linear_combination -hDet - 2 * γ * pointLensCriticalS γ φ * Real.sin_sq_add_cos_sq φ
  · linear_combination hDet - 2 * γ * pointLensCriticalS γ φ * Real.sin_sq_add_cos_sq φ

/-- At every angle the inverse squared critical radius lies between the two axis values.
Math Workspace anchor: h-90f77f41258b84bd -/
theorem point_lens_caustic_s_bounds {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) (φ : ℝ) :
    1 - γ ≤ pointLensCriticalS γ φ ∧ pointLensCriticalS γ φ ≤ 1 + γ := by
  let s := pointLensCriticalS γ φ
  have hs : 0 < s := (point_lens_critical_s_roots hγ hγ₁ φ).1
  obtain ⟨hC, hS⟩ := point_lens_caustic_radius_equations hγ hγ₁ φ
  have hb : 0 < s + (1 + γ) := by positivity
  have ha : 0 < s + (1 - γ) := add_pos hs (sub_pos.mpr hγ₁)
  constructor
  · apply sub_nonneg.mp ((mul_nonneg_iff_of_pos_right hb).mp ?_)
    change 0 ≤ (s - (1 - γ)) * (s + (1 + γ))
    rw [hC]
    positivity
  · apply sub_nonneg.mp ((mul_nonneg_iff_of_pos_right ha).mp ?_)
    change 0 ≤ ((1 + γ) - s) * (s + (1 - γ))
    rw [hS]
    positivity

private theorem caustic_raw_coordinates {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) (φ : ℝ) :
    let s := pointLensCriticalS γ φ
    pointLensCausticPoint γ φ = pointLensPlane
      ((1 - γ - s) * ((Real.sqrt s)⁻¹ * Real.cos φ)) ((1 + γ - s) * ((Real.sqrt s)⁻¹ * Real.sin φ)) := by
  let r := pointLensCriticalRadius γ φ
  have hr : 0 < r := point_lens_critical_radius_pos hγ hγ₁ φ
  have hNorm : ‖pointLensCriticalPoint γ φ‖ = r := by
    unfold pointLensCriticalPoint
    rw [norm_smul, point_lens_direction_norm, mul_one, Real.norm_of_nonneg hr.le]
  have hx : pointLensCriticalPoint γ φ ≠ 0 := norm_ne_zero_iff.mp (hNorm.trans_ne hr.ne')
  rw [pointLensCausticPoint, point_lens_shear_map_coordinates γ hx, hNorm, radius_sq_inv hγ hγ₁ φ, inv_inv]
  rfl

/-- The exact cubic-coordinate representation, with different finite-shear factors on the two axes.
Math Workspace anchor: h-90f77f41258b84bd -/
theorem point_lens_caustic_coordinates {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) (φ : ℝ) :
    let s := pointLensCriticalS γ φ
    pointLensCausticPoint γ φ = pointLensPlane
      (-(4 * γ * Real.sqrt s * (Real.cos φ) ^ 3 / (s + (1 + γ))))
      (4 * γ * Real.sqrt s * (Real.sin φ) ^ 3 / (s + (1 - γ))) := by
  let s := pointLensCriticalS γ φ
  have hs : 0 < s := (point_lens_critical_s_roots hγ hγ₁ φ).1
  have hb : 0 < s + (1 + γ) := by positivity
  have ha : 0 < s + (1 - γ) := add_pos hs (sub_pos.mpr hγ₁)
  obtain ⟨hC, hS⟩ := point_lens_caustic_radius_equations hγ hγ₁ φ
  have hRoot : s * (Real.sqrt s)⁻¹ = Real.sqrt s := by
    calc
      _ = (Real.sqrt s) ^ 2 * (Real.sqrt s)⁻¹ := by rw [Real.sq_sqrt hs.le]
      _ = _ := by rw [pow_two, mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hs).ne', mul_one]
  rw [caustic_raw_coordinates hγ hγ₁ φ]
  congr 1
  · rw [← neg_div]
    apply (eq_div_iff hb.ne').mpr
    calc
      _ = -((s - (1 - γ)) * (s + (1 + γ))) * (Real.sqrt s)⁻¹ * Real.cos φ := by ring
      _ = -(4 * γ * (s * (Real.sqrt s)⁻¹) * (Real.cos φ) ^ 3) := by rw [hC]; ring
      _ = _ := by rw [hRoot]
  · apply (eq_div_iff ha.ne').mpr
    calc
      _ = ((1 + γ - s) * (s + (1 - γ))) * (Real.sqrt s)⁻¹ * Real.sin φ := by ring
      _ = 4 * γ * (s * (Real.sqrt s)⁻¹) * (Real.sin φ) ^ 3 := by rw [hS]; ring
      _ = _ := by rw [hRoot]

/-- The two exact squared-coordinate formulas expressed in the inverse radial variable.
Math Workspace anchor: h-90f77f41258b84bd -/
theorem point_lens_caustic_squared_coordinates {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) (φ : ℝ) :
    let s := pointLensCriticalS γ φ
    (pointLensCausticPoint γ φ 0) ^ 2 = (s - (1 - γ)) ^ 3 * (s + (1 + γ)) / (4 * γ * s ^ 2) ∧
      (pointLensCausticPoint γ φ 1) ^ 2 = ((1 + γ) - s) ^ 3 * (s + (1 - γ)) / (4 * γ * s ^ 2) := by
  let s := pointLensCriticalS γ φ
  have hs : 0 < s := (point_lens_critical_s_roots hγ hγ₁ φ).1
  obtain ⟨hC, hS⟩ := point_lens_caustic_radius_equations hγ hγ₁ φ
  have hDen : 4 * γ * s ≠ 0 := by positivity
  have hCos : (Real.cos φ) ^ 2 = ((s - (1 - γ)) * (s + (1 + γ))) / (4 * γ * s) := by
    apply (eq_div_iff hDen).mpr
    rw [hC]
    ring
  have hSin : (Real.sin φ) ^ 2 = (((1 + γ) - s) * (s + (1 - γ))) / (4 * γ * s) := by
    apply (eq_div_iff hDen).mpr
    rw [hS]
    ring
  rw [caustic_raw_coordinates hγ hγ₁ φ, (point_lens_plane_coordinates _ _).1,
    (point_lens_plane_coordinates _ _).2]
  change ((1 - γ - s) * ((Real.sqrt s)⁻¹ * Real.cos φ)) ^ 2 =
      (s - (1 - γ)) ^ 3 * (s + (1 + γ)) / (4 * γ * s ^ 2) ∧
    ((1 + γ - s) * ((Real.sqrt s)⁻¹ * Real.sin φ)) ^ 2 =
      (1 + γ - s) ^ 3 * (s + (1 - γ)) / (4 * γ * s ^ 2)
  constructor
  · rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hs.le, hCos]
    field_simp [hγ.ne', hs.ne']
    ring
  · rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hs.le, hSin]
    field_simp [hγ.ne', hs.ne']

/-- The real normalized source coordinates use the finite-shear cubic factors explicitly.
Math Workspace anchor: h-90f77f41258b84bd -/
theorem point_lens_caustic_scaled_coordinates {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) (φ : ℝ) :
    let s := pointLensCriticalS γ φ
    pointLensCausticScaled γ φ = pointLensPlane
      (-(2 * Real.sqrt s / (s + 1 + γ)) * (Real.cos φ) ^ 3)
      ((2 * Real.sqrt s / (s + 1 - γ)) * (Real.sin φ) ^ 3) := by
  let s := pointLensCriticalS γ φ
  have hs : 0 < s := (point_lens_critical_s_roots hγ hγ₁ φ).1
  have hb : 0 < s + 1 + γ := by positivity
  have ha : 0 < s + 1 - γ := by linarith
  rw [pointLensCausticScaled, point_lens_caustic_coordinates hγ hγ₁ φ]
  ext i
  fin_cases i
  · change (2 * γ)⁻¹ * -(4 * γ * Real.sqrt s * (Real.cos φ) ^ 3 / (s + (1 + γ))) = _
    change _ = -(2 * Real.sqrt s / (s + 1 + γ)) * (Real.cos φ) ^ 3
    rw [show s + (1 + γ) = s + 1 + γ by ring]
    field_simp [hb.ne', hγ.ne']
    ring
  · change (2 * γ)⁻¹ * (4 * γ * Real.sqrt s * (Real.sin φ) ^ 3 / (s + (1 - γ))) = _
    change _ = (2 * Real.sqrt s / (s + 1 - γ)) * (Real.sin φ) ^ 3
    rw [show s + (1 - γ) = s + 1 - γ by ring]
    field_simp [ha.ne', hγ.ne']
    ring

private theorem sqrt_close {s γ : ℝ} (hs : 0 ≤ s) (hLower : 1 - γ ≤ s) (hUpper : s ≤ 1 + γ) :
    |Real.sqrt s - 1| ≤ γ := by
  have hFactor : (Real.sqrt s - 1) * (Real.sqrt s + 1) = s - 1 := by
    nlinarith only [Real.sq_sqrt hs]
  have hAbs : |Real.sqrt s - 1| * (Real.sqrt s + 1) = |s - 1| := by
    rw [← hFactor]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt s + 1)]
  have hSmall : |s - 1| ≤ γ := abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith only [hAbs, hSmall, mul_nonneg (abs_nonneg (Real.sqrt s - 1)) (Real.sqrt_nonneg s)]

private theorem scaling_coefficient_bound {s γ k : ℝ} (hs : 0 ≤ s) (hγ : 0 < γ) (hγHalf : γ ≤ 1 / 2)
    (hk : |k| ≤ γ) (hDen : 1 ≤ s + 1 + k) (hSmall : |Real.sqrt s - 1| ≤ γ) :
    |2 * Real.sqrt s / (s + 1 + k) - 1| ≤ 2 * γ := by
  have hDenPos : 0 < s + 1 + k := zero_lt_one.trans_le hDen
  have hNum : 2 * Real.sqrt s - (s + 1 + k) = -(Real.sqrt s - 1) ^ 2 - k := by
    nlinarith only [Real.sq_sqrt hs]
  have hSmallSq := (sq_le_sq₀ (abs_nonneg (Real.sqrt s - 1)) hγ.le).mpr hSmall
  rw [sq_abs] at hSmallSq
  rw [div_sub_one hDenPos.ne', abs_div, abs_of_pos hDenPos, hNum, div_le_iff₀ hDenPos]
  calc
    _ ≤ |-(Real.sqrt s - 1) ^ 2| + |-k| := abs_add_le _ _
    _ ≤ γ ^ 2 + γ := by rw [abs_neg, abs_neg, abs_of_nonneg (sq_nonneg _)]; exact add_le_add hSmallSq hk
    _ ≤ (2 * γ) * (s + 1 + k) := by
      nlinarith only [mul_nonneg hγ.le (show 0 ≤ 1 - γ by linarith),
        mul_nonneg hγ.le (show 0 ≤ s + 1 + k - 1 by linarith)]

/-- An explicit Euclidean error bound, uniform in the angle, for the scaled source-plane curve.
Math Workspace anchor: h-90f77f41258b84bd -/
theorem point_lens_caustic_uniform_small_shear {γ : ℝ} (hγ : 0 < γ) (hγHalf : γ ≤ 1 / 2) (φ : ℝ) :
    ‖pointLensCausticScaled γ φ - pointLensCausticLimit φ‖ ≤ 3 * γ := by
  let s := pointLensCriticalS γ φ
  have hγ₁ : γ < 1 := by linarith
  have hs : 0 < s := (point_lens_critical_s_roots hγ hγ₁ φ).1
  obtain ⟨ha, hb⟩ := point_lens_caustic_s_bounds hγ hγ₁ φ
  have hClose := sqrt_close hs.le ha hb
  have hLeft := scaling_coefficient_bound hs.le hγ hγHalf (by rw [abs_of_pos hγ]) (by linarith : 1 ≤ s + 1 + γ) hClose
  have hRight := scaling_coefficient_bound hs.le hγ hγHalf (by rw [abs_neg, abs_of_pos hγ])
    (by linarith : 1 ≤ s + 1 + -γ) hClose
  rw [← sub_eq_add_neg] at hRight
  have hCos : |(Real.cos φ) ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
  have hSin : |(Real.sin φ) ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
  let d := pointLensCausticScaled γ φ - pointLensCausticLimit φ
  have hD₀ : d 0 = -(2 * Real.sqrt s / (s + 1 + γ) - 1) * (Real.cos φ) ^ 3 := by
    unfold d pointLensCausticLimit
    rw [point_lens_caustic_scaled_coordinates hγ hγ₁ φ]
    change -(2 * Real.sqrt s / (s + 1 + γ)) * (Real.cos φ) ^ 3 - (-(Real.cos φ) ^ 3) = _
    ring
  have hD₁ : d 1 = (2 * Real.sqrt s / (s + 1 - γ) - 1) * (Real.sin φ) ^ 3 := by
    unfold d pointLensCausticLimit
    rw [point_lens_caustic_scaled_coordinates hγ hγ₁ φ]
    change (2 * Real.sqrt s / (s + 1 - γ)) * (Real.sin φ) ^ 3 - (Real.sin φ) ^ 3 = _
    ring
  have hd₀ : |d 0| ≤ 2 * γ := by
    rw [hD₀, abs_mul, abs_neg]
    exact (mul_le_mul_of_nonneg_left hCos (abs_nonneg _)).trans (by simpa only [mul_one] using hLeft)
  have hd₁ : |d 1| ≤ 2 * γ := by
    rw [hD₁, abs_mul]
    exact (mul_le_mul_of_nonneg_left hSin (abs_nonneg _)).trans (by simpa only [mul_one] using hRight)
  have hd₀₂ := (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ 2 * γ by positivity)).mpr hd₀
  have hd₁₂ := (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ 2 * γ by positivity)).mpr hd₁
  rw [sq_abs] at hd₀₂ hd₁₂
  change ‖d‖ ≤ 3 * γ
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [point_lens_plane_norm_sq]
  nlinarith only [hd₀₂, hd₁₂, sq_nonneg γ]

/-- The actual scaled source coordinate converges from positive shear to the astroid point.
Math Workspace anchor: h-90f77f41258b84bd -/
theorem point_lens_caustic_scaled_tendsto (φ : ℝ) :
    Tendsto (fun γ : ℝ => pointLensCausticScaled γ φ) (𝓝[Set.Ioi 0] 0) (𝓝 (pointLensCausticLimit φ)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hId : Tendsto (fun γ : ℝ => γ) (𝓝[Set.Ioi 0] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hBound : Tendsto (fun γ : ℝ => 3 * γ) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    simpa only [mul_zero] using hId.const_mul 3
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hBound
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds] with γ hγ hHalf
  rw [dist_eq_norm]
  exact point_lens_caustic_uniform_small_shear hγ hHalf.le φ

/-- The unscaled caustic point approaches the origin in the same small-shear limit.
Math Workspace anchor: h-90f77f41258b84bd -/
theorem point_lens_caustic_unscaled_tendsto (φ : ℝ) :
    Tendsto (fun γ : ℝ => pointLensCausticPoint γ φ) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
  have hId : Tendsto (fun γ : ℝ => γ) (𝓝[Set.Ioi 0] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hScalar : Tendsto (fun γ : ℝ => 2 * γ) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    simpa only [mul_zero] using hId.const_mul 2
  have h := hScalar.smul (point_lens_caustic_scaled_tendsto φ)
  rw [zero_smul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  show (2 * γ) • pointLensCausticScaled γ φ = pointLensCausticPoint γ φ
  rw [pointLensCausticScaled, smul_smul, mul_inv_cancel₀ (mul_ne_zero two_ne_zero (show 0 < γ from hγ).ne'), one_smul]

/-- The exact inverse squared critical radius in the diagonal direction.
Math Workspace anchor: h-652af4cbd7f14b2f -/
theorem point_lens_diagonal_critical_s (γ : ℝ) :
    pointLensCriticalS γ (Real.pi / 4) = Real.sqrt (1 - γ ^ 2) := by
  rw [pointLensCriticalS, show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- The positive diagonal radius has the stated inverse fourth-root scale.
Math Workspace anchor: h-652af4cbd7f14b2f -/
theorem point_lens_diagonal_critical_radius_fourth {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) :
    pointLensCriticalRadius γ (Real.pi / 4) ^ 4 = (1 - γ ^ 2)⁻¹ := by
  have h : 0 ≤ 1 - γ ^ 2 := by nlinarith only [mul_pos (sub_pos.mpr hγ₁) (show 0 < 1 + γ by positivity)]
  rw [pointLensCriticalRadius, point_lens_diagonal_critical_s, inv_pow, show (4 : ℕ) = 2 * 2 by norm_num,
    pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt h]

/-- The unscaled image-plane diagonal critical radius tends to the unit Einstein radius.
Math Workspace anchor: h-652af4cbd7f14b2f -/
theorem point_lens_diagonal_critical_radius_tendsto :
    Tendsto (fun γ : ℝ => pointLensCriticalRadius γ (Real.pi / 4)) (𝓝[Set.Ioi 0] 0) (𝓝 1) := by
  have hDen : ContinuousAt (fun γ : ℝ => Real.sqrt (Real.sqrt (1 - γ ^ 2))) 0 := by fun_prop
  have hInv := hDen.inv₀ (by norm_num : Real.sqrt (Real.sqrt (1 - (0 : ℝ) ^ 2)) ≠ 0)
  have hRepr : (fun γ : ℝ => pointLensCriticalRadius γ (Real.pi / 4)) =
      fun γ => (Real.sqrt (Real.sqrt (1 - γ ^ 2)))⁻¹ := by
    funext γ
    rw [pointLensCriticalRadius, point_lens_diagonal_critical_s]
  rw [hRepr]
  simpa using hInv.tendsto.mono_left nhdsWithin_le_nhds

/-- Scaling the actual source-plane coordinates gives the diagonal astroid coordinates in the book.
Math Workspace anchor: h-652af4cbd7f14b2f -/
theorem point_lens_caustic_diagonal_limit :
    Tendsto (fun γ : ℝ => pointLensCausticScaled γ (Real.pi / 4)) (𝓝[Set.Ioi 0] 0)
      (𝓝 (pointLensPlane (-(1 / (2 * Real.sqrt 2))) (1 / (2 * Real.sqrt 2)))) := by
  have hC : (Real.sqrt 2 / 2) ^ 3 = 1 / (2 * Real.sqrt 2) := by
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    nlinarith only [congrArg (fun z : ℝ => z ^ 2) (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))]
  simpa only [pointLensCausticLimit, Real.cos_pi_div_four, Real.sin_pi_div_four, hC] using
    point_lens_caustic_scaled_tendsto (Real.pi / 4)

end MathLibrary.MathematicalRelativity
