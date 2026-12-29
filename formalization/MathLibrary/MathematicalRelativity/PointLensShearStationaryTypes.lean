import MathLibrary.MathematicalRelativity.PointLensShearAxialCounts
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The actual Fermat stationary types and their counts in the two source regions. -/

open Filter InnerProductSpace Set
open scoped Gradient RealInnerProductSpace Topology

namespace MathLibrary.MathematicalRelativity

private theorem shear_quadratic_matrix (γ : ℝ) (y : ThinLensScreen) {x : ThinLensScreen}
    (hx : x ≠ 0) (v : ThinLensScreen) :
    let J := pointLensShearJacobian γ x
    pointLensShearSecondVariation γ y x v =
      J 0 0 * v 0 ^ 2 + 2 * J 0 1 * v 0 * v 1 + J 1 1 * v 1 ^ 2 := by
  dsimp only
  rw [point_lens_shear_second_variation_eq γ y hx]
  simp only [point_lens_shear_jacobian_entries γ hx]
  norm_num
  ring

private theorem shear_symmetric_determinant (γ : ℝ) {x : ThinLensScreen} (hx : x ≠ 0) :
    let J := pointLensShearJacobian γ x
    J.det = J 0 0 * J 1 1 - J 0 1 ^ 2 := by
  dsimp only
  have hSymm : pointLensShearJacobian γ x 1 0 = pointLensShearJacobian γ x 0 1 := by
    simp only [point_lens_shear_jacobian_entries γ hx]
    norm_num
    ring
  rw [Matrix.det_fin_two, hSymm, pow_two]

private theorem shear_quadratic_square (γ : ℝ) (y : ThinLensScreen) {x : ThinLensScreen}
    (hx : x ≠ 0) (hA : pointLensShearJacobian γ x 0 0 ≠ 0) (v : ThinLensScreen) :
    let J := pointLensShearJacobian γ x
    let a := J 0 0
    pointLensShearSecondVariation γ y x v =
      a * (v 0 + J 0 1 / a * v 1) ^ 2 + (J.det / a) * v 1 ^ 2 := by
  dsimp only
  rw [shear_quadratic_matrix γ y hx, shear_symmetric_determinant γ hx]
  field_simp
  ring

/-- The actual Fermat Hessian is positive in the radial direction on the punctured plane.
Math Workspace anchor: h-70f69634e085ea8b -/
theorem point_lens_shear_radial_positive {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1)
    (y : ThinLensScreen) {x : ThinLensScreen} (hx : x ≠ 0) :
    0 < pointLensShearSecondVariation γ y x x := by
  let e : ThinLensScreen := (‖x‖)⁻¹ • x
  let s := (‖x‖ ^ 2)⁻¹
  have hN : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hDot : e 0 * x 0 + e 1 * x 1 = ‖x‖ := by
    change (‖x‖)⁻¹ * x 0 * x 0 + (‖x‖)⁻¹ * x 1 * x 1 = ‖x‖
    calc
      _ = (‖x‖)⁻¹ * (x 0 ^ 2 + x 1 ^ 2) := by ring
      _ = _ := by rw [← point_lens_plane_norm_sq, pow_two, ← mul_assoc, inv_mul_cancel₀ hN, one_mul]
  have hS : s * ‖x‖ ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero _ hN)
  have hNorm := point_lens_plane_norm_sq x
  have hForm : pointLensShearSecondVariation γ y x x =
      (1 - γ) * x 0 ^ 2 + (1 + γ) * x 1 ^ 2 + 1 := by
    rw [point_lens_shear_second_variation_eq γ y hx]
    change (1 - γ - s) * x 0 ^ 2 + (1 + γ - s) * x 1 ^ 2 +
      2 * s * (e 0 * x 0 + e 1 * x 1) ^ 2 = _
    rw [hDot]
    linear_combination hS + s * hNorm
  rw [hForm]
  have ha : 0 < 1 - γ := sub_pos.mpr hγ₁
  positivity

/-- A positive actual Jacobian determinant makes the Fermat Hessian positive
definite on every nonzero direction.
Math Workspace anchor: h-70f69634e085ea8b -/
theorem point_lens_shear_hessian_positive {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1)
    (y : ThinLensScreen) {x : ThinLensScreen} (hx : x ≠ 0)
    (hD : 0 < (pointLensShearJacobian γ x).det) {v : ThinLensScreen} (hv : v ≠ 0) :
    0 < pointLensShearSecondVariation γ y x v := by
  let J := pointLensShearJacobian γ x
  let a := J 0 0
  have haNe : a ≠ 0 := by
    intro ha
    have hd : J.det = a * J 1 1 - J 0 1 ^ 2 := shear_symmetric_determinant γ hx
    rw [ha, zero_mul, zero_sub] at hd
    linarith [sq_nonneg (J 0 1)]
  have ha : 0 < a := by
    by_contra! h
    have hNeg : a < 0 := lt_of_le_of_ne h haNe
    have hQ := point_lens_shear_radial_positive hγ hγ₁ y hx
    rw [shear_quadratic_square γ y hx haNe] at hQ
    have hNonpos : J.det / a ≤ 0 := div_nonpos_of_nonneg_of_nonpos hD.le hNeg.le
    have hNon := add_nonpos (mul_nonpos_of_nonpos_of_nonneg hNeg.le
      (sq_nonneg (x 0 + J 0 1 / a * x 1)))
      (mul_nonpos_of_nonpos_of_nonneg hNonpos (sq_nonneg (x 1)))
    exact (not_lt_of_ge hNon) hQ
  rw [shear_quadratic_square γ y hx haNe]
  change 0 < a * (v 0 + J 0 1 / a * v 1) ^ 2 + (J.det / a) * v 1 ^ 2
  by_cases hz : v 1 = 0
  · have hv₀ : v 0 ≠ 0 := by
      intro h0
      apply hv
      ext i
      fin_cases i
      · exact h0
      · exact hz
    rw [hz, mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero]
    exact mul_pos ha (sq_pos_of_ne_zero hv₀)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (sq_nonneg _))
      (mul_pos (div_pos hD ha) (sq_pos_of_ne_zero hz))

/-- A negative actual Jacobian determinant gives opposite signs of the true
Fermat Hessian along two image-screen directions.
Math Workspace anchor: h-70f69634e085ea8b -/
theorem point_lens_shear_hessian_indefinite {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1)
    (y : ThinLensScreen) {x : ThinLensScreen} (hx : x ≠ 0)
    (hD : (pointLensShearJacobian γ x).det < 0) :
    (∃ v : ThinLensScreen, 0 < pointLensShearSecondVariation γ y x v) ∧
      ∃ v : ThinLensScreen, pointLensShearSecondVariation γ y x v < 0 := by
  refine ⟨⟨x, point_lens_shear_radial_positive hγ hγ₁ y hx⟩, ?_⟩
  let J := pointLensShearJacobian γ x
  let a := J 0 0
  let b := J 0 1
  let c := J 1 1
  rcases lt_trichotomy a 0 with ha | ha | ha
  · refine ⟨pointLensPlane 1 0, ?_⟩
    rw [shear_quadratic_matrix γ y hx]
    change a * (1 : ℝ) ^ 2 + 2 * b * 1 * 0 + c * (0 : ℝ) ^ 2 < 0
    simpa using ha
  · have hb : b ≠ 0 := by
      intro h
      have hd : J.det = a * c - b ^ 2 := shear_symmetric_determinant γ hx
      rw [ha, h] at hd
      norm_num at hd
      exact hD.ne hd
    refine ⟨pointLensPlane (-(c + 1) / (2 * b)) 1, ?_⟩
    rw [shear_quadratic_matrix γ y hx]
    change a * (-(c + 1) / (2 * b)) ^ 2 + 2 * b * (-(c + 1) / (2 * b)) * 1 +
      c * (1 : ℝ) ^ 2 < 0
    simp only [ha, zero_mul, zero_add, mul_one, one_pow]
    rw [mul_div_cancel₀ (-(c + 1)) (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hb)]
    linarith
  · refine ⟨pointLensPlane (-(b / a)) 1, ?_⟩
    rw [shear_quadratic_square γ y hx ha.ne']
    change a * (-(b / a) + b / a * 1) ^ 2 + J.det / a * (1 : ℝ) ^ 2 < 0
    simpa using div_neg_of_neg_of_pos hD ha

private theorem actual_shear_gradient (γ : ℝ) (y : ThinLensScreen) {x : ThinLensScreen}
    (hx : x ≠ 0) :
    HasGradientAt (thinLensAngularFermat (pointLensShearedPotential γ) y)
      (pointLensShearMap γ x - y) x := by
  have h₀ : DifferentiableAt ℝ (fun z : ThinLensScreen => z 0) x :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).differentiableAt
  have h₁ : DifferentiableAt ℝ (fun z : ThinLensScreen => z 1) x :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).differentiableAt
  have hQ : DifferentiableAt ℝ (pointLensShearTerm γ) x :=
    ((h₀.pow 2).sub (h₁.pow 2)).const_mul (γ / 2)
  have h := thin_lens_angular_fermat_gradient
    ((point_lens_log_norm_gradient hx).differentiableAt.add hQ) y
  have he : x - y - ∇ (pointLensShearedPotential γ) x = pointLensShearMap γ x - y := by
    unfold pointLensShearMap thinLensImageToSource
    abel
  rwa [← he]

private theorem shear_hasDerivAt_line (x v : ThinLensScreen) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • v) v t := by
  simpa only [one_smul] using ((hasDerivAt_id t).smul_const v).const_add x

private theorem actual_shear_line_derivatives (γ : ℝ) (y x v : ThinLensScreen) (t : ℝ)
    (ht : x + t • v ≠ 0) :
    let z := fun s : ℝ => x + s • v
    let f := thinLensAngularFermat (pointLensShearedPotential γ) y ∘ z
    HasDerivAt f ⟪v, pointLensShearMap γ (z t) - y⟫_ℝ t ∧
      HasDerivAt (deriv f) (pointLensShearSecondVariation γ y (z t) v) t := by
  let φ := thinLensAngularFermat (pointLensShearedPotential γ) y
  let z := fun s : ℝ => x + s • v
  let f := φ ∘ z
  have hz : HasDerivAt z v t := shear_hasDerivAt_line x v t
  have first (s : ℝ) (hs : z s ≠ 0) :
      HasDerivAt f ⟪v, pointLensShearMap γ (z s) - y⟫_ℝ s := by
    have hf := (actual_shear_gradient γ y hs).hasFDerivAt.comp_hasDerivAt s
      (shear_hasDerivAt_line x v s)
    simpa only [toDual_apply_apply, real_inner_comm] using hf
  refine ⟨first t ht, ?_⟩
  have hNear : (fun p => pointLensShearMap γ p - y) =ᶠ[𝓝 (z t)] ∇ φ :=
    (eventually_ne_nhds ht).mono fun p hp => (actual_shear_gradient γ y hp).gradient.symm
  have hG : DifferentiableAt ℝ (∇ φ) (z t) :=
    ((point_lens_shear_map_smooth γ ht).differentiableAt (by simp)).sub
      (differentiableAt_const y) |>.congr_of_eventuallyEq hNear.symm
  have hDeriv : deriv f =ᶠ[𝓝 t] fun s => ⟪v, ∇ φ (z s)⟫_ℝ := by
    filter_upwards [hz.continuousAt.eventually_ne ht] with s hs
    rw [(first s hs).deriv, (actual_shear_gradient γ y hs).gradient]
  have hAlong := hG.hasFDerivAt.comp_hasDerivAt t hz
  have hSecond := ((innerSL ℝ v).hasFDerivAt (x := (∇ φ) (z t))).comp_hasDerivAt t hAlong
  exact hSecond.congr_of_eventuallyEq hDeriv

private theorem actual_shear_det_continuous (γ : ℝ) {x : ThinLensScreen} (hx : x ≠ 0) :
    ContinuousAt (fun p => (pointLensShearJacobian γ p).det) x := by
  have h := ContinuousLinearMap.continuous_det.continuousAt.comp
    ((point_lens_shear_map_smooth γ hx).continuousAt_fderiv (by simp))
  have hEq : (fun p => (fderiv ℝ (pointLensShearMap γ) p).det) =
      fun p => (pointLensShearJacobian γ p).det := by
    funext p
    have he := congrArg Inv.inv (point_lens_shear_signed_magnification_eq γ p)
    simpa only [thinLensSignedMagnification, thinLensSignedJacobian, ContinuousLinearMap.det,
      pointLensShearMap, inv_inv] using he
  rwa [← hEq]

/-- Positive determinant at an actual image implies a strict local minimum of
the fixed-source Fermat potential. The whole short segment lies in the region
where the second derivative is positive along its displacement.
Math Workspace anchor: h-70f69634e085ea8b -/
theorem point_lens_shear_strict_fermat_minimum {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1)
    {y x : ThinLensScreen} (hx : x ≠ 0) (hMap : pointLensShearMap γ x = y)
    (hD : 0 < (pointLensShearJacobian γ x).det) :
    let φ := thinLensAngularFermat (pointLensShearedPotential γ) y
    ∀ᶠ p in 𝓝 x, p ≠ x → φ x < φ p := by
  let φ := thinLensAngularFermat (pointLensShearedPotential γ) y
  have hDetNear := (actual_shear_det_continuous γ hx).tendsto.eventually (eventually_gt_nhds hD)
  have hNear := (eventually_ne_nhds hx).and hDetNear
  obtain ⟨ε, hε, hBall⟩ := Metric.eventually_nhds_iff_ball.mp hNear
  have hSmall : ∀ᶠ p in 𝓝 x, p ∈ Metric.ball x ε := Metric.ball_mem_nhds x hε
  refine hSmall.mono ?_
  intro p hp hpNe
  let v := p - x
  let z := fun t : ℝ => x + t • v
  let f := φ ∘ z
  let I := Icc (0 : ℝ) 1
  have hv : v ≠ 0 := sub_ne_zero.mpr hpNe
  have hz0 : z 0 = x := by simp [z]
  have hz1 : z 1 = p := by simp [z, v]
  have hz (t : ℝ) (ht : t ∈ I) : z t ∈ Metric.ball x ε := by
    change dist (z t) x < ε
    have he : z t - x = t • v := by dsimp [z]; abel
    rw [dist_eq_norm, he, norm_smul, Real.norm_of_nonneg ht.1, ← dist_eq_norm]
    have hLe : t * dist p x ≤ dist p x := mul_le_of_le_one_left dist_nonneg ht.2
    exact hLe.trans_lt hp
  have hDerivs (t : ℝ) (ht : t ∈ I) :
      HasDerivAt f ⟪v, pointLensShearMap γ (z t) - y⟫_ℝ t ∧
        HasDerivAt (deriv f) (pointLensShearSecondVariation γ y (z t) v) t :=
    actual_shear_line_derivatives γ y x v t (hBall (z t) (hz t ht)).1
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hZero : deriv f 0 = 0 := by
    rw [(hDerivs 0 h0).1.deriv, hz0, hMap, sub_self, inner_zero_right]
  have hDerivMono : StrictMonoOn (deriv f) I := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun t ht => (hDerivs t ht).2.continuousAt.continuousWithinAt
    · intro t ht
      have htI : t ∈ I := interior_subset ht
      rw [(hDerivs t htI).2.deriv]
      obtain ⟨htNe, htD⟩ := hBall (z t) (hz t htI)
      exact point_lens_shear_hessian_positive hγ hγ₁ y htNe htD hv
  have hMono : StrictMonoOn f I := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun t ht => (hDerivs t ht).1.continuousAt.continuousWithinAt
    · intro t ht
      have htI : t ∈ I := interior_subset ht
      have ht0 : 0 < t := by
        change t ∈ interior (Icc (0 : ℝ) 1) at ht
        rw [interior_Icc] at ht
        exact ht.1
      exact hZero ▸ hDerivMono h0 htI ht0
  have hLt := hMono h0 h1 zero_lt_one
  simpa only [f, Function.comp_apply, hz0, hz1] using hLt

private theorem shear_stationary_line_both_second_zero {f : ℝ → ℝ}
    (hMin : IsLocalMin f 0) (hMax : IsLocalMax f 0) : deriv (deriv f) 0 = 0 := by
  have he : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [show ∀ᶠ t in 𝓝 0, f 0 ≤ f t from hMin, show ∀ᶠ t in 𝓝 0, f t ≤ f 0 from hMax] with _ hm hM
    exact hM.antisymm hm
  simpa using he.deriv.deriv_eq

/-- A Fermat saddle is a stationary point with both second-variation signs and
no local minimum or maximum for the actual fixed-source arrival-time function.
Math Workspace anchor: h-70f69634e085ea8b -/
def PointLensShearFermatSaddle (γ : ℝ) (y x : ThinLensScreen) : Prop :=
  let φ := thinLensAngularFermat (pointLensShearedPotential γ) y
  fderiv ℝ φ x = 0 ∧
    (∃ v : ThinLensScreen, 0 < pointLensShearSecondVariation γ y x v) ∧
    (∃ w : ThinLensScreen, pointLensShearSecondVariation γ y x w < 0) ∧
    ¬ IsLocalExtr φ x

/-- Negative determinant at an actual image gives a genuine saddle of the
fixed-source Fermat potential, using increasing and decreasing directions.
Math Workspace anchor: h-70f69634e085ea8b -/
theorem point_lens_shear_fermat_saddle {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1)
    {y x : ThinLensScreen} (hx : x ≠ 0) (hMap : pointLensShearMap γ x = y)
    (hD : (pointLensShearJacobian γ x).det < 0) : PointLensShearFermatSaddle γ y x := by
  let φ := thinLensAngularFermat (pointLensShearedPotential γ) y
  obtain ⟨⟨v, hv⟩, ⟨w, hw⟩⟩ := point_lens_shear_hessian_indefinite hγ hγ₁ y hx hD
  have hStationary := (point_lens_shear_stationary_iff γ hx y).mpr hMap
  refine ⟨hStationary, ⟨v, hv⟩, ⟨w, hw⟩, ?_⟩
  let f (d : ThinLensScreen) := φ ∘ fun t : ℝ => x + t • d
  have hAlong (d : ThinLensScreen) : ContinuousAt (f d) 0 ∧ deriv (f d) 0 = 0 ∧
      deriv (deriv (f d)) 0 = pointLensShearSecondVariation γ y x d := by
    obtain ⟨h₁, h₂⟩ := actual_shear_line_derivatives γ y x d 0 (by simpa using hx)
    refine ⟨h₁.continuousAt, ?_, ?_⟩
    · simpa [hMap] using h₁.deriv
    · simpa using h₂.deriv
  have hvD : 0 < deriv (deriv (f v)) 0 := (hAlong v).2.2 ▸ hv
  have hwD : deriv (deriv (f w)) 0 < 0 := (hAlong w).2.2 ▸ hw
  have hMinV := isLocalMin_of_deriv_deriv_pos hvD (hAlong v).2.1 (hAlong v).1
  have hMaxW := isLocalMax_of_deriv_deriv_neg hwD (hAlong w).2.1 (hAlong w).1
  change ¬ (IsLocalMin φ x ∨ IsLocalMax φ x)
  rintro (hMin | hMax)
  · have hMinW : IsLocalMin (f w) 0 := by
      exact IsLocalMin.comp_continuous (by simpa using hMin) (shear_hasDerivAt_line x w 0).continuousAt
    exact hwD.ne (shear_stationary_line_both_second_zero hMinW hMaxW)
  · have hMaxV : IsLocalMax (f v) 0 := by
      exact IsLocalMax.comp_continuous (by simpa using hMax) (shear_hasDerivAt_line x v 0).continuousAt
    exact hvD.ne' (shear_stationary_line_both_second_zero hMinV hMaxV)

/-- Every actual image of a regular source is classified by the sign of its
Jacobian determinant as a local Fermat minimum or a saddle.
Math Workspace anchor: h-70f69634e085ea8b -/
theorem point_lens_shear_regular_fermat_types {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1)
    {y : ThinLensScreen} (hy : y ∉ pointLensCausticSet γ) (p : PointLensShearFiber γ y) :
    let φ := thinLensAngularFermat (pointLensShearedPotential γ) y
    let D := (pointLensShearJacobian γ p.1).det
    (IsLocalMin φ p.1 ↔ 0 < D) ∧
      (PointLensShearFermatSaddle γ y p.1 ↔ D < 0) ∧
      (IsLocalMin φ p.1 ∨ PointLensShearFermatSaddle γ y p.1) := by
  let φ := thinLensAngularFermat (pointLensShearedPotential γ) y
  let D := (pointLensShearJacobian γ p.1).det
  have hd : D ≠ 0 := fun h => hy ⟨p.1, ⟨p.2.1, h⟩, p.2.2⟩
  have hMin (h : 0 < D) : IsLocalMin φ p.1 := by
    have hStrict := point_lens_shear_strict_fermat_minimum hγ hγ₁ p.2.1 p.2.2 h
    refine hStrict.mono fun z hZ => ?_
    by_cases he : z = p.1
    · rw [he]
    · exact (hZ he).le
  have hSaddle (h : D < 0) : PointLensShearFermatSaddle γ y p.1 :=
    point_lens_shear_fermat_saddle hγ hγ₁ p.2.1 p.2.2 h
  have hSign := lt_or_gt_of_ne hd
  refine ⟨⟨fun hm => ?_, hMin⟩, ⟨fun hs => ?_, hSaddle⟩, ?_⟩
  · exact hSign.resolve_left fun h => (hSaddle h).2.2.2 (Or.inl hm)
  · exact hSign.resolve_right fun h => hs.2.2.2 (Or.inl (hMin h))
  · exact hSign.elim (Or.inr ∘ hSaddle) (Or.inl ∘ hMin)

private theorem regular_fermat_count_subtypes {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1)
    {y : ThinLensScreen} (hy : y ∉ pointLensCausticSet γ) :
    let φ := thinLensAngularFermat (pointLensShearedPotential γ) y
    let F := PointLensShearFiber γ y
    let pos := fun p : F => 0 < (pointLensShearJacobian γ p.1).det
    Nat.card {p : F // IsLocalMin φ p.1} = Nat.card {p : F // pos p} ∧
      Nat.card F = Nat.card {p : F // pos p} + Nat.card {p : F // PointLensShearFermatSaddle γ y p.1} := by
  classical
  let φ := thinLensAngularFermat (pointLensShearedPotential γ) y
  let F := PointLensShearFiber γ y
  let pos := fun p : F => 0 < (pointLensShearJacobian γ p.1).det
  let saddle := fun p : F => PointLensShearFermatSaddle γ y p.1
  have hMin (p : F) : IsLocalMin φ p.1 ↔ pos p := (point_lens_shear_regular_fermat_types hγ hγ₁ hy p).1
  have hSaddle (p : F) : (¬ pos p) ↔ saddle p := by
    constructor
    · intro h
      rcases (point_lens_shear_regular_fermat_types hγ hγ₁ hy p).2.2 with hM | hS
      · exact (h ((hMin p).mp hM)).elim
      · exact hS
    · exact fun hS hp => hS.2.2.2 (Or.inl ((hMin p).mpr hp))
  letI : Fintype F := (point_lens_shear_regular_fiber_finite hγ hγ₁ hy).fintype
  have hTotal := (Nat.card_congr (Equiv.sumCompl pos)).symm
  rw [Nat.card_sum, Nat.card_congr (Equiv.subtypeEquivRight hSaddle)] at hTotal
  exact ⟨Nat.card_congr (Equiv.subtypeEquivRight hMin), hTotal⟩

/-- For a source away from the actual caustic, the inner region has two Fermat
minima and two saddles, and the outer region has one of each. These classes
exhaust the actual fixed-source stationary images of the punctured lens.
Math Workspace anchor: h-15a0bb3237e74395 -/
theorem point_lens_shear_fermat_region_classification {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1)
    {y : ThinLensScreen} (hy : y ∉ pointLensCausticSet γ) :
    let φ := thinLensAngularFermat (pointLensShearedPotential γ) y
    let F := PointLensShearFiber γ y
    let minima := {p : F // IsLocalMin φ p.1}
    let saddles := {p : F // PointLensShearFermatSaddle γ y p.1}
    (y ∈ pointLensCausticInside γ ∨ y ∈ pointLensCausticOutside γ) ∧
      (∀ p : F, IsLocalMin φ p.1 ∨ PointLensShearFermatSaddle γ y p.1) ∧
      (y ∈ pointLensCausticInside γ → Nat.card F = 4 ∧ Nat.card minima = 2 ∧ Nat.card saddles = 2) ∧
      (y ∈ pointLensCausticOutside γ → Nat.card F = 2 ∧ Nat.card minima = 1 ∧ Nat.card saddles = 1) := by
  have hRegions : y ∈ pointLensCausticInside γ ∪ pointLensCausticOutside γ := by
    rw [(point_lens_caustic_regions_partition hγ hγ₁).1]
    exact hy
  obtain ⟨hM, hTotal⟩ := regular_fermat_count_subtypes hγ hγ₁ hy
  obtain ⟨hIn, hOut⟩ := point_lens_shear_region_counts hγ hγ₁ y
  refine ⟨hRegions, fun p => (point_lens_shear_regular_fermat_types hγ hγ₁ hy p).2.2, ?_, ?_⟩
  · intro hi
    obtain ⟨hN, hP⟩ := hIn hi
    refine ⟨hN, hM.trans hP, ?_⟩
    rw [hN, hP] at hTotal
    exact Nat.add_left_cancel hTotal.symm
  · intro ho
    obtain ⟨hN, hP⟩ := hOut ho
    refine ⟨hN, hM.trans hP, ?_⟩
    rw [hN, hP] at hTotal
    exact Nat.add_left_cancel hTotal.symm

end MathLibrary.MathematicalRelativity
