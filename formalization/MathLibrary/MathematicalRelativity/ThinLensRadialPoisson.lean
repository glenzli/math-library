import MathLibrary.MathematicalRelativity.ThinLensProjectedPoisson

/-! Axisymmetric projected Poisson equation and the true radial and tangential Jacobians. -/

open Filter InnerProductSpace MeasureTheory Set
open scoped Gradient Interval RealInnerProductSpace Topology

namespace MathLibrary.MathematicalRelativity

/-- The actual angular potential obtained from a radial profile.
Math Workspace anchor: h-aa92b3d592663e26 -/
noncomputable def thinLensRadialPotential (f : ℝ → ℝ) (x : ThinLensScreen) : ℝ := f ‖x‖

/-- The normalized enclosed surface mass in the angular critical-circle equation.
Math Workspace anchor: h-aa92b3d592663e26 -/
noncomputable def thinLensEnclosedMass (κ : ℝ → ℝ) (r : ℝ) : ℝ :=
  2*(∫ q in 0..r, κ q*q)

private theorem thin_lens_radius_derivative {x : ThinLensScreen} (hx : x ≠ 0) :
    HasFDerivAt (fun p : ThinLensScreen => ‖p‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  simp_rw [Real.sqrt_sq (norm_nonneg _)] at h
  convert h using 1
  ext1 v
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hn := norm_ne_zero_iff.mpr hx
  field_simp [hn]
  rw [two_nsmul]
  ring

/-- The gradient of the actual radial potential at a nonzero angular position.
Math Workspace anchor: h-aa92b3d592663e26 -/
theorem thin_lens_radial_potential_gradient {f : ℝ → ℝ} {x : ThinLensScreen} (hx : x ≠ 0)
    (hf : DifferentiableAt ℝ f ‖x‖) :
    HasGradientAt (thinLensRadialPotential f) ((deriv f ‖x‖/‖x‖) • x) x := by
  have h := hf.hasDerivAt.comp_hasFDerivAt x (thin_lens_radius_derivative hx)
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h using 1
  ext1 v
  simp [toDual_apply_apply, div_eq_mul_inv, mul_assoc]

private theorem thin_lens_radial_has_hessian {f : ℝ → ℝ} {x : ThinLensScreen} (hx : x ≠ 0)
    (hf : ∀ᶠ t in 𝓝 ‖x‖, DifferentiableAt ℝ f t)
    (hd : DifferentiableAt ℝ (deriv f) ‖x‖) :
    let r := ‖x‖
    HasFDerivAt (∇ (thinLensRadialPotential f))
      ((deriv f r/r) • ContinuousLinearMap.id ℝ ThinLensScreen +
        ((deriv (deriv f) r*r - deriv f r)/r^3) • (innerSL ℝ x).smulRight x) x := by
  let r := ‖x‖
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr hx
  have hNorm := thin_lens_radius_derivative hx
  have hScalar : HasDerivAt (fun t : ℝ => deriv f t/t)
      ((deriv (deriv f) r*r - deriv f r)/r^2) r := by
    simpa only [id_eq, mul_one] using hd.hasDerivAt.div (hasDerivAt_id r) hr
  have h := ((hScalar.comp_hasFDerivAt x hNorm).smul (hasFDerivAt_id x)).congr_of_eventuallyEq
    (show (∇ (thinLensRadialPotential f)) =ᶠ[𝓝 x] (fun y => (deriv f ‖y‖/‖y‖) • y) from by
      filter_upwards [eventually_ne_nhds hx, hNorm.continuousAt.eventually hf] with y hy hyf
      exact (thin_lens_radial_potential_gradient hy hyf).gradient)
  dsimp only
  convert h using 1
  ext1 v
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, smul_eq_mul, smul_smul]
  congr 2
  field_simp [show ‖x‖ ≠ 0 from hr]
  ring

/-- The genuine radial Hessian acts by the scalar second derivative on the radial line,
by the first derivative divided by the radius on its orthogonal line, and has the sum
of those values as its Euclidean Laplacian.
Math Workspace anchor: h-aa92b3d592663e26 -/
theorem thin_lens_radial_hessian_values {f : ℝ → ℝ} {x : ThinLensScreen} (hx : x ≠ 0)
    (hf : ∀ᶠ t in 𝓝 ‖x‖, DifferentiableAt ℝ f t)
    (hd : DifferentiableAt ℝ (deriv f) ‖x‖) :
    let r := ‖x‖
    let T := fderiv ℝ (∇ (thinLensRadialPotential f)) x
    T x = deriv (deriv f) r • x ∧
      (∀ v ∈ (ℝ ∙ x)ᗮ, T v = (deriv f r/r) • v) ∧
      thinLensTransverseLaplacian (thinLensRadialPotential f) x =
        deriv (deriv f) r + deriv f r/r := by
  have hr := norm_ne_zero_iff.mpr hx
  have h := (thin_lens_radial_has_hessian hx hf hd).fderiv
  dsimp only at h ⊢
  unfold thinLensTransverseLaplacian
  rw [h]
  refine ⟨?_, ?_, ?_⟩
  · simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, smul_smul, ← add_smul]
    congr 1
    field_simp [hr]
    ring
  · intro v hv
    have hz := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv
    simp [hz]
  · change LinearMap.trace ℝ ThinLensScreen
      ((deriv f ‖x‖/‖x‖) • LinearMap.id +
        ((deriv (deriv f) ‖x‖*‖x‖-deriv f ‖x‖)/‖x‖^3) •
          ((innerSL ℝ x).toLinearMap.smulRight x)) = _
    simp only [map_add, map_smul, LinearMap.trace_id, LinearMap.trace_smulRight,
      finrank_euclideanSpace_fin, Nat.cast_ofNat, smul_eq_mul,
      ContinuousLinearMap.coe_coe, innerSL_apply_apply, real_inner_self_eq_norm_sq]
    field_simp [hr]
    ring

private theorem thin_lens_radial_flux_derivative {f κ : ℝ → ℝ}
    (hFirst : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ f r)
    (hSecond : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ (deriv f) r)
    (hPoisson : ∀ x : ThinLensScreen, x ≠ 0 →
      thinLensTransverseLaplacian (thinLensRadialPotential f) x = 2*κ ‖x‖)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => t*deriv f t) (2*(κ r*r)) r := by
  let e : ThinLensScreen := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have he0 : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
  have hx := smul_ne_zero hr.ne' he0
  have hn : ‖r • e‖ = r := by rw [norm_smul, he, Real.norm_eq_abs, abs_of_pos hr, mul_one]
  have hNear : ∀ᶠ t in 𝓝 ‖r • e‖, DifferentiableAt ℝ f t := by
    rw [hn]
    exact (show ∀ᶠ t : ℝ in 𝓝 r, 0 < t from Ioi_mem_nhds hr).mono fun t ht => hFirst t ht
  have hD : DifferentiableAt ℝ (deriv f) ‖r • e‖ := by rw [hn]; exact hSecond r hr
  have h := (thin_lens_radial_hessian_values hx hNear hD).2.2
  rw [hPoisson _ hx, hn] at h
  have hDerivatives : deriv f r+r*deriv (deriv f) r = 2*(κ r*r) := by
    calc
      _ = (deriv (deriv f) r+deriv f r/r)*r := by field_simp [hr.ne']; ring
      _ = _ := by rw [← h]; ring
  have hProduct := (hasDerivAt_id r).mul (hSecond r hr).hasDerivAt
  convert hProduct using 1
  simpa only [id_eq, one_mul] using hDerivatives.symm

/-- Integrating the true radial Poisson equation gives the enclosed mass plus the central
boundary constant. This constant is zero in the smooth no-point-mass reading of the chapter.
Math Workspace anchor: h-aa92b3d592663e26 -/
theorem thin_lens_radial_flux {f κ : ℝ → ℝ}
    (hFirst : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ f r)
    (hSecond : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ (deriv f) r)
    (hPoisson : ∀ x : ThinLensScreen, x ≠ 0 →
      thinLensTransverseLaplacian (thinLensRadialPotential f) x = 2*κ ‖x‖)
    {r center : ℝ} (hr : 0 < r) (hκ : IntervalIntegrable (fun q => κ q*q) volume 0 r)
    (hCenter : Tendsto (fun t => t*deriv f t) (𝓝[>] 0) (𝓝 center)) :
    r*deriv f r = thinLensEnclosedMass κ r + center := by
  have hEnd := (thin_lens_radial_flux_derivative hFirst hSecond hPoisson hr).continuousAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hr
    (fun _ ht => thin_lens_radial_flux_derivative hFirst hSecond hPoisson ht.1)
    (hκ.const_mul 2) hCenter hEnd.continuousWithinAt
  rw [intervalIntegral.integral_const_mul] at h
  unfold thinLensEnclosedMass
  linarith only [h]

/-- Equation 23.2 for the actual image-to-source Jacobian. The boundary at zero fixes the
derivative by the normalized enclosed mass, with the radial and tangent slots distinguished.
Math Workspace anchor: h-aa92b3d592663e26 -/
theorem thin_lens_radial_jacobian {f κ : ℝ → ℝ}
    (hFirst : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ f r)
    (hSecond : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ (deriv f) r)
    (hPoisson : ∀ x : ThinLensScreen, x ≠ 0 →
      thinLensTransverseLaplacian (thinLensRadialPotential f) x = 2*κ ‖x‖)
    {x : ThinLensScreen} (hx : x ≠ 0)
    (hκ : IntervalIntegrable (fun q => κ q*q) volume 0 ‖x‖)
    (hCenter : Tendsto (fun t => t*deriv f t) (𝓝[>] 0) (𝓝 0)) :
    let r := ‖x‖
    let m := thinLensEnclosedMass κ r
    let J := fderiv ℝ (thinLensImageToSource (thinLensRadialPotential f)) x
    deriv f r = m/r ∧ J x = (1-2*κ r+m/r^2) • x ∧
      ∀ v ∈ (ℝ ∙ x)ᗮ, J v = (1-m/r^2) • v := by
  let r := ‖x‖
  let m := thinLensEnclosedMass κ r
  have hr := norm_pos_iff.mpr hx
  have hNear : ∀ᶠ t in 𝓝 r, DifferentiableAt ℝ f t :=
    (show ∀ᶠ t : ℝ in 𝓝 r, 0 < t from Ioi_mem_nhds hr).mono (fun t ht => hFirst t ht)
  have hD := hSecond r hr
  have hFlux := thin_lens_radial_flux hFirst hSecond hPoisson hr hκ hCenter
  have hFirstValue : deriv f r = m/r := by
    apply (eq_div_iff hr.ne').2
    rw [mul_comm]
    simpa only [add_zero] using hFlux
  have hSlope : deriv f r/r = m/r^2 := by rw [hFirstValue, div_div, ← pow_two]
  have hValues := thin_lens_radial_hessian_values hx hNear hD
  have hLaplacian := hValues.2.2
  change thinLensTransverseLaplacian (thinLensRadialPotential f) x =
    deriv (deriv f) r+deriv f r/r at hLaplacian
  rw [hPoisson x hx, hSlope] at hLaplacian
  have hNearX : ∀ᶠ p in 𝓝 x, DifferentiableAt ℝ (thinLensRadialPotential f) p := by
    filter_upwards [eventually_ne_nhds hx] with p hp
    exact (thin_lens_radial_potential_gradient hp (hFirst ‖p‖ (norm_pos_iff.mpr hp))).differentiableAt
  have hH := thin_lens_radial_has_hessian hx hNear hD
  have hJ := (thin_lens_jacobian_fermat_hessian hNearX hH 0).1
  dsimp only at hValues ⊢
  rw [hJ, ← hH.fderiv]
  refine ⟨hFirstValue, ?_, ?_⟩
  · rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, hValues.1]
    have hSecondValue : deriv (deriv f) ‖x‖ = 2*κ r-m/r^2 := by
      change deriv (deriv f) r = _
      linarith only [hLaplacian]
    rw [hSecondValue]
    module
  · intro v hv
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, hValues.2.1 v hv]
    change v-(deriv f r/r) • v = (1-m/r^2) • v
    rw [hSlope]
    module

/-- A nonzero tangential direction is in the real Jacobian kernel precisely when the
enclosed average convergence equals one.
Math Workspace anchor: h-aa92b3d592663e26 -/
theorem thin_lens_tangential_critical_iff {m r : ℝ} {v : ThinLensScreen} (hv : v ≠ 0)
    {J : ThinLensScreen →L[ℝ] ThinLensScreen} (hJ : J v = (1-m/r^2) • v) :
    J v = 0 ↔ m/r^2 = 1 := by
  rw [hJ]
  constructor
  · intro h
    exact (sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hv)).symm
  · intro h
    rw [h, sub_self, zero_smul]

end MathLibrary.MathematicalRelativity
