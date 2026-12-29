import MathLibrary.MathematicalRelativity.PointMassLensImages

/-! The envelope derivative of the fixed-source delay and the exactly aligned lens. -/

open Asymptotics Filter InnerProductSpace MeasureTheory Set
open scoped Gradient Interval RealInnerProductSpace Topology

namespace MathLibrary.MathematicalRelativity

private theorem point_lens_separation_derivative (u : ℝ) :
    HasDerivAt pointLensSeparation (u/pointLensSeparation u) u := by
  have h := (((hasDerivAt_id u).pow 2).add_const 4).sqrt
    (show (id u)^2+4 ≠ 0 by positivity)
  convert h using 1
  simp [pointLensSeparation]
  ring

private theorem point_lens_collinear_root_derivative {x : ℝ → ℝ} {u dx : ℝ}
    (hD : HasDerivAt x dx u) (hN : x u ≠ 0) (hR : x u-u = (x u)⁻¹) :
    HasDerivAt (fun v => pointLensCollinearFermat v (x v)) (u-x u) u := by
  have h := (((hD.sub (hasDerivAt_id u)).pow 2).div_const 2).sub (hD.log hN)
  convert h using 1
  · funext v
    simp [pointLensCollinearFermat, Real.log_abs]
  · simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.sub_apply, id_eq]
    have hneg : u-x u = -(x u-u) := by ring
    rw [hneg, hR]
    ring

/-- The derivatives of the actual stationary time values. The terms containing the image
derivatives vanish by the signed stationary equation.
Math Workspace anchor: h-6d83267f3164c052 -/
theorem point_lens_stationary_time_envelope (u : ℝ) :
    HasDerivAt (fun v => pointLensCollinearFermat v (pointLensOuter v))
      (u-pointLensOuter u) u ∧
    HasDerivAt (fun v => pointLensCollinearFermat v (pointLensInner v))
      (u-pointLensInner u) u := by
  obtain ⟨ho, hi, _, _⟩ := point_lens_root_algebra u
  obtain ⟨h₁, h₂⟩ := point_lens_root_correction u
  have hout : HasDerivAt pointLensOuter ((1+u/pointLensSeparation u)/2) u :=
    ((hasDerivAt_id u).add (point_lens_separation_derivative u)).div_const 2
  have hin : HasDerivAt pointLensInner ((1-u/pointLensSeparation u)/2) u :=
    ((hasDerivAt_id u).sub (point_lens_separation_derivative u)).div_const 2
  exact ⟨point_lens_collinear_root_derivative hout ho.ne' h₁,
    point_lens_collinear_root_derivative hin hi.ne h₂⟩

/-- Late minus early time has derivative exactly equal to the image separation.
Math Workspace anchor: h-6d83267f3164c052 -/
theorem point_lens_delay_derivative (u : ℝ) :
    HasDerivAt pointLensNormalizedDelay (pointLensSeparation u) u := by
  obtain ⟨ho, hi⟩ := point_lens_stationary_time_envelope u
  convert hi.sub ho using 1
  unfold pointLensOuter pointLensInner
  ring

/-- The delay is continuous at alignment, where its limiting value is zero.
Math Workspace anchor: h-6d83267f3164c052 -/
theorem point_lens_delay_tends_to_zero :
    Tendsto pointLensNormalizedDelay (𝓝[>] 0) (𝓝 0) := by
  have hzero : pointLensNormalizedDelay 0 = 0 := by
    rw [point_lens_normalized_delay]
    simp [pointLensSeparation]
  have h : Tendsto pointLensNormalizedDelay (𝓝[>] (0 : ℝ)) (𝓝 (pointLensNormalizedDelay 0)) :=
    (point_lens_delay_derivative 0).continuousAt.continuousWithinAt
  rwa [hzero] at h

/-- The normalized delay is the integral of the actual derivative from alignment.
Math Workspace anchor: h-6d83267f3164c052 -/
theorem point_lens_delay_integral (u : ℝ) :
    pointLensNormalizedDelay u = ∫ v in 0..u, pointLensSeparation v := by
  have hzero : pointLensNormalizedDelay 0 = 0 := by
    rw [point_lens_normalized_delay]
    simp [pointLensSeparation]
  have hcont : Continuous pointLensSeparation := by unfold pointLensSeparation; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => point_lens_delay_derivative v) (hcont.intervalIntegrable _ _), hzero, sub_zero]

private theorem point_lens_separation_remainder {v : ℝ} (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    let A := 2+v^2/4-v^4/64
    0 ≤ pointLensSeparation v-A ∧ pointLensSeparation v-A ≤ v^6/128 := by
  let A := 2+v^2/4-v^4/64
  let s := pointLensSeparation v
  have hs2 : s^2 = v^2+4 := Real.sq_sqrt (by positivity)
  have hs : 2 ≤ s := (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp (by
    change (2 : ℝ)^2 ≤ s^2
    rw [hs2]
    nlinarith only [sq_nonneg v])
  have hv2 : v^2 ≤ 1 := (sq_le_sq₀ hv zero_le_one).mpr hv1 |>.trans_eq (by norm_num)
  have h4 : v^4 ≤ v^2 := by nlinarith only [mul_nonneg (sq_nonneg v) (sub_nonneg.mpr hv2)]
  have h8 : v^8 ≤ v^6 := by
    nlinarith only [mul_nonneg (pow_nonneg hv 6) (sub_nonneg.mpr hv2)]
  have hA : 0 ≤ A := by dsimp only [A]; nlinarith only [h4, sq_nonneg v]
  have heq : (s-A)*(s+A) = v^6/128-v^8/4096 := by dsimp only [A]; nlinarith only [hs2]
  have hden : 0 < s+A := by linarith
  have hfirst : 0 ≤ s-A := (mul_nonneg_iff_of_pos_right hden).1 (by
    rw [heq]
    nlinarith only [h8, pow_nonneg hv 6])
  have hprod := mul_le_mul_of_nonneg_left (show 1 ≤ s+A by linarith) hfirst
  refine ⟨hfirst, ?_⟩
  change s-A ≤ v^6/128
  nlinarith only [hprod, heq, pow_nonneg hv 8]

/-- Integrating the square-root expansion gives the stated first three nonzero coefficients
and a uniform seventh-order error estimate, all at the actual model delay.
Math Workspace anchor: h-6d83267f3164c052 -/
theorem point_lens_delay_series_bound {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    let remainder := pointLensNormalizedDelay u-(2*u+u^3/12-u^5/320)
    0 ≤ remainder ∧ remainder ≤ u^7/128 := by
  let A : ℝ → ℝ := fun v => 2+v^2/4-v^4/64
  let P : ℝ → ℝ := fun v => 2*v+v^3/12-v^5/320
  have hA : Continuous A := by dsimp [A]; fun_prop
  have hS : Continuous pointLensSeparation := by unfold pointLensSeparation; fun_prop
  have hP (v : ℝ) : HasDerivAt P (A v) v := by
    have h := (((hasDerivAt_id v).const_mul 2).add (((hasDerivAt_id v).pow 3).div_const 12)).sub
      (((hasDerivAt_id v).pow 5).div_const 320)
    convert h using 1
    dsimp [A]
    norm_num
    ring
  have hIntA : (∫ v in 0..u, A v) = P u := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hP v)
      (hA.intervalIntegrable _ _)]
    simp [P]
  change 0 ≤ pointLensNormalizedDelay u-P u ∧ pointLensNormalizedDelay u-P u ≤ u^7/128
  rw [point_lens_delay_integral, ← hIntA,
    ← intervalIntegral.integral_sub (hS.intervalIntegrable _ _) (hA.intervalIntegrable _ _)]
  have hErr : IntervalIntegrable (fun v => pointLensSeparation v-A v) volume 0 u :=
    (hS.sub hA).intervalIntegrable _ _
  refine ⟨intervalIntegral.integral_nonneg hu0 (fun v hv =>
    (point_lens_separation_remainder hv.1 (hv.2.trans hu1)).1), ?_⟩
  calc
    _ ≤ ∫ v in 0..u, u^6/128 := intervalIntegral.integral_mono_on hu0 hErr intervalIntegrable_const
      (fun v hv => (point_lens_separation_remainder hv.1 (hv.2.trans hu1)).2.trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ hv.1 hv.2 6) (by norm_num)))
    _ = _ := by rw [intervalIntegral.integral_const]; simp only [sub_zero, smul_eq_mul]; ring

/-- The seventh-order asymptotic remainder for a source approaching alignment from above.
Math Workspace anchor: h-6d83267f3164c052 -/
theorem point_lens_delay_series :
    (fun u : ℝ => pointLensNormalizedDelay u-(2*u+u^3/12-u^5/320)) =O[𝓝[>] 0] (fun u => u^7) := by
  apply isBigO_iff.mpr
  refine ⟨1/128, ?_⟩
  have hlo : ∀ᶠ (u : ℝ) in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
  have hhi : ∀ᶠ (u : ℝ) in 𝓝[>] 0, u < 1 :=
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hlo, hhi] with u hu0 hu1
  obtain ⟨h₁, h₂⟩ := point_lens_delay_series_bound hu0.le hu1.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h₁, abs_of_nonneg (pow_nonneg hu0.le _)]
  exact h₂.trans_eq (by ring)

/-- With exact alignment the true stationary set on the punctured screen is the Einstein
circle, with no isolated image at the origin.
Math Workspace anchor: h-a39ef64643e6f5c3 -/
theorem point_lens_aligned_stationary {x : ThinLensScreen} (hx : x ≠ 0) :
    fderiv ℝ (pointLensFermat 0) x = 0 ↔ ‖x‖ = 1 := by
  rw [point_lens_stationary_equation hx]
  constructor
  · intro h
    have hscalar := (smul_eq_zero.mp h.symm).resolve_right hx
    have hn := norm_ne_zero_iff.mpr hx
    field_simp [hn] at hscalar
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
    simpa only [one_pow] using (show ‖x‖^2 = 1 from by linarith only [hscalar])
  · intro h
    simp [h]

/-- At each point of the Einstein circle the Hessian maps onto the radial line and kills
the tangent line. Its rank is exactly one and its determinant is zero.
Math Workspace anchor: h-a39ef64643e6f5c3 -/
theorem point_lens_aligned_hessian_rank {x : ThinLensScreen} (hr : ‖x‖ = 1) :
    let H := fderiv ℝ (∇ (pointLensFermat 0)) x
    H x = (2 : ℝ) • x ∧ (∀ v ∈ (ℝ ∙ x)ᗮ, H v = 0) ∧
      Module.finrank ℝ (LinearMap.range H.toLinearMap) = 1 ∧
      LinearMap.det H.toLinearMap = 0 := by
  have hx : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hr]; norm_num)
  let H := fderiv ℝ (∇ (pointLensFermat 0)) x
  let L := (innerSL ℝ x).smulRight ((2 : ℝ) • x)
  have h := point_lens_hessian_radial_tangential hx 0
  dsimp only at h
  have h₁ : H x = (2 : ℝ) • x := by rw [hr] at h; norm_num at h; exact h.1
  have h₂ : ∀ v ∈ (ℝ ∙ x)ᗮ, H v = 0 := by
    intro v hv
    have hv' := h.2 v hv
    rw [hr] at hv'
    simpa using hv'
  have hEq : H.toLinearMap = L.toLinearMap := by
    refine LinearMap.ext_on_codisjoint
      (Submodule.isCompl_orthogonal_of_hasOrthogonalProjection (K := ℝ ∙ x)).codisjoint
      (LinearMap.eqOn_span' ?_) ?_
    · intro v hv
      have hvx : v = x := by simpa using hv
      subst v
      change H x = L x
      rw [h₁]
      simp [L, hr]
    · intro v hv
      change H v = L v
      rw [h₂ v hv]
      simp [L, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv]
  have hInner : innerSL ℝ x ≠ 0 := by
    intro hZero
    have hz := congrArg (fun T : ThinLensScreen →L[ℝ] ℝ => T x) hZero
    simp [hr] at hz
  have hv : (2 : ℝ) • x ≠ 0 := smul_ne_zero (by norm_num) hx
  refine ⟨h₁, h₂, ?_, ?_⟩
  · change Module.finrank ℝ (LinearMap.range H.toLinearMap) = 1
    rw [hEq, ContinuousLinearMap.range_smulRight_apply hInner]
    exact finrank_span_singleton hv
  · rw [point_lens_hessian_det hx, hr]
    norm_num

/-- In exact alignment the actual lens Jacobian is singular, as a nonzero tangent direction
is in its kernel. The nondegenerate local area multiplier cannot apply.
Math Workspace anchor: h-a39ef64643e6f5c3 -/
theorem point_lens_aligned_jacobian_singular {x : ThinLensScreen} (hr : ‖x‖ = 1) :
    let J := fderiv ℝ (thinLensImageToSource (fun p => Real.log ‖p‖)) x
    ¬ Function.Injective J ∧ LinearMap.det J.toLinearMap = 0 := by
  have hx : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hr]; norm_num)
  have hEq : thinLensImageToSource (fun p => Real.log ‖p‖) =ᶠ[𝓝 x] (∇ (pointLensFermat 0)) := by
    filter_upwards [eventually_ne_nhds hx] with p hp
    change thinLensImageToSource (fun z => Real.log ‖z‖) p =
      ∇ (thinLensAngularFermat (fun z : ThinLensScreen => Real.log ‖z‖) 0) p
    rw [(thin_lens_angular_fermat_gradient (point_lens_log_norm_gradient hp).differentiableAt 0).gradient,
      sub_zero, thinLensImageToSource]
  dsimp only
  rw [hEq.fderiv_eq]
  have hH := point_lens_aligned_hessian_rank hr
  obtain ⟨v, hv, hperp⟩ := point_lens_transverse_exists hx
  refine ⟨fun hInjective => hv (hInjective ?_), hH.2.2.2⟩
  rw [ContinuousLinearMap.map_zero]
  exact hH.2.1 v hperp

end MathLibrary.MathematicalRelativity
