import MathLibrary.MathematicalRelativity.SchwarzschildWeakDeflectionExpansion
import MathLibrary.MathematicalRelativity.ThinLensFermatDifferential
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The actual relative axial integral of the point-mass potential and its lensing units. -/

open Filter MeasureTheory Set InnerProductSpace
open scoped Gradient Interval Topology

namespace MathLibrary.MathematicalRelativity

/-- The point-mass potential at positive physical impact radius, with mass parameter equal
to the product of the gravitational constant and the mass.
Math Workspace anchor: h-98609ad4799fc71a -/
noncomputable def pointMassAxialPotential (m ρ z : ℝ) : ℝ :=
  -m / Real.sqrt (ρ^2 + z^2)

private theorem axial_sqrt_rescale {ρ : ℝ} (hρ : 0 < ρ) (z : ℝ) :
    ρ * Real.sqrt (1+(z/ρ)^2) = Real.sqrt (ρ^2+z^2) := by
  apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp [hρ.ne']

private theorem point_mass_axial_continuous (m : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    Continuous (pointMassAxialPotential m ρ) := by
  have h : Continuous (fun z : ℝ => ρ^2 + z^2) := continuous_const.add (continuous_id.pow 2)
  exact continuous_const.div h.sqrt (fun z => (Real.sqrt_pos.mpr (by positivity)).ne')

private theorem point_mass_axial_primitive (m : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (z : ℝ) :
    HasDerivAt (fun t => -m * Real.arsinh (t/ρ)) (pointMassAxialPotential m ρ z) z := by
  have h := ((hasDerivAt_id z).div_const ρ).arsinh.const_mul (-m)
  convert h using 1
  unfold pointMassAxialPotential
  rw [← axial_sqrt_rescale hρ z]
  simp only [id_eq, smul_eq_mul]
  have hs : Real.sqrt (1+(z/ρ)^2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  generalize Real.sqrt (1+(z/ρ)^2) = q at hs ⊢
  field_simp [hρ.ne', hs]

/-- The integral on an actual finite symmetric axial cutoff, using the analytic primitive.
Math Workspace anchor: h-98609ad4799fc71a -/
theorem point_mass_axial_cutoff_integral (m : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (R : ℝ) :
    (∫ z in -R..R, pointMassAxialPotential m ρ z) = -2*m*Real.arsinh (R/ρ) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ => point_mass_axial_primitive m hρ z)
    ((point_mass_axial_continuous m hρ).intervalIntegrable _ _), neg_div, Real.arsinh_neg]
  ring

private theorem arsinh_of_positive_ratio {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) :
    Real.arsinh (R/ρ) = Real.log R - Real.log ρ + Real.log (1 + Real.sqrt (1+(ρ/R)^2)) := by
  have hs := axial_sqrt_rescale hρ R
  have hR' := axial_sqrt_rescale hR ρ
  rw [add_comm (R^2)] at hR'
  have hroot : Real.sqrt (1+(R/ρ)^2) = (R/ρ)*Real.sqrt (1+(ρ/R)^2) := by
    apply (mul_left_cancel₀ hρ.ne')
    rw [hs, ← hR']
    field_simp [hρ.ne']
  rw [Real.arsinh, hroot, ← mul_one_add, Real.log_mul (by positivity) (by positivity),
    Real.log_div hR.ne' hρ.ne']

private theorem point_mass_arsinh_ratio_limit {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) :
    Tendsto (fun R : ℝ => Real.arsinh (R/ρ) - Real.arsinh (R/σ)) atTop
      (𝓝 (Real.log (σ/ρ))) := by
  have hAux (p : ℝ) :
      Tendsto (fun R : ℝ => Real.log (1 + Real.sqrt (1+(p/R)^2))) atTop
        (𝓝 (Real.log 2)) := by
    have hconst : Tendsto (fun _ : ℝ => p) atTop (𝓝 p) := tendsto_const_nhds
    have hsmall : Tendsto (fun R : ℝ => p/R) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using hconst.mul tendsto_inv_atTop_zero
    have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hsum : Tendsto (fun R : ℝ => 1+(p/R)^2) atTop (𝓝 1) := by
      simpa only [zero_pow (by decide : 2 ≠ 0), add_zero] using hone.add (hsmall.pow 2)
    have hsqrt : Tendsto (fun R : ℝ => Real.sqrt (1+(p/R)^2)) atTop (𝓝 1) := by
      simpa only [Real.sqrt_one] using Real.continuous_sqrt.continuousAt.tendsto.comp hsum
    have htotal : Tendsto (fun R : ℝ => 1+Real.sqrt (1+(p/R)^2)) atTop (𝓝 2) := by
      convert hone.add hsqrt using 1
      norm_num
    exact (Real.continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp htotal
  have hconst (r : ℝ) : Tendsto (fun _ : ℝ => r) atTop (𝓝 r) := tendsto_const_nhds
  have h := ((hconst (-Real.log ρ)).add (hAux ρ)).sub ((hconst (-Real.log σ)).add (hAux σ))
  have hvalue : -Real.log ρ + Real.log 2 - (-Real.log σ + Real.log 2) = Real.log (σ/ρ) := by
    rw [Real.log_div hσ.ne' hρ.ne']
    ring
  rw [hvalue] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [arsinh_of_positive_ratio hR hρ, arsinh_of_positive_ratio hR hσ]
  ring

private theorem point_mass_axial_mono {m ρ σ : ℝ} (hm : 0 ≤ m) (hρ : 0 < ρ)
    (horder : ρ ≤ σ) (z : ℝ) :
    pointMassAxialPotential m ρ z ≤ pointMassAxialPotential m σ z := by
  have hσ := hρ.trans_le horder
  have hp : 0 < Real.sqrt (ρ^2+z^2) := Real.sqrt_pos.mpr (by positivity)
  have hr : Real.sqrt (ρ^2+z^2) ≤ Real.sqrt (σ^2+z^2) :=
    Real.sqrt_le_sqrt (by nlinarith only [(sq_le_sq₀ hρ.le hσ.le).mpr horder])
  unfold pointMassAxialPotential
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left hm hp hr

/-- The relative potential is integrable over the whole axis, and its actual integral is the
limit of the same symmetric cutoffs on both rays.
Math Workspace anchor: h-98609ad4799fc71a -/
theorem point_mass_relative_axial_integral {m ρ σ : ℝ} (hm : 0 ≤ m)
    (hρ : 0 < ρ) (hσ : 0 < σ) :
    Integrable (fun z => pointMassAxialPotential m ρ z - pointMassAxialPotential m σ z) ∧
      (∫ z, pointMassAxialPotential m ρ z - pointMassAxialPotential m σ z) =
        2*m*Real.log (ρ/σ) := by
  let f : ℝ → ℝ := fun z => pointMassAxialPotential m ρ z - pointMassAxialPotential m σ z
  have hρc := point_mass_axial_continuous m hρ
  have hσc := point_mass_axial_continuous m hσ
  have hcont : Continuous f := hρc.sub hσc
  have hval : -2*m*Real.log (σ/ρ) = 2*m*Real.log (ρ/σ) := by
    rw [Real.log_div hσ.ne' hρ.ne', Real.log_div hρ.ne' hσ.ne']
    ring
  have hlim : Tendsto (fun R : ℝ => ∫ z in -R..R, f z) atTop (𝓝 (2*m*Real.log (ρ/σ))) := by
    have hC : Tendsto (fun _ : ℝ => -2*m) atTop (𝓝 (-2*m)) := tendsto_const_nhds
    have h := hC.mul (point_mass_arsinh_ratio_limit hρ hσ)
    rw [hval] at h
    apply h.congr'
    filter_upwards with R
    dsimp only [f]
    rw [intervalIntegral.integral_sub (hρc.intervalIntegrable _ _) (hσc.intervalIntegrable _ _),
      point_mass_axial_cutoff_integral m hρ, point_mass_axial_cutoff_integral m hσ]
    ring
  have hNorm : ∃ k : ℝ, Tendsto (fun R : ℝ => ∫ z in -R..R, ‖f z‖) atTop (𝓝 k) := by
    rcases le_total ρ σ with h | h
    · have hsign (z : ℝ) : f z ≤ 0 := sub_nonpos.mpr (point_mass_axial_mono hm hρ h z)
      refine ⟨-(2*m*Real.log (ρ/σ)), ?_⟩
      simp_rw [Real.norm_eq_abs, abs_of_nonpos (hsign _), intervalIntegral.integral_neg]
      exact hlim.neg
    · have hsign (z : ℝ) : 0 ≤ f z := sub_nonneg.mpr (point_mass_axial_mono hm hσ h z)
      refine ⟨2*m*Real.log (ρ/σ), ?_⟩
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hsign _)] using hlim
  obtain ⟨k, hk⟩ := hNorm
  have hloc (R : ℝ) : IntegrableOn f (Ioc (-R) R) :=
    hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint := integrable_of_intervalIntegral_norm_tendsto k hloc
    tendsto_neg_atTop_atBot tendsto_id hk
  exact ⟨hint, tendsto_nhds_unique (intervalIntegral_tendsto_integral hint
    tendsto_neg_atTop_atBot tendsto_id) hlim⟩

/-- The static angular Einstein radius squared.
Math Workspace anchor: h-98609ad4799fc71a -/
noncomputable def pointLensEinsteinSquared (m c Dd Ds : ℝ) : ℝ :=
  4*m*(Ds-Dd)/(c^2*Dd*Ds)

/-- The physical normalized potential of a point mass before computing the axial integral.
Math Workspace anchor: h-98609ad4799fc71a -/
noncomputable def pointLensAngularPotential (m c Dd Ds : ℝ) (reference θ : ThinLensScreen) : ℝ :=
  2*(Ds-Dd)/(c^2*Dd*Ds) *
    thinLensRelativePotential (fun p => pointMassAxialPotential m ‖p‖) reference (Dd • θ)

/-- The physical potential obtained from the actual real-line relative integral.
Math Workspace anchor: h-98609ad4799fc71a -/
theorem point_lens_angular_potential_value {m c Dd Ds : ℝ} (hm : 0 ≤ m) (hd : 0 < Dd)
    {reference θ : ThinLensScreen} (href : reference ≠ 0) (hθ : θ ≠ 0) :
    pointLensAngularPotential m c Dd Ds reference θ =
      pointLensEinsteinSquared m c Dd Ds * Real.log (Dd*‖θ‖/‖reference‖) := by
  unfold pointLensAngularPotential thinLensRelativePotential
  rw [(point_mass_relative_axial_integral hm (norm_pos_iff.mpr (smul_ne_zero hd.ne' hθ))
    (norm_pos_iff.mpr href)).2, norm_smul, Real.norm_eq_abs, abs_of_pos hd]
  unfold pointLensEinsteinSquared
  ring

/-- The physical static time unit, after normalization by the squared Einstein radius.
Math Workspace anchor: h-98609ad4799fc71a -/
theorem point_lens_einstein_time_unit {m c Dd Ds : ℝ} (hc : 0 < c) (hd : 0 < Dd)
    (hds : Dd < Ds) :
    thinLensTimeUnit c Dd Ds * pointLensEinsteinSquared m c Dd Ds = 4*m/c^3 := by
  unfold thinLensTimeUnit pointLensEinsteinSquared
  field_simp [hc.ne', hd.ne', (hd.trans hds).ne', (sub_pos.mpr hds).ne']

/-- Substituting the actual rescaled image and source angles yields the dimensionless
point-lens Fermat functional, up to the additive reference constant.
Math Workspace anchor: h-98609ad4799fc71a -/
theorem point_lens_fermat_normalization {m c Dd Ds : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hd : 0 < Dd) (hds : Dd < Ds) {reference x : ThinLensScreen} (href : reference ≠ 0)
    (hx : x ≠ 0) (y : ThinLensScreen) :
    let e := Real.sqrt (pointLensEinsteinSquared m c Dd Ds)
    thinLensFermatPotential c Dd Ds (fun p => pointMassAxialPotential m ‖p‖)
        reference (e • x) (e • y) / e^2 =
      thinLensAngularFermat (fun p => Real.log ‖p‖) y x +
        Real.log (‖reference‖/(Dd*e)) := by
  let e := Real.sqrt (pointLensEinsteinSquared m c Dd Ds)
  have he2 : 0 < pointLensEinsteinSquared m c Dd Ds := by
    unfold pointLensEinsteinSquared
    have hs := hd.trans hds
    have hgap := sub_pos.mpr hds
    positivity
  have he : 0 < e := Real.sqrt_pos.mpr he2
  have heq : e^2 = pointLensEinsteinSquared m c Dd Ds := Real.sq_sqrt he2.le
  have hlog : Real.log (Dd*‖e • x‖/‖reference‖) =
      Real.log ‖x‖ - Real.log (‖reference‖/(Dd*e)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos he, ← mul_assoc,
      Real.log_div (by positivity : Dd*e*‖x‖ ≠ 0) (norm_ne_zero_iff.mpr href),
      Real.log_mul (mul_ne_zero hd.ne' he.ne') (norm_ne_zero_iff.mpr hx),
      Real.log_div (norm_ne_zero_iff.mpr href) (mul_ne_zero hd.ne' he.ne')]
    ring
  change (‖e • x-e • y‖^2/2 - pointLensAngularPotential m c Dd Ds reference (e • x))/e^2 =
    thinLensAngularFermat (fun p => Real.log ‖p‖) y x + Real.log (‖reference‖/(Dd*e))
  rw [point_lens_angular_potential_value hm.le hd href (smul_ne_zero he.ne' hx),
    hlog, ← heq, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos he]
  unfold thinLensAngularFermat
  field_simp [he.ne']
  ring

/-- The genuine gradient of the logarithmic radial potential away from the lens centre.
Math Workspace anchor: h-0b56424deefa5bea -/
theorem point_lens_log_norm_gradient {θ : ThinLensScreen} (hθ : θ ≠ 0) :
    HasGradientAt (fun x : ThinLensScreen => Real.log ‖x‖) ((‖θ‖^2)⁻¹ • θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := ((hasStrictFDerivAt_norm_sq θ).hasFDerivAt.log
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hθ))).const_mul (1/2)
  have heq : (fun x : ThinLensScreen => (1/2 : ℝ)*Real.log (‖x‖^2)) =
      fun x => Real.log ‖x‖ := by
    funext x
    rw [Real.log_pow]
    norm_num
    ring
  rw [heq] at h
  convert h using 1
  ext1 v
  simp [toDual_apply_apply]
  ring

/-- The reduced deflection is the actual gradient of the physical projected potential.
Math Workspace anchor: h-0b56424deefa5bea -/
theorem point_lens_reduced_deflection {m c Dd Ds : ℝ} (hm : 0 ≤ m) (hd : 0 < Dd)
    {reference θ : ThinLensScreen} (href : reference ≠ 0) (hθ : θ ≠ 0) :
    HasGradientAt (pointLensAngularPotential m c Dd Ds reference)
      ((pointLensEinsteinSquared m c Dd Ds / ‖θ‖^2) • θ) θ := by
  let A := pointLensEinsteinSquared m c Dd Ds
  have hg := (point_lens_log_norm_gradient hθ).hasFDerivAt
  have hF := ((hg.add_const (Real.log Dd)).sub_const (Real.log ‖reference‖)).const_mul A
  rw [div_eq_mul_inv, ← smul_smul, hasGradientAt_iff_hasFDerivAt, map_smul]
  apply hF.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hθ] with x hx
  rw [point_lens_angular_potential_value hm hd href hx,
    Real.log_div (mul_ne_zero hd.ne' (norm_ne_zero_iff.mpr hx)) (norm_ne_zero_iff.mpr href),
    Real.log_mul hd.ne' (norm_ne_zero_iff.mpr hx)]
  dsimp only [A]
  ring

/-- Removing the distance ratio recovers the physical first-order deflection at the actual
impact radius D_d times the observed angular norm.
Math Workspace anchor: h-0b56424deefa5bea -/
theorem point_lens_physical_deflection {m c Dd Ds : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hd : 0 < Dd) (hds : Dd < Ds) {reference θ : ThinLensScreen} (href : reference ≠ 0)
    (hθ : θ ≠ 0) :
    let reduced := ‖∇ (pointLensAngularPotential m c Dd Ds reference) θ‖
    reduced = pointLensEinsteinSquared m c Dd Ds/‖θ‖ ∧
      reduced / ((Ds-Dd)/Ds) = 4*m/(c^2*(Dd*‖θ‖)) := by
  have ht := norm_pos_iff.mpr hθ
  have hs := hd.trans hds
  have hgap := sub_pos.mpr hds
  have hA : 0 < pointLensEinsteinSquared m c Dd Ds := by
    unfold pointLensEinsteinSquared
    positivity
  have hnorm : ‖∇ (pointLensAngularPotential m c Dd Ds reference) θ‖ =
      pointLensEinsteinSquared m c Dd Ds/‖θ‖ := by
    rw [(point_lens_reduced_deflection hm.le hd href hθ).gradient, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (div_nonneg hA.le (sq_nonneg _))]
    field_simp [ht.ne']
  refine ⟨hnorm, ?_⟩
  rw [hnorm]
  unfold pointLensEinsteinSquared
  field_simp [hc.ne', hd.ne', hs.ne', hgap.ne', ht.ne']

/-- In geometric units the physical deflection equals the first term of the independently
proved Schwarzschild impact expansion at the identified weak-field impact parameter.
Math Workspace anchor: h-0b56424deefa5bea -/
theorem point_lens_matches_schwarzschild_first_order {m c Dd Ds r : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hd : 0 < Dd) (hds : Dd < Ds)
    {reference θ : ThinLensScreen} (href : reference ≠ 0) (hθ : θ ≠ 0)
    (hr : 3*(m/c^2) < r) (hweak : 2*(m/c^2)/r ≤ 1/3)
    (himpact : Dd*‖θ‖ = schwarzschildScatteringImpact (m/c^2) r) :
    let M := m/c^2
    let q := M/schwarzschildScatteringImpact M r
    let deflection := ‖∇ (pointLensAngularPotential m c Dd Ds reference) θ‖ / ((Ds-Dd)/Ds)
    deflection = 4*q ∧
      |schwarzschildDeflectionAngle (2*M/r) - (deflection + (15*Real.pi/4)*q^2)| ≤
        (64*(20*Real.pi + 2 + |15*Real.pi/16 - 1|))*q^3 := by
  dsimp only
  have hlead :
      ‖∇ (pointLensAngularPotential m c Dd Ds reference) θ‖ / ((Ds-Dd)/Ds) =
        4*(m/c^2 / schwarzschildScatteringImpact (m/c^2) r) := by
    rw [(point_lens_physical_deflection hm hc hd hds href hθ).2, himpact]
    ring
  refine ⟨hlead, ?_⟩
  rw [hlead]
  exact (schwarzschild_weak_deflection_two_expansions (by positivity) hr hweak).2

end MathLibrary.MathematicalRelativity
