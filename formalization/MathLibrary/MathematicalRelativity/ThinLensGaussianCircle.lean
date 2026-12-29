import MathLibrary.MathematicalRelativity.ThinLensRadialPoisson
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The Gaussian lens: actual angular potential and tangential critical circles. -/

open Filter InnerProductSpace MeasureTheory Set
open scoped Gradient Interval RealInnerProductSpace Topology

namespace MathLibrary.MathematicalRelativity

/-- The physical radial Gaussian convergence.
Math Workspace anchor: h-30ee00014df820d5 -/
noncomputable def thinLensGaussianConvergence (K σ r : ℝ) : ℝ :=
  K*Real.exp (-r^2/(2*σ^2))

private theorem thin_lens_gaussian_continuous (K σ : ℝ) :
    Continuous (thinLensGaussianConvergence K σ) := by
  unfold thinLensGaussianConvergence
  fun_prop

private theorem thin_lens_gaussian_mass_derivative (K σ r : ℝ) :
    HasDerivAt (thinLensEnclosedMass (thinLensGaussianConvergence K σ))
      (2*(thinLensGaussianConvergence K σ r*r)) r := by
  have h : Continuous (fun t => thinLensGaussianConvergence K σ t*t) :=
    (thin_lens_gaussian_continuous K σ).mul continuous_id
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 r)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).const_mul 2

/-- The closed form of the actual enclosed Gaussian mass, evaluated by the radial integral.
Math Workspace anchor: h-30ee00014df820d5 -/
theorem thin_lens_gaussian_enclosed_mass (K : ℝ) {σ : ℝ} (hσ : 0 < σ) (r : ℝ) :
    thinLensEnclosedMass (thinLensGaussianConvergence K σ) r =
      2*K*σ^2*(1-Real.exp (-r^2/(2*σ^2))) := by
  have hD (t : ℝ) :
      HasDerivAt (fun q => -(K*σ^2)*Real.exp (-q^2/(2*σ^2)))
        (thinLensGaussianConvergence K σ t*t) t := by
    have h := ((((hasDerivAt_id t).pow 2).neg.div_const (2*σ^2)).exp).const_mul (-(K*σ^2))
    convert h using 1
    simp only [thinLensGaussianConvergence, Pi.neg_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hσ.ne']
  have hC := (thin_lens_gaussian_continuous K σ).mul continuous_id
  unfold thinLensEnclosedMass
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t) (hC.intervalIntegrable _ _)]
  simp only [zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one]
  ring

/-- Average convergence, represented by the actual change of variables from the enclosed
mass integral to the unit interval.
Math Workspace anchor: h-30ee00014df820d5 -/
noncomputable def thinLensGaussianAverage (K σ r : ℝ) : ℝ :=
  2*(∫ t in 0..1, thinLensGaussianConvergence K σ (r*t)*t)

/-- The unit-interval Gaussian average is exactly the normalized enclosed mass.
Math Workspace anchor: h-30ee00014df820d5 -/
theorem thin_lens_gaussian_average_mass (K σ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    thinLensGaussianAverage K σ r = thinLensEnclosedMass (thinLensGaussianConvergence K σ) r/r^2 := by
  let f := fun q : ℝ => thinLensGaussianConvergence K σ q*q
  have hEq : (fun t : ℝ => thinLensGaussianConvergence K σ (r*t)*t) =
      fun t => r⁻¹*f (r*t) := by
    funext t
    dsimp [f]
    field_simp [hr]
  unfold thinLensGaussianAverage thinLensEnclosedMass
  rw [hEq, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left f hr]
  simp only [mul_zero, mul_one, smul_eq_mul]
  field_simp [hr]
  ring

private theorem thin_lens_gaussian_profile_decreasing {K σ : ℝ} (hK : 0 < K) (hσ : 0 < σ) :
    StrictAntiOn (thinLensGaussianConvergence K σ) (Ici (0 : ℝ)) := by
  intro a ha b hb hab
  have hsq := (sq_lt_sq₀ (mem_Ici.mp ha) (mem_Ici.mp hb)).mpr hab
  have hexp := Real.exp_lt_exp.2 (div_lt_div_of_pos_right (neg_lt_neg hsq) (by positivity : 0 < 2*σ^2))
  exact mul_lt_mul_of_pos_left hexp hK

private theorem thin_lens_gaussian_average_zero (K σ : ℝ) : thinLensGaussianAverage K σ 0 = K := by
  unfold thinLensGaussianAverage thinLensGaussianConvergence
  simp only [zero_mul, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one]
  rw [intervalIntegral.integral_const_mul, integral_id]
  norm_num
  ring

/-- Strict monotonicity comes from the actual positive-weight radial average, including
the comparison with the limiting value at the center.
Math Workspace anchor: h-30ee00014df820d5 -/
theorem thin_lens_gaussian_average_decreasing {K σ : ℝ} (hK : 0 < K) (hσ : 0 < σ) :
    StrictAntiOn (thinLensGaussianAverage K σ) (Ici (0 : ℝ)) := by
  intro a ha b hb hab
  have hprofile := thin_lens_gaussian_profile_decreasing hK hσ
  have hC (r : ℝ) : Continuous (fun t : ℝ => thinLensGaussianConvergence K σ (r*t)*t) :=
    ((thin_lens_gaussian_continuous K σ).comp (continuous_const.mul continuous_id)).mul continuous_id
  have hStrict {t : ℝ} (ht : 0 < t) :
      thinLensGaussianConvergence K σ (b*t)*t < thinLensGaussianConvergence K σ (a*t)*t :=
    mul_lt_mul_of_pos_right (hprofile (mul_nonneg (mem_Ici.mp ha) ht.le)
      (mul_nonneg (mem_Ici.mp hb) ht.le) (mul_lt_mul_of_pos_right hab ht)) ht
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (0 : ℝ) < 1) (hC b).continuousOn (hC a).continuousOn
    (fun t ht => (hStrict ht.1).le) ⟨1, by norm_num, hStrict (by norm_num)⟩
  exact mul_lt_mul_of_pos_left h (by norm_num)

private theorem thin_lens_gaussian_average_squeeze {K σ r : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    (hr : 0 ≤ r) :
    thinLensGaussianConvergence K σ r ≤ thinLensGaussianAverage K σ r ∧
      thinLensGaussianAverage K σ r ≤ K := by
  have hprofile := (thin_lens_gaussian_profile_decreasing hK hσ).antitoneOn
  have hC : Continuous (fun t => thinLensGaussianConvergence K σ (r*t)*t) :=
    ((thin_lens_gaussian_continuous K σ).comp (continuous_const.mul continuous_id)).mul continuous_id
  have hInt (j : ℝ) : IntervalIntegrable (fun t : ℝ => j*t) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hValue (j : ℝ) : 2*(∫ t in (0 : ℝ)..1, j*t) = j := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num
    ring
  have hBounds (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      thinLensGaussianConvergence K σ r ≤ thinLensGaussianConvergence K σ (r*t) ∧
        thinLensGaussianConvergence K σ (r*t) ≤ K := by
    have hnonneg : 0 ≤ r*t := mul_nonneg hr ht.1
    have hle : r*t ≤ r := by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 hr
    have upper := hprofile (mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0)) hnonneg hnonneg
    exact ⟨hprofile hnonneg hr hle, by simpa [thinLensGaussianConvergence] using upper⟩
  unfold thinLensGaussianAverage
  have hl := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (hInt (thinLensGaussianConvergence K σ r)) (hC.intervalIntegrable _ _)
    (fun t ht => mul_le_mul_of_nonneg_right (hBounds t ht).1 ht.1)
  have hh := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (hC.intervalIntegrable _ _) (hInt K)
    (fun t ht => mul_le_mul_of_nonneg_right (hBounds t ht).2 ht.1)
  exact ⟨(hValue _).symm.trans_le (mul_le_mul_of_nonneg_left hl (by norm_num)),
    (mul_le_mul_of_nonneg_left hh (by norm_num)).trans_eq (hValue _)⟩

/-- The actual average tends to central convergence at zero and to zero at infinity.
Math Workspace anchor: h-30ee00014df820d5 -/
theorem thin_lens_gaussian_average_limits {K σ : ℝ} (hK : 0 < K) (hσ : 0 < σ) :
    Tendsto (thinLensGaussianAverage K σ) (𝓝[>] 0) (𝓝 K) ∧
      Tendsto (thinLensGaussianAverage K σ) atTop (𝓝 0) := by
  have h₀ : ∀ᶠ (r : ℝ) in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hCont : Tendsto (thinLensGaussianConvergence K σ) (𝓝[>] 0)
      (𝓝 (thinLensGaussianConvergence K σ 0)) :=
    (thin_lens_gaussian_continuous K σ).continuousAt.continuousWithinAt
  have hKlim : Tendsto (thinLensGaussianConvergence K σ) (𝓝[>] 0) (𝓝 K) := by
    simpa [thinLensGaussianConvergence] using hCont
  refine ⟨hKlim.squeeze' tendsto_const_nhds
    (h₀.mono (fun _ h => (thin_lens_gaussian_average_squeeze hK hσ h.le).1))
    (h₀.mono (fun _ h => (thin_lens_gaussian_average_squeeze hK hσ h.le).2)), ?_⟩
  have hUpper : Tendsto (fun r : ℝ => 2*K*σ^2/r^2) atTop (𝓝 0) := by
    have hC : Tendsto (fun _ : ℝ => 2*K*σ^2) atTop (𝓝 (2*K*σ^2)) := tendsto_const_nhds
    have hInv : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, div_eq_mul_inv, inv_pow] using
      hC.mul (hInv.pow 2)
  have hPositive : ∀ᶠ r : ℝ in atTop, 0 < r := eventually_gt_atTop 0
  refine tendsto_const_nhds.squeeze' hUpper (hPositive.mono (fun _ h =>
    (show 0 ≤ thinLensGaussianConvergence K σ _ by unfold thinLensGaussianConvergence; positivity).trans
      (thin_lens_gaussian_average_squeeze hK hσ h.le).1)) ?_
  filter_upwards [hPositive] with r hr
  rw [thin_lens_gaussian_average_mass K σ hr.ne', thin_lens_gaussian_enclosed_mass K hσ]
  apply div_le_div_of_nonneg_right _ (sq_nonneg r)
  have hCoeff : 0 ≤ 2*K*σ^2 := by positivity
  exact mul_le_of_le_one_right hCoeff (sub_le_self _ (Real.exp_pos _).le)

/-- The scalar mean-convergence criterion has exactly one positive root iff the central
convergence exceeds one.
Math Workspace anchor: h-30ee00014df820d5 -/
theorem thin_lens_gaussian_average_unique_radius {K σ : ℝ} (hK : 0 < K) (hσ : 0 < σ) :
    (∃! r : ℝ, 0 < r ∧ thinLensGaussianAverage K σ r = 1) ↔ 1 < K := by
  let F := thinLensGaussianAverage K σ
  have hStrict := thin_lens_gaussian_average_decreasing hK hσ
  constructor
  · rintro ⟨r, ⟨hr, hVal⟩, _⟩
    have h := hStrict (show (0 : ℝ) ∈ Ici 0 from by simp) (mem_Ici.mpr hr.le) hr
    rwa [thin_lens_gaussian_average_zero, hVal] at h
  · intro hCrit
    obtain ⟨h₀,hInf⟩ := thin_lens_gaussian_average_limits hK hσ
    have h₀pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
    obtain ⟨a, ha, hFa⟩ := (h₀pos.and (h₀.eventually (lt_mem_nhds hCrit))).exists
    obtain ⟨b, hab, hFb⟩ := ((eventually_gt_atTop a).and
      (hInf.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))).exists
    have hCont : ContinuousOn F (Icc a b) := by
      have hShape : EqOn F (fun r : ℝ => 2*K*σ^2*(1-Real.exp (-r^2/(2*σ^2)))/r^2) (Icc a b) := by
        intro r hr
        have hp := ha.trans_le hr.1
        dsimp only [F]
        rw [thin_lens_gaussian_average_mass K σ hp.ne', thin_lens_gaussian_enclosed_mass K hσ]
      apply ContinuousOn.congr _ hShape
      have hNumerator : Continuous (fun r : ℝ => 2*K*σ^2*(1-Real.exp (-r^2/(2*σ^2)))) := by fun_prop
      exact hNumerator.continuousOn.div (continuous_id.pow 2).continuousOn fun _ hr =>
        pow_ne_zero 2 (ha.trans_le hr.1).ne'
    obtain ⟨r, hr, hF⟩ := intermediate_value_Icc' hab.le hCont
      (show (1 : ℝ) ∈ Icc (F b) (F a) from ⟨hFb.le, hFa.le⟩)
    have hr0 := ha.trans_le hr.1
    exact ⟨r, ⟨hr0,hF⟩, fun t ht => hStrict.injOn (mem_Ici.mpr ht.1.le)
      (mem_Ici.mpr hr0.le) (ht.2.trans hF.symm)⟩

/-- A genuine radial Gaussian potential, obtained by integrating the normalized enclosed
mass divided by radius with the central additive value fixed at zero.
Math Workspace anchor: h-30ee00014df820d5 -/
noncomputable def thinLensGaussianPotential (K σ r : ℝ) : ℝ :=
  ∫ t in 0..r, thinLensEnclosedMass (thinLensGaussianConvergence K σ) t/t

private theorem thin_lens_gaussian_quotient_continuous (K σ : ℝ) :
    Continuous (fun r : ℝ => thinLensEnclosedMass (thinLensGaussianConvergence K σ) r/r) := by
  let m := thinLensEnclosedMass (thinLensGaussianConvergence K σ)
  have hm0 : m 0 = 0 := by simp [m, thinLensEnclosedMass]
  have hder0 : deriv m 0 = 0 := by
    simpa [m] using (thin_lens_gaussian_mass_derivative K σ 0).deriv
  have heq : (fun r : ℝ => m r/r) = dslope m 0 := by
    funext r
    rcases eq_or_ne r 0 with rfl | hr
    · rw [dslope_same, hder0, div_zero]
    · rw [dslope_of_ne _ hr, slope_def_field, hm0, sub_zero, sub_zero]
  change Continuous (fun r => m r/r)
  rw [heq]
  apply continuous_iff_continuousAt.mpr
  intro r
  rcases eq_or_ne r 0 with rfl | hr
  · exact continuousAt_dslope_same.mpr (thin_lens_gaussian_mass_derivative K σ 0).differentiableAt
  · exact (continuousAt_dslope_of_ne hr).mpr (thin_lens_gaussian_mass_derivative K σ r).continuousAt

/-- The deflection of the actual Gaussian potential is exactly the computed enclosed mass
over radius.
Math Workspace anchor: h-30ee00014df820d5 -/
theorem thin_lens_gaussian_potential_derivative (K σ r : ℝ) :
    HasDerivAt (thinLensGaussianPotential K σ)
      (thinLensEnclosedMass (thinLensGaussianConvergence K σ) r/r) r := by
  have hc := thin_lens_gaussian_quotient_continuous K σ
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 r)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private theorem thin_lens_gaussian_potential_second (K σ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (deriv (thinLensGaussianPotential K σ))
      ((2*(thinLensGaussianConvergence K σ r*r)*r -
        thinLensEnclosedMass (thinLensGaussianConvergence K σ) r)/r^2) r := by
  have heq : deriv (thinLensGaussianPotential K σ) =
      fun t => thinLensEnclosedMass (thinLensGaussianConvergence K σ) t/t :=
    funext fun t => (thin_lens_gaussian_potential_derivative K σ t).deriv
  rw [heq]
  simpa only [id_eq, mul_one] using
    (thin_lens_gaussian_mass_derivative K σ r).div (hasDerivAt_id r) hr

/-- The constructed potential really has the Gaussian convergence and no central point
mass. The tangential eigenvalue of its actual lens Jacobian is one minus the enclosed mean.
Math Workspace anchor: h-30ee00014df820d5 -/
theorem thin_lens_gaussian_tangential_jacobian (K σ : ℝ) {x : ThinLensScreen} (hx : x ≠ 0) :
    let ψ := thinLensRadialPotential (thinLensGaussianPotential K σ)
    let J := fderiv ℝ (thinLensImageToSource ψ) x
    ∀ v ∈ (ℝ ∙ x)ᗮ, J v = (1-thinLensGaussianAverage K σ ‖x‖) • v := by
  have hFirst (r : ℝ) (_ : 0 < r) :
      DifferentiableAt ℝ (thinLensGaussianPotential K σ) r :=
    (thin_lens_gaussian_potential_derivative K σ r).differentiableAt
  have hSecond (r : ℝ) (hr : 0 < r) :
      DifferentiableAt ℝ (deriv (thinLensGaussianPotential K σ)) r :=
    (thin_lens_gaussian_potential_second K σ hr.ne').differentiableAt
  have hPoisson (p : ThinLensScreen) (hp : p ≠ 0) :
      thinLensTransverseLaplacian (thinLensRadialPotential (thinLensGaussianPotential K σ)) p =
        2*thinLensGaussianConvergence K σ ‖p‖ := by
    have hn := norm_pos_iff.mpr hp
    have hNear : ∀ᶠ t in 𝓝 ‖p‖, DifferentiableAt ℝ (thinLensGaussianPotential K σ) t :=
      (show ∀ᶠ t : ℝ in 𝓝 ‖p‖, 0 < t from Ioi_mem_nhds hn).mono hFirst
    have h := (thin_lens_radial_hessian_values hp hNear (hSecond _ hn)).2.2
    rw [h, (thin_lens_gaussian_potential_derivative K σ ‖p‖).deriv,
      (thin_lens_gaussian_potential_second K σ hn.ne').deriv]
    field_simp [hn.ne']
    ring
  let m := thinLensEnclosedMass (thinLensGaussianConvergence K σ)
  have hm0 : m 0 = 0 := by simp [m, thinLensEnclosedMass]
  have hMass : Tendsto m (𝓝[>] (0 : ℝ)) (𝓝 (m 0)) :=
    (thin_lens_gaussian_mass_derivative K σ 0).continuousAt.continuousWithinAt
  have hCenter : Tendsto (fun t => t*deriv (thinLensGaussianPotential K σ) t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [hm0] at hMass
    apply hMass.congr'
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    filter_upwards [hpos] with t ht
    rw [(thin_lens_gaussian_potential_derivative K σ t).deriv]
    change m t = t*(m t/t)
    field_simp [ht.ne']
  have hInt : IntervalIntegrable (fun t => thinLensGaussianConvergence K σ t*t) volume 0 ‖x‖ :=
    ((thin_lens_gaussian_continuous K σ).mul continuous_id).intervalIntegrable _ _
  have hJ := (thin_lens_radial_jacobian hFirst hSecond hPoisson hx hInt hCenter).2.2
  dsimp only at hJ ⊢
  rw [← thin_lens_gaussian_average_mass K σ (norm_ne_zero_iff.mpr hx)] at hJ
  exact hJ

/-- Exact characterization of actual tangential critical circles for the Gaussian lens,
and their unique positive radius iff the physical central convergence is greater than one.
Math Workspace anchor: h-30ee00014df820d5 -/
theorem thin_lens_gaussian_unique_critical_circle {K σ : ℝ} (hK : 0 < K) (hσ : 0 < σ) :
    let ψ := thinLensRadialPotential (thinLensGaussianPotential K σ)
    (∃! r : ℝ, 0 < r ∧ ∀ x : ThinLensScreen, ‖x‖ = r →
      ∀ v ∈ (ℝ ∙ x)ᗮ, (fderiv ℝ (thinLensImageToSource ψ) x) v = 0) ↔ 1 < K := by
  let ψ := thinLensRadialPotential (thinLensGaussianPotential K σ)
  have hequiv (r : ℝ) : (0 < r ∧ ∀ x : ThinLensScreen, ‖x‖ = r →
        ∀ v ∈ (ℝ ∙ x)ᗮ, (fderiv ℝ (thinLensImageToSource ψ) x) v = 0) ↔
      0 < r ∧ thinLensGaussianAverage K σ r = 1 := by
    constructor
    · rintro ⟨hr,hAll⟩
      let B := fun i : Fin 2 => EuclideanSpace.single i (1 : ℝ)
      have hB : Orthonormal ℝ B := EuclideanSpace.orthonormal_single
      let x := r • B 0
      let v := B 1
      have hxNorm : ‖x‖ = r := by
        rw [norm_smul, hB.norm_eq_one 0, mul_one, Real.norm_eq_abs, abs_of_pos hr]
      have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hB.norm_eq_one 1]; norm_num)
      have hx0 : x ≠ 0 := norm_pos_iff.mp (by rwa [hxNorm])
      have hvperp : v ∈ (ℝ ∙ x)ᗮ := by
        apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        change ⟪r • B 0, B 1⟫_ℝ = 0
        rw [real_inner_smul_left, hB.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1), mul_zero]
      have hJac := thin_lens_gaussian_tangential_jacobian K σ hx0 v hvperp
      change (fderiv ℝ (thinLensImageToSource ψ) x) v = _ at hJac
      rw [hxNorm, hAll x hxNorm v hvperp] at hJac
      exact ⟨hr, (sub_eq_zero.mp ((smul_eq_zero.mp hJac.symm).resolve_right hv0)).symm⟩
    · rintro ⟨hr,hMean⟩
      refine ⟨hr, fun x hx v hv => ?_⟩
      have hx0 : x ≠ 0 := norm_pos_iff.mp (by rwa [hx])
      have hJac := thin_lens_gaussian_tangential_jacobian K σ hx0 v hv
      change (fderiv ℝ (thinLensImageToSource ψ) x) v = _ at hJac
      rwa [hx, hMean, sub_self, zero_smul] at hJac
  change (∃! r, 0 < r ∧ ∀ x : ThinLensScreen, ‖x‖ = r →
    ∀ v ∈ (ℝ ∙ x)ᗮ, (fderiv ℝ (thinLensImageToSource ψ) x) v = 0) ↔ 1 < K
  simp only [hequiv]
  exact thin_lens_gaussian_average_unique_radius hK hσ

end MathLibrary.MathematicalRelativity
