import MathLibrary.MathematicalRelativity.FLRWDistanceDrift

/-! Angular widths of source rulers and observed bolometric flux for a fixed comoving source. -/

open Filter Set MeasureTheory
open scoped Topology Interval

namespace MathLibrary.MathematicalRelativity

/-- Linear angular width of an infinitesimal transverse ruler of emission-time proper length.
Math Workspace anchor: h-2487f194ea639b3b -/
noncomputable def flrwSameSourceAngularWidth (a emit ruler : ℝ → ℝ)
    (profile : ℝ) (sky : OpticalScreenMatrix) (t : ℝ) : ℝ :=
  ruler (emit t)/flrwSameSourceAngularDistance a emit profile sky t

/-- Actual received bolometric flux, including both factors relating unit emitted proper
time and energy to the corresponding received pulse.
Math Workspace anchor: h-2487f194ea639b3b -/
noncomputable def flrwSameSourceObservedFlux (a emit luminosity : ℝ → ℝ)
    (profile t : ℝ) : ℝ :=
  let η := 1+flrwSameSourceRedshift a emit t
  flrwBolometricFlux (a t*profile) (luminosity (emit t)) 1 η⁻¹ η

/-- The operational flux agrees with the luminosity-distance definition on a positive
screen, also when the intrinsic luminosity depends on emission time.
Math Workspace anchor: h-2487f194ea639b3b -/
theorem flrw_same_source_observed_flux_eq {a emit luminosity : ℝ → ℝ}
    {q profile energy interval : ℝ} (hO : 0 < a q) (hS : 0 < a (emit q))
    (hP : 0 < profile) (hE : 0 < energy) (hInt : 0 < interval) (hLum : 0 < luminosity (emit q)) :
    flrwSameSourceObservedFlux a emit luminosity profile q =
      luminosity (emit q)/(4*Real.pi*(flrwSameSourceLuminosityDistance a emit profile energy interval q)^2) := by
  let η := 1+flrwSameSourceRedshift a emit q
  have hη : η = a q/a (emit q) := by simp [η, flrwSameSourceRedshift]
  have hSky : (1 : OpticalScreenMatrix).det ≠ 0 := by simp
  have hDist := flrw_same_source_distance_values hO hS hP hE hInt hSky
  have hL :
      flrwSameSourceLuminosityDistance a emit profile energy interval q = η*(a q*profile) :=
    hDist.2.2.1.trans (congrArg (fun v => η*v) hDist.2.1)
  have hFlux := (flrw_bolometric_distance_reciprocity
    (profile := profile) (energy := luminosity (emit q)) (interval := 1)
    hS hO hP hLum zero_lt_one hSky).2.1
  change flrwBolometricFlux (a q*profile) (luminosity (emit q)) 1 η⁻¹ η = _
  rw [hη, hFlux, hL, hη, div_one, mul_pow]
  ring

/-- Actual observer-time logarithmic derivatives of apparent angular width and total flux.
The intrinsic ruler and source rates are measured on the emission clock.
Math Workspace anchor: h-2487f194ea639b3b -/
theorem flrw_same_source_observational_rates {a emit ruler luminosity : ℝ → ℝ}
    {obs profile energy interval : ℝ} {sky : OpticalScreenMatrix}
    (hO : 0 < a obs) (hS : 0 < a (emit obs)) (hAo : DifferentiableAt ℝ a obs)
    (hAs : DifferentiableAt ℝ a (emit obs)) (hP : 0 < profile) (hE : 0 < energy)
    (hInt : 0 < interval) (hSky : sky.det ≠ 0)
    (hRuler : 0 < ruler (emit obs)) (hLum : 0 < luminosity (emit obs))
    (hRd : DifferentiableAt ℝ ruler (emit obs)) (hLd : DifferentiableAt ℝ luminosity (emit obs))
    (hT : HasDerivAt emit (1+flrwSameSourceRedshift a emit obs)⁻¹ obs)
    (hZ : HasDerivAt (flrwSameSourceRedshift a emit)
      ((1+flrwSameSourceRedshift a emit obs)*flrwCosmicHubble a obs -
        flrwCosmicHubble a (emit obs)) obs) :
    let η := 1+flrwSameSourceRedshift a emit obs
    let Ho := flrwCosmicHubble a obs
    let Hs := flrwCosmicHubble a (emit obs)
    let ℓRate := deriv (Real.log ∘ ruler) (emit obs)
    let lRate := deriv (Real.log ∘ luminosity) (emit obs)
    HasDerivAt (Real.log ∘ flrwSameSourceAngularWidth a emit ruler profile sky)
      ((1/η)*(ℓRate-Hs)) obs ∧
    HasDerivAt (Real.log ∘ flrwSameSourceObservedFlux a emit luminosity profile)
      ((1/η)*lRate-2*(2*Ho-Hs/η)) obs := by
  let η := 1+flrwSameSourceRedshift a emit obs
  let DA := flrwSameSourceAngularDistance a emit profile sky
  let DL := flrwSameSourceLuminosityDistance a emit profile energy interval
  let Hs := flrwCosmicHubble a (emit obs)
  let Ho := flrwCosmicHubble a obs
  let ℓRate := deriv (Real.log ∘ ruler) (emit obs)
  let lRate := deriv (Real.log ∘ luminosity) (emit obs)
  have hη : 0 < η := by
    have he : η = a obs/a (emit obs) := by simp [η, flrwSameSourceRedshift]
    rw [he]
    exact div_pos hO hS
  obtain ⟨hDA, _, hDL⟩ :=
    flrw_same_source_log_distance_rates hO hS hAo hAs hP hE hInt hSky hT hZ
  have hONear : ∀ᶠ q in 𝓝 obs, 0 < a q :=
    hAo.continuousAt.tendsto.eventually (Ioi_mem_nhds hO)
  have hSNear : ∀ᶠ q in 𝓝 obs, 0 < a (emit q) :=
    (hAs.continuousAt.comp hT.continuousAt).tendsto.eventually (Ioi_mem_nhds hS)
  have hRNear : ∀ᶠ q in 𝓝 obs, 0 < ruler (emit q) :=
    (hRd.continuousAt.comp hT.continuousAt).tendsto.eventually (Ioi_mem_nhds hRuler)
  have hLNear : ∀ᶠ q in 𝓝 obs, 0 < luminosity (emit q) :=
    (hLd.continuousAt.comp hT.continuousAt).tendsto.eventually (Ioi_mem_nhds hLum)
  have hEll : HasDerivAt ((Real.log ∘ ruler) ∘ emit) (ℓRate*η⁻¹) obs :=
    (hRd.hasDerivAt.log hRuler.ne').differentiableAt.hasDerivAt.comp obs hT
  have hLumD : HasDerivAt ((Real.log ∘ luminosity) ∘ emit) (lRate*η⁻¹) obs :=
    (hLd.hasDerivAt.log hLum.ne').differentiableAt.hasDerivAt.comp obs hT
  have hAngle :
      Real.log ∘ flrwSameSourceAngularWidth a emit ruler profile sky =ᶠ[𝓝 obs]
        fun q => Real.log (ruler (emit q)) - Real.log (DA q) := by
    filter_upwards [hONear, hSNear, hRNear] with q hqo hqs hqr
    have hVals := flrw_same_source_distance_values hqo hqs hP hE hInt hSky
    have hDApos : 0 < DA q := by
      change 0 < flrwSameSourceAngularDistance a emit profile sky q
      rw [hVals.1]
      exact mul_pos hqs hP
    exact Real.log_div hqr.ne' hDApos.ne'
  have hFlux :
      Real.log ∘ flrwSameSourceObservedFlux a emit luminosity profile =ᶠ[𝓝 obs]
        fun q => Real.log (luminosity (emit q)) - Real.log (4*Real.pi) -
          2*Real.log (DL q) := by
    filter_upwards [hONear, hSNear, hLNear] with q hqo hqs hql
    have hEq : 1+flrwSameSourceRedshift a emit q = a q/a (emit q) := by
      simp [flrwSameSourceRedshift]
    have hVals := flrw_same_source_distance_values hqo hqs hP hE hInt hSky
    have hDLpos : 0 < DL q := by
      change 0 < flrwSameSourceLuminosityDistance a emit profile energy interval q
      rw [hVals.2.2.1, hVals.2.1, hEq]
      exact mul_pos (div_pos hqo hqs) (mul_pos hqo hP)
    have hn : (4*Real.pi : ℝ) ≠ 0 := (mul_pos (by norm_num) Real.pi_pos).ne'
    change Real.log (flrwSameSourceObservedFlux a emit luminosity profile q) = _
    rw [flrw_same_source_observed_flux_eq hqo hqs hP hE hInt hql,
      Real.log_div hql.ne' (mul_ne_zero hn (pow_ne_zero _ hDLpos.ne')),
      Real.log_mul hn (pow_ne_zero _ hDLpos.ne'), Real.log_pow]
    ring
  refine ⟨?_, ?_⟩
  · convert ((hEll.sub hDA).congr_of_eventuallyEq hAngle) using 1
    change (1/η)*(ℓRate-Hs) = ℓRate*η⁻¹-Hs/η
    ring
  · convert (((hLumD.sub_const (Real.log (4*Real.pi))).sub (hDL.const_mul 2)).congr_of_eventuallyEq hFlux) using 1
    change (1/η)*lRate-2*(2*Ho-Hs/η) = lRate*η⁻¹-2*(2*Ho-Hs/η)
    ring

/-- Equation 21.3 on a genuine fixed comoving source, obtained from the actual path integral
rather than assigning an arbitrary emission-time derivative to the observer.
Math Workspace anchor: h-2487f194ea639b3b -/
theorem flrw_fixed_source_observational_drift {a ruler luminosity : ℝ → ℝ} {D : Set ℝ}
    {em obs χ energy interval : ℝ} {K : FLRWCurvatureSign} {sky : OpticalScreenMatrix}
    (hD : IsOpen D) (hDC : OrdConnected D) (hEm : em ∈ D) (hObs : obs ∈ D)
    (hPos : ∀ q ∈ D, 0 < a q) (hA : ∀ q ∈ D, DifferentiableAt ℝ a q)
    (hPath : (∫ q in em..obs, (a q)⁻¹) = χ) (hχ : 0 < χ)
    (hBranch : K = .positive → χ < Real.pi) (hE : 0 < energy) (hInt : 0 < interval)
    (hSky : sky.det ≠ 0) (hR : 0 < ruler em) (hL : 0 < luminosity em)
    (hRd : DifferentiableAt ℝ ruler em) (hLd : DifferentiableAt ℝ luminosity em) :
    ∃ emit : ℝ → ℝ, emit obs = em ∧
      ((fun q => ∫ t in emit q..q, (a t)⁻¹) =ᶠ[𝓝 obs] fun _ => χ) ∧
      let η := 1+flrwSameSourceRedshift a emit obs
      let H := flrwCosmicHubble a
      let profile := flrwSpatialRadius K χ
      HasDerivAt (Real.log ∘ flrwSameSourceAngularWidth a emit ruler profile sky)
        ((1/η)*(deriv (Real.log ∘ ruler) em-H em)) obs ∧
      HasDerivAt (Real.log ∘ flrwSameSourceObservedFlux a emit luminosity profile)
        ((1/η)*deriv (Real.log ∘ luminosity) em-2*(2*H obs-H em/η)) obs := by
  obtain ⟨emit, hEmTime, hFix, hT, hZ, _, _, _⟩ :=
    flrw_fixed_source_distance_drift (K := K) hD hDC hEm hObs hPos hA hPath hχ hBranch hE hInt hSky
  have hP := flrw_spatial_radius_pos hχ hBranch
  have hZ' := hZ
  change HasDerivAt (flrwSameSourceRedshift a emit)
    ((1+flrwSameSourceRedshift a emit obs)*flrwCosmicHubble a obs-flrwCosmicHubble a em) obs at hZ'
  rw [← hEmTime] at hZ'
  have eq := flrw_same_source_observational_rates
    (hPos obs hObs) (hEmTime.symm ▸ hPos em hEm) (hA obs hObs) (hEmTime.symm ▸ hA em hEm)
    hP hE hInt hSky (hEmTime.symm ▸ hR) (hEmTime.symm ▸ hL)
    (hEmTime.symm ▸ hRd) (hEmTime.symm ▸ hLd) hT hZ'
  rw [hEmTime] at eq
  exact ⟨emit, hEmTime, hFix, eq⟩

/-- At the same instant the two rulers can have identical angular size while the physical
standard ruler narrows and the comoving ruler's angular width is stationary.
Math Workspace anchor: h-dc45a19a4f87fc5a -/
theorem flrw_two_standard_rulers {a emit : ℝ → ℝ} {obs profile c : ℝ} {sky : OpticalScreenMatrix}
    (hO : 0 < a obs) (hS : 0 < a (emit obs)) (hAo : DifferentiableAt ℝ a obs)
    (hAs : DifferentiableAt ℝ a (emit obs)) (hExpand : 0 < deriv a (emit obs))
    (hP : 0 < profile) (hc : 0 < c) (hSky : sky.det ≠ 0)
    (hT : HasDerivAt emit (1+flrwSameSourceRedshift a emit obs)⁻¹ obs)
    (hZ : HasDerivAt (flrwSameSourceRedshift a emit)
      ((1+flrwSameSourceRedshift a emit obs)*flrwCosmicHubble a obs -
        flrwCosmicHubble a (emit obs)) obs) :
    let fixed := fun _ : ℝ => c*a (emit obs)
    let comoving := fun q : ℝ => c*a q
    let wFixed := flrwSameSourceAngularWidth a emit fixed profile sky
    let wComoving := flrwSameSourceAngularWidth a emit comoving profile sky
    let η := 1+flrwSameSourceRedshift a emit obs
    let Hs := flrwCosmicHubble a (emit obs)
    wFixed obs = wComoving obs ∧
      HasDerivAt (Real.log ∘ wFixed) (-(Hs/η)) obs ∧
      HasDerivAt (Real.log ∘ wComoving) 0 obs ∧
      deriv (Real.log ∘ wFixed) obs < 0 := by
  let fixed := fun _ : ℝ => c*a (emit obs)
  let comoving := fun q : ℝ => c*a q
  let η := 1+flrwSameSourceRedshift a emit obs
  let Hs := flrwCosmicHubble a (emit obs)
  have hLength : 0 < c*a (emit obs) := mul_pos hc hS
  have hL : HasDerivAt comoving (c*deriv a (emit obs)) (emit obs) := hAs.hasDerivAt.const_mul c
  have hF := (flrw_same_source_observational_rates (ruler := fixed) (luminosity := fun _ => 1)
    hO hS hAo hAs hP zero_lt_one zero_lt_one hSky hLength zero_lt_one
    (differentiableAt_const _) (differentiableAt_const _) hT hZ).1
  have hC := (flrw_same_source_observational_rates (ruler := comoving) (luminosity := fun _ => 1)
    hO hS hAo hAs hP zero_lt_one zero_lt_one hSky hLength zero_lt_one
    hL.differentiableAt (differentiableAt_const _) hT hZ).1
  have hFixedRate : deriv (Real.log ∘ fixed) (emit obs) = 0 :=
    (hasDerivAt_const (emit obs) (Real.log (c*a (emit obs)))).deriv
  have hComovingRate : deriv (Real.log ∘ comoving) (emit obs) = Hs := by
    change deriv (fun t => Real.log (comoving t)) (emit obs) = Hs
    rw [(hL.log hLength.ne').deriv]
    change c*deriv a (emit obs)/(c*a (emit obs)) = deriv a (emit obs)/a (emit obs)
    field_simp [hc.ne', hS.ne']
  change HasDerivAt (Real.log ∘ flrwSameSourceAngularWidth a emit fixed profile sky)
    ((1/η)*(deriv (Real.log ∘ fixed) (emit obs)-Hs)) obs at hF
  change HasDerivAt (Real.log ∘ flrwSameSourceAngularWidth a emit comoving profile sky)
    ((1/η)*(deriv (Real.log ∘ comoving) (emit obs)-Hs)) obs at hC
  rw [hFixedRate] at hF
  rw [hComovingRate, sub_self, mul_zero] at hC
  have hF' : HasDerivAt (Real.log ∘ flrwSameSourceAngularWidth a emit fixed profile sky)
      (-(Hs/η)) obs := by
    convert hF using 1
    ring
  have hη : 0 < η := by
    have h : η = a obs/a (emit obs) := by simp [η, flrwSameSourceRedshift]
    rw [h]
    exact div_pos hO hS
  refine ⟨rfl, hF', hC, ?_⟩
  change deriv (Real.log ∘ flrwSameSourceAngularWidth a emit fixed profile sky) obs < 0
  rw [hF'.deriv]
  exact neg_lt_zero.mpr (div_pos (div_pos hExpand hS) hη)

/-- The four rates and the constant-luminosity dimming rate in exercise 21.1, on the same
physical distance and flux readouts evaluated on the given comoving light path.
Math Workspace anchor: h-ed7c61e6c4f233b4 -/
theorem flrw_four_same_source_readings {a emit : ℝ → ℝ} {obs profile L : ℝ}
    {sky : OpticalScreenMatrix}
    (hO : 0 < a obs) (hS : 0 < a (emit obs))
    (hAo : DifferentiableAt ℝ a obs) (hAs : DifferentiableAt ℝ a (emit obs))
    (hP : 0 < profile) (hL : 0 < L) (hSky : sky.det ≠ 0)
    (hT : HasDerivAt emit (1+flrwSameSourceRedshift a emit obs)⁻¹ obs)
    (hZ : HasDerivAt (flrwSameSourceRedshift a emit)
      ((1+flrwSameSourceRedshift a emit obs)*flrwCosmicHubble a obs -
        flrwCosmicHubble a (emit obs)) obs)
    (hEta : 1+flrwSameSourceRedshift a emit obs = 2)
    (hRatio : flrwCosmicHubble a (emit obs) = 3*flrwCosmicHubble a obs)
    (hHo : 0 < flrwCosmicHubble a obs) :
    let Ho := flrwCosmicHubble a obs
    let Z := flrwSameSourceRedshift a emit
    let DA := flrwSameSourceAngularDistance a emit profile sky
    let DM := flrwSameSourceTransverseDistance a emit profile sky
    let DL := flrwSameSourceLuminosityDistance a emit profile L 1
    let F := flrwSameSourceObservedFlux a emit (fun _ => L) profile
    HasDerivAt Z (-Ho) obs ∧ HasDerivAt (Real.log ∘ DA) (3*Ho/2) obs ∧
      HasDerivAt (Real.log ∘ DM) Ho obs ∧ HasDerivAt (Real.log ∘ DL) (Ho/2) obs ∧
      HasDerivAt (Real.log ∘ F) (-Ho) obs ∧ deriv (Real.log ∘ F) obs < 0 := by
  let Ho := flrwCosmicHubble a obs
  obtain ⟨hDA, hDM, hDL⟩ :=
    flrw_same_source_log_distance_rates hO hS hAo hAs hP hL zero_lt_one hSky hT hZ
  have hFlux := (flrw_same_source_observational_rates (ruler := fun _ => 1) (luminosity := fun _ => L)
    hO hS hAo hAs hP hL zero_lt_one hSky zero_lt_one hL
    (differentiableAt_const _) (differentiableAt_const _) hT hZ).2
  have hLumRate : deriv (Real.log ∘ (fun _ : ℝ => L)) (emit obs) = 0 :=
    (hasDerivAt_const (emit obs) (Real.log L)).deriv
  have hZ' : HasDerivAt (flrwSameSourceRedshift a emit) (-Ho) obs := by
    rw [hEta, hRatio] at hZ
    convert hZ using 1
    change -Ho = 2*Ho-3*Ho
    ring
  change HasDerivAt (Real.log ∘ flrwSameSourceAngularDistance a emit profile sky)
    (flrwCosmicHubble a (emit obs)/(1+flrwSameSourceRedshift a emit obs)) obs at hDA
  rw [hEta,hRatio] at hDA
  change HasDerivAt (Real.log ∘ flrwSameSourceLuminosityDistance a emit profile L 1)
    (2*Ho-flrwCosmicHubble a (emit obs)/(1+flrwSameSourceRedshift a emit obs)) obs at hDL
  rw [hEta,hRatio] at hDL
  have hDL' : HasDerivAt (Real.log ∘ flrwSameSourceLuminosityDistance a emit profile L 1)
      (Ho/2) obs := by
    convert hDL using 1
    change Ho/2 = 2*Ho-3*Ho/2
    ring
  change HasDerivAt (Real.log ∘ flrwSameSourceObservedFlux a emit (fun _ => L) profile)
    ((1/(1+flrwSameSourceRedshift a emit obs))*deriv (Real.log ∘ (fun _ : ℝ => L)) (emit obs)-
      2*(2*Ho-flrwCosmicHubble a (emit obs)/(1+flrwSameSourceRedshift a emit obs))) obs at hFlux
  rw [hEta,hRatio,hLumRate] at hFlux
  have hFlux' : HasDerivAt (Real.log ∘ flrwSameSourceObservedFlux a emit (fun _ => L) profile)
      (-Ho) obs := by
    convert hFlux using 1
    change -Ho = (1/2)*0-2*(2*Ho-3*Ho/2)
    ring
  refine ⟨hZ', hDA, hDM, hDL', hFlux', ?_⟩
  rw [hFlux'.deriv]
  exact neg_lt_zero.mpr hHo

end MathLibrary.MathematicalRelativity
