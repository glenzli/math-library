import MathLibrary.MathematicalRelativity.FLRWRedshiftDrift

/-! Logarithmic drift of the physical FLRW distance readouts of one comoving source. -/

open Filter Set MeasureTheory
open scoped Topology Interval

namespace MathLibrary.MathematicalRelativity

/-- The source screen area divided by observed solid angle determines angular distance.
Math Workspace anchor: h-27e5504cad4f135c -/
noncomputable def flrwSameSourceAngularDistance (a emit : ℝ → ℝ)
    (profile : ℝ) (sky : OpticalScreenMatrix) (t : ℝ) : ℝ :=
  flrwAngularDiameterDistance (a (emit t)*profile) sky

/-- The transverse comoving distance uses the scale at the receiving epoch.
Math Workspace anchor: h-27e5504cad4f135c -/
noncomputable def flrwSameSourceTransverseDistance (a emit : ℝ → ℝ)
    (profile : ℝ) (sky : OpticalScreenMatrix) (t : ℝ) : ℝ :=
  (1+flrwSameSourceRedshift a emit t)*flrwSameSourceAngularDistance a emit profile sky t

/-- The physical total-flux distance, using redshift of energy and dilation of pulse arrival.
Math Workspace anchor: h-27e5504cad4f135c -/
noncomputable def flrwSameSourceLuminosityDistance (a emit : ℝ → ℝ)
    (profile energy interval : ℝ) (t : ℝ) : ℝ :=
  let η := 1+flrwSameSourceRedshift a emit t
  flrwLuminosityDistance (a t*profile) energy interval η⁻¹ η

/-- The angular area and total-flux definitions give the three geometric values in
equation 21.1, with the actual receiving scale kept in the transverse distance.
Math Workspace anchor: h-27e5504cad4f135c -/
theorem flrw_same_source_distance_values {a emit : ℝ → ℝ} {q profile energy interval : ℝ}
    {sky : OpticalScreenMatrix} (hObs : 0 < a q) (hEm : 0 < a (emit q)) (hP : 0 < profile)
    (hE : 0 < energy) (hInt : 0 < interval) (hSky : sky.det ≠ 0) :
    let η := 1+flrwSameSourceRedshift a emit q
    flrwSameSourceAngularDistance a emit profile sky q = a (emit q)*profile ∧
      flrwSameSourceTransverseDistance a emit profile sky q = a q*profile ∧
      flrwSameSourceLuminosityDistance a emit profile energy interval q =
        η * flrwSameSourceTransverseDistance a emit profile sky q ∧
      flrwSameSourceLuminosityDistance a emit profile energy interval q =
        η^2 * flrwSameSourceAngularDistance a emit profile sky q := by
  let η := 1+flrwSameSourceRedshift a emit q
  have hη : η = a q/a (emit q) := by simp [η, flrwSameSourceRedshift]
  have hLaw := flrw_bolometric_distance_reciprocity
    (profile := profile) hEm hObs hP hE hInt hSky
  have hDA : flrwSameSourceAngularDistance a emit profile sky q = a (emit q)*profile := hLaw.1
  have hDM : flrwSameSourceTransverseDistance a emit profile sky q = a q*profile := by
    change η * flrwSameSourceAngularDistance a emit profile sky q = _
    rw [hDA, hη]
    field_simp [hEm.ne']
  have hDL : flrwSameSourceLuminosityDistance a emit profile energy interval q =
      η*(a q*profile) := by
    change flrwLuminosityDistance (a q*profile) energy interval η⁻¹ η = _
    rw [hη]
    exact hLaw.2.2.1
  refine ⟨hDA, hDM, ?_, ?_⟩
  · rw [hDL, hDM]
  · change flrwLuminosityDistance (a q*profile) energy interval η⁻¹ η =
      η^2 * flrwSameSourceAngularDistance a emit profile sky q
    rw [hη]
    exact hLaw.2.2.2

/-- The three physical logarithmic derivatives, using the emission and frequency
derivatives already obtained from one fixed conformal path.
Math Workspace anchor: h-406653c85a267a9b -/
theorem flrw_same_source_log_distance_rates {a emit : ℝ → ℝ} {obs profile energy interval : ℝ}
    {sky : OpticalScreenMatrix}
    (hObs : 0 < a obs) (hEm : 0 < a (emit obs))
    (hAo : DifferentiableAt ℝ a obs) (hAs : DifferentiableAt ℝ a (emit obs))
    (hP : 0 < profile) (hE : 0 < energy) (hInt : 0 < interval) (hSky : sky.det ≠ 0)
    (hT : HasDerivAt emit (1+flrwSameSourceRedshift a emit obs)⁻¹ obs)
    (hZ : HasDerivAt (flrwSameSourceRedshift a emit)
      ((1+flrwSameSourceRedshift a emit obs)*flrwCosmicHubble a obs -
        flrwCosmicHubble a (emit obs)) obs) :
    let Z := flrwSameSourceRedshift a emit
    let η := 1+Z obs
    let H := flrwCosmicHubble a
    let DA := flrwSameSourceAngularDistance a emit profile sky
    let DM := flrwSameSourceTransverseDistance a emit profile sky
    let DL := flrwSameSourceLuminosityDistance a emit profile energy interval
    HasDerivAt (Real.log ∘ DA) (H (emit obs)/η) obs ∧
      HasDerivAt (Real.log ∘ DM) (H obs) obs ∧
      HasDerivAt (Real.log ∘ DL) (2*H obs-H (emit obs)/η) obs := by
  let Z := flrwSameSourceRedshift a emit
  let η := 1+Z obs
  let H := flrwCosmicHubble a
  let DA := flrwSameSourceAngularDistance a emit profile sky
  let DM := flrwSameSourceTransverseDistance a emit profile sky
  let DL := flrwSameSourceLuminosityDistance a emit profile energy interval
  have hη : 0 < η := by
    have hEq : η = a obs/a (emit obs) := by simp [η, Z, flrwSameSourceRedshift]
    rw [hEq]
    exact div_pos hObs hEm
  have hO : ∀ᶠ q in 𝓝 obs, 0 < a q :=
    hAo.continuousAt.tendsto.eventually (Ioi_mem_nhds hObs)
  have hS : ∀ᶠ q in 𝓝 obs, 0 < a (emit q) :=
    (hAs.continuousAt.comp hT.continuousAt).tendsto.eventually (Ioi_mem_nhds hEm)
  have hVals : ∀ᶠ q in 𝓝 obs,
      DA q = a (emit q)*profile ∧ DM q = a q*profile ∧
        DL q = (1+Z q) * DM q ∧ DL q = (1+Z q)^2 * DA q := by
    filter_upwards [hO, hS] with q hq0 hqs
    exact flrw_same_source_distance_values hq0 hqs hP hE hInt hSky
  have hAO := hAo.hasDerivAt.mul_const profile
  have hAS := (hAs.hasDerivAt.comp obs hT).mul_const profile
  have hAl : Real.log ∘ DA =ᶠ[𝓝 obs] fun q => Real.log (a (emit q)*profile) :=
    hVals.mono (fun q hq => congrArg Real.log hq.1)
  have hMl : Real.log ∘ DM =ᶠ[𝓝 obs] fun q => Real.log (a q*profile) :=
    hVals.mono (fun q hq => congrArg Real.log hq.2.1)
  have hLl : Real.log ∘ DL =ᶠ[𝓝 obs] fun q => Real.log ((1+Z q)*(a q*profile)) :=
    hVals.mono (fun q hq => by change Real.log (DL q) = _; rw [hq.2.2.1, hq.2.1])
  have hLum := (hZ.const_add 1).mul hAO
  have hLum0 : (1+Z obs)*(a obs*profile) ≠ 0 := (mul_pos hη (mul_pos hObs hP)).ne'
  refine ⟨?_, ?_, ?_⟩
  · convert ((hAS.log (mul_pos hEm hP).ne').congr_of_eventuallyEq hAl) using 1
    change H (emit obs)/η = deriv a (emit obs)*η⁻¹*profile / (a (emit obs)*profile)
    simp only [H, flrwCosmicHubble]
    field_simp [hEm.ne', hη.ne', hP.ne']
  · convert ((hAO.log (mul_pos hObs hP).ne').congr_of_eventuallyEq hMl) using 1
    change H obs = deriv a obs * profile / (a obs*profile)
    simp only [H, flrwCosmicHubble]
    field_simp [hObs.ne', hP.ne']
  · convert ((hLum.log hLum0).congr_of_eventuallyEq hLl) using 1
    change 2*H obs-H (emit obs)/η =
      ((η*H obs-H (emit obs))*(a obs*profile) + η*(deriv a obs*profile)) /
        (η*(a obs*profile))
    simp only [H, flrwCosmicHubble]
    field_simp [hObs.ne', (mul_pos hObs hP).ne', hη.ne', hP.ne', hEm.ne']
    ring

/-- One actual fixed radial light-path integral supplies the common emission-time map,
redshift rate and distance rates of theorem 21.1.
Math Workspace anchor: h-406653c85a267a9b -/
theorem flrw_fixed_source_distance_drift {a : ℝ → ℝ} {D : Set ℝ} {em obs χ energy interval : ℝ}
    {K : FLRWCurvatureSign} {sky : OpticalScreenMatrix}
    (hD : IsOpen D) (hDC : OrdConnected D) (hEm : em ∈ D) (hObs : obs ∈ D)
    (hPos : ∀ q ∈ D, 0 < a q) (hA : ∀ q ∈ D, DifferentiableAt ℝ a q)
    (hPath : (∫ q in em..obs, (a q)⁻¹) = χ) (hχ : 0 < χ)
    (hBranch : K = .positive → χ < Real.pi)
    (hE : 0 < energy) (hInt : 0 < interval) (hSky : sky.det ≠ 0) :
    ∃ emit : ℝ → ℝ, emit obs = em ∧
      ((fun q => ∫ t in emit q..q, (a t)⁻¹) =ᶠ[𝓝 obs] fun _ => χ) ∧
      let Z := flrwSameSourceRedshift a emit
      let η := 1+Z obs
      let H := flrwCosmicHubble a
      let profile := flrwSpatialRadius K χ
      HasDerivAt emit η⁻¹ obs ∧ HasDerivAt Z (η*H obs-H em) obs ∧
        HasDerivAt (Real.log ∘ flrwSameSourceAngularDistance a emit profile sky) (H em/η) obs ∧
        HasDerivAt (Real.log ∘ flrwSameSourceTransverseDistance a emit profile sky) (H obs) obs ∧
        HasDerivAt (Real.log ∘ flrwSameSourceLuminosityDistance a emit profile energy interval)
          (2*H obs-H em/η) obs := by
  obtain ⟨emit, h0, hFix, hTime, hZ, _⟩ := flrw_same_source_redshift_drift hD hDC hEm hObs hPos hA
  rw [hPath] at hFix
  have hZ' := hZ
  have hT : HasDerivAt emit (1+flrwSameSourceRedshift a emit obs)⁻¹ obs := hTime
  change HasDerivAt (flrwSameSourceRedshift a emit)
    ((1+flrwSameSourceRedshift a emit obs)*flrwCosmicHubble a obs-flrwCosmicHubble a em) obs at hZ'
  rw [← h0] at hZ'
  have he : a (emit obs) = a em := congrArg a h0
  have td : DifferentiableAt ℝ a (emit obs) := h0.symm ▸ hA em hEm
  have routes := flrw_same_source_log_distance_rates
    (hPos obs hObs) (he.symm ▸ hPos em hEm) (hA obs hObs) td
    (flrw_spatial_radius_pos hχ hBranch) hE hInt hSky hT hZ'
  have hHr : flrwCosmicHubble a (emit obs) = flrwCosmicHubble a em := congrArg (flrwCosmicHubble a) h0
  obtain ⟨hDA, hDM, hDL⟩ := routes
  rw [hHr] at hDA hDL
  exact ⟨emit, h0, hFix, hTime, hZ, hDA, hDM, hDL⟩

/-- The measured geometric rates give the receiver and emitter Hubble rates, and the two
equivalent luminosity drift checks in theorem 21.1.
Math Workspace anchor: h-4b79f0dd730e87da -/
theorem flrw_distance_drift_readouts {Z DA DL : ℝ → ℝ} {q Ho Hs : ℝ}
    (hη : 0 < 1+Z q) (hZ : HasDerivAt Z ((1+Z q)*Ho-Hs) q)
    (hA : HasDerivAt (Real.log ∘ DA) (Hs/(1+Z q)) q)
    (hL : HasDerivAt (Real.log ∘ DL) (2*Ho-Hs/(1+Z q)) q) :
    let dz := deriv Z q / (1+Z q)
    let ang := deriv (Real.log ∘ DA) q
    let lum := deriv (Real.log ∘ DL) q
    dz+ang = Ho ∧ Hs = (1+Z q)*ang ∧ lum = Ho+dz ∧ lum = ang+2*dz ∧
      (0 < ang ↔ 0 < Hs) := by
  simp only [hZ.deriv, hA.deriv, hL.deriv]
  constructor
  · field_simp [hη.ne']
    ring
  constructor
  · field_simp [hη.ne']
  constructor
  · field_simp [hη.ne']
    ring
  constructor
  · field_simp [hη.ne']
    ring
  · rw [lt_div_iff₀ hη, zero_mul]

/-- The two specified geometrical readings in exercise 21.4. The emitter rate keeps its
measured redshift factor, while the luminosity-distance drift needs no further datum.
Math Workspace anchor: h-fd5d6fb1d41acf42 -/
theorem flrw_distance_drift_exercise_four {Z DA DL : ℝ → ℝ} {q Ho Hs γ : ℝ}
    (hη : 0 < 1+Z q) (hZ : HasDerivAt Z ((1+Z q)*Ho-Hs) q)
    (hA : HasDerivAt (Real.log ∘ DA) (Hs/(1+Z q)) q)
    (hL : HasDerivAt (Real.log ∘ DL) (2*Ho-Hs/(1+Z q)) q)
    (h1 : deriv (Real.log ∘ DA) q = 2*γ)
    (h2 : deriv Z q / (1+Z q) = -γ/2) :
    Ho = 3*γ/2 ∧ Hs = 2*(1+Z q)*γ ∧ deriv (Real.log ∘ DL) q = γ := by
  obtain ⟨ho, hs, hl, _, _⟩ := flrw_distance_drift_readouts hη hZ hA hL
  change deriv Z q/(1+Z q)+deriv (Real.log ∘ DA) q = Ho at ho
  change Hs = (1+Z q)*deriv (Real.log ∘ DA) q at hs
  change deriv (Real.log ∘ DL) q = Ho+deriv Z q/(1+Z q) at hl
  rw [h1, h2] at ho
  rw [h1] at hs
  rw [h2] at hl
  exact ⟨by linarith, hs.trans (by ring), by linarith⟩

end MathLibrary.MathematicalRelativity
