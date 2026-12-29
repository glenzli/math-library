import MathLibrary.MathematicalRelativity.FLRWObservationalDrift
import MathLibrary.MathematicalRelativity.FLRWPowerLawDrift

/-! Physical distance and flux drift on one source in the two-thirds power-law model. -/

open Filter Set MeasureTheory
open scoped Topology Interval

namespace MathLibrary.MathematicalRelativity

/-- In the two-thirds power law the emitting scale rate, divided by the actual redshift
factor of the ray, is the receiving rate times the square root of that factor.
Math Workspace anchor: h-dc2c2de643768e9e -/
theorem flrw_two_thirds_received_hubble {A em obs : ℝ} (hA : 0 < A)
    (he : 0 < em) (heo : em < obs) :
    let a := flrwGeneralPowerScale A (2/3)
    let z := flrwTemporalRedshift a obs em
    let η := 1+z
    let Ho := flrwCosmicHubble a obs
    let Hs := flrwCosmicHubble a em
    0 < z ∧ 0 < Ho ∧ Hs/η = Ho*Real.sqrt η := by
  let a := flrwGeneralPowerScale A (2/3)
  let z := flrwTemporalRedshift a obs em
  let η := 1+z
  let Ho := flrwCosmicHubble a obs
  let Hs := flrwCosmicHubble a em
  have hp : (0 : ℝ) < 2/3 := by norm_num
  have hRates := flrw_general_power_drift hA hp he heo
  have hz : 0 < z := hRates.1
  have hη : 0 < η := by dsimp [η]; linarith
  have hHo : 0 < Ho := by
    change 0 < flrwCosmicHubble (flrwGeneralPowerScale A (2/3)) obs
    rw [(flrw_general_power_rates hA hp (he.trans heo)).1]
    exact div_pos hp (he.trans heo)
  have hD := hRates.2.2
  change (η*Ho-Hs)/Ho = η-η^(1/(2/3) : ℝ) at hD
  rw [show (1/(2/3) : ℝ) = 3/2 by norm_num, Real.rpow_div_two_eq_sqrt _ hη.le] at hD
  let x := Real.sqrt η
  have hPow : (Real.sqrt η)^(3 : ℝ) = x^(3 : ℕ) := Real.rpow_natCast _ 3
  rw [hPow] at hD
  have hProd := (div_eq_iff hHo.ne').mp hD
  have hHs : Hs = Ho*x^3 := by
    calc
      Hs = η*Ho-((η-x^3)*Ho) := by rw [← hProd]; ring
      _ = Ho*x^3 := by ring
  refine ⟨hz, hHo, ?_⟩
  change Hs/η = Ho*x
  rw [hHs, pow_succ, Real.sq_sqrt hη.le]
  field_simp [hη.ne']

private theorem positive_readout_derivative {F : ℝ → ℝ} {obs d : ℝ}
    (hNear : ∀ᶠ q in 𝓝 obs, 0 < F q) (h : HasDerivAt (Real.log ∘ F) d obs) :
    HasDerivAt F (F obs*d) obs := by
  have hExp : F =ᶠ[𝓝 obs] fun t => Real.exp ((Real.log ∘ F) t) :=
    hNear.mono (fun q hq => (Real.exp_log hq).symm)
  have h' := h.exp.congr_of_eventuallyEq hExp
  change HasDerivAt F (Real.exp (Real.log (F obs))*d) obs at h'
  rwa [Real.exp_log hNear.self_of_nhds] at h'

/-- In the specified power law a standard candle fades before z=3, is stationary there
to first order, and brightens beyond it. The same actual ray has decreasing redshift
and increasing angular diameter distance.
Math Workspace anchor: h-996371729032e3ae -/
theorem flrw_two_thirds_standard_candle_drift {A em obs χ L : ℝ} {K : FLRWCurvatureSign}
    {sky : OpticalScreenMatrix} (hA : 0 < A) (he : 0 < em) (heo : em < obs)
    (hPath : (∫ q in em..obs, (flrwGeneralPowerScale A (2/3) q)⁻¹) = χ)
    (hχ : 0 < χ) (hBranch : K = .positive → χ < Real.pi)
    (hL : 0 < L) (hSky : sky.det ≠ 0) :
    let a := flrwGeneralPowerScale A (2/3)
    let profile := flrwSpatialRadius K χ
    ∃ emit : ℝ → ℝ, emit obs = em ∧
      ((fun q => ∫ t in emit q..q, (a t)⁻¹) =ᶠ[𝓝 obs] fun _ => χ) ∧
      let Z := flrwSameSourceRedshift a emit
      let z := Z obs
      let Ho := flrwCosmicHubble a obs
      let x := Real.sqrt (1+z)
      let DA := flrwSameSourceAngularDistance a emit profile sky
      let DL := flrwSameSourceLuminosityDistance a emit profile L 1
      let F := flrwSameSourceObservedFlux a emit (fun _ => L) profile
      0 < z ∧ deriv Z obs < 0 ∧ HasDerivAt (Real.log ∘ DA) (Ho*x) obs ∧
        0 < deriv DA obs ∧ HasDerivAt (Real.log ∘ DL) (Ho*(2-x)) obs ∧
        (0 < deriv DL obs ↔ z < 3) ∧ (deriv DL obs = 0 ↔ z = 3) ∧
        (deriv DL obs < 0 ↔ 3 < z) ∧
        HasDerivAt (Real.log ∘ F) (-2*Ho*(2-x)) obs ∧
        (deriv F obs < 0 ↔ z < 3) ∧ (deriv F obs = 0 ↔ z = 3) ∧
        (0 < deriv F obs ↔ 3 < z) := by
  let a := flrwGeneralPowerScale A (2/3)
  let profile := flrwSpatialRadius K χ
  have hP : 0 < profile := flrw_spatial_radius_pos hχ hBranch
  have ho := he.trans heo
  have hp (q : ℝ) (hq : q ∈ Ioi (0 : ℝ)) : 0 < a q :=
    mul_pos hA (Real.rpow_pos_of_pos hq _)
  have hd (q : ℝ) (hq : q ∈ Ioi (0 : ℝ)) : DifferentiableAt ℝ a q :=
    ((Real.hasDerivAt_rpow_const (p := 2/3) (Or.inl (show 0 < q from hq).ne')).const_mul A).differentiableAt
  obtain ⟨emit, hEm, hFix, hT, hZ, hLgA, _, hLgL⟩ :=
    flrw_fixed_source_distance_drift (a := a) (D := Ioi 0) (sky := sky) (energy := L)
      (interval := 1) isOpen_Ioi ordConnected_Ioi he ho hp hd hPath hχ hBranch hL zero_lt_one hSky
  let Z := flrwSameSourceRedshift a emit
  let z := Z obs
  let η := 1+z
  let Ho := flrwCosmicHubble a obs
  let Hs := flrwCosmicHubble a em
  let x := Real.sqrt η
  let DA := flrwSameSourceAngularDistance a emit profile sky
  let DL := flrwSameSourceLuminosityDistance a emit profile L 1
  let F := flrwSameSourceObservedFlux a emit (fun _ => L) profile
  have hId : z = flrwTemporalRedshift a obs em := by
    change a obs/a (emit obs)-1 = a obs/a em-1
    rw [hEm]
  obtain ⟨hz, hHo, hH⟩ := flrw_two_thirds_received_hubble hA he heo
  change 0 < flrwTemporalRedshift a obs em at hz
  rw [← hId] at hz
  change Hs/(1+flrwTemporalRedshift a obs em) = Ho*Real.sqrt (1+flrwTemporalRedshift a obs em) at hH
  rw [← hId] at hH
  change Hs/η = Ho*x at hH
  have hη : 0 < η := by dsimp [η]; linarith
  have hx : 0 < x := Real.sqrt_pos.mpr hη
  have hOne : 1 < x := (Real.lt_sqrt (show (0 : ℝ) ≤ 1 by norm_num)).mpr (by dsimp [η]; nlinarith)
  have hHs : Hs = Ho*x*η := (div_eq_iff hη.ne').mp hH
  have hZneg : deriv Z obs < 0 := by
    have hDer : deriv Z obs = η*Ho-Hs := hZ.deriv
    rw [hDer, hHs]
    have hProduct : 0 < η*Ho*(x-1) := mul_pos (mul_pos hη hHo) (sub_pos.mpr hOne)
    linarith only [hProduct]
  change HasDerivAt (Real.log ∘ DA) (Hs/η) obs at hLgA
  rw [hH] at hLgA
  change HasDerivAt (Real.log ∘ DL) (2*Ho-Hs/η) obs at hLgL
  rw [hH, show 2*Ho-Ho*x = Ho*(2-x) by ring] at hLgL
  have ht : emit obs ∈ Ioi (0 : ℝ) := hEm.symm ▸ he
  have hZ' : HasDerivAt Z (η*Ho-flrwCosmicHubble a (emit obs)) obs := by
    rw [hEm]
    exact hZ
  have hLf := (flrw_same_source_observational_rates (ruler := fun _ => 1) (luminosity := fun _ => L)
    (hp obs ho) (hp _ ht) (hd _ ho) (hd _ ht) hP hL zero_lt_one hSky zero_lt_one hL
    (differentiableAt_const _) (differentiableAt_const _) hT hZ').2
  have hConst : deriv (Real.log ∘ (fun _ : ℝ => L)) (emit obs) = 0 :=
    (hasDerivAt_const (emit obs) (Real.log L)).deriv
  have hEqTime : flrwCosmicHubble a (emit obs) = Hs := congrArg (flrwCosmicHubble a) hEm
  change HasDerivAt (Real.log ∘ F)
    ((1/η)*deriv (Real.log ∘ (fun _ : ℝ => L)) (emit obs)-2*(2*Ho-flrwCosmicHubble a (emit obs)/η)) obs at hLf
  rw [hConst, hEqTime, hH] at hLf
  have hLf' : HasDerivAt (Real.log ∘ F) (-2*Ho*(2-x)) obs := by
    convert hLf using 1
    ring
  have hONear : ∀ᶠ q in 𝓝 obs, q ∈ Ioi (0 : ℝ) := Ioi_mem_nhds ho
  have hSNear : ∀ᶠ q in 𝓝 obs, emit q ∈ Ioi (0 : ℝ) :=
    hT.continuousAt.tendsto.eventually (Ioi_mem_nhds (show 0 < emit obs from ht))
  have hNear :
      ∀ᶠ q in 𝓝 obs, 0 < DA q ∧ 0 < DL q ∧ 0 < F q := by
    filter_upwards [hONear, hSNear] with q hqo hqs
    have hR : 0 < 1+Z q := by
      have h : 1+Z q = a q/a (emit q) := by simp [Z, flrwSameSourceRedshift]
      rw [h]
      exact div_pos (hp q hqo) (hp _ hqs)
    have hV := flrw_same_source_distance_values (hp q hqo) (hp _ hqs) hP hL zero_lt_one hSky
    have hApos : 0 < DA q := by
      change 0 < flrwSameSourceAngularDistance a emit profile sky q
      rw [hV.1]
      exact mul_pos (hp _ hqs) hP
    have hLpos : 0 < DL q := by
      change 0 < flrwSameSourceLuminosityDistance a emit profile L 1 q
      rw [hV.2.2.1, hV.2.1]
      exact mul_pos hR (mul_pos (hp q hqo) hP)
    have hFpos : 0 < F q := by
      change 0 < flrwSameSourceObservedFlux a emit (fun _ => L) profile q
      rw [flrw_same_source_observed_flux_eq (hp q hqo) (hp _ hqs) hP hL zero_lt_one hL]
      exact div_pos hL (by change 0 < 4*Real.pi*(DL q)^2; positivity)
    exact ⟨hApos, hLpos, hFpos⟩
  have hAp := hNear.mono (fun _ hq => hq.1)
  have hLp := hNear.mono (fun _ hq => hq.2.1)
  have hFp := hNear.mono (fun _ hq => hq.2.2)
  have hAraw := positive_readout_derivative hAp hLgA
  have hLraw := positive_readout_derivative hLp hLgL
  have hFraw := positive_readout_derivative hFp hLf'
  have hBelow : x < 2 ↔ z < 3 := by
    change Real.sqrt (1+z) < 2 ↔ z < 3
    rw [Real.sqrt_lt hη.le (by norm_num), show (2 : ℝ)^2 = 4 by norm_num]
    constructor <;> intro h <;> linarith
  have hEqual : x = 2 ↔ z = 3 := by
    constructor
    · intro h
      have hs : x^2 = 1+z := Real.sq_sqrt hη.le
      rw [h] at hs
      linarith
    · intro h
      change Real.sqrt (1+z) = 2
      rw [h, show (1+3 : ℝ) = (2 : ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hAbove : 2 < x ↔ 3 < z := by
    change 2 < Real.sqrt (1+z) ↔ 3 < z
    rw [Real.lt_sqrt (by norm_num), show (2 : ℝ)^2 = 4 by norm_num]
    constructor <;> intro h <;> linarith
  have hdA : 0 < deriv DA obs := hAraw.deriv.symm ▸ mul_pos hAp.self_of_nhds (mul_pos hHo hx)
  let cL : ℝ := DL obs*Ho
  let cF : ℝ := F obs*(2*Ho)
  have hcL : 0 < cL := mul_pos hLp.self_of_nhds hHo
  have hcF : 0 < cF := mul_pos hFp.self_of_nhds (by positivity)
  have dL : deriv DL obs = cL*(2-x) := by rw [hLraw.deriv]; dsimp [cL]; ring
  have dF : deriv F obs = cF*(x-2) := by rw [hFraw.deriv]; dsimp [cF]; ring
  refine ⟨emit, hEm, hFix, hz, hZneg, hLgA, hdA, hLgL, ?_, ?_, ?_, hLf', ?_, ?_, ?_⟩
  · rw [dL, mul_pos_iff_of_pos_left hcL, sub_pos, hBelow]
  · rw [dL, mul_eq_zero, or_iff_right hcL.ne', sub_eq_zero, eq_comm, hEqual]
  · rw [dL, (show cL*(2-x) < 0 ↔ 2-x < 0 by
      constructor
      · intro hNeg
        exact lt_of_not_ge (fun hn => hNeg.not_ge (mul_nonneg hcL.le hn))
      · exact mul_neg_of_pos_of_neg hcL), sub_neg, hAbove]
  · rw [dF, (show cF*(x-2) < 0 ↔ x-2 < 0 by
      constructor
      · intro hNeg
        exact lt_of_not_ge (fun hn => hNeg.not_ge (mul_nonneg hcF.le hn))
      · exact mul_neg_of_pos_of_neg hcF), sub_neg, hBelow]
  · rw [dF, mul_eq_zero, or_iff_right hcF.ne', sub_eq_zero, hEqual]
  · rw [dF, mul_pos_iff_of_pos_left hcF, sub_pos, hAbove]

end MathLibrary.MathematicalRelativity
