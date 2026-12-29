import MathLibrary.MathematicalRelativity.FLRWRedshiftCoordinate
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Time drift of redshift along one fixed comoving FLRW source. -/

open Filter Set MeasureTheory
open scoped Topology Interval

namespace MathLibrary.MathematicalRelativity

/-- The redshift measured at a varying receiving time for the same comoving source.
Math Workspace anchor: h-03ac5c0059179388 -/
noncomputable def flrwSameSourceRedshift (a emit : ℝ → ℝ) (obs : ℝ) : ℝ :=
  a obs / a (emit obs) - 1

/-- A positive scale gives a local emission-time readout of the actual fixed light-path
integral. The map's derivative is computed from its conformal inverse.
Math Workspace anchor: h-03ac5c0059179388 -/
theorem flrw_same_source_emission {a : ℝ → ℝ} {D : Set ℝ} {em obs : ℝ}
    (hD : IsOpen D) (hDC : OrdConnected D) (hEm : em ∈ D) (hObs : obs ∈ D)
    (ha : ContinuousOn a D) (hpos : ∀ q ∈ D, 0 < a q) :
    ∃ emit : ℝ → ℝ, emit obs = em ∧
      (∀ᶠ q in 𝓝 obs, q ∈ D ∧ emit q ∈ D ∧
        (∫ t in emit q..q, (a t)⁻¹) = (∫ t in em..obs, (a t)⁻¹) ∧
        HasDerivAt emit (a (emit q)/a q) q) := by
  let w : ℝ → ℝ := fun t => (a t)⁻¹
  let F : ℝ → ℝ := fun q => ∫ t in em..q, w t
  have hw : ContinuousOn w D := ha.inv₀ (fun t ht => (hpos t ht).ne')
  have hInt (t : ℝ) (ht : t ∈ D) : IntervalIntegrable w volume em t :=
    (hw.mono (hDC.uIcc_subset hEm ht)).intervalIntegrable
  have hF (t : ℝ) (ht : t ∈ D) : HasDerivAt F (w t) t := by
    have hm : AEStronglyMeasurable w (volume.restrict D) := hw.aestronglyMeasurable hD.measurableSet
    exact intervalIntegral.integral_hasDerivAt_right (hInt t ht)
      (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hm (hD.mem_nhds ht))
      ((hw t ht).continuousAt (hD.mem_nhds ht))
  have hS (t : ℝ) (ht : t ∈ D) : HasStrictDerivAt F (w t) t := by
    have hNear : ∀ᶠ q in 𝓝 t, q ∈ D := hD.mem_nhds ht
    exact hasStrictDerivAt_of_hasDerivAt_of_continuousAt
      (hNear.mono (fun q hq => hF q hq)) ((hw t ht).continuousAt (hD.mem_nhds ht))
  have hN : w em ≠ 0 := inv_ne_zero (hpos em hEm).ne'
  let G : ℝ → ℝ := (hS em hEm).localInverse F (w em) em hN
  let χ := F obs - F em
  let Q : ℝ → ℝ := fun t => F t - χ
  let emit : ℝ → ℝ := G ∘ Q
  have hQObs : Q obs = F em := by dsimp [Q, χ]; ring
  have hLeft : ∀ᶠ y in 𝓝 em, G (F y) = y :=
    (hS em hEm).eventually_left_inverse hN
  have hRight : ∀ᶠ y in 𝓝 (F em), F (G y) = y :=
    (hS em hEm).eventually_right_inverse hN
  have hG : ContinuousAt G (F em) := ((hS em hEm).to_localInverse hN).hasDerivAt.continuousAt
  have hQ : ContinuousAt Q obs := (hF obs hObs).continuousAt.sub continuousAt_const
  have hE : emit obs = em := by
    change G (Q obs) = em
    rw [hQObs]
    exact hLeft.self_of_nhds
  have hECont : ContinuousAt emit obs := (hQObs.symm ▸ hG).comp hQ
  obtain ⟨U, hULeft, hUOpen, hEmU⟩ := eventually_nhds_iff.mp hLeft
  have hUE : ∀ᶠ q in 𝓝 obs, emit q ∈ U :=
    hECont.preimage_mem_nhds (hUOpen.mem_nhds (hE.symm ▸ hEmU))
  have hDE : ∀ᶠ q in 𝓝 obs, emit q ∈ D :=
    hECont.preimage_mem_nhds (hD.mem_nhds (hE.symm ▸ hEm))
  have hQTend : Tendsto Q (𝓝 obs) (𝓝 (F em)) := hQObs ▸ hQ.tendsto
  have hRE : ∀ᶠ q in 𝓝 obs, F (emit q) = Q q := hQTend.eventually hRight
  refine ⟨emit, hE, ?_⟩
  filter_upwards [hD.mem_nhds hObs, hDE, hUE, hRE] with q hq ht hqt hEq
  have hUNear : ∀ᶠ y in 𝓝 (emit q), y ∈ U := hUOpen.mem_nhds hqt
  have hInv : HasDerivAt G ((w (emit q))⁻¹) (F (emit q)) :=
    ((hS _ ht).to_local_left_inverse (inv_ne_zero (hpos _ ht).ne')
      (hUNear.mono (fun y hy => hULeft y hy))).hasDerivAt
  rw [hEq] at hInv
  have hDer : HasDerivAt emit (a (emit q)/a q) q := by
    simpa [emit, w, div_eq_mul_inv] using hInv.comp q ((hF q hq).sub_const χ)
  refine ⟨hq, ht, ?_, hDer⟩
  have hSub := intervalIntegral.integral_interval_sub_left (hInt q hq) (hInt (emit q) ht)
  change F q - F (emit q) = _ at hSub
  rw [hEq] at hSub
  rw [← hSub]
  simp [Q, χ, F, w]

private theorem same_source_redshift_derivative {a emit : ℝ → ℝ} {q : ℝ}
    (ha : DifferentiableAt ℝ a q) (he : DifferentiableAt ℝ a (emit q))
    (hq : 0 < a q) (hs : 0 < a (emit q))
    (hEmit : HasDerivAt emit (a (emit q)/a q) q) :
    HasDerivAt (flrwSameSourceRedshift a emit)
      ((1+flrwSameSourceRedshift a emit q)*flrwCosmicHubble a q -
        flrwCosmicHubble a (emit q)) q := by
  have h := (ha.hasDerivAt.div (he.hasDerivAt.comp q hEmit) hs.ne').sub_const 1
  convert h using 1
  simp only [flrwSameSourceRedshift, flrwCosmicHubble, Function.comp_apply]
  field_simp [hq.ne', hs.ne']
  ring

/-- First and second comoving redshift drift hold for the same actual locally fixed
conformal light-path integral, without assuming a formula for the emission time.
Math Workspace anchor: h-03ac5c0059179388 -/
theorem flrw_same_source_redshift_drift {a : ℝ → ℝ} {D : Set ℝ} {em obs : ℝ}
    (hD : IsOpen D) (hDC : OrdConnected D) (hEm : em ∈ D) (hObs : obs ∈ D)
    (hpos : ∀ q ∈ D, 0 < a q) (hA : ∀ q ∈ D, DifferentiableAt ℝ a q) :
    ∃ emit : ℝ → ℝ, emit obs = em ∧
      ((fun q => ∫ t in emit q..q, (a t)⁻¹) =ᶠ[𝓝 obs] fun _ => ∫ t in em..obs, (a t)⁻¹) ∧
      let Z := flrwSameSourceRedshift a emit
      let H := flrwCosmicHubble a
      HasDerivAt emit (1+Z obs)⁻¹ obs ∧
        HasDerivAt Z ((1+Z obs)*H obs-H em) obs ∧
        (DifferentiableAt ℝ H obs → DifferentiableAt ℝ H em →
          HasDerivAt (deriv Z)
            (H obs*deriv Z obs + (1+Z obs)*deriv H obs - deriv H em/(1+Z obs)) obs) := by
  have ha : ContinuousOn a D := fun q hq => (hA q hq).continuousAt.continuousWithinAt
  obtain ⟨emit, hE, hLocal⟩ := flrw_same_source_emission hD hDC hEm hObs ha hpos
  let Z := flrwSameSourceRedshift a emit
  let H := flrwCosmicHubble a
  have hloc (q : ℝ) (hq : q ∈ D) (he : emit q ∈ D)
      (hT : HasDerivAt emit (a (emit q)/a q) q) :
      HasDerivAt Z ((1+Z q)*H q-H (emit q)) q :=
    same_source_redshift_derivative (hA q hq) (hA _ he) (hpos q hq) (hpos _ he) hT
  have hT := (Filter.Eventually.self_of_nhds hLocal).2.2.2
  have hZ := hloc obs hObs (hE.symm ▸ hEm) hT
  have hTinv : HasDerivAt emit (1+Z obs)⁻¹ obs := by
    have hEta : 1+Z obs = a obs / a (emit obs) := by simp [Z, flrwSameSourceRedshift]
    rw [hEta, inv_div]
    exact hT
  refine ⟨emit, hE, hLocal.mono (fun _ hq => hq.2.2.1), hTinv, ?_, ?_⟩
  · rwa [hE] at hZ
  · intro hHo hHs
    have hHEmit : HasDerivAt (H ∘ emit) (deriv H (emit obs)*(1+Z obs)⁻¹) obs :=
      ((hE.symm ▸ hHs).hasDerivAt).comp obs hTinv
    have hRead : deriv Z =ᶠ[𝓝 obs] fun q => (1+Z q)*H q-H (emit q) :=
      hLocal.mono (fun q hq => (hloc q hq.1 hq.2.1 hq.2.2.2).deriv)
    have hDiff := (((hZ.differentiableAt.hasDerivAt.const_add 1).mul hHo.hasDerivAt).sub
      hHEmit).congr_of_eventuallyEq hRead
    have hDobs : HasDerivAt (deriv Z)
        (deriv Z obs * H obs + (1+Z obs)*deriv H obs - deriv H (emit obs)*(1+Z obs)⁻¹) obs := hDiff
    rw [hE] at hDobs
    rw [div_eq_mul_inv, mul_comm (H obs) (deriv Z obs)]
    exact hDobs

/-- The time-based redshift used for drift agrees with the frequency ratio of any actual
radial affine ray realizing the same emission and receiving events.
Math Workspace anchor: h-03ac5c0059179388 -/
theorem flrw_same_source_frequency_redshift {a emit : ℝ → ℝ} {γ : ℝ → ℝ × ℝ}
    {D : Set ℝ} {q uo us : ℝ} (hus : uo < us) (hγ : IsFLRWPastRadialNullOn a γ (Icc uo us))
    (hMap : MapsTo (fun u => (γ u).1) (Icc uo us) D)
    (hA : ∀ t ∈ D, 0 < a t ∧ DifferentiableAt ℝ a t)
    (hObs : (γ uo).1 = q) (hEm : (γ us).1 = emit q) :
    flrwRadialRedshift γ us uo = flrwSameSourceRedshift a emit q := by
  have h := (flrw_radial_comoving_redshift hus hγ hMap
    (fun t ht => (hA t ht).1) (fun t ht => (hA t ht).2)).2.2.1
  rw [hObs, hEm] at h
  unfold flrwSameSourceRedshift
  linarith

/-- The Milne cosmic emission time for comoving separation χ and a given receiving time.
Math Workspace anchor: h-d41789db705edfe2 -/
noncomputable def flrwMilneEmission (χ obs : ℝ) : ℝ := obs * Real.exp (-χ)

private theorem milne_same_source_ratio (χ : ℝ) {obs : ℝ} (ho : 0 < obs) :
    obs/(flrwMilneEmission χ obs) = Real.exp χ := by
  unfold flrwMilneEmission
  rw [Real.exp_neg]
  field_simp [ho.ne', (Real.exp_pos χ).ne']

/-- At fixed positive comoving separation, actual Milne light-path integrals give the same
positive redshift at every positive receiving time, so its time derivative is zero.
Math Workspace anchor: h-d41789db705edfe2 -/
theorem flrw_milne_same_source_drift {χ obs : ℝ} (hχ : 0 < χ) (ho : 0 < obs) :
    let emit := flrwMilneEmission χ
    let z := flrwSameSourceRedshift id emit
    emit obs ∈ Ioo 0 obs ∧ (∫ t in emit obs..obs, t⁻¹) = χ ∧
      1+z obs = Real.exp χ ∧ 0 < z obs ∧ HasDerivAt z 0 obs := by
  let emit := flrwMilneEmission χ
  let z := flrwSameSourceRedshift id emit
  have hEm : 0 < emit obs := mul_pos ho (Real.exp_pos _)
  have hLt : emit obs < obs := by
    have hOne : Real.exp (-χ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hχ)
    exact mul_lt_of_lt_one_right ho hOne
  have hNoZero : (0 : ℝ) ∉ [[emit obs, obs]] := by
    rw [uIcc_of_le hLt.le]
    intro h
    exact hEm.not_ge h.1
  have hRatio : obs/(emit obs) = Real.exp χ := milne_same_source_ratio χ ho
  have hRed (q : ℝ) (hq : 0 < q) : z q = Real.exp χ - 1 := by
    change q/(emit q) - 1 = _
    rw [milne_same_source_ratio χ hq]
  have hZ : 1+z obs = Real.exp χ := by rw [hRed obs ho]; ring
  have hZPos : 0 < z obs := by
    rw [hRed obs ho]
    exact sub_pos.mpr (Real.one_lt_exp_iff.mpr hχ)
  have hNear : ∀ᶠ q in 𝓝 obs, 0 < q := Ioi_mem_nhds ho
  have hFix : z =ᶠ[𝓝 obs] fun _ => Real.exp χ - 1 :=
    hNear.mono (fun q hq => hRed q hq)
  refine ⟨⟨hEm, hLt⟩, ?_, hZ, hZPos, (hasDerivAt_const obs _).congr_of_eventuallyEq hFix⟩
  rw [integral_inv hNoZero, hRatio, Real.log_exp]

end MathLibrary.MathematicalRelativity
