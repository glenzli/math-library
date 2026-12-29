import MathLibrary.MathematicalRelativity.FLRWRedshiftDrift
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.DerivativeTest

/-! Local cosmographic coefficients and Taylor expansion of the fixed-epoch drift curve. -/

open Filter Set
open scoped Topology ContDiff

namespace MathLibrary.MathematicalRelativity

/-- The deceleration parameter from the actual first and second cosmic-time derivatives.
Math Workspace anchor: h-7a6e9e006345ea50 -/
noncomputable def flrwDeceleration (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(a t * deriv (deriv a) t) / (deriv a t)^2

/-- The jerk parameter from the actual third cosmic-time derivative.
Math Workspace anchor: h-7a6e9e006345ea50 -/
noncomputable def flrwJerk (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  a t^2 * deriv (deriv (deriv a)) t / (deriv a t)^3

/-- The cosmic-time derivative of the actual Hubble rate expressed through deceleration.
Math Workspace anchor: h-7a6e9e006345ea50 -/
theorem flrw_hubble_cosmic_derivative {a : ℝ → ℝ} {t : ℝ}
    (ha : a t ≠ 0) (hb : deriv a t ≠ 0)
    (hA : DifferentiableAt ℝ a t) (hB : DifferentiableAt ℝ (deriv a) t) :
    HasDerivAt (flrwCosmicHubble a)
      (-(1+flrwDeceleration a t)*(flrwCosmicHubble a t)^2) t := by
  convert hB.hasDerivAt.div hA.hasDerivAt ha using 1
  simp only [flrwCosmicHubble, flrwDeceleration]
  field_simp [ha, hb]
  ring

/-- The cosmic-time derivative of the actual deceleration in terms of the Hubble rate and jerk.
Math Workspace anchor: h-7a6e9e006345ea50 -/
theorem flrw_deceleration_cosmic_derivative {a : ℝ → ℝ} {t : ℝ}
    (ha : a t ≠ 0) (hb : deriv a t ≠ 0) (hA : DifferentiableAt ℝ a t)
    (hB : DifferentiableAt ℝ (deriv a) t) (hC : DifferentiableAt ℝ (deriv (deriv a)) t) :
    let q := flrwDeceleration a t
    let j := flrwJerk a t
    HasDerivAt (flrwDeceleration a) (flrwCosmicHubble a t*(q+2*q^2-j)) t := by
  convert (hA.hasDerivAt.mul hC.hasDerivAt).neg.div (hB.hasDerivAt.pow 2) (pow_ne_zero _ hb) using 1
  simp only [flrwCosmicHubble, flrwDeceleration, flrwJerk, Pi.neg_apply, Pi.mul_apply, Pi.pow_apply]
  field_simp [ha, hb]
  ring

private theorem flrw_local_cosmographic_time {a : ℝ → ℝ} {obs : ℝ}
    (hA : ContDiffAt ℝ 3 a obs) (hPos : 0 < a obs) (hExp : 0 < deriv a obs) :
    let z := flrwTemporalRedshift a obs
    ∃ K : ℝ → ℝ, K 0 = obs ∧ ContDiffAt ℝ 2 K 0 ∧
      (∀ᶠ r in 𝓝 0,
        z (K r) = r ∧ 0 < a (K r) ∧ 0 < deriv a (K r) ∧ ContDiffAt ℝ 3 a (K r) ∧
        0 < 1+r ∧ HasDerivAt K (-(1+r)*flrwCosmicHubble a (K r))⁻¹ r) := by
  let z := flrwTemporalRedshift a obs
  let H := flrwCosmicHubble a
  have hZ0 : z obs = 0 := by simp [z, flrwTemporalRedshift, div_self hPos.ne']
  have hAc : ContDiffAt ℝ 2 a obs := hA.of_le (by norm_num)
  have hZc : ContDiffAt ℝ 2 z obs :=
    (contDiffAt_const.div hAc hPos.ne').sub contDiffAt_const
  have hH : 0 < H obs := div_pos hExp hPos
  have hZd := flrw_temporal_redshift_derivative obs hPos (hA.differentiableAt (by norm_num))
  change HasDerivAt z (-(1+z obs)*H obs) obs at hZd
  rw [hZ0, add_zero, neg_one_mul] at hZd
  have hF := hZd.hasFDerivAt_equiv (neg_ne_zero.mpr hH.ne')
  let hn : ((2 : WithTop ℕ∞) ≠ 0) := by norm_num
  let K := hZc.localInverse hF hn
  have hKz : K (z obs) = obs := hZc.localInverse_apply_image hF hn
  have hK0 : K 0 = obs := hZ0 ▸ hKz
  have hKc : ContDiffAt ℝ 2 K 0 := hZ0 ▸ hZc.to_localInverse hF hn
  have hRight : ∀ᶠ r in 𝓝 0, z (K r) = r := by
    rw [← hZ0]
    exact (hZc.hasStrictFDerivAt' hF hn).eventually_right_inverse
  obtain ⟨U, hRightU, hU, hU0⟩ := eventually_nhds_iff.mp hRight
  have hKT : Tendsto K (𝓝 0) (𝓝 obs) := hK0 ▸ hKc.continuousAt.tendsto
  have hDerivCont : ContinuousAt (deriv a) obs :=
    (hA.derivWithin (m := 2) (by norm_num)).continuousAt
  have hPosNear : ∀ᶠ q in 𝓝 obs, 0 < a q := hA.continuousAt.tendsto.eventually (Ioi_mem_nhds hPos)
  have hExpNear : ∀ᶠ q in 𝓝 obs, 0 < deriv a q :=
    hDerivCont.tendsto.eventually (Ioi_mem_nhds hExp)
  have hAnear := hA.eventually (by norm_num : (3 : WithTop ℕ∞) ≠ ∞)
  have hKnear := hKc.eventually (by norm_num : (2 : WithTop ℕ∞) ≠ ∞)
  refine ⟨K, hK0, hKc, ?_⟩
  filter_upwards [hU.mem_nhds hU0, hKT.eventually hPosNear, hKT.eventually hExpNear,
    hKT.eventually hAnear, hKnear] with r hr hp he hSr hKr
  have hZr := hRightU r hr
  have hRpos : 0 < 1+r := by
    rw [← hZr]
    have ht : 1+z (K r) = a obs/a (K r) := by simp [z, flrwTemporalRedshift]
    rw [ht]
    exact div_pos hPos hp
  have hN : ∀ᶠ q in 𝓝 r, q ∈ U := hU.mem_nhds hr
  have hInv : z ∘ K =ᶠ[𝓝 r] id := hN.mono (fun q hq => hRightU q hq)
  have hZder := flrw_temporal_redshift_derivative obs hp (hSr.differentiableAt (by norm_num))
  change HasDerivAt z (-(1+z (K r))*H (K r)) (K r) at hZder
  rw [hZr] at hZder
  have hKr' := hKr.differentiableAt (by norm_num)
  have hEq := (hZder.comp r hKr'.hasDerivAt).deriv.symm.trans
    (((hasDerivAt_id r).congr_of_eventuallyEq hInv).deriv)
  have hDen : -(1+r)*H (K r) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hRpos.ne') (div_pos he hp).ne'
  have hDerK : deriv K r = (-(1+r)*H (K r))⁻¹ := by
    rw [← one_div]
    exact (eq_div_iff hDen).mpr (by simpa only [mul_comm] using hEq)
  refine ⟨hZr, hp, he, hSr, hRpos, ?_⟩
  rw [← hDerK]
  exact hKr'.hasDerivAt

private theorem redshift_cosmographic_rates {a K : ℝ → ℝ} {r : ℝ}
    (ha : 0 < a (K r)) (hb : 0 < deriv a (K r))
    (hA : ContDiffAt ℝ 3 a (K r)) (hr : 0 < 1+r)
    (hK : HasDerivAt K (-(1+r)*flrwCosmicHubble a (K r))⁻¹ r) :
    let Hz := flrwCosmicHubble a ∘ K
    let Qz := flrwDeceleration a ∘ K
    let Jz := flrwJerk a ∘ K
    HasDerivAt Hz ((1+Qz r)*Hz r/(1+r)) r ∧
      HasDerivAt Qz ((Jz r-Qz r-2*(Qz r)^2)/(1+r)) r := by
  have h1 := hA.derivWithin (m := 2) (by norm_num)
  have h2 := h1.derivWithin (m := 1) (by norm_num)
  have hA' := hA.differentiableAt (by norm_num)
  have hB' := h1.differentiableAt (by norm_num)
  have hC' := h2.differentiableAt (by norm_num)
  have hn : flrwCosmicHubble a (K r) ≠ 0 := (div_pos hb ha).ne'
  refine ⟨?_, ?_⟩
  · convert (flrw_hubble_cosmic_derivative ha.ne' hb.ne' hA' hB').comp r hK using 1
    simp only [Function.comp_apply]
    field_simp [hr.ne', hn]
  · convert (flrw_deceleration_cosmic_derivative ha.ne' hb.ne' hA' hB' hC').comp r hK using 1
    simp only [Function.comp_apply]
    field_simp [hr.ne', hn]
    ring

private theorem redshift_hubble_second {Hz Qz Jz : ℝ → ℝ} {r : ℝ} (hr : 0 < 1+r)
    (hH : HasDerivAt Hz ((1+Qz r)*Hz r/(1+r)) r)
    (hQ : HasDerivAt Qz ((Jz r-Qz r-2*(Qz r)^2)/(1+r)) r)
    (hRead : deriv Hz =ᶠ[𝓝 r] fun w => (1+Qz w)*Hz w/(1+w)) :
    HasDerivAt (deriv Hz) (Hz r*(Jz r-(Qz r)^2)/(1+r)^2) r := by
  have hShift : HasDerivAt (fun w : ℝ => 1+w) 1 r := (hasDerivAt_id r).const_add 1
  have h := (((hQ.const_add 1).mul hH).div hShift hr.ne').congr_of_eventuallyEq hRead
  convert h using 1
  simp only [Pi.mul_apply]
  field_simp [hr.ne']
  ring

private theorem second_order_taylor_at_zero {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) :
    (fun r => f r - (f 0 + deriv f 0*r + deriv (deriv f) 0*r^2/2)) =o[𝓝 0] fun r => r^2 := by
  obtain ⟨s, hs, hSmooth⟩ := hf.contDiffOn (m := 2) le_rfl (by norm_num)
  obtain ⟨ε, hε, hSub⟩ := Metric.mem_nhds_iff.mp hs
  let U := Metric.ball (0 : ℝ) ε
  have hU0 : (0 : ℝ) ∈ U := Metric.mem_ball_self hε
  have hUs : U ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds _ hε
  have hUsmooth : ContDiffOn ℝ 2 f U := hSmooth.mono hSub
  have hT := taylor_isLittleO (convex_ball (0 : ℝ) ε) hU0 hUsmooth
  rw [nhdsWithin_eq_nhds.2 hUs] at hT
  have hI1 : iteratedDerivWithin 1 f U 0 = deriv f 0 := by
    rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball hU0, iteratedDeriv_one]
  have hI2 : iteratedDerivWithin 2 f U 0 = deriv (deriv f) 0 := by
    rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball hU0]
    change iteratedDeriv (1+1) f 0 = _
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hPoly (r : ℝ) : taylorWithinEval f 2 U 0 r =
      f 0 + deriv f 0*r + deriv (deriv f) 0*r^2/2 := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hI1, hI2]
    norm_num [Nat.factorial, iteratedDerivWithin_zero, smul_eq_mul]
    ring
  change (fun r => f r - taylorWithinEval f 2 U 0 r) =o[𝓝 0] fun r => (r-0)^2 at hT
  have hh : (fun r => f r - taylorWithinEval f 2 U 0 r) =
      fun r => f r - (f 0 + deriv f 0*r + deriv (deriv f) 0*r^2/2) := by
    funext r
    rw [hPoly r]
  rw [hh] at hT
  simpa only [sub_zero] using hT

/-- The actual fixed-observation redshift drift curve has the textbook second-order
cosmographic expansion, with a genuine little-o remainder as positive redshift tends to zero.
Math Workspace anchor: h-7a6e9e006345ea50 -/
theorem flrw_cosmographic_redshift_expansion {a : ℝ → ℝ} {obs : ℝ}
    (hA : ContDiffAt ℝ 3 a obs) (ha : 0 < a obs) (hb : 0 < deriv a obs) :
    ∃ K : ℝ → ℝ, K 0 = obs ∧
      (∀ᶠ r in 𝓝 0, flrwTemporalRedshift a obs (K r) = r) ∧
      (∀ᶠ r in 𝓝[Ioi (0 : ℝ)] 0, K r < obs) ∧
      let H₀ := flrwCosmicHubble a obs
      let q₀ := flrwDeceleration a obs
      let j₀ := flrwJerk a obs
      let G := fun r : ℝ => (1+r)*H₀ - flrwCosmicHubble a (K r)
      (fun r => G r + H₀*q₀*r + H₀*(j₀-q₀^2)*r^2/2) =o[𝓝[Ioi (0 : ℝ)] 0] fun r => r^2 := by
  obtain ⟨K,hK0,hKc,hNear⟩ := flrw_local_cosmographic_time hA ha hb
  let Hz := flrwCosmicHubble a ∘ K
  let Qz := flrwDeceleration a ∘ K
  let Jz := flrwJerk a ∘ K
  let H₀ := flrwCosmicHubble a obs
  let q₀ := flrwDeceleration a obs
  let j₀ := flrwJerk a obs
  have hH0 : Hz 0 = H₀ := by change flrwCosmicHubble a (K 0) = _; rw [hK0]
  have hQ0 : Qz 0 = q₀ := by change flrwDeceleration a (K 0) = _; rw [hK0]
  have hJ0 : Jz 0 = j₀ := by change flrwJerk a (K 0) = _; rw [hK0]
  have hRates : ∀ᶠ r in 𝓝 0,
      ((HasDerivAt Hz ((1+Qz r)*Hz r/(1+r)) r) ∧
        (HasDerivAt Qz ((Jz r-Qz r-2*(Qz r)^2)/(1+r)) r)) :=
    hNear.mono (fun r ⟨_,hp,he,hs,hr,hd⟩ => redshift_cosmographic_rates hp he hs hr hd)
  have hRead : deriv Hz =ᶠ[𝓝 (0 : ℝ)] fun r => (1+Qz r)*Hz r/(1+r) :=
    hRates.mono (fun _ hd => hd.1.deriv)
  have hFirst := hRates.self_of_nhds
  have hSecond := redshift_hubble_second (by norm_num : 0 < (1 : ℝ)+0) hFirst.1 hFirst.2 hRead
  have hH1 : deriv Hz 0 = (1+q₀)*H₀ := by
    rw [hFirst.1.deriv, hQ0, hH0, add_zero, div_one]
  have hH2 : deriv (deriv Hz) 0 = H₀*(j₀-q₀^2) := by
    rw [hSecond.deriv, hH0, hQ0, hJ0]
    norm_num
  have hSc : ContDiffAt ℝ 2 (flrwCosmicHubble a) obs :=
    (hA.derivWithin (m := 2) (by norm_num)).div (hA.of_le (by norm_num)) ha.ne'
  have hHzc : ContDiffAt ℝ 2 Hz 0 := (hK0.symm ▸ hSc).comp 0 hKc
  have hExpansion := second_order_taylor_at_zero hHzc
  rw [hH0, hH1, hH2] at hExpansion
  have hKDer := hNear.self_of_nhds.2.2.2.2.2
  have hNeg : deriv (fun r => K r - obs) 0 < 0 := by
    rw [(hKDer.sub_const obs).deriv, hK0, add_zero, neg_one_mul]
    exact inv_lt_zero.mpr (neg_lt_zero.mpr (div_pos hb ha))
  have hSign := eventually_nhdsWithin_sign_eq_of_deriv_neg hNeg (show K 0-obs = 0 by rw [hK0, sub_self])
  have hPast : ∀ᶠ r in 𝓝[Ioi (0 : ℝ)] 0, K r < obs := by
    have hPos : ∀ᶠ r in 𝓝[Ioi (0 : ℝ)] 0, 0 < r := self_mem_nhdsWithin
    filter_upwards [hSign.filter_mono nhdsWithin_le_nhds, hPos] with r hr hp
    exact sub_neg.mp (sign_eq_neg_one_iff.mp (hr.trans (sign_neg (sub_neg.mpr hp))))
  refine ⟨K, hK0, hNear.mono (fun _ hr => hr.1), hPast, ?_⟩
  have hResult := hExpansion.neg_left.mono (nhdsWithin_le_nhds : 𝓝[Ioi (0 : ℝ)] 0 ≤ 𝓝 0)
  convert hResult using 1
  funext r
  change (1+r)*H₀-Hz r + H₀*q₀*r + H₀*(j₀-q₀^2)*r^2/2 = _
  ring

private theorem two_right_asymptotic_coefficients {A B : ℝ}
    (h : (fun r : ℝ => A*r+B*r^2) =o[𝓝[Ioi (0 : ℝ)] 0] fun r => r^2) :
    A = 0 ∧ B = 0 := by
  let N := 𝓝[Ioi (0 : ℝ)] 0
  have hp : ∀ᶠ r in N, 0 < r := self_mem_nhdsWithin
  have hDen : ∀ᶠ r in N, r^2 = 0 → A*r+B*r^2 = 0 :=
    hp.mono (fun _ hPos hZ => False.elim ((pow_pos hPos 2).ne' hZ))
  have ht : Tendsto (fun r : ℝ => (A*r+B*r^2)/r^2) N (𝓝 0) :=
    (Asymptotics.isLittleO_iff_tendsto' hDen).mp h
  have h0 : Tendsto (fun r : ℝ => r) N (𝓝 0) := nhdsWithin_le_nhds
  have hAcalc : Tendsto (fun r : ℝ => A+B*r) N (𝓝 0) := by
    have hm := (ht.mul h0).congr' (show (fun r : ℝ => (A*r+B*r^2)/r^2*r) =ᶠ[N] fun r => A+B*r from by
      filter_upwards [hp] with r hr
      field_simp [hr.ne'])
    simpa only [mul_zero] using hm
  have hAlim : Tendsto (fun r : ℝ => A+B*r) N (𝓝 A) := by
    have hConst : Tendsto (fun _ : ℝ => A) N (𝓝 A) := tendsto_const_nhds
    simpa only [mul_zero, add_zero] using hConst.add (h0.const_mul B)
  have hA : A = 0 := tendsto_nhds_unique hAlim hAcalc
  have hBcalc : Tendsto (fun _ : ℝ => B) N (𝓝 0) := ht.congr' (by
    filter_upwards [hp] with r hr
    rw [hA, zero_mul, zero_add, mul_div_cancel_right₀ B (pow_ne_zero _ hr.ne')])
  exact ⟨hA, tendsto_nhds_unique tendsto_const_nhds hBcalc⟩

/-- Comparing the displayed right-hand Taylor coefficients of the same fixed-epoch drift
requires deceleration −1/4 and jerk 13/16. The first expansion comes from the actual FLRW law.
Math Workspace anchor: h-2bb6e163355f6fe5 -/
theorem flrw_cosmographic_coefficients_readout {G : ℝ → ℝ} {H₀ q₀ j₀ : ℝ} (hH : 0 < H₀)
    (law : (fun r => G r + H₀*q₀*r + H₀*(j₀-q₀^2)*r^2/2) =o[𝓝[Ioi (0 : ℝ)] 0] fun r => r^2)
    (observed : (fun r => G r - H₀*(r/4-3*r^2/8)) =o[𝓝[Ioi (0 : ℝ)] 0] fun r => r^2) :
    q₀ = -(1/4) ∧ j₀ = 13/16 := by
  have hPoly : (fun r : ℝ => (H₀*(q₀+1/4))*r + (H₀*((j₀-q₀^2)/2-3/8))*r^2)
      =o[𝓝[Ioi (0 : ℝ)] 0] fun r => r^2 := by
    convert law.sub observed using 1
    funext r
    ring
  obtain ⟨hq, hj⟩ := two_right_asymptotic_coefficients hPoly
  have hq' : q₀ = -(1/4) := by
    have h := (mul_eq_zero.mp hq).resolve_left hH.ne'
    linarith
  have hj' : (j₀-q₀^2)/2-3/8 = 0 := (mul_eq_zero.mp hj).resolve_left hH.ne'
  rw [hq'] at hj'
  exact ⟨hq', by linarith⟩

/-- The measured Taylor coefficients concern the actual family of sources labeled by local
redshift at one observation epoch, with the Hubble scale, deceleration and jerk at that epoch.
Math Workspace anchor: h-2bb6e163355f6fe5 -/
theorem flrw_cosmographic_coefficients_at_fixed_epoch {a : ℝ → ℝ} {obs : ℝ}
    (hA : ContDiffAt ℝ 3 a obs) (ha : 0 < a obs) (hb : 0 < deriv a obs) :
    ∃ K : ℝ → ℝ, K 0 = obs ∧
      (∀ᶠ r in 𝓝 0, flrwTemporalRedshift a obs (K r) = r) ∧
      (∀ᶠ r in 𝓝[Ioi (0 : ℝ)] 0, K r < obs) ∧
      let H₀ := flrwCosmicHubble a obs
      let G := fun r : ℝ => (1+r)*H₀-flrwCosmicHubble a (K r)
      ((fun r => G r - H₀*(r/4-3*r^2/8)) =o[𝓝[Ioi (0 : ℝ)] 0] fun r => r^2) →
        flrwDeceleration a obs = -(1/4) ∧ flrwJerk a obs = 13/16 := by
  obtain ⟨K, hK, hInv, hPast, hLaw⟩ := flrw_cosmographic_redshift_expansion hA ha hb
  exact ⟨K, hK, hInv, hPast, fun hObs => flrw_cosmographic_coefficients_readout (div_pos hb ha) hLaw hObs⟩

end MathLibrary.MathematicalRelativity
