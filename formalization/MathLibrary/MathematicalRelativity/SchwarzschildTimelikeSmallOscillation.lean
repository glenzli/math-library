import MathLibrary.MathematicalRelativity.SchwarzschildTimelikeWellChart
import MathLibrary.MathematicalRelativity.SchwarzschildTimelikeRadialEscape
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Actual turning-point oscillations near a stable timelike circle -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Interval

/-- The finite whole-cycle quadrature for a given rate in affine time.
Math Workspace anchor: h-816d7f373ad9519c -/
def SchwarzschildTimelikeWellChart.cycleIntegral {M R ℓ : ℝ}
    (c : SchwarzschildTimelikeWellChart M R ℓ) (amplitude : ℝ) (rate : ℝ → ℝ) : ℝ :=
  ∫ θ in -(Real.pi / 2)..(Real.pi + Real.pi / 2),
    rate (c.radius (amplitude * Real.sin θ)) / c.speed (amplitude * Real.sin θ)

/-- One actual radial cycle, with the inner turning point at affine time zero.
Math Workspace anchor: h-816d7f373ad9519c -/
structure SchwarzschildTimelikeRadialCycle (M e ℓ inner outer : ℝ) where
  orbit : SchwarzschildEquatorialCurve
  outerTime : ℝ
  period : ℝ
  outer_pos : 0 < outerTime
  outer_lt_period : outerTime < period
  inner_lt_outer : inner < outer
  future : 0 < e
  contained : ∀ s ∈ Icc 0 period, orbit.radius s ∈ Icc inner outer
  geometric : ∀ s ∈ Icc 0 period,
    IsSchwarzschildEquatorialAffineAt M orbit s ∧
    schwarzschildEquatorialMetric M (orbit.radius s) (orbit.tangent s) (orbit.tangent s) = 1 ∧
    schwarzschildEquatorialEnergy M orbit s = e ∧ schwarzschildEquatorialAngularMomentum orbit s = ℓ
  at_turns : orbit.radius 0 = inner ∧ orbit.radius outerTime = outer ∧ orbit.radius period = inner
  resting : deriv orbit.radius 0 = 0 ∧ deriv orbit.radius outerTime = 0 ∧ deriv orbit.radius period = 0
  outward : ∀ s ∈ Ioo 0 outerTime, 0 < deriv orbit.radius s
  inward : ∀ s ∈ Ioo outerTime period, deriv orbit.radius s < 0

/-- The sinusoidal phase in the signed square-root well gives a genuine
future timelike orbit between consecutive periapses. Both the azimuth and
the exterior clock advance by their exact, regularized cycle integrals.
Math Workspace anchor: h-816d7f373ad9519c -/
theorem schwarzschild_timelike_well_oscillation {M R ℓ amplitude : ℝ} (hM : 0 < M)
    (c : SchwarzschildTimelikeWellChart M R ℓ) (hAmplitude : 0 < amplitude)
    (hSmall : amplitude < c.reach) :
    let e := Real.sqrt (schwarzschildEffectivePotential M 1 ℓ R + amplitude ^ 2)
    ∃ orbit : SchwarzschildTimelikeRadialCycle M e ℓ (c.radius (-amplitude)) (c.radius amplitude),
      orbit.period = c.cycleIntegral amplitude (fun _ => 1) ∧
      orbit.orbit.azimuth orbit.period - orbit.orbit.azimuth 0 =
        c.cycleIntegral amplitude (fun r => ℓ / r ^ 2) ∧
      orbit.orbit.time orbit.period - orbit.orbit.time 0 =
        c.cycleIntegral amplitude (fun r => e / schwarzschildF (2 * M) r) := by
  intro e
  let θa := -(Real.pi / 2)
  let θb := Real.pi / 2
  let θc := Real.pi + Real.pi / 2
  let q := fun θ => amplitude * Real.sin θ
  let radius := c.radius ∘ q
  let speed := c.speed ∘ q
  let clock := schwarzschildNullAffineClock speed θc
  let X := schwarzschildNullQuadratureCurve M e ℓ θc radius speed univ
  have hc0 : (0 : ℝ) ∈ Metric.ball 0 c.reach := Metric.mem_ball_self c.reach_pos
  have hR := c.radius_zero ▸ c.exterior 0 hc0
  have hPotential : 0 < schwarzschildEffectivePotential M 1 ℓ R :=
    mul_pos (schwarzschild_equatorial_F_pos hM hR) (by positivity)
  have hE : e ^ 2 = schwarzschildEffectivePotential M 1 ℓ R + amplitude ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hQ (θ : ℝ) : q θ ∈ Metric.ball 0 c.reach := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    apply lt_of_le_of_lt _ hSmall
    dsimp [q]
    rw [abs_mul, abs_of_pos hAmplitude]
    exact mul_le_of_le_one_right hAmplitude.le (Real.abs_sin_le_one θ)
  have hRpos (θ : ℝ) : 2 * M < radius θ := c.exterior _ (hQ θ)
  have hSpeed (θ : ℝ) : 0 < speed θ := c.speed_pos _ (hQ θ)
  have hSpeedCont : Continuous speed :=
    c.speed_continuous.comp_continuous (continuous_const.mul Real.continuous_sin) hQ
  have hRadiusDeriv (θ : ℝ) : HasDerivAt radius (amplitude * Real.cos θ / speed θ) θ := by
    have h := (c.derivative _ (hQ θ)).comp θ ((Real.hasDerivAt_sin θ).const_mul amplitude)
    simpa only [speed,Function.comp_apply,div_eq_mul_inv,mul_comm] using h
  have hRadiusCont : Continuous radius := continuous_iff_continuousAt.2
    (fun θ => (hRadiusDeriv θ).continuousAt)
  have hVelocity (θ : ℝ) : (-speed θ) * deriv radius θ = -amplitude * Real.cos θ := by
    rw [(hRadiusDeriv θ).deriv]
    field_simp [(hSpeed θ).ne']
  have hRadEnergy (θ : ℝ) : ((-speed θ) * deriv radius θ) ^ 2 +
      schwarzschildEffectivePotential M 1 ℓ (radius θ) = e ^ 2 := by
    change ((-speed θ) * deriv radius θ) ^ 2 +
      schwarzschildEffectivePotential M 1 ℓ (c.radius (q θ)) = e ^ 2
    rw [hVelocity,hE,c.potential _ (hQ θ)]
    dsimp [q]
    have hTrig := congrArg (fun x => amplitude ^ 2 * x) (Real.sin_sq_add_cos_sq θ)
    change amplitude ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) = amplitude ^ 2 * 1 at hTrig
    nlinarith only [hTrig]
  have hRadAcc (θ : ℝ) : HasDerivAt (fun u => (-speed u) * deriv radius u)
      (deriv (schwarzschildEffectivePotential M 1 ℓ) (radius θ) / (2 * speed θ)) θ := by
    simp_rw [hVelocity]
    change HasDerivAt (fun u => -amplitude * Real.cos u)
      (deriv (schwarzschildEffectivePotential M 1 ℓ) (c.radius (q θ)) / (2 * speed θ)) θ
    rw [c.force _ (hQ θ)]
    have hd := (Real.hasDerivAt_cos θ).const_mul (-amplitude)
    convert hd using 1
    dsimp [q, speed]
    have hg := (hSpeed θ).ne'
    change c.speed (amplitude * Real.sin θ) ≠ 0 at hg
    field_simp [hg]
  have hGeo := schwarzschild_equatorial_quadrature_geodesic (κ := 1) (q₀ := θc) (e := e) (ℓ := ℓ) hM
    isOpen_univ (convex_univ : Convex ℝ (univ : Set ℝ)) isOpen_univ convex_univ
    (Subset.rfl : (univ : Set ℝ) ⊆ univ) (mem_univ θc) hRadiusCont.measurable hSpeedCont.measurable
    hSpeedCont.continuousOn (fun θ _ => hSpeed θ) (fun θ _ => hRpos θ)
    (fun θ _ => (hRadiusDeriv θ).differentiableAt) (fun θ _ => hRadEnergy θ) (fun θ _ => hRadAcc θ)
  have hClock := schwarzschild_null_affine_clock_inverse (q₀ := θc) isOpen_univ
    (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ θc) hSpeedCont.measurable
    hSpeedCont.continuousOn (fun θ _ => hSpeed θ)
  have hClock0 : clock θc = 0 := hClock.1
  have hAnti : StrictAnti clock := fun u v h => hClock.2.2.1 (mem_univ u) (mem_univ v) h
  have hBackward {u v : ℝ} (h : clock u < clock v) : v < u := by
    by_contra! hle
    exact (not_lt_of_ge (hAnti.antitone hle)) h
  have hOrder1 : θa < θb := by dsimp [θa,θb]; linarith [Real.pi_pos]
  have hOrder2 : θb < θc := by dsimp [θb,θc]; linarith [Real.pi_pos]
  have hClockPos : 0 < clock θb := hClock0 ▸ hAnti hOrder2
  have hClockOrder : clock θb < clock θa := hAnti hOrder1
  have hClockCont : Continuous clock := by
    have hInv : Continuous (fun θ => (speed θ)⁻¹) := hSpeedCont.inv₀ (fun θ => (hSpeed θ).ne')
    exact (intervalIntegral.continuous_primitive hInv.intervalIntegrable θc).neg
  have hCover (s : ℝ) (hs : s ∈ Icc 0 (clock θa)) :
      ∃ θ ∈ Icc θa θc, clock θ = s := by
    apply intermediate_value_Icc' (hOrder1.trans hOrder2).le hClockCont.continuousOn
    rwa [hClock0]
  have hQa : q θa = -amplitude := by simp [q,θa,Real.sin_neg, Real.sin_pi_div_two]
  have hQb : q θb = amplitude := by simp [q,θb,Real.sin_pi_div_two]
  have hQc : q θc = -amplitude := by
    simp [q,θc, add_comm Real.pi, Real.sin_add_pi,Real.sin_pi_div_two]
  have hCos (θ : ℝ) (hθ : θ = θa ∨ θ = θb ∨ θ = θc) : Real.cos θ = 0 := by
    rcases hθ with rfl | rfl | rfl
    · simp [θa,Real.cos_neg,Real.cos_pi_div_two]
    · simp [θb,Real.cos_pi_div_two]
    · simp [θc,add_comm Real.pi,Real.cos_add_pi,Real.cos_pi_div_two]
  have hMono : StrictMonoOn c.radius (Metric.ball 0 c.reach) := by
    apply strictMonoOn_of_deriv_pos (convex_ball _ _)
    · exact fun u hu => (c.derivative u hu).continuousAt.continuousWithinAt
    · intro u hu
      have h := interior_subset hu
      rw [(c.derivative u h).deriv]
      exact inv_pos.mpr (c.speed_pos u h)
  have hAtRadius (θ : ℝ) : X.radius (clock θ) = c.radius (q θ) := (hGeo θ (mem_univ θ)).1
  have hActualVelocity (θ : ℝ) : deriv X.radius (clock θ) = -amplitude * Real.cos θ :=
    (hGeo θ (mem_univ θ)).2.1.deriv.trans (hVelocity θ)
  have hInnerOuter : c.radius (-amplitude) < c.radius amplitude :=
    hMono (hQa ▸ hQ θa) (hQb ▸ hQ θb) (by linarith)
  let cycle : SchwarzschildTimelikeRadialCycle M e ℓ (c.radius (-amplitude)) (c.radius amplitude) := {
    orbit := X
    outerTime := clock θb
    period := clock θa
    outer_pos := hClockPos
    outer_lt_period := hClockOrder
    inner_lt_outer := hInnerOuter
    future := Real.sqrt_pos.mpr (by positivity)
    contained := by
      intro s hs
      obtain ⟨θ,_,rfl⟩ := hCover s hs
      rw [hAtRadius]
      have hS := abs_le.mp (Real.abs_sin_le_one θ)
      have hLo : -amplitude ≤ q θ := by
        simpa [q] using mul_le_mul_of_nonneg_left hS.1 hAmplitude.le
      have hHi : q θ ≤ amplitude := by
        simpa [q] using mul_le_mul_of_nonneg_left hS.2 hAmplitude.le
      exact ⟨hMono.monotoneOn (hQa ▸ hQ θa) (hQ θ) hLo,
        hMono.monotoneOn (hQ θ) (hQb ▸ hQ θb) hHi⟩
    geometric := by
      intro s hs
      obtain ⟨θ,_,rfl⟩ := hCover s hs
      exact (hGeo θ (mem_univ θ)).2.2
    at_turns := by
      simpa only [hClock0,hQc,hQb,hQa] using And.intro (hAtRadius θc)
        (And.intro (hAtRadius θb) (hAtRadius θa))
    resting := by
      simpa only [hClock0,hCos θa (Or.inl rfl),hCos θb (Or.inr (Or.inl rfl)),
        hCos θc (Or.inr (Or.inr rfl)),mul_zero] using And.intro (hActualVelocity θc)
        (And.intro (hActualVelocity θb) (hActualVelocity θa))
    outward := by
      intro s hs
      obtain ⟨θ,_,rfl⟩ := hCover s ⟨hs.1.le, (hs.2.trans hClockOrder).le⟩
      have hLow : θb < θ := hBackward hs.2
      have hHigh : θ < θc := hBackward (hClock0.symm ▸ hs.1)
      rw [hActualVelocity]
      exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hAmplitude)
        (Real.cos_neg_of_pi_div_two_lt_of_lt hLow hHigh)
    inward := by
      intro s hs
      obtain ⟨θ,_,rfl⟩ := hCover s ⟨(hClockPos.trans hs.1).le,hs.2.le⟩
      have hLow : θa < θ := hBackward hs.2
      have hHigh : θ < θb := hBackward hs.1
      rw [hActualVelocity]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hAmplitude)
        (Real.cos_pos_of_mem_Ioo ⟨hLow,hHigh⟩)
  }
  have hInverse (θ : ℝ) : Function.invFunOn clock univ (clock θ) = θ :=
    (hClock.2.2.2 θ (mem_univ θ)).1
  refine ⟨cycle,?_,?_,?_⟩
  · change clock θa = _
    unfold clock schwarzschildNullAffineClock SchwarzschildTimelikeWellChart.cycleIntegral
    rw [intervalIntegral.integral_symm]
    simp [θa,θc,speed,q,one_div]
  · change X.azimuth (clock θa) - X.azimuth 0 = _
    rw [← hClock0]
    change (-(∫ u in θc..Function.invFunOn clock univ (clock θa), (ℓ / radius u ^ 2) / speed u)) -
      (-(∫ u in θc..Function.invFunOn clock univ (clock θc), (ℓ / radius u ^ 2) / speed u)) = _
    rw [hInverse,hInverse,intervalIntegral.integral_same,neg_zero,sub_zero,intervalIntegral.integral_symm]
    simp [SchwarzschildTimelikeWellChart.cycleIntegral,θa,θc,radius,speed,q]
  · change X.time (clock θa) - X.time 0 = _
    rw [← hClock0]
    change (-(∫ u in θc..Function.invFunOn clock univ (clock θa),
      (e / schwarzschildF (2 * M) (radius u)) / speed u)) -
      (-(∫ u in θc..Function.invFunOn clock univ (clock θc),
        (e / schwarzschildF (2 * M) (radius u)) / speed u)) = _
    rw [hInverse,hInverse,intervalIntegral.integral_same,neg_zero,sub_zero,intervalIntegral.integral_symm]
    simp [SchwarzschildTimelikeWellChart.cycleIntegral,θa,θc,radius,speed,q]

end

end MathLibrary.MathematicalRelativity
