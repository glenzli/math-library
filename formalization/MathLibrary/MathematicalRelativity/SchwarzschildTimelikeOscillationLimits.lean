import MathLibrary.MathematicalRelativity.SchwarzschildTimelikeSmallOscillation
import MathLibrary.MathematicalRelativity.SchwarzschildTimelikeFrequencies
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-! # Actual small-amplitude apsidal and coordinate-time limits -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Interval

/-- The sine substitution removes the turning-point singularity. The
regularized cycle integrand converges uniformly in the whole angular phase,
and its definite integral converges to the interval width times its limit.
Math Workspace anchor: h-816d7f373ad9519c -/
theorem SchwarzschildTimelikeWellChart.cycle_integrand_and_integral_limits {M R ℓ : ℝ}
    (c : SchwarzschildTimelikeWellChart M R ℓ) (weight rate : ℝ → ℝ)
    (hWeight : ContinuousAt weight 0) (hRate : ContinuousOn rate (Ioi (2 * M))) :
    let limit := weight 0 * rate R / c.speed 0
    (∀ ε > 0, ∀ᶠ a in 𝓝 (0 : ℝ), ∀ θ : ℝ,
      dist (weight a * rate (c.radius (a * Real.sin θ)) / c.speed (a * Real.sin θ)) limit < ε) ∧
    Tendsto (fun a => c.cycleIntegral a (fun r => weight a * rate r)) (𝓝 0)
      (𝓝 (2 * Real.pi * limit)) := by
  intro limit
  let f := fun (p : ℝ × ℝ) => weight p.1 * rate (c.radius p.2) / c.speed p.2
  let lower := -(Real.pi / 2)
  let upper := Real.pi + Real.pi / 2
  have h0 : (0 : ℝ) ∈ Metric.ball 0 c.reach := Metric.mem_ball_self c.reach_pos
  have hRadius : ContinuousOn c.radius (Metric.ball 0 c.reach) :=
    fun u hu => (c.derivative u hu).continuousAt.continuousWithinAt
  have hRateComp : ContinuousOn (rate ∘ c.radius) (Metric.ball 0 c.reach) :=
    hRate.comp hRadius c.exterior
  have hS0 : ContinuousAt c.speed 0 :=
    (c.speed_continuous 0 h0).continuousAt (Metric.ball_mem_nhds 0 c.reach_pos)
  have hRC0 : ContinuousAt (rate ∘ c.radius) 0 :=
    (hRateComp 0 h0).continuousAt (Metric.ball_mem_nhds 0 c.reach_pos)
  have hf₁ : ContinuousAt (Prod.fst : ℝ × ℝ → ℝ) (0,0) := continuous_fst.continuousAt
  have hf₂ : ContinuousAt (Prod.snd : ℝ × ℝ → ℝ) (0,0) := continuous_snd.continuousAt
  have hW : ContinuousAt (fun p : ℝ × ℝ => weight p.1) (0,0) := hWeight.comp_of_eq hf₁ rfl
  have hRC : ContinuousAt (fun p : ℝ × ℝ => rate (c.radius p.2)) (0,0) := hRC0.comp_of_eq hf₂ rfl
  have hSC : ContinuousAt (fun p : ℝ × ℝ => c.speed p.2) (0,0) := hS0.comp_of_eq hf₂ rfl
  have hF0 : ContinuousAt f (0,0) := (hW.mul hRC).div hSC (c.speed_pos 0 h0).ne'
  have hFVal : f (0,0) = limit := by simp [f,limit,c.radius_zero]
  have hAmpBound (a θ : ℝ) : |a * Real.sin θ| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg a) (Real.abs_sin_le_one θ)
  have hUniform (ε : ℝ) (hε : 0 < ε) : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ θ : ℝ,
      dist (f (a, a * Real.sin θ)) limit < ε := by
    obtain ⟨δ,hδ,hNear⟩ := Metric.continuousAt_iff.1 hF0 ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with a ha
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at ha
    intro θ
    rw [← hFVal]
    apply hNear
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,max_lt_iff]
    exact ⟨ha,(hAmpBound a θ).trans_lt ha⟩
  refine ⟨hUniform,?_⟩
  refine Metric.tendsto_nhds.2 (fun ε hε => ?_)
  let B := |upper - lower|
  let C := ε / (B + 1)
  have hB : 0 ≤ B := abs_nonneg _
  have hC : 0 < C := by dsimp [C]; positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) c.reach_pos, hUniform C hC] with a ha hBound
  have hQ (θ : ℝ) : a * Real.sin θ ∈ Metric.ball 0 c.reach := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at ha ⊢
    exact (hAmpBound a θ).trans_lt ha
  have hComp : Continuous (fun θ => rate (c.radius (a * Real.sin θ))) :=
    hRateComp.comp_continuous (continuous_const.mul Real.continuous_sin) hQ
  have hSpeeds : Continuous (fun θ => c.speed (a * Real.sin θ)) :=
    c.speed_continuous.comp_continuous (continuous_const.mul Real.continuous_sin) hQ
  have hCont : Continuous (fun θ => f (a, a * Real.sin θ)) := by
    change Continuous (fun θ => weight a * rate (c.radius (a * Real.sin θ)) / c.speed (a * Real.sin θ))
    have hMul : Continuous (fun θ => weight a * rate (c.radius (a * Real.sin θ))) :=
      continuous_const.mul hComp
    exact hMul.div hSpeeds (fun θ => (c.speed_pos _ (hQ θ)).ne')
  have hWidth : upper - lower = 2 * Real.pi := by dsimp [upper,lower]; ring
  have hIntegralSub : c.cycleIntegral a (fun r => weight a * rate r) - 2 * Real.pi * limit =
      ∫ θ in lower..upper, f (a, a * Real.sin θ) - limit := by
    rw [intervalIntegral.integral_sub (hCont.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, hWidth, smul_eq_mul]
    rfl
  rw [Real.dist_eq,hIntegralSub,← Real.norm_eq_abs]
  have hNorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun θ => f (a, a * Real.sin θ) - limit) (a := lower) (b := upper) (C := C) (by
      intro θ _
      rw [Real.norm_eq_abs,← Real.dist_eq]
      exact (hBound θ).le)
  apply hNorm.trans_lt
  have hMul : C * (B + 1) = ε := div_mul_cancel₀ _ (by positivity)
  change C * B < ε
  linarith only [hC,show C * B + C = ε by simpa only [mul_add,mul_one] using hMul]

/-- The exact total unwrapped azimuth and its excess over one revolution
converge for the actual timelike cycles of the fixed angular momentum.
Math Workspace anchor: h-816d7f373ad9519c -/
theorem schwarzschild_timelike_apsidal_limit {M R e ℓ : ℝ} (c : SchwarzschildTimelikeWellChart M R ℓ)
    (hM : 0 < M) (hR : 6 * M < R) (he : 0 < e) (hℓ : 0 < ℓ)
    (hStationary : deriv (schwarzschildEffectivePotential M 1 ℓ) R = 0)
    (hEnergy : schwarzschildEffectivePotential M 1 ℓ R = e ^ 2) :
    let rate := fun r : ℝ => ℓ / r ^ 2
    let k := (Real.sqrt (1 - 6 * M / R))⁻¹
    Tendsto (fun a => c.cycleIntegral a rate) (𝓝 0) (𝓝 (2 * Real.pi * k)) ∧
      Tendsto (fun a => c.cycleIntegral a rate - 2 * Real.pi) (𝓝 0)
        (𝓝 (2 * Real.pi * (k - 1))) := by
  intro rate k
  have hRate : ContinuousOn rate (Ioi (2 * M)) := by
    apply continuousOn_const.div (continuous_id.continuousOn.pow 2)
    exact fun r hr => pow_ne_zero 2 ((show 0 < 2 * M by positivity).trans hr).ne'
  have hω := (schwarzschild_timelike_circular_frequencies hM he hℓ hR hStationary hEnergy).2.1
  change Real.sqrt (deriv (deriv (schwarzschildEffectivePotential M 1 ℓ)) R / 2) /
    (ℓ / R ^ 2) = _ at hω
  have hLimit : rate R / c.speed 0 = k := by
    rw [← inv_div,c.speed_zero]
    change (Real.sqrt (deriv (deriv (schwarzschildEffectivePotential M 1 ℓ)) R / 2) /
      (ℓ / R ^ 2))⁻¹ = _
    rw [hω]
  have h := (c.cycle_integrand_and_integral_limits (fun _ => 1) rate continuousAt_const hRate).2
  simp only [one_mul,hLimit] at h
  refine ⟨h,?_⟩
  have hConst : Tendsto (fun _ : ℝ => 2 * Real.pi) (𝓝 0) (𝓝 (2 * Real.pi)) := tendsto_const_nhds
  have hs := h.sub hConst
  have hExcess : 2 * Real.pi * k - 2 * Real.pi = 2 * Real.pi * (k - 1) := by ring
  simpa only [hExcess] using hs

/-- In the same turning-point integral, the clock rate is the conserved
energy divided by F. Both its phase integrand and its actual cycle
increment have the stated coordinate-time limits.
Math Workspace anchor: h-ee7bfacd3d85f4c3 -/
theorem schwarzschild_timelike_coordinate_period_limit {M R e ℓ : ℝ}
    (c : SchwarzschildTimelikeWellChart M R ℓ) (hM : 0 < M) (hR : 6 * M < R)
    (he : 0 < e) (hℓ : 0 < ℓ)
    (hStationary : deriv (schwarzschildEffectivePotential M 1 ℓ) R = 0)
    (hEnergy : schwarzschildEffectivePotential M 1 ℓ R = e ^ 2) :
    let energy := fun a : ℝ => Real.sqrt (schwarzschildEffectivePotential M 1 ℓ R + a ^ 2)
    let Ω := Real.sqrt (M / R ^ 3) * Real.sqrt (1 - 6 * M / R)
    (∀ ε > 0, ∀ᶠ a in 𝓝 (0 : ℝ), ∀ θ : ℝ,
      dist ((energy a / schwarzschildF (2 * M) (c.radius (a * Real.sin θ))) /
        c.speed (a * Real.sin θ)) (e / (schwarzschildF (2 * M) R * c.speed 0)) < ε) ∧
    Tendsto (fun a => c.cycleIntegral a (fun r => energy a / schwarzschildF (2 * M) r))
      (𝓝 0) (𝓝 (2 * Real.pi / Ω)) := by
  intro energy Ω
  let rate := fun r => (schwarzschildF (2 * M) r)⁻¹
  have hEnergy0 : energy 0 = e := by
    dsimp [energy]
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero,hEnergy,Real.sqrt_sq he.le]
  have hWeight : ContinuousAt energy 0 := by
    dsimp [energy]
    exact Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add (continuousAt_id.pow 2))
  have hF : ContinuousOn (schwarzschildF (2 * M)) (Ioi (2 * M)) := by
    unfold schwarzschildF
    exact continuousOn_const.sub (continuousOn_const.div continuous_id.continuousOn
      (fun r hr => ((show 0 < 2 * M by positivity).trans hr).ne'))
  have hRate : ContinuousOn rate (Ioi (2 * M)) := hF.inv₀
    (fun _ hr => (schwarzschild_equatorial_F_pos hM hr).ne')
  obtain ⟨hUniform,hInt⟩ := c.cycle_integrand_and_integral_limits energy rate hWeight hRate
  have hClock := (schwarzschild_timelike_circular_frequencies hM he hℓ hR hStationary hEnergy).2.2.2
  change schwarzschildF (2 * M) R / e *
    Real.sqrt (deriv (deriv (schwarzschildEffectivePotential M 1 ℓ)) R / 2) = Ω at hClock
  rw [← c.speed_zero] at hClock
  have hR2 : 2 * M < R := by linarith
  have hFd := (schwarzschild_equatorial_F_pos hM hR2).ne'
  have hPos := c.speed_pos 0 (Metric.mem_ball_self c.reach_pos)
  have hLimit : energy 0 * rate R / c.speed 0 = e / (schwarzschildF (2 * M) R * c.speed 0) := by
    rw [hEnergy0]
    dsimp [rate]
    rw [div_mul_eq_div_div,div_eq_mul_inv e (schwarzschildF (2 * M) R)]
  have hCycleValue : 2 * Real.pi * (energy 0 * rate R / c.speed 0) = 2 * Real.pi / Ω := by
    rw [hLimit,← hClock]
    field_simp [hFd,hPos.ne',he.ne']
  refine ⟨?_,?_⟩
  · simpa only [hLimit,rate,div_eq_mul_inv] using hUniform
  · rw [hCycleValue] at hInt
    simpa only [rate,div_eq_mul_inv] using hInt

/-- At eight masses the unwrapped angle tends to two revolutions while its
excess tends to one. The limiting direction agrees modulo a full revolution,
and the radial coordinate-time frequency is strictly smaller.
Math Workspace anchor: h-d28e55c69485f5aa -/
theorem schwarzschild_timelike_eight_mass_apsidal_limit {M e ℓ : ℝ}
    (c : SchwarzschildTimelikeWellChart M (8 * M) ℓ) (hM : 0 < M) (he : 0 < e) (hℓ : 0 < ℓ)
    (hStationary : deriv (schwarzschildEffectivePotential M 1 ℓ) (8 * M) = 0)
    (hEnergy : schwarzschildEffectivePotential M 1 ℓ (8 * M) = e ^ 2) :
    let rate := fun r : ℝ => ℓ / r ^ 2
    let ωφ := Real.sqrt (M / (8 * M) ^ 3)
    let ωr := ωφ * Real.sqrt (1 - 6 * M / (8 * M))
    Tendsto (fun a => c.cycleIntegral a rate) (𝓝 0) (𝓝 (4 * Real.pi)) ∧
      Tendsto (fun a => c.cycleIntegral a rate - 2 * Real.pi) (𝓝 0) (𝓝 (2 * Real.pi)) ∧
      ωr / ωφ = 1 / 2 ∧ ωφ = 2 * ωr ∧ ωr < ωφ ∧
      ((4 * Real.pi : ℝ) : Real.Angle) = 0 ∧ ((2 * Real.pi : ℝ) : Real.Angle) = 0 := by
  intro rate ωφ ωr
  have hR : 6 * M < 8 * M := by linarith
  have hRadicand : 1 - 6 * M / (8 * M) = ((1 : ℝ) / 2) ^ 2 := by
    field_simp [hM.ne']
    ring
  have hFactor : Real.sqrt (1 - 6 * M / (8 * M)) = 1 / 2 := by
    rw [hRadicand,Real.sqrt_sq (by norm_num)]
  obtain ⟨hA,hB⟩ := schwarzschild_timelike_apsidal_limit c hM hR he hℓ hStationary hEnergy
  simp only [hFactor] at hA hB
  have hEq₂ : 2 * Real.pi * ((1 / 2 : ℝ)⁻¹ - 1) = 2 * Real.pi := by norm_num
  have hEq₄ : 2 * Real.pi * (1 / 2 : ℝ)⁻¹ = 4 * Real.pi := by norm_num; ring
  rw [hEq₄] at hA
  rw [hEq₂] at hB
  have hP : 0 < ωφ := Real.sqrt_pos.mpr (by positivity)
  have hHalf : ωr = ωφ * (1 / 2) := by dsimp [ωr]; rw [hFactor]
  refine ⟨hA,hB,?_,?_,?_,?_,Real.Angle.coe_two_pi⟩
  · rw [hHalf]
    field_simp [hP.ne']
  · linarith only [hHalf]
  · linarith only [hHalf,hP]
  · rw [show 4 * Real.pi = 2 * Real.pi + 2 * Real.pi by ring,Real.Angle.coe_add,
      Real.Angle.coe_two_pi,zero_add]

end

end MathLibrary.MathematicalRelativity
