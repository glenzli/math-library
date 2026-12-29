import MathLibrary.MathematicalRelativity.SchwarzschildTimelikeOscillationLimits
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.Gronwall

/-! # Identification of all nearby cycles with the turning-point quadrature -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Set Filter
open scoped Topology

private theorem timelike_acceleration_smooth_on_exterior {M ℓ upper : ℝ} (hM : 0 < M) :
    ContDiffOn ℝ 1 (fun r => -deriv (schwarzschildEffectivePotential M 1 ℓ) r / 2)
      (Icc (2 * M) upper) := by
  let D := Icc (2 * M) upper
  have hr0 (r : ℝ) (hr : r ∈ D) : r ≠ 0 := ((show 0 < 2 * M by positivity).trans_le hr.1).ne'
  have hPow (n : ℕ) : ContDiffOn ℝ 1 (fun r : ℝ => r ^ n) D := (contDiff_id.pow n).contDiffOn
  have hA : ContDiffOn ℝ 1 (fun r : ℝ => 2 * M / r ^ 2) D :=
    contDiffOn_const.div (hPow 2) (fun r hr => pow_ne_zero 2 (hr0 r hr))
  have hN : ContDiff ℝ 1 (fun r : ℝ => 2 * ℓ ^ 2 * (3 * M - r)) := by fun_prop
  have hB : ContDiffOn ℝ 1 (fun r : ℝ => 2 * ℓ ^ 2 * (3 * M - r) / r ^ 4) D :=
    hN.contDiffOn.div (hPow 4) (fun r hr => pow_ne_zero 4 (hr0 r hr))
  have hC := (hA.add hB).neg.div_const (2 : ℝ)
  apply hC.congr
  intro r hr
  rw [(schwarzschild_timelike_potential_hasDerivAt M ℓ (hr0 r hr)).deriv]

private theorem equal_cycle_radial_phase {M e ℓ inner outer : ℝ} (hM : 0 < M)
    (X Y : SchwarzschildTimelikeRadialCycle M e ℓ inner outer) :
    ∀ s ∈ Icc 0 (min X.period Y.period),
      X.orbit.radius s = Y.orbit.radius s ∧ deriv X.orbit.radius s = deriv Y.orbit.radius s := by
  let stop := min X.period Y.period
  let D := {z : ℝ × ℝ | z.1 ∈ Icc (2 * M) outer}
  let acceleration := fun r => -deriv (schwarzschildEffectivePotential M 1 ℓ) r / 2
  let field := fun z : ℝ × ℝ => (z.2, acceleration z.1)
  let phase := fun Z : SchwarzschildEquatorialCurve => fun s => (Z.radius s, deriv Z.radius s)
  have hPhase (Z : SchwarzschildTimelikeRadialCycle M e ℓ inner outer) {s : ℝ}
      (hs : s ∈ Icc 0 Z.period) : HasDerivAt (phase Z.orbit) (field (phase Z.orbit s)) s := by
    have h0 : (0 : ℝ) ∈ Icc 0 Z.period := ⟨le_rfl,(Z.outer_pos.trans Z.outer_lt_period).le⟩
    have hF := schwarzschild_equatorial_radial_equations (κ := 1) hM Z.orbit
      (fun u hu => (Z.geometric u hu).1) (fun u hu => (Z.geometric u hu).2.1) s hs
    rw [(Z.geometric 0 h0).2.2.2] at hF
    exact (Z.geometric s hs).1.radius_diff.hasDerivAt.prodMk hF.2.2.2
  have hDom (Z : SchwarzschildTimelikeRadialCycle M e ℓ inner outer) {s : ℝ}
      (hs : s ∈ Icc 0 Z.period) : phase Z.orbit s ∈ D :=
    ⟨(Z.geometric s hs).1.exterior.le,(Z.contained s hs).2⟩
  have hSmooth := timelike_acceleration_smooth_on_exterior (ℓ := ℓ) (upper := outer) hM
  obtain ⟨K,hLip⟩ := hSmooth.exists_lipschitzOnWith (by norm_num) (convex_Icc _ _) isCompact_Icc
  have hFst : LipschitzOnWith 1 (Prod.fst : ℝ × ℝ → ℝ) D := LipschitzWith.prod_fst.lipschitzOnWith
  have hSnd : LipschitzOnWith 1 (Prod.snd : ℝ × ℝ → ℝ) D := LipschitzWith.prod_snd.lipschitzOnWith
  have hComp : LipschitzOnWith K (fun z : ℝ × ℝ => acceleration z.1) D := by
    simpa only [mul_one] using hLip.comp hFst (fun _ hz => hz)
  have hField : LipschitzOnWith (max 1 K) field D := hSnd.prodMk hComp
  have hXSub : Icc 0 stop ⊆ Icc 0 X.period := Icc_subset_Icc_right (min_le_left _ _)
  have hYSub : Icc 0 stop ⊆ Icc 0 Y.period := Icc_subset_Icc_right (min_le_right _ _)
  have hSame0 : phase X.orbit 0 = phase Y.orbit 0 :=
    Prod.ext (X.at_turns.1.trans Y.at_turns.1.symm) (X.resting.1.trans Y.resting.1.symm)
  have hSame := ODE_solution_unique_of_mem_Icc_right
    (s := fun _ => D) (v := fun _ => field) (K := max 1 K)
    (fun _ _ => hField) (HasDerivAt.continuousOn (fun _ hs => hPhase X (hXSub hs)))
    (fun _ hs => (hPhase X (hXSub (mem_Icc_of_Ico hs))).hasDerivWithinAt)
    (fun _ hs => hDom X (hXSub (mem_Icc_of_Ico hs)))
    (HasDerivAt.continuousOn (fun _ hs => hPhase Y (hYSub hs)))
    (fun _ hs => (hPhase Y (hYSub (mem_Icc_of_Ico hs))).hasDerivWithinAt)
    (fun _ hs => hDom Y (hYSub (mem_Icc_of_Ico hs))) hSame0
  intro s hs
  exact ⟨congrArg Prod.fst (hSame hs),congrArg Prod.snd (hSame hs)⟩

private theorem timelike_cycle_period_ge {M e ℓ inner outer : ℝ} (hM : 0 < M)
    (X Y : SchwarzschildTimelikeRadialCycle M e ℓ inner outer) : Y.period ≤ X.period := by
  by_contra! hLt
  have hPositive := X.outer_pos.trans X.outer_lt_period
  have hEnd : X.period ∈ Icc 0 (min X.period Y.period) := ⟨hPositive.le, le_min le_rfl hLt.le⟩
  obtain ⟨hRadius,hVelocity⟩ := equal_cycle_radial_phase hM X Y X.period hEnd
  have hRest := hVelocity.symm.trans X.resting.2.2
  rcases lt_trichotomy X.period Y.outerTime with h | h | h
  · exact (ne_of_gt (Y.outward _ ⟨hPositive,h⟩)) hRest
  · have hOuter : X.orbit.radius X.period = outer := hRadius.trans (by rw [h,Y.at_turns.2.1])
    exact X.inner_lt_outer.ne (X.at_turns.2.2.symm.trans hOuter)
  · exact (ne_of_lt (Y.inward _ ⟨h,hLt⟩)) hRest

/-- Every complete exterior cycle with the same conserved quantities and
turning radii has the same proper period, angle and exterior time lapse.
Additive clock and azimuth origins are arbitrary on each orbit.
Math Workspace anchor: h-816d7f373ad9519c -/
theorem schwarzschild_timelike_cycle_increments_unique {M e ℓ inner outer : ℝ} (hM : 0 < M)
    (X Y : SchwarzschildTimelikeRadialCycle M e ℓ inner outer) :
    X.period = Y.period ∧
      X.orbit.azimuth X.period - X.orbit.azimuth 0 = Y.orbit.azimuth Y.period - Y.orbit.azimuth 0 ∧
      X.orbit.time X.period - X.orbit.time 0 = Y.orbit.time Y.period - Y.orbit.time 0 := by
  have hPeriod := le_antisymm (timelike_cycle_period_ge hM Y X) (timelike_cycle_period_ge hM X Y)
  have hPositive := X.outer_pos.trans X.outer_lt_period
  have hRadius (s : ℝ) (hs : s ∈ Icc 0 X.period) : X.orbit.radius s = Y.orbit.radius s := by
    have h := equal_cycle_radial_phase hM X Y s
    rw [min_eq_left hPeriod.le] at h
    exact (h hs).1
  have hEqual {f g rate : ℝ → ℝ}
      (hf : ∀ s ∈ Icc 0 X.period, HasDerivAt f (rate (X.orbit.radius s)) s)
      (hg : ∀ s ∈ Icc 0 Y.period, HasDerivAt g (rate (Y.orbit.radius s)) s) :
      f X.period - f 0 = g Y.period - g 0 := by
    have hf' (s : ℝ) (hs : s ∈ Icc 0 X.period) := (hf s hs).sub_const (f 0)
    have hg' (s : ℝ) (hs : s ∈ Icc 0 X.period) :
        HasDerivAt (fun u => g u - g 0) (rate (X.orbit.radius s)) s := by
      rw [hRadius s hs]
      exact (hg s (hPeriod ▸ hs)).sub_const (g 0)
    rw [← hPeriod]
    exact eq_of_has_deriv_right_eq
      (fun s hs => (hf' s (mem_Icc_of_Ico hs)).hasDerivWithinAt)
      (fun s hs => (hg' s (mem_Icc_of_Ico hs)).hasDerivWithinAt)
      (HasDerivAt.continuousOn hf') (HasDerivAt.continuousOn hg') (by simp) _ ⟨hPositive.le,le_rfl⟩
  have hAz (Z : SchwarzschildTimelikeRadialCycle M e ℓ inner outer) (s : ℝ) (hs : s ∈ Icc 0 Z.period) :
      HasDerivAt Z.orbit.azimuth (ℓ / Z.orbit.radius s ^ 2) s := by
    obtain ⟨hGeo,_,_,hL⟩ := Z.geometric s hs
    have hr : 0 < Z.orbit.radius s := (show 0 < 2 * M by positivity).trans hGeo.exterior
    have hD : deriv Z.orbit.azimuth s = ℓ / Z.orbit.radius s ^ 2 :=
      (eq_div_iff (pow_ne_zero 2 hr.ne')).2 (by rw [mul_comm]; exact hL)
    rw [← hD]
    exact hGeo.azimuth_diff.hasDerivAt
  have hTime (Z : SchwarzschildTimelikeRadialCycle M e ℓ inner outer) (s : ℝ) (hs : s ∈ Icc 0 Z.period) :
      HasDerivAt Z.orbit.time (e / schwarzschildF (2 * M) (Z.orbit.radius s)) s := by
    obtain ⟨hGeo,_,hE,_⟩ := Z.geometric s hs
    have hF := (schwarzschild_equatorial_F_pos hM hGeo.exterior).ne'
    have hD : deriv Z.orbit.time s = e / schwarzschildF (2 * M) (Z.orbit.radius s) :=
      (eq_div_iff hF).2 (by rw [mul_comm]; exact hE)
    rw [← hD]
    exact hGeo.time_diff.hasDerivAt
  exact ⟨hPeriod,hEqual (rate := fun r => ℓ / r ^ 2) (hAz X) (hAz Y),
    hEqual (rate := fun r => e / schwarzschildF (2 * M) r) (hTime X) (hTime Y)⟩

/-- Inside the signed potential chart, these are exactly the radial
turning radii at the given energy above the minimum.
Math Workspace anchor: h-816d7f373ad9519c -/
theorem schwarzschild_timelike_well_turning_radii {M R ℓ a u : ℝ}
    (c : SchwarzschildTimelikeWellChart M R ℓ) (ha : 0 < a) (hSmall : a < c.reach)
    (hu : u ∈ Metric.ball 0 c.reach) :
    schwarzschildEffectivePotential M 1 ℓ (c.radius u) = schwarzschildEffectivePotential M 1 ℓ R + a ^ 2 ↔
      c.radius u = c.radius (-a) ∨ c.radius u = c.radius a := by
  rw [c.potential _ hu]
  constructor
  · intro h
    have hFac : (u - a) * (u + a) = 0 := by nlinarith only [h]
    rcases mul_eq_zero.mp hFac with h₁ | h₂
    · exact Or.inr (congrArg c.radius (sub_eq_zero.mp h₁))
    · exact Or.inl (congrArg c.radius (eq_neg_of_add_eq_zero_left h₂))
  · intro h
    have hA : a ∈ Metric.ball 0 c.reach := by simpa [Real.dist_eq,abs_of_pos ha] using hSmall
    have hNegA : -a ∈ Metric.ball 0 c.reach := by simpa [Real.dist_eq,abs_of_pos ha] using hSmall
    have hV := c.potential _ hu
    rcases h with h | h
    · rw [h,c.potential _ hNegA,neg_sq] at hV
      exact hV.symm
    · rw [h,c.potential _ hA] at hV
      exact hV.symm

/-- Vanishing signed-well amplitude is equivalent to the actual periapsis
radius approaching the given circular radius.
Math Workspace anchor: h-816d7f373ad9519c -/
theorem schwarzschild_timelike_well_amplitude_tendsto_iff {ι : Type*} {l : Filter ι}
    {M R ℓ : ℝ} (hM : 0 < M) (c : SchwarzschildTimelikeWellChart M R ℓ) (a : ι → ℝ)
    (ha : ∀ᶠ i in l, 0 ≤ a i ∧ a i < c.reach) :
    Tendsto a l (𝓝 0) ↔ Tendsto (fun i => c.radius (-a i)) l (𝓝 R) := by
  let V := schwarzschildEffectivePotential M 1 ℓ
  have h0 : (0 : ℝ) ∈ Metric.ball 0 c.reach := Metric.mem_ball_self c.reach_pos
  constructor
  · intro h
    have hMinus : Tendsto (fun i => -a i) l (𝓝 (0 : ℝ)) := by simpa using h.neg
    have hC := (c.derivative 0 h0).continuousAt
    rw [ContinuousAt,c.radius_zero] at hC
    exact hC.comp hMinus
  · intro h
    have hR : 0 < R := (show 0 < 2 * M by positivity).trans (c.radius_zero ▸ c.exterior 0 h0)
    have hV : ContinuousAt V R := (schwarzschild_effective_potential_hasDerivAt M 1 ℓ hR.ne').continuousAt
    have hV0 : Tendsto (fun i => V (c.radius (-a i))) l (𝓝 (V R)) := hV.tendsto.comp h
    have hConst : Tendsto (fun _ : ι => V R) l (𝓝 (V R)) := tendsto_const_nhds
    have hSub : Tendsto (fun i => V (c.radius (-a i)) - V R) l (𝓝 (0 : ℝ)) := by
      simpa only [sub_self] using hV0.sub hConst
    have hSqrt : Tendsto (fun i => Real.sqrt (V (c.radius (-a i)) - V R)) l (𝓝 (0 : ℝ)) := by
      simpa only [Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hSub
    apply hSqrt.congr'
    filter_upwards [ha] with i hi
    have hiB : -a i ∈ Metric.ball 0 c.reach := by simpa [Real.dist_eq,abs_of_nonneg hi.1] using hi.2
    change Real.sqrt (schwarzschildEffectivePotential M 1 ℓ (c.radius (-a i)) -
      schwarzschildEffectivePotential M 1 ℓ R) = a i
    rw [c.potential _ hiB,add_sub_cancel_left,neg_sq,Real.sqrt_sq hi.1]

/-- Arbitrary exterior cycles between the given turning points have the
same exact period and coordinate increments as the constructed phase curve.
Math Workspace anchor: h-816d7f373ad9519c -/
theorem schwarzschild_timelike_well_cycle_readout {M R ℓ a : ℝ} (hM : 0 < M)
    (c : SchwarzschildTimelikeWellChart M R ℓ) (ha : 0 < a) (hSmall : a < c.reach)
    (cycle : SchwarzschildTimelikeRadialCycle M
      (Real.sqrt (schwarzschildEffectivePotential M 1 ℓ R + a ^ 2)) ℓ (c.radius (-a)) (c.radius a)) :
    cycle.period = c.cycleIntegral a (fun _ => 1) ∧
      cycle.orbit.azimuth cycle.period - cycle.orbit.azimuth 0 = c.cycleIntegral a (fun r => ℓ / r ^ 2) ∧
      cycle.orbit.time cycle.period - cycle.orbit.time 0 = c.cycleIntegral a
        (fun r => Real.sqrt (schwarzschildEffectivePotential M 1 ℓ R + a ^ 2) / schwarzschildF (2 * M) r) := by
  obtain ⟨canonical,hP,hA,hT⟩ := schwarzschild_timelike_well_oscillation hM c ha hSmall
  obtain ⟨hp,ha,ht⟩ := schwarzschild_timelike_cycle_increments_unique hM cycle canonical
  exact ⟨hp.trans hP,ha.trans hA,ht.trans hT⟩

/-- The limiting advance and limiting exterior period apply to any family
of actual nearby cycles whose periapsis converges to the circle, at the
fixed angular momentum. The angles here are unwrapped real increments.
Math Workspace anchor: h-816d7f373ad9519c -/
theorem schwarzschild_timelike_actual_small_oscillation_limits {ι : Type*} {l : Filter ι}
    {M R e ℓ : ℝ} (hM : 0 < M) (hR : 6 * M < R) (he : 0 < e) (hℓ : 0 < ℓ)
    (hStationary : deriv (schwarzschildEffectivePotential M 1 ℓ) R = 0)
    (hEnergy : schwarzschildEffectivePotential M 1 ℓ R = e ^ 2)
    (c : SchwarzschildTimelikeWellChart M R ℓ) (a : ι → ℝ)
    (cycles : ∀ i, SchwarzschildTimelikeRadialCycle M
      (Real.sqrt (schwarzschildEffectivePotential M 1 ℓ R + (a i) ^ 2)) ℓ (c.radius (-a i)) (c.radius (a i)))
    (ha : ∀ᶠ i in l, 0 < a i ∧ a i < c.reach)
    (hNear : Tendsto (fun i => (cycles i).orbit.radius 0) l (𝓝 R)) :
    let k := (Real.sqrt (1 - 6 * M / R))⁻¹
    let Ω := Real.sqrt (M / R ^ 3) * Real.sqrt (1 - 6 * M / R)
    Tendsto (fun i => (cycles i).orbit.azimuth (cycles i).period - (cycles i).orbit.azimuth 0 - 2 * Real.pi)
      l (𝓝 (2 * Real.pi * (k - 1))) ∧
    Tendsto (fun i => (cycles i).orbit.time (cycles i).period - (cycles i).orbit.time 0)
      l (𝓝 (2 * Real.pi / Ω)) := by
  intro k Ω
  have hNear' : Tendsto (fun i => c.radius (-a i)) l (𝓝 R) := by
    apply hNear.congr'
    exact Eventually.of_forall (fun i => (cycles i).at_turns.1)
  have hToZero := (schwarzschild_timelike_well_amplitude_tendsto_iff hM c a
    (ha.mono (fun _ h => ⟨h.1.le,h.2⟩))).2 hNear'
  have hAz := (schwarzschild_timelike_apsidal_limit c hM hR he hℓ hStationary hEnergy).2.comp hToZero
  have hT := (schwarzschild_timelike_coordinate_period_limit c hM hR he hℓ hStationary hEnergy).2.comp hToZero
  constructor
  · apply hAz.congr'
    filter_upwards [ha] with i hi
    exact congrArg (fun x => x - 2 * Real.pi)
      (schwarzschild_timelike_well_cycle_readout hM c hi.1 hi.2 (cycles i)).2.1.symm
  · apply hT.congr'
    filter_upwards [ha] with i hi
    exact (schwarzschild_timelike_well_cycle_readout hM c hi.1 hi.2 (cycles i)).2.2.symm

end

end MathLibrary.MathematicalRelativity
