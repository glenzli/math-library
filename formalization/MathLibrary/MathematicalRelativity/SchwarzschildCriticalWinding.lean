import MathLibrary.MathematicalRelativity.SchwarzschildCriticalDeflectionAsymptotic
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Existence and scaling of critical scattering rays with a fixed phase -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Set Filter MeasureTheory
open scoped Topology Interval

/-- The total physical azimuth is continuous on the entire scattering
parameter interval. The local dominating bound stays below the critical
endpoint, so no small-field differentiability estimate is needed here.
Math Workspace anchor: h-f49791daa51c32d0 -/
theorem schwarzschild_deflection_azimuth_continuous_on :
    ContinuousOn schwarzschildDeflectionAzimuth (Iio ((2 : ℝ) / 3)) := by
  intro h hh
  have hh' : h < (2 : ℝ) / 3 := hh
  let b := Real.pi / 2
  let H := (max h 0 + 2 / 3) / 2
  let p := fun k t => schwarzschildDeflectionSmooth k (Real.sin t)
  let f := fun k => ∫ t in (0 : ℝ)..b, p k t
  have hb : 0 < b := half_pos Real.pi_pos
  have hMax : max h 0 < (2 : ℝ) / 3 := max_lt hh' (by norm_num)
  have hH0 : 0 ≤ H := by dsimp [H]; linarith only [le_max_right h 0]
  have hhH : h < H := by dsimp [H]; linarith only [hMax,le_max_left h 0]
  have hH1 : H < (2 : ℝ) / 3 := by dsimp [H]; linarith only [hMax]
  have hDen : 0 < 1 - H * (3 / 2) := by linarith only [hH1]
  have hSin (t : ℝ) (ht : t ∈ Ioc 0 b) : Real.sin t ∈ Icc (0 : ℝ) 1 := by
    have hTop : b ≤ Real.pi := by dsimp [b]; linarith [Real.pi_pos]
    exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (ht.2.trans hTop),Real.sin_le_one t⟩
  have hW (k t : ℝ) (hk : k < H) (ht : t ∈ Ioc 0 b) :
      1 - H * (3 / 2) ≤ 1 - k * schwarzschildDeflectionWeight (Real.sin t) := by
    obtain ⟨hL,hU,_⟩ := schwarzschild_deflection_weight_bounds (hSin t ht)
    have hW0 := zero_le_one.trans hL
    linarith only [mul_le_mul_of_nonneg_right hk.le hW0,mul_le_mul_of_nonneg_left hU hH0]
  have hF : Tendsto f (𝓝 h) (𝓝 (f h)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (fun _ => (Real.sqrt (1 - H * (3 / 2)))⁻¹)
    · apply Eventually.of_forall
      intro k
      have hm : Measurable (p k) := by dsimp [p,schwarzschildDeflectionSmooth,schwarzschildDeflectionWeight]; fun_prop
      exact hm.aestronglyMeasurable
    · filter_upwards [Iio_mem_nhds hhH] with k hk
      apply ae_of_all volume
      intro t ht
      rw [uIoc_of_le hb.le] at ht
      have hPos : 0 < 1 - k * schwarzschildDeflectionWeight (Real.sin t) := hDen.trans_le (hW k t hk ht)
      change ‖(Real.sqrt (1 - k * schwarzschildDeflectionWeight (Real.sin t)))⁻¹‖ ≤ _
      rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hPos))]
      exact (inv_le_inv₀ (Real.sqrt_pos.mpr hPos) (Real.sqrt_pos.mpr hDen)).2 (Real.sqrt_le_sqrt (hW k t hk ht))
    · exact intervalIntegrable_const
    · apply ae_of_all volume
      intro t ht
      rw [uIoc_of_le hb.le] at ht
      have hCArg : Continuous (fun k => 1 - k * schwarzschildDeflectionWeight (Real.sin t)) := by fun_prop
      have hC : ContinuousAt (fun k => p k t) h := ((Real.continuous_sqrt.comp hCArg).continuousAt).inv₀
        (Real.sqrt_pos.mpr (hDen.trans_le (hW h t hhH ht))).ne'
      exact hC.tendsto
  have hEq : (fun k => 2 * f k) =ᶠ[𝓝 h] schwarzschildDeflectionAzimuth := by
    filter_upwards [Iio_mem_nhds hh'] with k hk
    exact (schwarzschild_deflection_sine_substitution hk).2.symm
  have hVal : schwarzschildDeflectionAzimuth h = 2 * f h := (schwarzschild_deflection_sine_substitution hh').2
  have hC : ContinuousAt schwarzschildDeflectionAzimuth h := by
    rw [ContinuousAt,hVal]
    exact (hF.const_mul 2).congr' hEq
  exact hC.continuousWithinAt

/-- The physical azimuth written in the positive gap of the exterior root.
Math Workspace anchor: h-f49791daa51c32d0 -/
def schwarzschildCriticalAzimuthAtGap (δ : ℝ) : ℝ := schwarzschildDeflectionAzimuth ((2 - δ) / 3)

/-- The actual exterior azimuth varies strictly and continuously with the
root gap, and is unbounded when that gap vanishes.
Math Workspace anchor: h-f49791daa51c32d0 -/
theorem schwarzschild_critical_azimuth_gap_properties :
    ContinuousOn schwarzschildCriticalAzimuthAtGap (Ioo (0 : ℝ) 2) ∧
      StrictAntiOn schwarzschildCriticalAzimuthAtGap (Ioo (0 : ℝ) 2) ∧
      Tendsto schwarzschildCriticalAzimuthAtGap (𝓝[>] (0 : ℝ)) atTop := by
  have hLin : Continuous (fun δ : ℝ => (2 - δ) / 3) := by fun_prop
  have hMap (δ : ℝ) (hδ : δ ∈ Ioo 0 2) : (2 - δ) / 3 ∈ Ico (0 : ℝ) (2 / 3) :=
    ⟨by linarith [hδ.2],by linarith [hδ.1]⟩
  refine ⟨schwarzschild_deflection_azimuth_continuous_on.comp hLin.continuousOn (fun δ hδ => (hMap δ hδ).2),?_,?_⟩
  · exact fun a ha b hb h => schwarzschild_deflection_azimuth_strict_mono (hMap b hb) (hMap a ha) (by linarith)
  · let K := 2 * Real.log (2 / (1 + (Real.sqrt 3)⁻¹))
    have hFin : Tendsto (fun δ => schwarzschildCriticalAzimuthAtGap δ / 2 - Real.log (4 / δ)) (𝓝[>] 0) (𝓝 K) :=
      schwarzschild_critical_half_azimuth_limit
    apply tendsto_atTop.2
    intro n
    have hLower := hFin.eventually (Ioi_mem_nhds (show K - 1 < K by linarith))
    have hLog := (tendsto_atBot.1 Real.tendsto_log_nhdsGT_zero) (Real.log 4 - n / 2 + K - 1)
    filter_upwards [self_mem_nhdsWithin,hLower,hLog] with δ hδ hc hl
    have hδ' : 0 < δ := hδ
    change K - 1 < schwarzschildCriticalAzimuthAtGap δ / 2 - Real.log (4 / δ) at hc
    rw [Real.log_div (by norm_num) hδ'.ne'] at hc
    change Real.log δ ≤ Real.log 4 - n / 2 + K - 1 at hl
    linarith only [hc,hl]

/-- Every sufficiently large desired unwrapped azimuth has exactly one
real exterior turning gap, by continuity and strict ordering.
Math Workspace anchor: h-f49791daa51c32d0 -/
theorem schwarzschild_critical_gap_exists_unique (θ : ℝ) (hθ : schwarzschildCriticalAzimuthAtGap 1 ≤ θ) :
    ∃! δ : ℝ, δ ∈ Ioo (0 : ℝ) 2 ∧ schwarzschildCriticalAzimuthAtGap δ = θ := by
  obtain ⟨hC,hStrict,hInf⟩ := schwarzschild_critical_azimuth_gap_properties
  have hNear : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 := nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  have hPositive : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨left, hTop, hLeft, hRight⟩ := ((tendsto_atTop.1 hInf θ).and (hPositive.and hNear)).exists
  have hSub : Icc left 1 ⊆ Ioo (0 : ℝ) 2 := fun t ht =>
    ⟨(show 0 < left from hLeft).trans_le ht.1, ht.2.trans_lt (by norm_num)⟩
  obtain ⟨q,hq,hEq⟩ := intermediate_value_Icc' hRight.le (hC.mono hSub) (show θ ∈
    Icc (schwarzschildCriticalAzimuthAtGap 1) (schwarzschildCriticalAzimuthAtGap left) from ⟨hθ,hTop⟩)
  exact ⟨q,⟨hSub hq,hEq⟩,fun u hu => hStrict.injOn hu.1 (hSub hq) (hu.2.trans hEq.symm)⟩

/-- A physical exterior turning radius for a specified positive gap.
Math Workspace anchor: h-f49791daa51c32d0 -/
def schwarzschildCriticalRadiusAtGap (M δ : ℝ) : ℝ := 3 * M / (1 - δ / 2)

/-- The exterior root and the gap are inverse coordinates, with their exact
azimuthal parameter and impact ratio.
Math Workspace anchor: h-f49791daa51c32d0 -/
theorem schwarzschild_critical_radius_coordinates {M δ : ℝ} (hM : 0 < M) (hδ : δ ∈ Ioo (0 : ℝ) 2) :
    let r := schwarzschildCriticalRadiusAtGap M δ
    3 * M < r ∧ 2 * M / r = (2 - δ) / 3 ∧ schwarzschildCriticalGap (2 * M / r) = δ ∧
      schwarzschildScatteringImpact M r / (3 * Real.sqrt 3 * M) - 1 = schwarzschildCriticalImpactExcess δ := by
  intro r
  have hD : 0 < 1 - δ / 2 := by linarith [hδ.2]
  have h3 : 0 < 3 * M := by positivity
  have hr : 3 * M < r := (lt_div_iff₀ hD).2 (by nlinarith only [mul_pos h3 hδ.1])
  have hH : 2 * M / r = (2 - δ) / 3 := by
    dsimp only [r,schwarzschildCriticalRadiusAtGap]
    field_simp [hD.ne',hM.ne']
  have hGap : schwarzschildCriticalGap (2 * M / r) = δ := by rw [hH]; unfold schwarzschildCriticalGap; ring
  have hExact := (schwarzschild_critical_impact_ratio hM hr).2.2.2
  rw [hGap] at hExact
  exact ⟨hr,hH,hGap,hExact⟩

private theorem winding_targets_unbounded (β c : ℝ) : ∀ᶠ n : ℕ in atTop, c < 2 * Real.pi * n + β := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((c - β) / (2 * Real.pi))
  have hn' := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).1 hn
  filter_upwards [eventually_ge_atTop n] with m hm
  have hm' : (n : ℝ) ≤ m := by exact_mod_cast hm
  have hProd := mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ 2 * Real.pi)
  linarith only [hn',hProd]

/-- The phase requirement of the source therefore has a unique exact
turning radius and a unique physical conserved impact parameter.
Math Workspace anchor: h-f49791daa51c32d0 -/
theorem schwarzschild_critical_physical_winding_exists_unique {M : ℝ} (hM : 0 < M) (β : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃! b : ℝ, ∃ r > 3 * M,
      b = schwarzschildScatteringImpact M r ∧ schwarzschildDeflectionAzimuth (2 * M / r) = 2 * Real.pi * n + β := by
  filter_upwards [winding_targets_unbounded β (schwarzschildCriticalAzimuthAtGap 1)] with n hn
  obtain ⟨δ,⟨hδ,hPhase⟩,hUnique⟩ := schwarzschild_critical_gap_exists_unique (2 * Real.pi * n + β) hn.le
  let r := schwarzschildCriticalRadiusAtGap M δ
  have hR := schwarzschild_critical_radius_coordinates hM hδ
  change 3 * M < r ∧ 2 * M / r = (2 - δ) / 3 ∧ _ at hR
  have hA := (schwarzschild_scattering_impact_monotonicity hM).2.2
  have hAz : StrictAntiOn (fun u => schwarzschildDeflectionAzimuth (2 * M / u)) (Ioi (3 * M)) := by
    intro u hu v hv huv
    have h := hA hu hv huv
    simpa only [schwarzschildDeflectionAngle,sub_lt_sub_iff_right] using h
  have hPhase' : schwarzschildDeflectionAzimuth (2 * M / r) = 2 * Real.pi * n + β := by
    rw [hR.2.1]; exact hPhase
  refine ⟨schwarzschildScatteringImpact M r,⟨r,hR.1,rfl,hPhase'⟩,?_⟩
  rintro b ⟨r',hr',rfl,hrPhase⟩
  have hSame := hAz.injOn hr' hR.1 (hrPhase.trans hPhase'.symm)
  rw [hSame]

/-- A chosen sequence of actual exterior gaps for an eventual fixed
azimuthal phase, including all sufficiently large integer windings.
Math Workspace anchor: h-f49791daa51c32d0 -/
theorem schwarzschild_critical_winding_gap_schedule (β : ℝ) : ∃ δ : ℕ → ℝ,
    ∀ᶠ n in atTop, δ n ∈ Ioo (0 : ℝ) 2 ∧
      schwarzschildCriticalAzimuthAtGap (δ n) = 2 * Real.pi * n + β := by
  classical
  let δ := fun n : ℕ =>
    if h : schwarzschildCriticalAzimuthAtGap 1 ≤ 2 * Real.pi * n + β then
      Classical.choose (schwarzschild_critical_gap_exists_unique (2 * Real.pi * n + β) h).exists
    else 1
  refine ⟨δ,?_⟩
  filter_upwards [winding_targets_unbounded β (schwarzschildCriticalAzimuthAtGap 1)] with n hn
  unfold δ
  rw [dif_pos hn.le]
  exact Classical.choose_spec (schwarzschild_critical_gap_exists_unique (2 * Real.pi * n + β) hn.le).exists

/-- Any phase-matched sequence approaches the critical gap and has both the
source's exact exponential equivalent and ratio of consecutive excesses.
Math Workspace anchor: h-f49791daa51c32d0 -/
theorem schwarzschild_critical_winding_limits (β : ℝ) (δ : ℕ → ℝ)
    (hPhase : ∀ᶠ n in atTop, δ n ∈ Ioo (0 : ℝ) 2 ∧
      schwarzschildCriticalAzimuthAtGap (δ n) = 2 * Real.pi * n + β) :
    let ε := fun n => schwarzschildCriticalImpactExcess (δ n)
    Tendsto δ atTop (𝓝[>] (0 : ℝ)) ∧
      Tendsto (fun n => ε n / (schwarzschildStrongDeflectionConstant * Real.exp (-(2 * Real.pi * n + β))))
        atTop (𝓝 1) ∧
      Tendsto (fun n => ε (n + 1) / ε n) atTop (𝓝 (Real.exp (-(2 * Real.pi)))) := by
  intro ε
  have hStrict := schwarzschild_critical_azimuth_gap_properties.2.1
  have hδ0 : Tendsto δ atTop (𝓝 (0 : ℝ)) := by
    apply Metric.tendsto_nhds.2
    intro d hd
    let stop := min d 1 / 2
    have hStop : stop ∈ Ioo (0 : ℝ) 2 := by
      refine ⟨half_pos (lt_min hd (by norm_num)),?_⟩
      have hh := min_le_right d (1 : ℝ)
      dsimp only [stop]
      linarith only [hh]
    filter_upwards [hPhase,winding_targets_unbounded β (schwarzschildCriticalAzimuthAtGap stop)] with n hn hTarget
    have hNear : δ n < stop := by
      by_contra! hN
      have hAz := hStrict.antitoneOn hStop hn.1 hN
      rw [hn.2] at hAz
      exact (not_lt_of_ge hAz) hTarget
    rw [Real.dist_eq,sub_zero,abs_of_pos hn.1.1]
    have hMin : (0 : ℝ) ≤ min d 1 := le_min hd.le (by norm_num)
    exact hNear.trans_le ((half_le_self hMin).trans (min_le_left _ _))
  have hRight : Tendsto δ atTop (𝓝[>] (0 : ℝ)) := tendsto_nhdsWithin_iff.2
    ⟨hδ0,hPhase.mono (fun _ hn => hn.1.1)⟩
  have hC := schwarzschild_strong_deflection_constant_identity.1
  let u := fun (n : ℕ) => Real.log (ε n) + (2 * Real.pi * n + β) - Real.log schwarzschildStrongDeflectionConstant
  have hBase := schwarzschild_critical_deflection_gap_limit.comp hRight
  have hU : Tendsto u atTop (𝓝 0) := by
    have hAdd : Tendsto (fun n => (schwarzschildDeflectionAngle ((2 - δ n) / 3) + Real.log (ε n)) +
        (Real.pi - Real.log schwarzschildStrongDeflectionConstant)) atTop (𝓝 0) := by
      have h := hBase.add_const (Real.pi - Real.log schwarzschildStrongDeflectionConstant)
      have hZero : Real.log schwarzschildStrongDeflectionConstant - Real.pi +
          (Real.pi - Real.log schwarzschildStrongDeflectionConstant) = 0 := by ring
      rw [hZero] at h
      exact h
    apply hAdd.congr'
    filter_upwards [hPhase] with n hn
    have hn' := hn.2
    change schwarzschildDeflectionAzimuth ((2 - δ n) / 3) = 2 * Real.pi * ↑n + β at hn'
    unfold u schwarzschildDeflectionAngle
    rw [hn']
    ring
  have hε : ∀ᶠ n in atTop, 0 < ε n := hPhase.mono (fun n hn =>
    (div_pos (sq_pos_of_pos hn.1.1) (by norm_num)).trans_le (schwarzschild_critical_impact_excess_lower hn.1))
  refine ⟨hRight,?_,?_⟩
  · have hExp := Real.continuous_exp.continuousAt.tendsto.comp hU
    rw [Real.exp_zero] at hExp
    apply hExp.congr'
    filter_upwards [hε] with n hn
    change Real.exp (u n) = _
    unfold u
    rw [Real.exp_sub,Real.exp_add,Real.exp_log hn,Real.exp_log hC,Real.exp_neg]
    field_simp [hC.ne',(Real.exp_pos _).ne']
  · have hShift : Tendsto (fun n : ℕ => u (n + 1)) atTop (𝓝 0) := hU.comp (tendsto_add_atTop_nat 1)
    have hDiff : Tendsto (fun n => u (n + 1) - u n - 2 * Real.pi) atTop (𝓝 (-(2 * Real.pi))) := by
      simpa only [sub_self,zero_sub] using (hShift.sub hU).sub_const (2 * Real.pi)
    have hExp := Real.continuous_exp.continuousAt.tendsto.comp hDiff
    have hε' : ∀ᶠ n : ℕ in atTop, 0 < ε (n + 1) := (tendsto_add_atTop_nat 1).eventually hε
    apply hExp.congr'
    filter_upwards [hε,hε'] with n hn hn'
    change Real.exp (u (n + 1) - u n - 2 * Real.pi) = _
    rw [← Real.exp_log (div_pos hn' hn),Real.log_div hn'.ne' hn.ne']
    congr 1
    unfold u
    push_cast
    ring

end

end MathLibrary.MathematicalRelativity
