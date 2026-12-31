import MathLibrary.FourierAndHarmonicAnalysis.FejerKernel
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Thickening

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MathLibrary.FourierAndHarmonicAnalysis

noncomputable section

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "circleHaar" => (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)
local notation "fundamentalInterval" => Ioc (-Real.pi) Real.pi

private def intervalHaar : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict fundamentalInterval

private theorem intervalHaar_preserves_circle :
    MeasurePreserving (fun t : ℝ => (t : PeriodicCircle)) intervalHaar circleHaar := by
  have hend : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have h : MeasurePreserving (fun t : ℝ => (t : PeriodicCircle))
      (volume.restrict fundamentalInterval) volume := by
    simpa only [hend] using AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi)
  refine ⟨h.measurable, ?_⟩
  rw [intervalHaar, Measure.map_smul, h.map_eq, AddCircle.volume_eq_smul_haarAddCircle,
    smul_smul, ENNReal.inv_mul_cancel (by positivity) (by finiteness), one_smul]

private theorem integral_from_interval (g : PeriodicCircle → ℝ) (hg : Integrable g circleHaar) :
    (∫ t : ℝ, g (t : PeriodicCircle) ∂intervalHaar) = ∫ u, g u ∂circleHaar := by
  have h := intervalHaar_preserves_circle
  have hm : AEStronglyMeasurable g
      (intervalHaar.map (fun t : ℝ => (t : PeriodicCircle))) := h.map_eq.symm ▸ hg.aestronglyMeasurable
  calc
    _ = ∫ u, g u ∂intervalHaar.map (fun t : ℝ => (t : PeriodicCircle)) :=
      (integral_map h.measurable.aemeasurable hm).symm
    _ = _ := by rw [h.map_eq]

/-- The normalized integral of the norm on a period is Haar's integral of the lifted norm. -/
theorem periodic_l1_eq (f : ℝ → ℂ) (hp : Function.Periodic f (2 * Real.pi)) :
    (∫ t : PeriodicCircle, ‖hp.lift t‖ ∂circleHaar) =
      (2 * Real.pi)⁻¹ * ∫ t in -Real.pi..Real.pi, ‖f t‖ := by
  have hend : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi) (fun t => ‖hp.lift t‖),
    hend]
  simp only [hp.lift_coe, smul_eq_mul]

private theorem norm_kernel_eq_real (n : ℕ) (u : PeriodicCircle) :
    ‖fejer_kernel n u‖ = (fejer_kernel n u).re := by
  obtain ⟨him, hpositive⟩ := fejer_kernel_real_nonneg n u
  have he : fejer_kernel n u = ((fejer_kernel n u).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa only [Complex.ofReal_im] using him
  calc
    _ = ‖((fejer_kernel n u).re : ℂ)‖ := congrArg norm he
    _ = _ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpositive]

/-- Math Workspace anchor: h-c592e36b61fdcbd2

A local oscillation bound controls the near part of the error. The far part
uses only the mass of the absolute value and the value at the evaluation point. -/
theorem fejer_local_error_bound (f : ℝ → ℂ) (hp : Function.Periodic f (2 * Real.pi))
    (hi : IntervalIntegrable f volume (-Real.pi) Real.pi) (n : ℕ) (x δ e : ℝ)
    (hδ : 0 < δ) (he : 0 ≤ e)
    (hnear : ∀ t : ℝ, |t| < δ → ‖f (x - t) - f x‖ ≤ e) :
    ‖fejer_mean hp.lift n (x : PeriodicCircle) - f x‖ ≤
      e + ((2 * Real.pi)⁻¹ * (∫ t in -Real.pi..Real.pi, ‖f t‖) + ‖f x‖) /
        (((n : ℝ) + 1) * Real.sin (δ / 2) ^ 2) := by
  let shifted (u : PeriodicCircle) := hp.lift ((x : PeriodicCircle) - u)
  let K : C(PeriodicCircle, ℂ) := ⟨fejer_kernel n, continuous_fejer_kernel n⟩
  let B : ℝ := 1 / (((n : ℝ) + 1) * Real.sin (δ / 2) ^ 2)
  let err (u : PeriodicCircle) := ‖(shifted u - f x) * fejer_kernel n u‖
  let major (u : PeriodicCircle) := e * (fejer_kernel n u).re + B * (‖shifted u‖ + ‖f x‖)
  have hf : Integrable hp.lift circleHaar := integrable_periodic_lift f hp hi
  have hs : Integrable shifted circleHaar := hf.comp_sub_left (x : PeriodicCircle)
  have hK : Integrable (fejer_kernel n) circleHaar :=
    (continuous_fejer_kernel n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hbounded : ∀ᵐ u ∂circleHaar, ‖fejer_kernel n u‖ ≤ ‖K‖ :=
    Filter.Eventually.of_forall K.norm_coe_le_norm
  have hprod : Integrable (fun u => shifted u * fejer_kernel n u) circleHaar :=
    hs.mul_bdd (continuous_fejer_kernel n).aestronglyMeasurable hbounded
  have herr : Integrable err circleHaar :=
    ((hs.sub (integrable_const _)).mul_bdd (continuous_fejer_kernel n).aestronglyMeasurable hbounded).norm
  have hfirst : Integrable (fun u => e * (fejer_kernel n u).re) circleHaar :=
    hK.re.const_mul e
  have hsecond : Integrable (fun u => B * (‖shifted u‖ + ‖f x‖)) circleHaar :=
    (hs.norm.add (integrable_const _)).const_mul B
  have hmajor : Integrable major circleHaar := hfirst.add hsecond
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hshift (t : ℝ) : shifted (t : PeriodicCircle) = f (x - t) := by
    change hp.lift ((x : PeriodicCircle) - (t : PeriodicCircle)) = _
    rw [← QuotientAddGroup.mk_sub, hp.lift_coe]
  have hin : ∀ᵐ t ∂intervalHaar, t ∈ fundamentalInterval :=
    Measure.ae_smul_measure (ae_restrict_mem (μ := volume) measurableSet_Ioc) _
  have hcompare : ∀ᵐ t : ℝ ∂intervalHaar, err (t : PeriodicCircle) ≤ major (t : PeriodicCircle) := by
    filter_upwards [hin] with t ht
    have htπ : |t| ≤ Real.pi := abs_le.mpr ⟨ht.1.le, ht.2⟩
    have hk : 0 ≤ (fejer_kernel n (t : PeriodicCircle)).re :=
      (fejer_kernel_real_nonneg n (t : PeriodicCircle)).2
    dsimp only [err, major]
    rw [norm_mul, norm_kernel_eq_real, hshift]
    by_cases hsmall : |t| < δ
    · exact (mul_le_mul_of_nonneg_right (hnear t hsmall) hk).trans
        (le_add_of_nonneg_right (mul_nonneg hB (by positivity)))
    · have htail : (fejer_kernel n (t : PeriodicCircle)).re ≤ B :=
        fejer_kernel_pointwise_tail n δ t hδ (le_of_not_gt hsmall) htπ
      calc
        _ ≤ (‖f (x - t)‖ + ‖f x‖) * B :=
          mul_le_mul (norm_sub_le _ _) htail hk (by positivity)
        _ = B * (‖f (x - t)‖ + ‖f x‖) := mul_comm _ _
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg he hk)
  have hcenter : fejer_mean hp.lift n (x : PeriodicCircle) - f x =
      ∫ u, (shifted u - f x) * fejer_kernel n u ∂circleHaar := by
    have hconst : (∫ u, f x * fejer_kernel n u ∂circleHaar) = f x :=
      (integral_const_mul (μ := circleHaar) (f x) (fejer_kernel n)).trans
        (by simpa only [mul_one] using congrArg (fun z : ℂ => f x * z) (fejer_kernel_mass n))
    calc
      _ = (∫ u, shifted u * fejer_kernel n u ∂circleHaar) - f x :=
        congrArg (fun z => z - f x) (fejer_mean_convolution hp.lift hf n (x : PeriodicCircle))
      _ = (∫ u, shifted u * fejer_kernel n u ∂circleHaar) -
          (∫ u, f x * fejer_kernel n u ∂circleHaar) := by rw [hconst]
      _ = _ := by rw [← integral_sub hprod (hK.const_mul (f x))]; simp_rw [sub_mul]
  have hmass : (∫ u, (fejer_kernel n u).re ∂circleHaar) = 1 := by
    have hre : (∫ u, (fejer_kernel n u).re ∂circleHaar) =
        (∫ u, fejer_kernel n u ∂circleHaar).re := integral_re hK
    rw [hre, fejer_kernel_mass, Complex.one_re]
  have hshift_integral : (∫ u, ‖shifted u‖ ∂circleHaar) =
      ∫ u, ‖hp.lift u‖ ∂circleHaar :=
    integral_sub_left_eq_self (fun u => ‖hp.lift u‖) circleHaar (x : PeriodicCircle)
  rw [hcenter]
  calc
    _ ≤ ∫ u, err u ∂circleHaar := norm_integral_le_integral_norm _
    _ = ∫ t : ℝ, err (t : PeriodicCircle) ∂intervalHaar := (integral_from_interval err herr).symm
    _ ≤ ∫ t : ℝ, major (t : PeriodicCircle) ∂intervalHaar :=
      integral_mono_ae (intervalHaar_preserves_circle.integrable_comp_of_integrable herr)
        (intervalHaar_preserves_circle.integrable_comp_of_integrable hmajor) hcompare
    _ = ∫ u, major u ∂circleHaar := integral_from_interval major hmajor
    _ = _ := by
      dsimp only [major]
      rw [integral_add hfirst hsecond,
        integral_const_mul (μ := circleHaar) e (fun u => (fejer_kernel n u).re),
        integral_const_mul (μ := circleHaar) B (fun u => ‖shifted u‖ + ‖f x‖),
        integral_add hs.norm (integrable_const _), hmass, mul_one, hshift_integral,
        periodic_l1_eq f hp]
      simp [B, div_eq_mul_inv, mul_comm]

private theorem local_oscillation_on_compact (f : ℝ → ℂ) {U S : Set ℝ}
    (hU : IsOpen U) (hS : IsCompact S) (hSU : S ⊆ U) (hf : ContinuousOn f U)
    (e : ℝ) (he : 0 < e) :
    ∃ δ, 0 < δ ∧ δ ≤ Real.pi ∧ ∀ x ∈ S, ∀ t : ℝ, |t| < δ → ‖f (x - t) - f x‖ ≤ e := by
  obtain ⟨η, hη, hηU⟩ := hS.exists_cthickening_subset_open hU hSU
  have hct : IsCompact (Metric.cthickening η S) := hS.cthickening
  have hunif := hct.uniformContinuousOn_of_continuous (hf.mono hηU)
  obtain ⟨r, hr, hcontrol⟩ := Metric.uniformContinuousOn_iff.mp hunif e he
  let δ := min (min η r) Real.pi
  have hδη : δ ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have hδr : δ ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨δ, lt_min (lt_min hη hr) Real.pi_pos, min_le_right _ _, ?_⟩
  intro x hx t ht
  have hd : dist (x - t) x = |t| := by
    rw [Real.dist_eq, show x - t - x = -t by ring, abs_neg]
  have hy : x - t ∈ Metric.cthickening η S :=
    Metric.mem_cthickening_of_dist_le _ x _ S hx (hd.trans_le (ht.le.trans hδη))
  have hx' : x ∈ Metric.cthickening η S := Metric.self_subset_cthickening S hx
  have hg := hcontrol (x - t) hy x hx' (hd.trans_lt (ht.trans_le hδr))
  simpa only [dist_eq_norm] using hg.le

/-- Math Workspace anchor: h-c592e36b61fdcbd2

Fejér means converge uniformly on every nonempty compact subset of an open set
where a Lebesgue-integrable periodic function is continuous. -/
theorem fejer_mean_locally_uniform (f : ℝ → ℂ) (hp : Function.Periodic f (2 * Real.pi))
    (hi : IntervalIntegrable f volume (-Real.pi) Real.pi) {U S : Set ℝ}
    (hU : IsOpen U) (hS : IsCompact S) (hSnonempty : S.Nonempty) (hSU : S ⊆ U)
    (hf : ContinuousOn f U) :
    TendstoUniformlyOn (fun N : ℕ => fun x : ℝ =>
      fejer_mean hp.lift (N - 1) (x : PeriodicCircle)) f atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, _hδπ, hnear⟩ :=
    local_oscillation_on_compact f hU hS hSU hf (ε / 2) (half_pos hε)
  obtain ⟨z, _hz, hmax⟩ := hS.exists_isMaxOn hSnonempty (hf.mono hSU).norm
  let M := sSup ((fun y : ℝ => ‖f y‖) '' S)
  have hbounded : BddAbove ((fun y : ℝ => ‖f y‖) '' S) := ⟨‖f z‖, by
    rintro _ ⟨x, hx, rfl⟩
    exact hmax hx⟩
  have hM (x : ℝ) (hx : x ∈ S) : ‖f x‖ ≤ M := le_csSup hbounded ⟨x, hx, rfl⟩
  let L := (2 * Real.pi)⁻¹ * ∫ t in -Real.pi..Real.pi, ‖f t‖
  let C := (L + M) / Real.sin (δ / 2) ^ 2
  have hfar : ∀ᶠ N : ℕ in atTop, C / (N : ℝ) < ε / 2 :=
    (tendsto_const_div_atTop_nhds_zero_nat C).eventually (eventually_lt_nhds (half_pos hε))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hfar] with N hN hTail x hx
  have hbound := fejer_local_error_bound f hp hi (N - 1) x δ (ε / 2) hδ (half_pos hε).le (hnear x hx)
  have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
    rw [Nat.cast_sub hN, Nat.cast_one, sub_add_cancel]
  rw [dist_comm, dist_eq_norm]
  calc
    _ ≤ ε / 2 + (L + ‖f x‖) / ((N : ℝ) * Real.sin (δ / 2) ^ 2) := by simpa only [hcast] using hbound
    _ ≤ ε / 2 + (L + M) / ((N : ℝ) * Real.sin (δ / 2) ^ 2) :=
      add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add le_rfl (hM x hx)) (by positivity))
    _ = ε / 2 + C / (N : ℝ) := by simp only [C, div_div, mul_comm]
    _ < ε := by linarith

end
end MathLibrary.FourierAndHarmonicAnalysis
