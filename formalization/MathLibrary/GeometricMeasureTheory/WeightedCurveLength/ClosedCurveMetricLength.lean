import MathLibrary.Analysis.MetricDerivative
import MathLibrary.GeometricMeasureTheory.LipschitzCurveArea.LipschitzCurveAreaMultiplicity

namespace MathLibrary.GeometricMeasureTheory

open Filter Set MeasureTheory MathLibrary.Analysis
open scoped ENNReal NNReal Topology

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

private theorem metric_quotient_tendsto_norm {n : ℕ} {f : ℝ → 𝔼[n]} {t : ℝ} {v : 𝔼[n]}
    (h : HasDerivAt f v t) :
    Tendsto (fun r : ℝ => dist (f (t + r)) (f t) / |r|) (𝓝[≠] 0) (𝓝 ‖v‖) := by
  simpa only [norm_smul, Real.norm_eq_abs, abs_inv, ← div_eq_inv_mul, dist_eq_norm] using
    h.tendsto_slope_zero.norm

private theorem punctured_nhds_le_metric_speed_filter {a b t : ℝ} (ht : t ∈ Ioo a b) :
    𝓝[≠] (0 : ℝ) ≤ 𝓝[{r : ℝ | r ≠ 0 ∧ t + r ∈ Icc a b}] 0 := by
  have hTranslate : Tendsto (fun r : ℝ => t + r) (𝓝[≠] (0 : ℝ)) (𝓝 t) := by
    have hContinuous : Continuous (fun r : ℝ => t + r) := continuous_const.add continuous_id'
    simpa only [add_zero] using
      (hContinuous.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
  filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ),
    hTranslate.eventually (Icc_mem_nhds ht.1 ht.2)] with r hr hMem
  exact ⟨by simpa only [mem_compl_iff, mem_singleton_iff] using hr, hMem⟩

/-- The length defined by the original partition sums equals the time
integral of the true Euclidean speed.

Math Workspace anchor: h-f814250303a6dcbf
-/
theorem closedCurve_eVariationOn_eq_lintegral_speed {a b : ℝ} {n : ℕ}
    (hab : a ≤ b) {γ : Icc a b → 𝔼[n]} {K : ℝ≥0} (hγ : LipschitzWith K γ) :
    eVariationOn (IccExtend hab γ) (Icc a b) =
      ∫⁻ t in Icc a b, ENNReal.ofReal (closedCurveSpeed hab γ t) := by
  let f := IccExtend hab γ
  have hf : LipschitzWith K f := lipschitzWith_closedCurveExtend hab hγ
  obtain ⟨m, _, hm, hMetric, _, hLength⟩ := exists_measurable_metric_speed hab
    (hasIntervalIntegralControlOn_const_of_lipschitzOnWith hf.lipschitzOnWith)
  have hDiff : ∀ᵐ t ∂volume.restrict (Ioo a b), DifferentiableAt ℝ f t :=
    ae_restrict_of_ae hf.ae_differentiableAt
  have hAgree : (fun t => closedCurveSpeed hab γ t) =ᵐ[volume.restrict (Ioo a b)] m := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hMetric, hDiff] with t ht hMetricAt hDiffAt
    have hVectorSpeed := metric_quotient_tendsto_norm hDiffAt.hasDerivAt
    have hMetricSpeed := hMetricAt.mono_left (punctured_nhds_le_metric_speed_filter ht)
    rw [closedCurveSpeed_eq_norm_deriv_of_mem_Ioo hab γ ht]
    exact tendsto_nhds_unique hVectorSpeed hMetricSpeed
  rw [restrict_Ioo_eq_restrict_Icc] at hAgree
  have hInt : Integrable m (volume.restrict (Icc a b)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hm.integrable
  calc
    _ = ENNReal.ofReal (∫ t in a..b, m t) :=
      hLength (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    _ = ∫⁻ t in Icc a b, ENNReal.ofReal (m t) := by
      rw [intervalIntegral.integral_of_le hab]
      change ENNReal.ofReal (∫ t, m t ∂volume.restrict (Ioc a b)) = _
      rw [restrict_Ioc_eq_restrict_Icc]
      exact ofReal_integral_eq_lintegral_ofReal hInt hm.nonneg
    _ = _ := lintegral_congr_ae (hAgree.symm.fun_comp ENNReal.ofReal)

/-- The ordinary finite parameter length is the Lebesgue integral of the
original speed on the closed parameter interval.

Math Workspace anchor: h-f814250303a6dcbf
-/
theorem closedCurve_parameterLength_eq_integral_speed {a b : ℝ} {n : ℕ}
    (hab : a ≤ b) {γ : Icc a b → 𝔼[n]} {K : ℝ≥0} (hγ : LipschitzWith K γ) :
    (eVariationOn (IccExtend hab γ) (Icc a b)).toReal =
      ∫ t in Icc a b, closedCurveSpeed hab γ t := by
  rw [closedCurve_eVariationOn_eq_lintegral_speed hab hγ]
  have hNonneg : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Icc a b)] closedCurveSpeed hab γ :=
    Eventually.of_forall fun _ => norm_nonneg _
  exact (integral_eq_lintegral_of_nonneg_ae hNonneg
    (integrableOn_closedCurveSpeed hab hγ measurableSet_Icc subset_rfl).aestronglyMeasurable).symm

end MathLibrary.GeometricMeasureTheory
