import MathLibrary.Probability.ContinuousDistributions.DensityCDF
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.Portmanteau

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace MathLibrary.Probability.WeakConvergence

open MathLibrary.Probability.ContinuousDistributions

/-- The textbook's characterization of convergence at continuity points of the limit CDF. -/
def CdfConverges {ι : Type*} (laws : ι → ProbabilityMeasure ℝ) (l : Filter ι)
    (law : ProbabilityMeasure ℝ) : Prop :=
  ∀ t : ℝ, ContinuousAt (cdf (law : Measure ℝ)) t →
    Tendsto (fun n => cdf (laws n : Measure ℝ) t) l (𝓝 (cdf (law : Measure ℝ) t))

/-- Continuity of the limit CDF makes the half-line boundary null, so weak convergence
controls the probability of the whole closed half-line. -/
theorem cdfConverges_of_weak {ι : Type*} {laws : ι → ProbabilityMeasure ℝ} {l : Filter ι}
    {law : ProbabilityMeasure ℝ} (h : Tendsto laws l (𝓝 law)) : CdfConverges laws l law := by
  intro t ht
  have hNull : (law : Measure ℝ) (frontier (Iic t)) = 0 := by
    rw [frontier_Iic]
    exact (cdf_continuousAt_iff_no_point_mass _ _).mp ht
  have hM := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hNull
  have hMass := (ENNReal.tendsto_toReal (measure_ne_top (law : Measure ℝ) (Iic t))).comp hM
  simpa only [cdf_eq_real, measureReal_def, Function.comp_def] using hMass

/-- Convergence in probability gives the exact CDF conclusion for real random variables. -/
theorem cdfConverges_of_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hX : ∀ n, AEMeasurable (X n) μ) (hY : AEMeasurable Y μ)
    (h : TendstoInMeasure μ X atTop Y) :
    CdfConverges (fun n => ⟨μ.map (X n), Measure.isProbabilityMeasure_map (hX n)⟩) atTop
      ⟨μ.map Y, Measure.isProbabilityMeasure_map hY⟩ :=
  cdfConverges_of_weak (h.tendstoInDistribution_of_aemeasurable hX hY).tendsto

private theorem shiftedReciprocal_tendsto :
    Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)

/-- The pointwise limit of the instrument's CDFs has a strict threshold at zero. -/
theorem positiveConstantReadings_pointwise (t : ℝ) :
    Tendsto (fun n : ℕ => cdf (Measure.dirac (1 / ((n : ℝ) + 1))) t) atTop
      (𝓝 (if 0 < t then 1 else 0)) := by
  by_cases hpos : 0 < t
  · rw [if_pos hpos]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [shiftedReciprocal_tendsto.eventually (Iio_mem_nhds hpos)] with n hn
    have hn' : 1 / ((n : ℝ) + 1) < t := hn
    rw [deterministicTime_cdf, if_pos hn'.le]
  · rw [if_neg hpos]
    have hvalue (n : ℕ) : cdf (Measure.dirac (1 / ((n : ℝ) + 1))) t = 0 := by
      rw [deterministicTime_cdf, if_neg (not_le.mpr ((le_of_not_gt hpos).trans_lt (by positivity)))]
    simpa only [hvalue] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

/-- The strict-threshold pointwise limit cannot be a CDF because its right limit at zero is one. -/
theorem positiveConstantReadings_pointwise_not_cdf (μ : Measure ℝ) :
    (fun t : ℝ => if 0 < t then 1 else 0) ≠ (cdf μ : ℝ → ℝ) := by
  intro h
  have hatzero : cdf μ 0 = 0 := by simpa using (congrFun h (0 : ℝ)).symm
  have hRight : Tendsto (cdf μ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc := ((cdf μ).right_continuous 0).mono (Ioi_subset_Ici_self : Ioi (0 : ℝ) ⊆ Ici 0)
    simpa only [ContinuousWithinAt, hatzero] using hc
  have hOne : Tendsto (cdf μ) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
    rw [← congrFun h t, if_pos (show 0 < t from ht)]
  exact zero_ne_one (tendsto_nhds_unique hRight hOne)

/-- The descending deterministic readings converge in distribution, while the CDFs at the
jump location stay zero instead of the limit law's value one. The index `n=0` uses time one. -/
theorem positiveConstantReadings_cdf :
    let laws : ℕ → ProbabilityMeasure ℝ := fun n => ⟨Measure.dirac (1 / ((n : ℝ) + 1)), inferInstance⟩
    let law : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
    CdfConverges laws atTop law ∧ (∀ n, cdf (laws n : Measure ℝ) 0 = 0) ∧ cdf (law : Measure ℝ) 0 = 1 := by
  let laws : ℕ → ProbabilityMeasure ℝ := fun n => ⟨Measure.dirac (1 / ((n : ℝ) + 1)), inferInstance⟩
  let law : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
  refine ⟨?_,?_,?_⟩
  · change CdfConverges laws atTop law
    intro t ht
    have ht0 : t ≠ 0 := by
      intro h
      subst t
      have he := (cdf_continuousAt_iff_no_point_mass (law : Measure ℝ) 0).mp ht
      change Measure.dirac (0 : ℝ) {0} = 0 at he
      simp at he
    change Tendsto (fun n : ℕ => cdf (Measure.dirac (1 / ((n : ℝ) + 1))) t) atTop
      (𝓝 (cdf (Measure.dirac 0) t))
    have he : cdf (Measure.dirac 0) t = if 0 < t then 1 else 0 := by
      rw [deterministicTime_cdf]
      by_cases hpos : 0 < t
      · rw [if_pos hpos, if_pos hpos.le]
      · have hneg := (lt_or_gt_of_ne ht0).resolve_right hpos
        rw [if_neg hpos, if_neg (not_le.mpr hneg)]
    rw [he]
    exact positiveConstantReadings_pointwise t
  · intro n
    change cdf (Measure.dirac (1 / ((n : ℝ) + 1))) 0 = 0
    rw [deterministicTime_cdf, if_neg (not_le.mpr (by positivity : 0 < 1/((n:ℝ)+1)))]
  · change cdf (Measure.dirac 0) 0 = 1
    rw [deterministicTime_cdf, if_pos le_rfl]

end MathLibrary.Probability.WeakConvergence
