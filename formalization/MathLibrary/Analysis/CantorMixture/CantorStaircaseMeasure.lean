import Mathlib.Topology.Instances.CantorSet
import Mathlib.Probability.CDF
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecificLimits.Basic

namespace MathLibrary.Analysis

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

private noncomputable def fairDigitMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private instance : IsProbabilityMeasure fairDigitMeasure := ⟨by
  norm_num [fairDigitMeasure, Measure.add_apply, Measure.smul_apply]
  simpa only [one_div] using ENNReal.add_halves 1⟩

private theorem fairDigitMeasure_singleton (b : Bool) : fairDigitMeasure {b} = 1 / 2 := by
  cases b <;> norm_num [fairDigitMeasure, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply']

private noncomputable def fairBitSequenceMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ => fairDigitMeasure)

private instance : IsProbabilityMeasure fairBitSequenceMeasure := by
  unfold fairBitSequenceMeasure
  infer_instance

private theorem fairBitSequenceMeasure_singleton (b : ℕ → Bool) : fairBitSequenceMeasure {b} = 0 := by
  have hLe (n : ℕ) : fairBitSequenceMeasure {b} ≤ (1 / 2 : ℝ≥0∞) ^ n := by
    have hSubset : {b} ⊆ ((Finset.range n : Finset ℕ) : Set ℕ).pi (fun i => {b i}) := by
      intro c hc
      rcases mem_singleton_iff.1 hc with rfl
      exact fun _ _ => rfl
    refine (measure_mono hSubset).trans_eq ?_
    rw [fairBitSequenceMeasure, Measure.infinitePi_pi _ (by measurability)]
    simp [fairDigitMeasure_singleton]
  have hLimit := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (1 / 2 : ℝ≥0∞) < 1)
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hLimit hLe) bot_le

private noncomputable def cantorDigitMap (v : ℕ → Bool) : ℝ := (cantorSetHomeomorphNatToBool.symm v).val

private theorem measurable_cantorDigitMap : Measurable cantorDigitMap :=
  (continuous_subtype_val.comp cantorSetHomeomorphNatToBool.symm.continuous).measurable

/-- The standard Cantor probability distribution, given by independent fair ternary digits 0 and 2. -/
noncomputable def ternaryCantorMeasure : Measure ℝ := Measure.map cantorDigitMap fairBitSequenceMeasure

instance : IsProbabilityMeasure ternaryCantorMeasure :=
  Measure.isProbabilityMeasure_map measurable_cantorDigitMap.aemeasurable

theorem ternaryCantorMeasure_complement : ternaryCantorMeasure cantorSetᶜ = 0 := by
  unfold ternaryCantorMeasure
  rw [Measure.map_apply measurable_cantorDigitMap isClosed_cantorSet.measurableSet.compl]
  have h : cantorDigitMap ⁻¹' cantorSetᶜ = ∅ := by
    ext b
    simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
    exact (cantorSetHomeomorphNatToBool.symm b).property
  rw [h, measure_empty]

theorem ternaryCantorMeasure_singleton (x : ℝ) : ternaryCantorMeasure {x} = 0 := by
  unfold ternaryCantorMeasure
  rw [Measure.map_apply measurable_cantorDigitMap (measurableSet_singleton x)]
  by_cases h : ∃ v, cantorDigitMap v = x
  · obtain ⟨v, hv⟩ := h
    have hEq : cantorDigitMap ⁻¹' {x} = {v} := by
      ext w
      change cantorDigitMap w = x ↔ w = v
      rw [← hv]
      exact ⟨fun he => cantorSetHomeomorphNatToBool.symm.injective (Subtype.ext he), fun he => congrArg cantorDigitMap he⟩
    rw [hEq, fairBitSequenceMeasure_singleton]
  · have hEq : cantorDigitMap ⁻¹' {x} = ∅ := by
      ext w
      exact ⟨fun hw => (h ⟨w, hw⟩).elim, False.elim⟩
    rw [hEq, measure_empty]

/-- The Cantor staircase is the CDF of the standard Cantor distribution. -/
noncomputable def ternaryCantorStaircase : StieltjesFunction ℝ := cdf ternaryCantorMeasure

theorem measure_ternaryCantorStaircase : ternaryCantorStaircase.measure = ternaryCantorMeasure :=
  measure_cdf _

theorem continuous_ternaryCantorStaircase : Continuous (ternaryCantorStaircase : ℝ → ℝ) := by
  apply continuous_iff_continuousAt.2
  intro x
  have h := ternaryCantorStaircase.measure_singleton x
  rw [measure_ternaryCantorStaircase, ternaryCantorMeasure_singleton] at h
  have hLe := sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp h.symm)
  have hEq : Function.leftLim ternaryCantorStaircase x = ternaryCantorStaircase x :=
    le_antisymm (ternaryCantorStaircase.mono.leftLim_le le_rfl) hLe
  exact ternaryCantorStaircase.mono.continuousAt_iff_leftLim_eq_rightLim.mpr
    (hEq.trans (ternaryCantorStaircase.rightLim_eq x).symm)

theorem ternaryCantorStaircase_zero : ternaryCantorStaircase 0 = 0 := by
  have hSub : Iic (0 : ℝ) ⊆ cantorSetᶜ ∪ {0} := by
    intro x hx
    by_cases h : x ∈ cantorSet
    · exact Or.inr (le_antisymm hx (cantorSet_subset_unitInterval h).1)
    · exact Or.inl h
  have hNull : ternaryCantorMeasure (Iic 0) = 0 := by
    apply le_antisymm _ bot_le
    calc
      ternaryCantorMeasure (Iic 0) ≤ ternaryCantorMeasure (cantorSetᶜ ∪ {0}) := measure_mono hSub
      _ ≤ ternaryCantorMeasure cantorSetᶜ + ternaryCantorMeasure {0} := measure_union_le _ _
      _ = 0 := by rw [ternaryCantorMeasure_complement, ternaryCantorMeasure_singleton, add_zero]
  rw [ternaryCantorStaircase, cdf_eq_real, Measure.real, hNull, ENNReal.toReal_zero]

theorem ternaryCantorStaircase_one : ternaryCantorStaircase 1 = 1 := by
  have hK : ∀ᵐ x ∂ternaryCantorMeasure, x ∈ cantorSet := ae_iff.mpr ternaryCantorMeasure_complement
  have hEq : Iic (1 : ℝ) =ᵐ[ternaryCantorMeasure] univ := hK.mono fun _ hx =>
    propext ⟨fun _ => trivial, fun _ => (cantorSet_subset_unitInterval hx).2⟩
  rw [ternaryCantorStaircase, cdf_eq_real, Measure.real, measure_congr hEq, measure_univ, ENNReal.toReal_one]

/-- The true distribution function is locally constant away from its Cantor support. -/
theorem eventuallyEq_ternaryCantorStaircase_of_not_mem {x : ℝ} (hx : x ∉ cantorSet) :
    (ternaryCantorStaircase : ℝ → ℝ) =ᶠ[𝓝 x] fun _ => ternaryCantorStaircase x := by
  obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp isClosed_cantorSet.isOpen_compl x hx
  have hLocal {a b : ℝ} (ha : a ∈ Metric.ball x δ) (hb : b ∈ Metric.ball x δ) (hab : a ≤ b) :
      ternaryCantorStaircase a = ternaryCantorStaircase b := by
    have hSub : Ioc a b ⊆ cantorSetᶜ := by
      intro z hz
      apply hBall
      simp only [Metric.mem_ball, Real.dist_eq, abs_lt] at ha hb ⊢
      exact ⟨by linarith [ha.1, hz.1], by linarith [hb.2, hz.2]⟩
    have hNull : ternaryCantorMeasure (Ioc a b) = 0 :=
      measure_mono_null hSub ternaryCantorMeasure_complement
    have h := ternaryCantorStaircase.measure_Ioc a b
    rw [measure_ternaryCantorStaircase, hNull] at h
    exact le_antisymm (ternaryCantorStaircase.mono hab) (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp h.symm))
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  rcases le_total y x with h | h
  · exact hLocal hy (Metric.mem_ball_self hδ) h
  · exact (hLocal (Metric.mem_ball_self hδ) hy h).symm

end MathLibrary.Analysis
