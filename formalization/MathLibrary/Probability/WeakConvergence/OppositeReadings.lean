import MathLibrary.Probability.WeakConvergence.CdfLimits
import MathLibrary.Probability.WeakLaw.SampleMean

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace MathLibrary.Probability.WeakConvergence

/-- The reading obtained by reversing the sign of the fair input. -/
noncomputable def oppositeReadout (w : Bool) : ℝ := -signedFairValue w

private theorem signedFair_negation_preserves_measure : signedFairLaw.map Bool.not = signedFairLaw := by
  let p := PMF.bernoulli (1/2) (by norm_num)
  have h : p.map Bool.not = p := by
    ext b
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    cases b <;> norm_num [p,PMF.bernoulli_apply]
  change p.toMeasure.map Bool.not = p.toMeasure
  rw [PMF.toMeasure_map Bool.not p Measurable.of_discrete, h]

local instance signedFairLaw_probabilityForCdf : IsProbabilityMeasure signedFairLaw :=
  inferInstanceAs (IsProbabilityMeasure (PMF.bernoulli (1/2) (by norm_num)).toMeasure)

/-- Opposite readings have equal pushforward laws because flipping the fair input preserves its law. -/
theorem oppositeReadout_same_law : signedFairLaw.map oppositeReadout = signedFairLaw.map signedFairValue := by
  have hComp : oppositeReadout = signedFairValue ∘ Bool.not := by
    funext b
    cases b <;> norm_num [oppositeReadout,signedFairValue]
  rw [hComp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    signedFair_negation_preserves_measure]

/-- The signed reading has the exact three-step CDF, including both endpoint jumps. -/
theorem signedFairReading_cdf (t : ℝ) :
    cdf (signedFairLaw.map signedFairValue) t = if t < -1 then 0 else if t < 1 then 1/2 else 1 := by
  letI : IsProbabilityMeasure (signedFairLaw.map signedFairValue) :=
    Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable
  rw [cdf_eq_real, map_measureReal_apply Measurable.of_discrete measurableSet_Iic]
  split_ifs with h0 h1
  · have he : signedFairValue ⁻¹' Iic t = ∅ := by
      ext b
      cases b <;> simp [mem_Iic,signedFairValue] <;> linarith
    rw [he,measureReal_empty]
  · have he : signedFairValue ⁻¹' Iic t = {false} := by
      ext b
      cases b <;> simp [mem_Iic,signedFairValue, le_of_not_gt h0, not_le.mpr h1]
    rw [he, signedFairLaw, measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    norm_num [PMF.bernoulli_apply]
  · have he : signedFairValue ⁻¹' Iic t = univ := by
      ext b
      cases b <;> simp [mem_Iic,signedFairValue] <;> linarith [le_of_not_gt h1]
    rw [he,probReal_univ]

/-- Repeated opposite readings converge in distribution to the original fair sign, even though
their pointwise distance stays two and the large-error event has probability one. -/
theorem oppositeReadout_cdf_convergence_and_probability_failure :
    let μ := signedFairLaw
    let X := signedFairValue
    let Y : ℕ → Bool → ℝ := fun _ => oppositeReadout
    let laws : ℕ → ProbabilityMeasure ℝ := fun _ =>
      ⟨μ.map oppositeReadout, Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable⟩
    let law : ProbabilityMeasure ℝ := ⟨μ.map X, Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable⟩
    CdfConverges laws atTop law ∧
      (∀ w : Bool, |oppositeReadout w - X w| = 2) ∧
      μ.real {w | oppositeReadout w = X w} = 0 ∧
      μ.real {w | 1 < |oppositeReadout w - X w|} = 1 ∧ ¬ TendstoInMeasure μ Y atTop X := by
  have hDiff (w : Bool) : |oppositeReadout w - signedFairValue w| = 2 := by
    cases w <;> norm_num [signedFairValue,oppositeReadout]
  have hEq : {w | oppositeReadout w = signedFairValue w} = ∅ := by
    ext w
    cases w <;> norm_num [signedFairValue,oppositeReadout]
  have hTail : {w : Bool | 1 < |oppositeReadout w - signedFairValue w|} = univ := by
    ext w
    simp [hDiff]
  dsimp only
  refine ⟨?_,hDiff,by rw [hEq,measureReal_empty],by rw [hTail,probReal_univ],?_⟩
  · intro t _
    change Tendsto (fun _ : ℕ => cdf (signedFairLaw.map oppositeReadout) t) atTop
      (𝓝 (cdf (signedFairLaw.map signedFairValue) t))
    rw [oppositeReadout_same_law]
    exact tendsto_const_nhds
  · intro h
    have himpossible := (MathLibrary.Probability.WeakLaw.tendstoInMeasure_iff_real_strict_tail _).mp h 1 zero_lt_one
    simp only [hTail,probReal_univ] at himpossible
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds himpossible)

end MathLibrary.Probability.WeakConvergence
