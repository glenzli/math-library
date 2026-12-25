import MathLibrary.Probability.Estimation.SampleMoments
import MathLibrary.Probability.DiscreteDistributions.BernoulliBinomial

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace MathLibrary.Probability.Estimation

open MathLibrary.Probability.DiscreteDistributions

noncomputable section

/-- Four independent observations have the two exact count probabilities from the example. -/
theorem four_bernoulli_count_probabilities {p : ℝ≥0} (hp : p ≤ 1) :
    let law := Measure.pi (fun _ : Fin 4 => (PMF.bernoulli p hp).toMeasure)
    law.real {x | successCount x = 0} = (1 - (p : ℝ)) ^ 4 ∧
      law.real {x | successCount x = 1} = 4 * (p : ℝ) * (1 - (p : ℝ)) ^ 3 := by
  dsimp only
  let law := Measure.pi (fun _ : Fin 4 => (PMF.bernoulli p hp).toMeasure)
  have hread (k : Fin 5) : law.real {x | successCount x = k} = (PMF.binomial p hp 4 k).toReal := by
    change (law (successCount ⁻¹' {k})).toReal = _
    rw [← Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
      bernoulli_product_map_successCount hp 4,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have hp' : (p : ℝ≥0∞) ≤ 1 := ENNReal.coe_le_coe.mpr hp
  have hs : (1 - (p : ℝ≥0∞)).toReal = 1 - (p : ℝ) := by
    rw [ENNReal.toReal_sub_of_le hp' ENNReal.coe_ne_top, ENNReal.toReal_one, ENNReal.coe_toReal]
  constructor
  · rw [hread, PMF.binomial_apply_zero, ENNReal.toReal_pow, hs]
  · rw [hread, PMF.binomial_apply]
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_pow, hs]
    ring

/-- The fair four-observation example has probabilities one sixteenth and one quarter. -/
theorem four_fair_count_probabilities :
    let law := Measure.pi (fun _ : Fin 4 => (PMF.bernoulli (1/2) (by norm_num)).toMeasure)
    law.real {x | successCount x = 0} = 1/16 ∧ law.real {x | successCount x = 1} = 1/4 := by
  obtain ⟨h0, h1⟩ := four_bernoulli_count_probabilities (p := 1/2) (by norm_num)
  constructor
  · exact h0.trans (by norm_num)
  · exact h1.trans (by norm_num)

/-- Both observations report the same fair bit in the dependent example. -/
def copiedObservation (_ : Fin 2) (b : Bool) : ℝ := if b then 1 else 0

private def fairLaw : Measure Bool := (PMF.bernoulli (1/2) (by norm_num)).toMeasure

theorem copiedObservation_same_law : fairLaw.map (copiedObservation 0) =
    fairLaw.map (copiedObservation 1) := rfl

theorem copiedObservation_joint_mass : fairLaw.real {b | copiedObservation 0 b = 1 ∧
      copiedObservation 1 b = 1} = 1/2 := by
  have hset : {b | copiedObservation 0 b = 1 ∧ copiedObservation 1 b = 1} = {true} := by
    ext b
    cases b <;> norm_num [copiedObservation]
  rw [hset, fairLaw, measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  norm_num [PMF.bernoulli_apply]

theorem copiedObservation_not_independent :
    ¬IndepFun (copiedObservation 0) (copiedObservation 1) fairLaw := by
  intro h
  have hEq : copiedObservation 0 ⁻¹' ({1} : Set ℝ) = {true} := by
    ext b
    cases b <;> norm_num [copiedObservation]
  have hOne : fairLaw.real ({true} : Set Bool) = 1/2 := by
    rw [fairLaw, measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    norm_num [PMF.bernoulli_apply]
  have hEq' : copiedObservation 1 ⁻¹' ({1} : Set ℝ) = {true} := hEq
  have ht := h.measure_inter_preimage_eq_mul ({1} : Set ℝ) ({1} : Set ℝ)
    (measurableSet_singleton _) (measurableSet_singleton _)
  rw [hEq, hEq', inter_self] at ht
  have hr := congrArg ENNReal.toReal ht
  rw [ENNReal.toReal_mul, ← measureReal_def, hOne] at hr
  norm_num at hr

/-- With the copied bit, the mean of two readings keeps the one-reading variance. -/
theorem copiedObservation_average_moments :
    let average := fun b : Bool => (copiedObservation 0 b + copiedObservation 1 b) / 2
    (∫ b, average b ∂fairLaw) = 1/2 ∧ Var[average; fairLaw] = 1/4 := by
  dsimp only
  have hF : (fun b => (copiedObservation 0 b + copiedObservation 1 b) / 2) =
      fun b => cond b (1 : ℝ) 0 := by
    funext b
    cases b <;> norm_num [copiedObservation]
  rw [hF, fairLaw, PMF.bernoulli_expectation (by norm_num), bernoulli_indicator_variance (by norm_num)]
  norm_num

/-- With independent readings, the same two-reading average has variance one eighth. -/
theorem independentFairObservation_average_variance :
    let law := Measure.pi (fun _ : Fin 2 => fairLaw)
    Var[fun x : Fin 2 → Bool => (∑ i, cond (x i) (1 : ℝ) 0) / 2; law] = 1/8 := by
  dsimp only
  have hv := (sample_mean_moments (PMF.bernoulli (1/2) (by norm_num))
    (fun b => cond b (1 : ℝ) 0) (n := 2) (by decide)).2
  rw [bernoulli_indicator_variance (by norm_num)] at hv
  norm_num at hv
  simpa [Fin.sum_univ_two, fairLaw] using hv

end

end MathLibrary.Probability.Estimation
