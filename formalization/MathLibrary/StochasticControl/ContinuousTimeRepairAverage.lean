import MathLibrary.StochasticControl.ContinuousTimeAverageBias
import MathLibrary.StochasticControl.ContinuousTimeClockExample
import MathLibrary.StochasticControl.ContinuousTimeResidualExample

/-! The exact action comparison and the two mixing certificates of Exercises 16.2 and 16.3. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl.ContinuousTime.ClockExample

open AverageCost

noncomputable section

private theorem fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> decide

private theorem clock_pos : (0 : ℝ) < 3 := by norm_num

private theorem only_action_zero (a : repairRates.Action 0) : a = (0 : Fin 1) :=
  @Subsingleton.elim (Fin 1) inferInstance a 0

private abbrev repairRow (i : Fin 2) (a : repairRates.Action i) : Distribution (Fin 2) :=
  repairRates.uniformizedRow clock_pos i a (repair_clock_bound i a)

private theorem concrete_rows :
    ((repairRow 0 (0 : Fin 1)).weight 0 = 1 / 3 ∧ (repairRow 0 (0 : Fin 1)).weight 1 = 2 / 3) ∧
      ((repairRow 1 (0 : Fin 2)).weight 0 = 1 / 3 ∧ (repairRow 1 (0 : Fin 2)).weight 1 = 2 / 3) ∧
      ((repairRow 1 (1 : Fin 2)).weight 0 = 1 ∧ (repairRow 1 (1 : Fin 2)).weight 1 = 0) := by
  obtain ⟨h₀, hs, hf, -⟩ := repair_clock_rows
  exact ⟨Prod.mk.inj h₀, Prod.mk.inj hs, Prod.mk.inj hf⟩

private def sourceActionValue (w : Fin 2 → ℝ) (i : Fin 2) (a : repairRates.Action i) : ℝ :=
  repairRates.cost i a + repairRates.generatorAction w i a

private theorem source_action_values (w : Fin 2 → ℝ) :
    sourceActionValue w 0 (0 : Fin 1) = 2 * (w 1 - w 0) ∧
      sourceActionValue w 1 (0 : Fin 2) = 1 + w 0 - w 1 ∧
      sourceActionValue w 1 (1 : Fin 2) = 4 / 3 + 3 * (w 0 - w 1) := by
  obtain ⟨⟨h₀₀, h₀₁⟩, ⟨hs₀, hs₁⟩, ⟨hf₀, hf₁⟩⟩ := concrete_rows
  have hc₀ : repairRates.cost 0 (0 : Fin 1) = 0 := rfl
  have hcs : repairRates.cost 1 (0 : Fin 2) = 1 := rfl
  have hcf : repairRates.cost 1 (1 : Fin 2) = 4 / 3 := rfl
  have he (i : Fin 2) (a : repairRates.Action i) :
      sourceActionValue w i a = repairRates.cost i a +
        3 * (((repairRow i a).weight 0 * w 0 + (repairRow i a).weight 1 * w 1) - w i) := by
    rw [sourceActionValue, ← repairRates.uniformized_generator clock_pos i a (repair_clock_bound i a),
      Distribution.mean, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_⟩
  · rw [he, hc₀, h₀₀, h₀₁]
    ring
  · rw [he, hcs, hs₀, hs₁]
    ring
  · rw [he, hcf, hf₀, hf₁]
    ring

/-- Math Workspace anchor: h-5fad1835b610e4d0

The genuine rate-action minima are the ones in the paired answer. -/
theorem repair_generator_minima (w : Fin 2 → ℝ) :
    repairRates.generatorMinimum w 0 = 2 * (w 1 - w 0) ∧
      repairRates.generatorMinimum w 1 = min (1 + w 0 - w 1) (4 / 3 + 3 * (w 0 - w 1)) := by
  obtain ⟨h₀, hs, hf⟩ := source_action_values w
  constructor
  · let f := sourceActionValue w 0
    change Finset.univ.inf' Finset.univ_nonempty f = _
    rw [← h₀]
    refine le_antisymm (Finset.inf'_le f (Finset.mem_univ (0 : Fin 1))) (Finset.le_inf' _ _ fun a _ => ?_)
    have ha := only_action_zero a
    rw [ha]
  · let f := sourceActionValue w 1
    change Finset.univ.inf' Finset.univ_nonempty f = _
    rw [← hs, ← hf]
    refine le_antisymm (le_min (Finset.inf'_le f (Finset.mem_univ (0 : Fin 2))) (Finset.inf'_le f (Finset.mem_univ (1 : Fin 2))))
      (Finset.le_inf' _ _ fun a _ => ?_)
    change min (f (0 : Fin 2)) (f (1 : Fin 2)) ≤ f a
    obtain (ha | ha) := fin_two_cases a
    · rw [ha]
      exact min_le_left _ _
    · rw [ha]
      exact min_le_right _ _

/-- Math Workspace anchor: h-5fad1835b610e4d0

The source bias table uses reference state zero. -/
def repairAverageBias (i : Fin 2) : ℝ := if i = 0 then 0 else 4 / 15

/-- Math Workspace anchor: h-5fad1835b610e4d0

The original average equation holds and the fast action has the smaller value. -/
theorem repair_average_equation :
    repairAverageBias 0 = 0 ∧ (∀ i, (8 / 15 : ℝ) = repairRates.generatorMinimum repairAverageBias i) ∧
      sourceActionValue repairAverageBias 1 (0 : Fin 2) = 11 / 15 ∧
        sourceActionValue repairAverageBias 1 (1 : Fin 2) = 8 / 15 :=
  by
    obtain ⟨h₀, h₁⟩ := repair_generator_minima repairAverageBias
    obtain ⟨-, hs, hf⟩ := source_action_values repairAverageBias
    refine ⟨by norm_num [repairAverageBias], ?_, ?_, ?_⟩
    · intro i
      obtain (hi | hi) := fin_two_cases i
      · rw [hi, h₀]
        norm_num [repairAverageBias]
      · rw [hi, h₁]
        norm_num [repairAverageBias, min_def]
    · rw [hs]
      norm_num [repairAverageBias]
    · rw [hf]
      norm_num [repairAverageBias]

/-- Math Workspace anchor: h-5fad1835b610e4d0

All reference-normalized solutions have the exact source gain and bias. -/
theorem repair_average_components (g : ℝ) (h : Fin 2 → ℝ) (hz : h 0 = 0)
    (hh : ∀ i, g = repairRates.generatorMinimum h i) : g = 8 / 15 ∧ h 1 = 4 / 15 := by
  obtain ⟨h₀, h₁⟩ := repair_generator_minima h
  have e₀ := (hh 0).trans h₀
  have e₁ := (hh 1).trans h₁
  rw [hz, sub_zero] at e₀
  rw [hz, add_zero, zero_sub] at e₁
  rw [show (4 / 3 : ℝ) + 3 * -h 1 = 4 / 3 - 3 * h 1 by ring] at e₁
  by_cases hcmp : 1 - h 1 ≤ 4 / 3 - 3 * h 1
  · rw [min_eq_left hcmp] at e₁
    linarith only [e₀, e₁, hcmp]
  · rw [min_eq_right (le_of_not_ge hcmp)] at e₁
    exact ⟨by linarith only [e₀, e₁], by linarith only [e₀, e₁]⟩

private theorem repairRow_weight_zero_lower (i : Fin 2) (a : repairRates.Action i) :
    (1 / 3 : ℝ) ≤ (repairRow i a).weight 0 := by
  obtain ⟨⟨h₀₀, -⟩, ⟨hs₀, -⟩, ⟨hf₀, -⟩⟩ := concrete_rows
  obtain (rfl | rfl) := fin_two_cases i
  · have ha := only_action_zero a
    rw [ha, h₀₀]
  · obtain (ha | ha) := fin_two_cases a
    · rw [ha, hs₀]
    · rw [ha, hf₀]
      norm_num

/-- Math Workspace anchor: h-616e7811999ec2c9

The full original action set has largest common mass one third with the stated point mass. -/
theorem repair_common_mass :
    repairRates.uniformizedCommonMass clock_pos repair_clock_bound = 1 / 3 ∧
      CommonMinorization (repairRates.uniformizedStage 0 clock_pos repair_clock_bound) (Distribution.dirac 0) (1 / 3) := by
  classical
  let ν : Distribution (Fin 2) := Distribution.dirac 0
  let M := repairRates.uniformizedStage 0 clock_pos repair_clock_bound
  have hν : CommonMinorization M ν (1 / 3) := by
    refine ⟨by norm_num, by norm_num, fun i a j => ?_⟩
    change (1 / 3 : ℝ) * ν.weight j ≤ (repairRow i a).weight j
    obtain (rfl | rfl) := fin_two_cases j
    · simpa [ν, Distribution.dirac] using repairRow_weight_zero_lower i a
    · simpa [ν, Distribution.dirac] using (repairRow i a).nonneg 1
  refine ⟨le_antisymm ?_ ((repairRates.uniformizedCommonMass_maximal clock_pos repair_clock_bound).2.2.1 ν _ hν), hν⟩
  obtain ⟨⟨h₀₀, -⟩, -, ⟨-, hf₁⟩⟩ := concrete_rows
  have h₀ := repairRates.uniformizedColumnMinimum_le clock_pos repair_clock_bound 0 (0 : Fin 1) 0
  have h₁ := repairRates.uniformizedColumnMinimum_le clock_pos repair_clock_bound 1 (1 : Fin 2) 1
  rw [h₀₀] at h₀
  rw [hf₁] at h₁
  rw [RateControl.uniformizedCommonMass, Fin.sum_univ_two]
  linarith only [h₀, h₁]

open ResidualExample (singleActionRates)

private theorem slowOnly_exit_zero : singleActionRates.exitRate 0 PUnit.unit = 2 := by
  have h : singleActionRates.rate 0 PUnit.unit 1 = 2 := rfl
  rw [singleActionRates.exitRate_eq_sum, Fin.sum_univ_two]
  norm_num [h]

private theorem slowOnly_exit_one : singleActionRates.exitRate 1 PUnit.unit = 1 := by
  have h : singleActionRates.rate 1 PUnit.unit 0 = 1 := rfl
  rw [singleActionRates.exitRate_eq_sum, Fin.sum_univ_two]
  norm_num [h]

private theorem slowOnly_bound (i : Fin 2) (a : singleActionRates.Action i) :
    singleActionRates.exitRate i a ≤ 3 := by
  cases a
  obtain (rfl | rfl) := fin_two_cases i
  · norm_num [slowOnly_exit_zero]
  · norm_num [slowOnly_exit_one]

/-- Math Workspace anchor: h-616e7811999ec2c9

The slow-only rows share the exact probability law in the source answer. -/
def slowOnlyCommonLaw : Distribution (Fin 2) where
  weight i := if i = 0 then 1 / 3 else 2 / 3
  nonneg i := by split_ifs <;> norm_num
  sum_eq_one := by rw [Fin.sum_univ_two]; norm_num

private theorem slowOnly_rows (i : Fin 2) (a : singleActionRates.Action i) :
    singleActionRates.uniformizedRow clock_pos i a (slowOnly_bound i a) = slowOnlyCommonLaw := by
  have hr₀ : singleActionRates.rate 0 PUnit.unit 1 = 2 := rfl
  have hr₁ : singleActionRates.rate 1 PUnit.unit 0 = 1 := rfl
  cases a
  apply distribution_eq_of_weights
  intro j
  obtain (rfl | rfl) := fin_two_cases i <;> obtain (rfl | rfl) := fin_two_cases j
  · rw [singleActionRates.uniformizedRow_self]
    norm_num [slowOnlyCommonLaw, slowOnly_exit_zero]
  · rw [singleActionRates.uniformizedRow_off _ _ _ _ _ (by decide)]
    norm_num [slowOnlyCommonLaw, hr₀]
  · rw [singleActionRates.uniformizedRow_off _ _ _ _ _ (by decide)]
    norm_num [slowOnlyCommonLaw, hr₁]
  · rw [singleActionRates.uniformizedRow_self]
    norm_num [slowOnlyCommonLaw, slowOnly_exit_one]

/-- Math Workspace anchor: h-616e7811999ec2c9

Deleting the fast action gives common mass one attained by that common law. -/
theorem slowOnly_common_mass :
    singleActionRates.uniformizedCommonMass clock_pos slowOnly_bound = 1 ∧
      CommonMinorization (singleActionRates.uniformizedStage 0 clock_pos slowOnly_bound) slowOnlyCommonLaw 1 := by
  let M := singleActionRates.uniformizedStage 0 clock_pos slowOnly_bound
  have h : CommonMinorization M slowOnlyCommonLaw 1 := by
    refine ⟨by norm_num, le_rfl, fun i a j => ?_⟩
    change 1 * slowOnlyCommonLaw.weight j ≤
      (singleActionRates.uniformizedRow clock_pos i a (slowOnly_bound i a)).weight j
    rw [slowOnly_rows, one_mul]
  have hm := singleActionRates.uniformizedCommonMass_maximal clock_pos slowOnly_bound
  exact ⟨le_antisymm hm.2.1 (hm.2.2.1 slowOnlyCommonLaw 1 h), h⟩

/-- Math Workspace anchor: h-616e7811999ec2c9

The original span certificates are two thirds and zero, with exact input independence after normalization. -/
theorem repair_average_span_bounds (f g : Fin 2 → ℝ) (z : Fin 2) :
    let M := repairRates.uniformizedStage 0 clock_pos repair_clock_bound
    let N := singleActionRates.uniformizedStage 0 clock_pos slowOnly_bound
    span (average_bellman M f - average_bellman M g) ≤ (2 / 3) * span (f - g) ∧
      relative_bellman N z f = relative_bellman N z g := by
  refine ⟨?_, ?_⟩
  · convert bellman_span_contraction repair_common_mass.2 f g using 1
    ring
  · let N := singleActionRates.uniformizedStage 0 clock_pos slowOnly_bound
    have hs := relative_bellman_contraction slowOnly_common_mass.2 z f g
    change span (relative_bellman N z f - relative_bellman N z g) ≤ _ at hs
    rw [sub_self, zero_mul] at hs
    have hz : (relative_bellman N z f - relative_bellman N z g) z = 0 := by simp
    have he := (sup_norm_le_span_at_zero hz).trans hs
    funext i
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
      ((Discounted.abs_le_sup_norm (relative_bellman N z f - relative_bellman N z g) i).trans he) (abs_nonneg _)))

end

end MathLibrary.StochasticControl.ContinuousTime.ClockExample
