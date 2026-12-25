import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-!
# A selected-coin mixture and its conditional moments

Both tosses use the same coin. The three-coordinate finite law records the coin
and the two tosses before counting heads.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory

namespace MathLibrary.Probability.JointDistributions.Exercises

/-- A record contains the coin label followed by the two toss results. -/
abbrev CoinRecord := Bool × (Bool × Bool)

/-- False selects the coin of bias one quarter, and true the coin of bias three quarters. -/
noncomputable def selectedBias (b : Bool) : ℝ := if b then 3 / 4 else 1 / 4

/-- The Bernoulli mass of a given Boolean result. -/
noncomputable def tossMass (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

private noncomputable def coinWeight (w : CoinRecord) : ℝ :=
  (1 / 2) * tossMass (selectedBias w.1) w.2.1 * tossMass (selectedBias w.1) w.2.2

private theorem coinWeight_nonneg (w : CoinRecord) : 0 ≤ coinWeight w := by
  rcases w with ⟨b,u,v⟩
  cases b <;> cases u <;> cases v <;> norm_num [coinWeight, selectedBias, tossMass]

private noncomputable def coinMixturePMF : PMF CoinRecord :=
  PMF.ofFintype (fun w ↦ ENNReal.ofReal (coinWeight w)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ ↦ coinWeight_nonneg w)]
    have h : (∑ w : CoinRecord, coinWeight w) = 1 := by
      norm_num [Fintype.sum_prod_type, Fintype.sum_bool, coinWeight, selectedBias, tossMass]
    rw [h, ENNReal.ofReal_one])

/-- Choose one of the two coins uniformly and toss that coin twice independently. -/
noncomputable def coinMixtureLaw : Measure CoinRecord := coinMixturePMF.toMeasure

instance coinMixture_isProbabilityMeasure : IsProbabilityMeasure coinMixtureLaw :=
  PMF.toMeasure.isProbabilityMeasure coinMixturePMF

/-- The number of heads in the last two components of the record. -/
def headsCount (w : CoinRecord) : ℝ :=
  (if w.2.1 then 1 else 0) + (if w.2.2 then 1 else 0)

/-- The measurable event that a specified coin was selected. -/
def selectedCoin (b : Bool) : Set CoinRecord := {w | w.1 = b}

private theorem mixture_event (P : CoinRecord → Prop) [DecidablePred P] :
    coinMixtureLaw.real {w | P w} = ∑ w, if P w then coinWeight w else 0 := by
  have hset : {w | P w} = (Finset.univ.filter P : Set CoinRecord) := by ext w; simp
  rw [hset, coinMixtureLaw, measureReal_def, PMF.toMeasure_apply_finset]
  rw [ENNReal.toReal_sum (fun w _ ↦ coinMixturePMF.apply_ne_top w), Finset.sum_filter]
  refine Finset.sum_congr rfl (fun w _ ↦ ?_)
  split_ifs
  · exact ENNReal.toReal_ofReal (coinWeight_nonneg w)
  · rfl

private theorem mixture_point (w : CoinRecord) : coinMixtureLaw.real {w} = coinWeight w := by
  rw [coinMixtureLaw, measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact ENNReal.toReal_ofReal (coinWeight_nonneg w)

/-- Both conditioning events have positive probability one half. -/
theorem selectedCoin_probability (b : Bool) : coinMixtureLaw.real (selectedCoin b) = 1 / 2 := by
  rw [selectedCoin, mixture_event]
  cases b <;> norm_num [Fintype.sum_prod_type, Fintype.sum_bool, coinWeight, selectedBias, tossMass]

private theorem conditional_coin_instance (b : Bool) :
    IsProbabilityMeasure (coinMixtureLaw[|selectedCoin b]) := by
  refine cond_isProbabilityMeasure ((measureReal_ne_zero_iff (measure_ne_top _ _)).mp ?_)
  rw [selectedCoin_probability]
  norm_num

private theorem conditional_coin_point (b : Bool) (w : CoinRecord) :
    (coinMixtureLaw[|selectedCoin b]).real {w} =
      if w.1 = b then tossMass (selectedBias b) w.2.1 * tossMass (selectedBias b) w.2.2 else 0 := by
  have hRatio : (coinMixtureLaw[|selectedCoin b]).real {w} =
      coinMixtureLaw.real (selectedCoin b ∩ {w}) / coinMixtureLaw.real (selectedCoin b) := by
    simp only [measureReal_def, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
      ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]
  rw [hRatio, selectedCoin_probability]
  split_ifs with he
  · have hset : selectedCoin b ∩ {w} = {w} := by
      exact inter_eq_right.mpr (singleton_subset_iff.mpr he)
    rw [hset, mixture_point, coinWeight, he]
    ring
  · have hset : selectedCoin b ∩ {w} = ∅ := by
      ext z
      simp only [selectedCoin, mem_inter_iff, mem_setOf_eq, mem_singleton_iff, mem_empty_iff_false]
      exact iff_false_intro (fun h ↦ he (congrArg Prod.fst h.2 ▸ h.1))
    simp [hset]

/-- Given the selected coin, each of the four ordered toss cells has the product mass. -/
theorem coinMixture_conditional_cell (b u v : Bool) :
    (coinMixtureLaw[|selectedCoin b]).real {w | w.2 = (u,v)} =
      tossMass (selectedBias b) u * tossMass (selectedBias b) v := by
  have hSet : {w : CoinRecord | w.2 = (u,v)} = {(true,u,v)} ∪ {(false,u,v)} := by
    ext w
    rcases w with ⟨c,s,t⟩
    cases c <;> simp
  rw [hSet, measureReal_union (disjoint_singleton.mpr (by simp)) (measurableSet_singleton _),
    conditional_coin_point, conditional_coin_point]
  cases b <;> simp

/-- The two row means are one half and three halves, and both row variances are three eighths. -/
theorem coinMixture_conditional_moments (b : Bool) :
    let ν := coinMixtureLaw[|selectedCoin b]
    (∫ w, headsCount w ∂ν) = (if b then 3 / 2 else 1 / 2) ∧ Var[headsCount; ν] = 3 / 8 := by
  let ν := coinMixtureLaw[|selectedCoin b]
  haveI : IsProbabilityMeasure ν := conditional_coin_instance b
  have hMean : (∫ w, headsCount w ∂ν) = if b then 3 / 2 else 1 / 2 := by
    rw [integral_fintype Integrable.of_finite]
    simp only [smul_eq_mul, ν, conditional_coin_point]
    cases b <;> norm_num [Fintype.sum_prod_type, Fintype.sum_bool, headsCount, selectedBias, tossMass]
  have hSquare : (∫ w, (headsCount ^ (2 : ℕ)) w ∂ν) = if b then 21 / 8 else 5 / 8 := by
    rw [integral_fintype Integrable.of_finite]
    simp only [smul_eq_mul, ν, conditional_coin_point, Pi.pow_apply]
    cases b <;> norm_num [Fintype.sum_prod_type, Fintype.sum_bool, headsCount, selectedBias, tossMass]
  refine ⟨hMean, ?_⟩
  change Var[headsCount; ν] = _
  rw [variance_eq_sub MemLp.of_discrete, hSquare, hMean]
  cases b <;> norm_num

private theorem mixture_integral (f : CoinRecord → ℝ) :
    (∫ w, f w ∂coinMixtureLaw) = ∑ w, coinWeight w * f w := by
  simp only [integral_fintype Integrable.of_finite, smul_eq_mul, mixture_point]

/-- The unconditional mean and variance include the variation between the two group means. -/
theorem coinMixture_total_moments :
    (∫ w, headsCount w ∂coinMixtureLaw) = 1 ∧
      Var[headsCount; coinMixtureLaw] = 5 / 8 ∧
      Var[headsCount; coinMixtureLaw] = 3 / 8 + 1 / 4 := by
  have hMean : (∫ w, headsCount w ∂coinMixtureLaw) = 1 := by
    rw [mixture_integral]
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, coinWeight, selectedBias, tossMass, headsCount]
  have hSq : (∫ w, (headsCount ^ (2 : ℕ)) w ∂coinMixtureLaw) = 13 / 8 := by
    rw [mixture_integral]
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, Pi.pow_apply,
      coinWeight, selectedBias, tossMass, headsCount]
  have hv : Var[headsCount; coinMixtureLaw] = 5 / 8 := by
    rw [variance_eq_sub MemLp.of_discrete, hMean, hSq]
    norm_num
  exact ⟨hMean,hv,by rw [hv]; norm_num⟩

/-- Marginal head probabilities are both one half, but two heads have probability five sixteenths. -/
theorem coinMixture_tosses_dependent :
    coinMixtureLaw.real {w | w.2.1 = true} = 1 / 2 ∧
      coinMixtureLaw.real {w | w.2.2 = true} = 1 / 2 ∧
      coinMixtureLaw.real {w | w.2.1 = true ∧ w.2.2 = true} = 5 / 16 ∧
      ¬ IndepFun (fun w ↦ w.2.1) (fun w ↦ w.2.2) coinMixtureLaw := by
  have hFirst : coinMixtureLaw.real {w | w.2.1 = true} = 1 / 2 := by
    rw [mixture_event]
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, coinWeight, selectedBias, tossMass]
  have hSecond : coinMixtureLaw.real {w | w.2.2 = true} = 1 / 2 := by
    rw [mixture_event]
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, coinWeight, selectedBias, tossMass]
  have hBoth : coinMixtureLaw.real {w | w.2.1 = true ∧ w.2.2 = true} = 5 / 16 := by
    rw [mixture_event]
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, coinWeight, selectedBias, tossMass]
  refine ⟨hFirst,hSecond,hBoth,fun h ↦ ?_⟩
  have hEq := congrArg ENNReal.toReal (h.measure_inter_preimage_eq_mul {true} {true}
    (measurableSet_singleton _) (measurableSet_singleton _))
  simp only [← measureReal_def, ENNReal.toReal_mul] at hEq
  change coinMixtureLaw.real {w | w.2.1 = true ∧ w.2.2 = true} =
    coinMixtureLaw.real {w | w.2.1 = true} * coinMixtureLaw.real {w | w.2.2 = true} at hEq
  rw [hBoth,hFirst,hSecond] at hEq
  norm_num at hEq

end MathLibrary.Probability.JointDistributions.Exercises
