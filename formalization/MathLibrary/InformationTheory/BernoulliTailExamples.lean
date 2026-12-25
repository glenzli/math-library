import MathLibrary.InformationTheory.BernoulliChernoff
import MathLibrary.InformationTheory.BernoulliBinomialCounts
import MathLibrary.InformationTheory.BernoulliTailBoundaries
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Exact comparisons for the worked Bernoulli tail examples. -/

namespace MathLibrary.InformationTheory

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

noncomputable section

local instance bernoulliTailExamplesDiscreteSpace (α : Type*) : MeasurableSpace α := ⊤
local instance bernoulliTailExamplesSingletons (α : Type*) : MeasurableSingletonClass α :=
  ⟨fun _ => trivial⟩

private theorem chernoff_bound_formula (n : ℕ) (q p : ℝ≥0) (hq : q ≤ 1) (hp : p < 1)
    (h₀ : 0 < p) :
    bernoulliChernoffBound n q p hq hp.le = Real.exp (-(n : ℝ) * bernoulliLogRatio q p) := by
  have hf := bernoulliRelativeEntropy_finite_of_interior q p hq hp h₀
  unfold bernoulliChernoffBound
  rw [if_neg hf, bernoulliRelativeEntropy_toReal _ _ _ _ hf]

private theorem third_pos : (0 : ℝ≥0) < 1 / 3 := by
  change (0 : ℝ) < 1 / 3
  norm_num

private theorem third_lt_one : (1 / 3 : ℝ≥0) < 1 := by
  change (1 / 3 : ℝ) < 1
  norm_num

private theorem two_thirds_le_one : (2 / 3 : ℝ≥0) ≤ 1 := by
  change (2 / 3 : ℝ) ≤ 1
  norm_num

private theorem three_fifths_le_one : (3 / 5 : ℝ≥0) ≤ 1 := by
  change (3 / 5 : ℝ) ≤ 1
  norm_num

/-- The exact tilt, divergence and bound used for both twelve-trial examples in Chapter 4. -/
theorem bernoulliChernoff_twelve_thirds_constants :
    bernoulliLogRatioSlope (2 / 3) (1 / 3) = Real.log 4 ∧
      bernoulliLogRatio (2 / 3) (1 / 3) = (1 / 3) * Real.log 2 ∧
      bernoulliChernoffBound 12 (2 / 3) (1 / 3) two_thirds_le_one third_lt_one.le = 1 / 16 := by
  have ht : bernoulliLogRatioSlope (2 / 3) (1 / 3) = Real.log 4 := by
    norm_num [bernoulliLogRatioSlope]
  have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
  have hd : bernoulliLogRatio (2 / 3) (1 / 3) = (1 / 3) * Real.log 2 := by
    unfold bernoulliLogRatio
    norm_num
    rw [hlog]
    ring
  refine ⟨ht, hd, ?_⟩
  rw [chernoff_bound_formula _ _ _ _ third_lt_one third_pos]
  norm_num
  rw [hd, show -((12 : ℝ) * (1 / 3 * Real.log 2)) = -((4 : ℕ) * Real.log 2) by ring,
    Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : 0 < (2 : ℝ))]
  norm_num

private theorem bernoulli_half_third_log_ratio :
    bernoulliLogRatio (1 / 2) (1 / 3) = (1 / 2) * Real.log (9 / 8) := by
  unfold bernoulliLogRatio
  norm_num
  rw [show (9 / 8 : ℝ) = (3 / 2) * (3 / 4) by norm_num,
    Real.log_mul (by norm_num : (3 / 2 : ℝ) ≠ 0) (by norm_num : (3 / 4 : ℝ) ≠ 0)]
  ring

private theorem bernoulli_three_fifths_third_log_ratio :
    bernoulliLogRatio (3 / 5) (1 / 3) = (3 / 5) * Real.log (9 / 5) + (2 / 5) * Real.log (3 / 5) := by
  norm_num [bernoulliLogRatio]

/-- The two formal Chernoff bounds for Exercise 4.3 and their strict comparison. -/
theorem bernoulliChernoff_five_threshold_values :
    bernoulliLogRatio (1 / 2) (1 / 3) = (1 / 2) * Real.log (9 / 8) ∧
      bernoulliLogRatio (3 / 5) (1 / 3) = (3 / 5) * Real.log (9 / 5) + (2 / 5) * Real.log (3 / 5) ∧
      bernoulliChernoffBound 5 (1 / 2) (1 / 3) (by norm_num) third_lt_one.le = (8 / 9 : ℝ) ^ (5 / 2 : ℝ) ∧
      bernoulliChernoffBound 5 (3 / 5) (1 / 3) three_fifths_le_one third_lt_one.le = 3125 / 6561 ∧
      bernoulliChernoffBound 5 (3 / 5) (1 / 3) three_fifths_le_one third_lt_one.le <
        bernoulliChernoffBound 5 (1 / 2) (1 / 3) (by norm_num) third_lt_one.le := by
  refine ⟨bernoulli_half_third_log_ratio, bernoulli_three_fifths_third_log_ratio, ?_, ?_, ?_⟩
  · rw [chernoff_bound_formula _ _ _ _ third_lt_one third_pos]
    norm_num
    rw [bernoulli_half_third_log_ratio, Real.rpow_def_of_pos (by norm_num : 0 < (8 / 9 : ℝ))]
    have hlog : Real.log (8 / 9 : ℝ) = - Real.log (9 / 8 : ℝ) := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
      ring
    rw [hlog]
    congr 1
    ring
  · rw [chernoff_bound_formula _ _ _ _ third_lt_one third_pos]
    norm_num
    rw [bernoulli_three_fifths_third_log_ratio]
    calc
      _ = (Real.exp (- Real.log (9 / 5))) ^ 3 * (Real.exp (- Real.log (3 / 5))) ^ 2 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring
      _ = _ := by
        rw [Real.exp_neg, Real.exp_neg, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
        norm_num
  · rw [chernoff_bound_formula _ _ _ _ third_lt_one third_pos,
      chernoff_bound_formula _ _ _ _ third_lt_one third_pos]
    norm_num
    exact bernoulliLogRatio_strictMonoOn_above (p := 1 / 3) ⟨by norm_num, by norm_num⟩
      (a := 1 / 2) (b := 3 / 5) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)

private theorem bernoulli_tail_exp_sum (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (q t : ℝ) :
    (∑ x, (independentBernoulliLaw n p hp x).toReal *
      Real.exp (t * ((bernoulliSuccesses x : ℝ) - (n : ℝ) * q))) =
      Real.exp ((n : ℝ) * bernoulliTailExponent p q t) := by
  let P := independentBernoulliLaw n p hp
  calc
    _ = Real.exp (-t * ((n : ℝ) * q)) * mgf (fun x => (bernoulliSuccesses x : ℝ)) P.toMeasure t := by
      rw [mgf, PMF.integral_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [smul_eq_mul, mul_comm (Real.exp (-t * ((n : ℝ) * q))), mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ = _ := by
      change _ * mgf (fun x => (bernoulliSuccesses x : ℝ)) (independentBernoulliLaw n p hp).toMeasure t = _
      have hpos : 0 < bernoulliMoment p t := bernoulliMoment_pos ⟨NNReal.coe_nonneg _, by exact_mod_cast hp⟩ t
      rw [independentBernoulliLaw_mgf, ← Real.exp_log hpos, ← Real.exp_nat_mul, ← Real.exp_add]
      unfold bernoulliTailExponent
      congr 1
      ring

/-- With a positive reference failure rate, the all-failure record has positive mass and makes
the exponential Markov inequality strict at positive thresholds. -/
theorem independentBernoulliLaw_exponential_upper_strict (n : ℕ) (hn : 0 < n) (p : ℝ≥0) (hp : p < 1)
    {q t : ℝ} (hq : 0 < q) (ht : 0 ≤ t) :
    ((independentBernoulliLaw n p hp.le).toOuterMeasure {x | q ≤ bernoulliFrequency x}).toReal <
      Real.exp ((n : ℝ) * bernoulliTailExponent p q t) := by
  classical
  let P := independentBernoulliLaw n p hp.le
  let A : Set (Fin n → Bool) := {x | q ≤ bernoulliFrequency x}
  let a := fun (_ : Fin n) => false
  have hnc : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hfin (x : Fin n → Bool) : A.indicator P x ≠ ⊤ := by
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      exact P.apply_ne_top x
    · simp [Set.indicator_of_notMem hx]
  have hf : bernoulliFrequency a = 0 := by simp [a, bernoulliFrequency, bernoulliSuccesses]
  have hapos : 0 < (P a).toReal := by
    change 0 < (independentBernoulliLaw n p hp.le a).toReal
    rw [independentBernoulliLaw_mass_by_count]
    have hcount : bernoulliSuccesses a = 0 := by simp [a, bernoulliSuccesses]
    rw [hcount, pow_zero, one_mul, Nat.sub_zero, ENNReal.toReal_pow, ENNReal.coe_toReal, NNReal.coe_sub hp.le,
      NNReal.coe_one]
    exact pow_pos (sub_pos.mpr (by exact_mod_cast hp)) _
  change (P.toOuterMeasure A).toReal < _
  rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum (fun x _ => hfin x),
    ← bernoulli_tail_exp_sum n p hp.le q t]
  refine Finset.sum_lt_sum (fun x _ => ?_) ⟨a, Finset.mem_univ _, ?_⟩
  · by_cases hx : x ∈ A
    · have hcount : (n : ℝ) * q ≤ (bernoulliSuccesses x : ℝ) := by
        change q ≤ bernoulliFrequency x at hx
        rwa [bernoulliFrequency, Fintype.card_fin, le_div_iff₀ hnc, mul_comm q] at hx
      rw [Set.indicator_of_mem hx]
      exact le_mul_of_one_le_right ENNReal.toReal_nonneg
        ((Real.one_le_exp_iff).mpr (mul_nonneg ht (sub_nonneg.mpr hcount)))
    · rw [Set.indicator_of_notMem hx, ENNReal.toReal_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  · have ha : a ∉ A := by
      change ¬q ≤ bernoulliFrequency a
      rw [hf]
      exact not_le_of_gt hq
    rw [Set.indicator_of_notMem ha, ENNReal.toReal_zero]
    exact mul_pos hapos (Real.exp_pos _)

/-- Interior upper tail thresholds give a strict inequality in the optimized Bernoulli bound. -/
theorem independentBernoulliLaw_chernoff_upper_strict (n : ℕ) (hn : 0 < n) (p q : ℝ≥0)
    (hp₀ : 0 < p) (hpq : p < q) (hq₁ : q < 1) :
    ((independentBernoulliLaw n p (hpq.trans hq₁).le).toOuterMeasure
      {x | (q : ℝ) ≤ bernoulliFrequency x}).toReal <
      bernoulliChernoffBound n q p hq₁.le (hpq.trans hq₁).le := by
  have hp₁ := hpq.trans hq₁
  have hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by exact_mod_cast hp₀, by exact_mod_cast hp₁⟩
  have hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by exact_mod_cast hp₀.trans hpq, by exact_mod_cast hq₁⟩
  have hpq' : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
  have ht := (bernoulliTailExponent_unique_minimum hp hq hpq').1
  have h := independentBernoulliLaw_exponential_upper_strict n hn p hp₁ hq.1 ht.le
  rw [bernoulliTailExponent_optimal_value hp hq] at h
  rw [chernoff_bound_formula _ _ _ _ hp₁ hp₀]
  simpa only [mul_neg, neg_mul] using h

/-- Twelve trials with success parameter one third have the textbook exact upper tail. -/
theorem bernoulli_twelve_tail_probability :
    let p : ℝ≥0 := 1 / 3
    let P := independentBernoulliLaw 12 p third_lt_one.le
    (P.toOuterMeasure {x | (2 / 3 : ℝ) ≤ bernoulliFrequency x}).toReal = 9969 / 531441 ∧
      0.01875 ≤ (P.toOuterMeasure {x | (2 / 3 : ℝ) ≤ bernoulliFrequency x}).toReal ∧
      (P.toOuterMeasure {x | (2 / 3 : ℝ) ≤ bernoulliFrequency x}).toReal < 0.01885 ∧
      (P.toOuterMeasure {x | (2 / 3 : ℝ) ≤ bernoulliFrequency x}).toReal <
        bernoulliChernoffBound 12 (2 / 3) p two_thirds_le_one third_lt_one.le := by
  let p : ℝ≥0 := 1 / 3
  let P := independentBernoulliLaw 12 p third_lt_one.le
  have hset : {x : Fin 12 → Bool | (2 / 3 : ℝ) ≤ bernoulliFrequency x} =
      {x | 8 ≤ bernoulliSuccesses x} := by
    ext x
    exact bernoulliFrequency_integer_threshold 12 (by norm_num) (2 / 3) 8 (by norm_num)
      (by norm_num) (by norm_num) x
  have ht : (P.toOuterMeasure {x | (2 / 3 : ℝ) ≤ bernoulliFrequency x}).toReal = 9969 / 531441 := by
    rw [hset]
    rw [independentBernoulliLaw_integer_tail]
    norm_num [p, Fin.sum_univ_succ, Nat.choose]
  change _ ∧ _ ∧ _ ∧ _
  refine ⟨ht, ?_, ?_, ?_⟩
  · rw [ht]
    norm_num
  · rw [ht]
    norm_num
  · have hpq : (1 / 3 : ℝ≥0) < 2 / 3 := by
      change (1 / 3 : ℝ) < 2 / 3
      norm_num
    have hq₁ : (2 / 3 : ℝ≥0) < 1 := by
      change (2 / 3 : ℝ) < 1
      norm_num
    exact_mod_cast independentBernoulliLaw_chernoff_upper_strict 12 (by norm_num) (1 / 3) (2 / 3)
      third_pos hpq hq₁

/-- In the copied experiment the same numeric thresholds give probability `1/3` above `1/16`. -/
theorem copiedBernoulli_twelve_counterexample :
    let p : ℝ≥0 := 1 / 3
    ((copiedBernoulliLaw 12 p third_lt_one.le).toOuterMeasure
      {x | (2 / 3 : ℝ) ≤ bernoulliFrequency x}).toReal = 1 / 3 ∧
    bernoulliChernoffBound 12 (2 / 3) p two_thirds_le_one third_lt_one.le = 1 / 16 ∧
    (1 / 16 : ℝ) < 1 / 3 := by
  refine ⟨?_, bernoulliChernoff_twelve_thirds_constants.2.2, by norm_num⟩
  rw [copiedBernoulliLaw_upper_mass _ (by norm_num) _ _ _ ⟨by norm_num, by norm_num⟩]
  norm_num

/-- The two real thresholds of Exercise 4.3 describe the same discrete event. -/
theorem bernoulli_five_threshold_events :
    {x : Fin 5 → Bool | (1 / 2 : ℝ) ≤ bernoulliFrequency x} = {x | 3 ≤ bernoulliSuccesses x} ∧
      {x : Fin 5 → Bool | (3 / 5 : ℝ) ≤ bernoulliFrequency x} = {x | 3 ≤ bernoulliSuccesses x} := by
  constructor
  · ext x
    exact bernoulliFrequency_integer_threshold 5 (by norm_num) (1 / 2) 3 (by norm_num)
      (by norm_num) (by norm_num) x
  · ext x
    exact bernoulliFrequency_integer_threshold 5 (by norm_num) (3 / 5) 3 (by norm_num)
      (by norm_num) (by norm_num) x

/-- The five-trial probability is `17/81`, with both exponentiated bounds valid for this event. -/
theorem bernoulli_five_tail_probability :
    let p : ℝ≥0 := 1 / 3
    let P := independentBernoulliLaw 5 p third_lt_one.le
    (P.toOuterMeasure {x | (1 / 2 : ℝ) ≤ bernoulliFrequency x}).toReal = 17 / 81 ∧
      (P.toOuterMeasure {x | (3 / 5 : ℝ) ≤ bernoulliFrequency x}).toReal = 17 / 81 ∧
      (17 / 81 : ℝ) ≤ (8 / 9 : ℝ) ^ (5 / 2 : ℝ) ∧ (17 / 81 : ℝ) ≤ 3125 / 6561 := by
  let P := independentBernoulliLaw 5 (1 / 3) third_lt_one.le
  have hP : (P.toOuterMeasure {x | 3 ≤ bernoulliSuccesses x}).toReal = 17 / 81 := by
    unfold P
    rw [independentBernoulliLaw_integer_tail]
    norm_num [Fin.sum_univ_succ, Nat.choose]
  obtain ⟨hA, hB⟩ := bernoulli_five_threshold_events
  have h₁ := independentBernoulliLaw_chernoff_upper 5 (by norm_num) (1 / 3) (1 / 2) third_lt_one.le
    (by norm_num) (by change (1 / 3 : ℝ) ≤ 1 / 2; norm_num)
  have h₂ := independentBernoulliLaw_chernoff_upper 5 (by norm_num) (1 / 3) (3 / 5) third_lt_one.le
    three_fifths_le_one (by change (1 / 3 : ℝ) ≤ 3 / 5; norm_num)
  have h₁' : (P.toOuterMeasure {x | (1 / 2 : ℝ) ≤ bernoulliFrequency x}).toReal ≤ (8 / 9 : ℝ) ^ (5 / 2 : ℝ) := by
    rw [bernoulliChernoff_five_threshold_values.2.2.1] at h₁
    exact_mod_cast h₁
  have h₂' : (P.toOuterMeasure {x | (3 / 5 : ℝ) ≤ bernoulliFrequency x}).toReal ≤ 3125 / 6561 := by
    rw [bernoulliChernoff_five_threshold_values.2.2.2.1] at h₂
    exact_mod_cast h₂
  rw [hA, hP] at h₁'
  rw [hB, hP] at h₂'
  refine ⟨?_, ?_, h₁', h₂'⟩
  · change (P.toOuterMeasure _).toReal = _
    rwa [hA]
  · change (P.toOuterMeasure _).toReal = _
    rwa [hB]

private theorem three_quarters_pos : (0 : ℝ≥0) < 3 / 4 := by
  change (0 : ℝ) < 3 / 4
  norm_num

private theorem three_quarters_lt_one : (3 / 4 : ℝ≥0) < 1 := by
  change (3 / 4 : ℝ) < 1
  norm_num

private theorem quarter_le_one : (1 / 4 : ℝ≥0) ≤ 1 := by
  change (1 / 4 : ℝ) ≤ 1
  norm_num

/-- Both counterexamples with a threshold below the mean have exact one-trial probabilities. -/
theorem bernoulli_below_mean_counterexamples :
    let p : ℝ≥0 := 3 / 4
    let P := independentBernoulliLaw 1 p three_quarters_lt_one.le
    (P.toOuterMeasure {x | 0 ≤ bernoulliFrequency x}).toReal = 1 ∧
      bernoulliLogRatio 0 (3 / 4) = Real.log 4 ∧
      bernoulliChernoffBound 1 0 p (by norm_num) three_quarters_lt_one.le = 1 / 4 ∧
      (P.toOuterMeasure {x | (1 / 4 : ℝ) ≤ bernoulliFrequency x}).toReal = 3 / 4 ∧
      bernoulliLogRatio (1 / 4) (3 / 4) = (1 / 2) * Real.log 3 ∧
      bernoulliChernoffBound 1 (1 / 4) p quarter_le_one three_quarters_lt_one.le = 1 / Real.sqrt 3 ∧
      (1 / Real.sqrt 3 : ℝ) < 3 / 4 := by
  let P := independentBernoulliLaw 1 (3 / 4) three_quarters_lt_one.le
  have huniv : {x : Fin 1 → Bool | 0 ≤ bernoulliFrequency x} = Set.univ := by
    ext x
    simp only [mem_setOf_eq, mem_univ, iff_true]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hzero : (P.toOuterMeasure {x | 0 ≤ bernoulliFrequency x}).toReal = 1 := by
    rw [huniv, (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _), ENNReal.toReal_one]
  have hq : {x : Fin 1 → Bool | (1 / 4 : ℝ) ≤ bernoulliFrequency x} =
      {x | 1 ≤ bernoulliSuccesses x} := by
    ext x
    exact bernoulliFrequency_integer_threshold 1 (by norm_num) (1 / 4) 1 (by norm_num)
      (by norm_num) (by norm_num) x
  have hd₀ : bernoulliLogRatio 0 (3 / 4) = Real.log 4 := by norm_num [bernoulliLogRatio]
  have hlog : Real.log (1 / 3 : ℝ) = - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
  have hd₁ : bernoulliLogRatio (1 / 4) (3 / 4) = (1 / 2) * Real.log 3 := by
    unfold bernoulliLogRatio
    norm_num
    rw [hlog]
    ring
  refine ⟨hzero, hd₀, ?_, ?_, hd₁, ?_, ?_⟩
  · rw [chernoff_bound_formula _ _ _ _ three_quarters_lt_one three_quarters_pos]
    norm_num
    rw [hd₀, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  · change (P.toOuterMeasure _).toReal = _
    rw [hq]
    unfold P
    rw [independentBernoulliLaw_integer_tail]
    norm_num [Fin.sum_univ_succ, Nat.choose]
  · rw [chernoff_bound_formula _ _ _ _ three_quarters_lt_one three_quarters_pos]
    norm_num
    rw [hd₁, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num : 0 < (3 : ℝ)),
      one_div, ← Real.exp_neg]
    congr 1
    ring
  · have h : (4 / 3 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    exact (div_lt_iff₀ (Real.sqrt_pos.2 (by norm_num))).2 (by linarith)

/-- A negative exponential parameter reverses the pointwise comparison on a strict upper event. -/
theorem negative_parameter_reverses_upper_comparison {t a x : ℝ} (ht : t < 0) (ha : a < x) :
    Real.exp (t * (x - a)) < 1 := by
  rw [Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos ht (sub_pos.mpr ha)

end

end MathLibrary.InformationTheory
