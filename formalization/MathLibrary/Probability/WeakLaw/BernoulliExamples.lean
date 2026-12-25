import MathLibrary.Probability.WeakLaw.SampleMean
import MathLibrary.Probability.BernoulliTailBounds

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace MathLibrary.Probability.WeakLaw

open MathLibrary.Probability.DiscreteDistributions

/-- A bound for the actual sample proportion that is uniform in the coin parameter. -/
theorem bernoulli_frequency_uniform_bound {p : ℝ≥0} (hp : p ≤ 1)
    {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    (tossRecordLaw hp n).real {w | ε ≤ |tossHeads w / (n : ℝ) - (p : ℝ)|} ≤
      1 / (4 * (n : ℝ) * ε ^ 2) := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hMax : (p : ℝ) * (1 - (p : ℝ)) ≤ 1/4 := by
    nlinarith [sq_nonneg ((p : ℝ) - 1/2)]
  calc
    _ ≤ ((p : ℝ) * (1 - (p : ℝ))) / ((n : ℝ) * ε ^ 2) := tossFrequency_chebyshev hp hn hε
    _ ≤ (1/4 : ℝ) / ((n : ℝ) * ε ^ 2) :=
      div_le_div_of_nonneg_right hMax (by positivity)
    _ = _ := by field_simp [hnR.ne', hε.ne']

/-- For ten thousand fair tosses the five-percentage-point deviation has probability at most one percent. -/
theorem fair_coin_ten_thousand_bound :
    (tossRecordLaw (p := 1/2) (by norm_num) 10000).real
      {w | (1/20 : ℝ) ≤ |tossHeads w / 10000 - 1/2|} ≤ 1/100 := by
  have h := bernoulli_frequency_uniform_bound (p := 1/2) (by norm_num)
    (n := 10000) (by decide) (ε := 1/20) (by norm_num)
  norm_num at h ⊢
  exact h

/-- Both endpoint parameters have deterministic empirical proportions at each positive sample size. -/
theorem bernoulli_frequency_endpoints {n : ℕ} (hn : 0 < n) :
    (tossRecordLaw (p := 0) (by norm_num) n).real {w | tossHeads w / (n : ℝ) = 0} = 1 ∧
    (tossRecordLaw (p := 1) le_rfl n).real {w | tossHeads w / (n : ℝ) = 1} = 1 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h0 : {w : Fin n → Bool | tossHeads w / (n : ℝ) = 0} = {w | tossHeads w = 0} := by
    ext w
    simp [div_eq_zero_iff,hnR]
  have h1 : {w : Fin n → Bool | tossHeads w / (n : ℝ) = 1} = {w | tossHeads w = (n : ℝ)} := by
    ext w
    simp [div_eq_iff hnR]
  rw [h0,h1]
  exact tossHeads_endpoint_probability n

/-- For tolerance three hundredths the worst-case bound reaches the target at sample size 5556. -/
theorem bernoulli_three_percent_bound {n : ℕ} (hn : 0 < n) :
    (1 : ℝ) / (4 * (n : ℝ) * (3/100 : ℝ) ^ 2) = 2500 / (9 * (n : ℝ)) ∧
    (2500 / (9 * (n : ℝ)) ≤ 1/20 ↔ 5556 ≤ n) := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨?_,?_⟩
  · field_simp [hnR.ne']
    norm_num
  · rw [div_le_iff₀ (show 0 < 9 * (n : ℝ) by positivity)]
    constructor
    · intro h
      by_contra hN
      have hNat : n ≤ 5555 := by omega
      have hReal : (n : ℝ) ≤ 5555 := by exact_mod_cast hNat
      linarith
    · intro h
      have hReal : (5556 : ℝ) ≤ n := by exact_mod_cast h
      linarith

/-- The least positive starting sample size for which the stated bound works at all later sizes. -/
theorem bernoulli_three_percent_minimum {n₀ : ℕ} (hn₀ : 0 < n₀) :
    (∀ n ≥ n₀, (1 : ℝ) / (4 * (n : ℝ) * (3/100 : ℝ) ^ 2) ≤ 1/20) ↔ 5556 ≤ n₀ := by
  constructor
  · intro h
    have h₀ := h n₀ le_rfl
    rw [(bernoulli_three_percent_bound hn₀).1] at h₀
    exact (bernoulli_three_percent_bound hn₀).2.mp h₀
  · intro h n hn
    have hPos : 0 < n := lt_of_lt_of_le hn₀ hn
    rw [(bernoulli_three_percent_bound hPos).1]
    exact (bernoulli_three_percent_bound hPos).2.mpr (h.trans hn)

/-- The actual population-free guarantee for the three-percentage-point event. -/
theorem bernoulli_three_percent_guarantee {p : ℝ≥0} (hp : p ≤ 1) {n : ℕ} (hn : 5556 ≤ n) :
    (tossRecordLaw hp n).real {w | (3/100 : ℝ) ≤ |tossHeads w / (n : ℝ) - (p : ℝ)|} ≤ 1/20 := by
  have hPos : 0 < n := by omega
  refine (bernoulli_frequency_uniform_bound hp hPos (by norm_num)).trans ?_
  rw [(bernoulli_three_percent_bound hPos).1]
  exact (bernoulli_three_percent_bound hPos).2.mpr hn

/-- Every time index reads one and the same fair coin instead of sampling a new one. -/
def copiedCoin (_ : ℕ) (b : Bool) : ℝ := cond b 1 0

noncomputable def copiedCoinLaw : Measure Bool :=
  (PMF.bernoulli (1/2) (by norm_num)).toMeasure

instance copiedCoinLaw_isProbabilityMeasure : IsProbabilityMeasure copiedCoinLaw :=
  inferInstanceAs (IsProbabilityMeasure (PMF.bernoulli (1/2) (by norm_num)).toMeasure)

private theorem copiedCoin_true_mass : copiedCoinLaw.real {true} = 1/2 := by
  rw [copiedCoinLaw,measureReal_def,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  norm_num [PMF.bernoulli_apply]

/-- The copied records have the same fair marginals, but are not independent. -/
theorem copiedCoin_marginals_and_dependence :
    (∀ i j, IdentDistrib (copiedCoin i) (copiedCoin j) copiedCoinLaw copiedCoinLaw) ∧
    (∀ i, (∫ b, copiedCoin i b ∂copiedCoinLaw) = 1/2 ∧ Var[copiedCoin i; copiedCoinLaw] = 1/4) ∧
    copiedCoinLaw.real {b | copiedCoin 0 b = 1 ∧ copiedCoin 1 b = 1} = 1/2 ∧
    copiedCoinLaw.real {b | copiedCoin 0 b = 1} * copiedCoinLaw.real {b | copiedCoin 1 b = 1} = 1/4 ∧
    ¬ iIndepFun copiedCoin copiedCoinLaw := by
  have hOne (i : ℕ) : {b | copiedCoin i b = 1} = {true} := by
    ext b
    cases b <;> norm_num [copiedCoin]
  have hBoth : {b | copiedCoin 0 b = 1 ∧ copiedCoin 1 b = 1} = {true} := by
    change {b | copiedCoin 0 b = 1} ∩ {b | copiedCoin 1 b = 1} = _
    rw [hOne,hOne,inter_self]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j
    exact IdentDistrib.refl Measurable.of_discrete.aemeasurable
  · intro i
    change (∫ b, cond b (1:ℝ) 0 ∂(PMF.bernoulli (1/2) (by norm_num)).toMeasure) = _ ∧
      Var[fun b : Bool ↦ cond b (1:ℝ) 0; (PMF.bernoulli (1/2) (by norm_num)).toMeasure] = _
    rw [PMF.bernoulli_expectation (by norm_num),bernoulli_indicator_variance (by norm_num)]
    norm_num
  · rw [hBoth,copiedCoin_true_mass]
  · rw [hOne,hOne,copiedCoin_true_mass]
    norm_num
  · intro h
    have hi := h.indepFun (show (0 : ℕ) ≠ 1 by decide)
    have hCell := hi.measure_inter_preimage_eq_mul ({1} : Set ℝ) ({1} : Set ℝ)
      (measurableSet_singleton _) (measurableSet_singleton _)
    change copiedCoinLaw ({b | copiedCoin 0 b = 1} ∩ {b | copiedCoin 1 b = 1}) =
      copiedCoinLaw {b | copiedCoin 0 b = 1} * copiedCoinLaw {b | copiedCoin 1 b = 1} at hCell
    rw [hOne,hOne,inter_self] at hCell
    have hReal := congrArg ENNReal.toReal hCell
    rw [ENNReal.toReal_mul,← measureReal_def,copiedCoin_true_mass] at hReal
    norm_num at hReal

/-- For each positive prefix the arithmetic average is the copied bit itself. -/
theorem copiedCoin_sampleMean {n : ℕ} (hn : 0 < n) (b : Bool) :
    prefixSampleMean copiedCoin n b = copiedCoin 0 b := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [prefixSampleMean,finiteSampleMean,finiteSampleSum,copiedCoin,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  field_simp

/-- At the inclusive half-unit threshold every positive prefix has tail probability one. -/
theorem copiedCoin_deviation_probability {n : ℕ} (hn : 0 < n) :
    copiedCoinLaw.real {b | (1/2 : ℝ) ≤ |prefixSampleMean copiedCoin n b - 1/2|} = 1 := by
  have hAll : {b | (1/2 : ℝ) ≤ |prefixSampleMean copiedCoin n b - 1/2|} = univ := by
    ext b
    simp only [mem_setOf_eq,mem_univ,iff_true,copiedCoin_sampleMean hn]
    cases b <;> norm_num [copiedCoin]
  rw [hAll,probReal_univ]

/-- Identical distributions and finite variance alone do not ensure the weak law. -/
theorem copiedCoin_not_convergent_in_probability :
    ¬ TendstoInMeasure copiedCoinLaw (prefixSampleMean copiedCoin) atTop (fun _ ↦ (1/2 : ℝ)) := by
  intro h
  have hZero := tendstoInMeasure_iff_measureReal_norm.mp h (1/2 : ℝ) (by norm_num)
  simp only [Real.norm_eq_abs] at hZero
  have hEventually : (fun _ : ℕ ↦ (1 : ℝ)) =ᶠ[atTop]
      (fun n ↦ copiedCoinLaw.real {b | (1/2 : ℝ) ≤ |prefixSampleMean copiedCoin n b - 1/2|}) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact (copiedCoin_deviation_probability (by omega)).symm
  have hOne := (tendsto_const_nhds (x := (1 : ℝ))).congr' hEventually
  exact zero_ne_one (tendsto_nhds_unique hZero hOne)

end MathLibrary.Probability.WeakLaw
