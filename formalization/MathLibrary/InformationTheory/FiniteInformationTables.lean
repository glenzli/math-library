import MathLibrary.InformationTheory.FiniteEntropyTables
import MathLibrary.InformationTheory.FiniteExamples

/-! Directed divergence near a null reference cell and mutual information with a null column. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal NNReal

noncomputable section

/-- The finite direction contributes one bit, the reverse direction is infinite, and the third
label contributes no mass to either law. -/
theorem point_and_half_law_divergences :
    klDivergence (PMF.pure (0 : Fin 3)) halfFirstTwo = 1 ∧
      klDivergence halfFirstTwo (PMF.pure (0 : Fin 3)) = ∞ ∧
      (PMF.pure (0 : Fin 3)) 2 = 0 ∧ halfFirstTwo 2 = 0 := by
  classical
  have firstSupport := three_law_supports.1
  have hp : (PMF.pure (0 : Fin 3)).support ⊆ halfFirstTwo.support := by
    rw [PMF.support_pure, firstSupport]
    simp
  refine ⟨?_, ?_, PMF.pure_apply_of_ne (0 : Fin 3) 2 (by decide), ?_⟩
  · apply (ENNReal.toReal_eq_one_iff _).mp
    rw [klDivergence_toReal _ _ hp, Fin.sum_univ_three]
    norm_num [PMF.pure_apply, halfFirstTwo, PMF.ofFintype_apply, Fin.reduceEq]
    simp [show (2 : Fin 3) ≠ 0 by decide, (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  · by_contra hf
    have hsub := (klDivergence_ne_top_iff _ _).mp hf
    have h1 : (1 : Fin 3) ∈ halfFirstTwo.support := by simp [firstSupport]
    have hImpossible := hsub h1
    simp [PMF.support_pure, show (1 : Fin 3) ≠ 0 by decide] at hImpossible
  · apply (halfFirstTwo.apply_eq_zero_iff _).mpr
    rw [firstSupport]
    decide

/-- An individual KL term is negative when its positive numerator is smaller than the reference. -/
theorem log_ratio_contribution_neg {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    p * Real.logb 2 (p / q) < 0 := by
  have hq : 0 < q := hp.trans hpq
  exact mul_neg_of_pos_of_neg hp
    ((Real.logb_neg_iff (by norm_num) (div_pos hp hq)).mpr ((div_lt_one hq).mpr hpq))

/-- A constant first coordinate carries zero mutual information. -/
theorem mutualInformation_eq_zero_of_fst_point_mass {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF (α × β)) (a : α) (ha : p.map Prod.fst a = 1) : mutualInformation p = 0 := by
  have hzero := (entropy_eq_zero_iff _).mpr ⟨a, ha⟩
  have hle := (mutualInformation_le_min_entropy p).trans (min_le_left _ _)
  rw [hzero] at hle
  exact le_antisymm hle (mutualInformation_nonneg p)

/-- The textbook table written with the observation label first. The first column is certain,
the second gives a fair bit, and the third has zero mass. -/
def observedNullColumn : PMF (Fin 3 × Bool) :=
  PMF.ofFintype (fun ab => ↑(if ab.1 = 0 then (cond ab.2 0 (1 / 2) : ℝ≥0) else
    if ab.1 = 1 then (1 / 4 : ℝ≥0) else 0)) (by
      rw [← ENNReal.coe_finset_sum, ← ENNReal.coe_one]
      apply ENNReal.coe_inj.mpr
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
      apply NNReal.coe_injective
      norm_num [show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 1 by decide])

theorem observedNullColumn_observation_mass (a : Fin 3) :
    (observedNullColumn.map Prod.fst a).toReal = (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) a := by
  rw [fst_mass, ENNReal.toReal_sum (fun b _ => observedNullColumn.apply_ne_top (a, b)), Fintype.sum_bool]
  fin_cases a <;> norm_num [observedNullColumn, PMF.ofFintype_apply, Fin.reduceEq]

theorem observedNullColumn_target_mass (b : Bool) :
    (observedNullColumn.map Prod.snd b).toReal = cond b (1 / 4 : ℝ) (3 / 4 : ℝ) := by
  rw [snd_mass, ENNReal.toReal_sum (fun a _ => observedNullColumn.apply_ne_top (a, b)), Fin.sum_univ_three]
  cases b <;> norm_num [observedNullColumn, PMF.ofFintype_apply,
    show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

/-- The two supported observation rows and the single null row. -/
theorem observedNullColumn_conditional_rows :
    ∃ ha : observedNullColumn.map Prod.fst 0 ≠ 0, ∃ hb : observedNullColumn.map Prod.fst 1 ≠ 0,
      conditionalRow observedNullColumn 0 ha = PMF.pure false ∧
      conditionalRow observedNullColumn 1 hb = fairCoin ∧ observedNullColumn.map Prod.fst 2 = 0 := by
  classical
  have ma : (observedNullColumn.map Prod.fst 0).toReal = 1 / 2 := observedNullColumn_observation_mass 0
  have mb : (observedNullColumn.map Prod.fst 1).toReal = 1 / 2 := observedNullColumn_observation_mass 1
  have mz : (observedNullColumn.map Prod.fst 2).toReal = 0 := observedNullColumn_observation_mass 2
  have ha : observedNullColumn.map Prod.fst 0 ≠ 0 := by intro h; norm_num [h] at ma
  have hb : observedNullColumn.map Prod.fst 1 ≠ 0 := by intro h; norm_num [h] at mb
  refine ⟨ha, hb, ?_, ?_, ((ENNReal.toReal_eq_zero_iff _).mp mz).resolve_right
    ((observedNullColumn.map Prod.fst).apply_ne_top 2)⟩
  · apply PMF.ext
    intro b
    apply (ENNReal.toReal_eq_toReal_iff' ((conditionalRow _ _ ha).apply_ne_top b)
      ((PMF.pure false).apply_ne_top b)).mp
    rw [conditionalRow_mass, ENNReal.toReal_div, ma]
    cases b <;> norm_num [observedNullColumn, PMF.ofFintype_apply, PMF.pure_apply]
  · apply PMF.ext
    intro b
    apply (ENNReal.toReal_eq_toReal_iff' ((conditionalRow _ _ hb).apply_ne_top b)
      (fairCoin.apply_ne_top b)).mp
    rw [conditionalRow_mass, ENNReal.toReal_div, mb, fairCoin_mass]
    cases b <;> norm_num [observedNullColumn, PMF.ofFintype_apply, show (1 : Fin 3) ≠ 0 by decide]

private theorem observedNullColumn_target_entropy :
    entropy (observedNullColumn.map Prod.snd) = entropy biasedCoin := by
  rw [biasedCoin, entropy_bernoulli, entropy, Fintype.sum_bool, observedNullColumn_target_mass,
    observedNullColumn_target_mass, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  change (Real.negMulLog (1 / 4) + Real.negMulLog (3 / 4)) / Real.log 2 =
    (Real.negMulLog (3 / 4) + Real.negMulLog (1 - 3 / 4)) / Real.log 2
  rw [show (1 - 3 / 4 : ℝ) = 1 / 4 by norm_num, add_comm (Real.negMulLog (1 / 4))]

/-- The exercise's KL certificate for the fair conditional row having larger entropy. -/
theorem observedNullColumn_kl_gap :
    (klDivergence (observedNullColumn.map Prod.snd) fairCoin).toReal =
      1 - entropy (observedNullColumn.map Prod.snd) ∧
      0 < (klDivergence (observedNullColumn.map Prod.snd) fairCoin).toReal := by
  let p := observedNullColumn.map Prod.snd
  have hsub : p.support ⊆ fairCoin.support := by
    intro b _
    apply (fairCoin.mem_support_iff b).mpr
    rw [fairCoin_mass]
    norm_num
  have hfinite := (klDivergence_ne_top_iff p fairCoin).mpr hsub
  have hdiff : p ≠ fairCoin := by
    intro h
    have ht : (p true).toReal = 1 / 4 := observedNullColumn_target_mass true
    rw [h, fairCoin_mass] at ht
    norm_num at ht
  have hpositive : 0 < (klDivergence p fairCoin).toReal :=
    ENNReal.toReal_pos (fun h => hdiff ((klDivergence_eq_zero_iff p fairCoin).mp h)) hfinite
  have term (b : Bool) : Real.log ((p b).toReal / (fairCoin b).toReal) =
      Real.log (p b).toReal + Real.log 2 := by
    have hp : 0 < (p b).toReal := by
      change 0 < (observedNullColumn.map Prod.snd b).toReal
      rw [observedNullColumn_target_mass]
      cases b <;> norm_num
    have hc : (fairCoin b).toReal = 1 / 2 := by rw [fairCoin_mass]; norm_num
    have logHalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
    rw [hc, Real.log_div hp.ne' (by norm_num), logHalf, sub_neg_eq_add]
  refine ⟨?_, hpositive⟩
  change (klDivergence p fairCoin).toReal = 1 - entropy p
  rw [klDivergence_toReal _ _ hsub]
  simp_rw [term, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_mass_toReal, one_mul,
    entropy, Real.negMulLog_def, neg_mul, Finset.sum_neg_distrib]
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hlog]
  ring

/-- The fair conditional row has larger entropy than the unconditioned target. The mutual
information rounds to 0.311 bit. -/
theorem observedNullColumn_information_values :
    conditionalEntropy observedNullColumn = 1 / 2 ∧
      entropy (observedNullColumn.map Prod.snd) = 2 - (3 / 4) * Real.logb 2 3 ∧
      mutualInformation observedNullColumn = 3 / 2 - (3 / 4) * Real.logb 2 3 ∧
      (3105 / 10000 : ℝ) < mutualInformation observedNullColumn ∧
      mutualInformation observedNullColumn < (3115 / 10000 : ℝ) ∧
      ∃ hb : observedNullColumn.map Prod.fst 1 ≠ 0,
        entropy (observedNullColumn.map Prod.snd) < entropy (conditionalRow observedNullColumn 1 hb) := by
  classical
  obtain ⟨ha, hb, hra, hrb, hz⟩ := observedNullColumn_conditional_rows
  have ma : (observedNullColumn.map Prod.fst 0).toReal = 1 / 2 := observedNullColumn_observation_mass 0
  have mb : (observedNullColumn.map Prod.fst 1).toReal = 1 / 2 := observedNullColumn_observation_mass 1
  have hPure : entropy (PMF.pure false) = 0 := (entropy_eq_zero_iff _).mpr ⟨false, PMF.pure_apply_self _⟩
  have hCond : conditionalEntropy observedNullColumn = 1 / 2 := by
    rw [conditionalEntropy, Fin.sum_univ_three, dif_pos ha, dif_pos hb, dif_neg (not_not_intro hz),
      hra, hrb, ma, mb, hPure, fairCoin_entropy]
    norm_num
  obtain ⟨_, hBias, _, hlo, hhi⟩ := binary_coin_entropies
  have hInfo := (mutualInformation_conditional_entropy observedNullColumn).2
  rw [hCond, observedNullColumn_target_entropy] at hInfo
  refine ⟨hCond, observedNullColumn_target_entropy.trans hBias, ?_, ?_, ?_, hb, ?_⟩
  · linarith only [hInfo, hBias]
  · linarith only [hInfo, hlo]
  · linarith only [hInfo, hhi]
  · rw [hrb, fairCoin_entropy]
    have hGap := observedNullColumn_kl_gap.2
    rwa [observedNullColumn_kl_gap.1, sub_pos] at hGap

end

end MathLibrary.InformationTheory
