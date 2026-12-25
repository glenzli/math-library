import MathLibrary.InformationTheory.FiniteEntropyTables

/-! The binary symmetric family, including the two endpoint laws. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal NNReal

noncomputable section

/-- Both diagonal cells have mass (t), both off-diagonal cells have mass (1/2-t). -/
def symmetricBits (t : ℝ≥0) (ht : t ≤ 1 / 2) : PMF (Bool × Bool) :=
  PMF.ofFintype (fun ab => ↑(if ab.1 = ab.2 then t else 1 / 2 - t)) (by
    have hr : t + (1 / 2 - t) = 1 / 2 := add_tsub_cancel_of_le ht
    have hc : (1 / 2 - t) + t = 1 / 2 := by rw [add_comm, hr]
    rw [← ENNReal.coe_finset_sum, ← ENNReal.coe_one]
    apply ENNReal.coe_inj.mpr
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.true_eq_false, Bool.false_eq_true,
      if_true, if_false, hr, hc]
    apply NNReal.coe_injective
    norm_num)

theorem symmetricBits_mass (t : ℝ≥0) (ht : t ≤ 1 / 2) (a b : Bool) :
    symmetricBits t ht (a, b) = ((if a = b then t else 1 / 2 - t : ℝ≥0) : ℝ≥0∞) := rfl

theorem symmetricBits_mass_real (t : ℝ≥0) (ht : t ≤ 1 / 2) (a b : Bool) :
    (symmetricBits t ht (a, b)).toReal = if a = b then (t : ℝ) else 1 / 2 - (t : ℝ) := by
  rw [symmetricBits_mass]
  split
  · rw [ENNReal.coe_toReal]
  · rw [ENNReal.coe_toReal, NNReal.coe_sub ht]
    norm_num

theorem symmetricBits_swap (t : ℝ≥0) (ht : t ≤ 1 / 2) :
    (symmetricBits t ht).map Prod.swap = symmetricBits t ht := by
  ext ab
  rcases ab with ⟨a, b⟩
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  cases a <;> cases b <;> simp [symmetricBits, PMF.ofFintype_apply, Prod.swap]

theorem symmetricBits_marginals (t : ℝ≥0) (ht : t ≤ 1 / 2) :
    (symmetricBits t ht).map Prod.fst = fairCoin ∧ (symmetricBits t ht).map Prod.snd = fairCoin := by
  have hr : t + (1 / 2 - t) = 1 / 2 := add_tsub_cancel_of_le ht
  have hc : (1 / 2 - t) + t = 1 / 2 := by rw [add_comm, hr]
  constructor
  · ext a
    rw [fst_mass, Fintype.sum_bool, fairCoin_mass]
    cases a
    · change ((↑(1 / 2 - t) : ℝ≥0∞) + ↑t) = _
      rw [← ENNReal.coe_add, hc]
    · change (↑t + (↑(1 / 2 - t) : ℝ≥0∞)) = _
      rw [← ENNReal.coe_add, hr]
  · ext b
    rw [snd_mass, Fintype.sum_bool, fairCoin_mass]
    cases b
    · change ((↑(1 / 2 - t) : ℝ≥0∞) + ↑t) = _
      rw [← ENNReal.coe_add, hc]
    · change (↑t + (↑(1 / 2 - t) : ℝ≥0∞)) = _
      rw [← ENNReal.coe_add, hr]

/-- Each conditional cell is obtained by dividing by its fair marginal. -/
theorem symmetricBits_conditional_mass (t : ℝ≥0) (ht : t ≤ 1 / 2) (a b : Bool)
    (ha : (symmetricBits t ht).map Prod.fst a ≠ 0) :
    (conditionalRow (symmetricBits t ht) a ha b).toReal =
      if a = b then 2 * (t : ℝ) else 1 - 2 * (t : ℝ) := by
  rw [conditionalRow_mass, ENNReal.toReal_div, (symmetricBits_marginals t ht).1, fairCoin_mass,
    symmetricBits_mass_real]
  by_cases h : a = b
  · norm_num [h]
    ring
  · norm_num [h]
    ring

theorem symmetricBits_conditional_entropy (t : ℝ≥0) (ht : t ≤ 1 / 2) :
    conditionalEntropy (symmetricBits t ht) = Real.binEntropy (2 * (t : ℝ)) / Real.log 2 := by
  classical
  let p := symmetricBits t ht
  have ha (a) : p.map Prod.fst a ≠ 0 := by
    change (symmetricBits t ht).map Prod.fst a ≠ 0
    rw [(symmetricBits_marginals t ht).1, fairCoin_mass]
    norm_num
  have row_entropy (a : Bool) : entropy (conditionalRow p a (ha a)) =
      Real.binEntropy (2 * (t : ℝ)) / Real.log 2 := by
    rw [entropy, Fintype.sum_bool, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    change (Real.negMulLog (conditionalRow (symmetricBits t ht) a (ha a) true).toReal +
      Real.negMulLog (conditionalRow (symmetricBits t ht) a (ha a) false).toReal) / Real.log 2 = _
    rw [symmetricBits_conditional_mass, symmetricBits_conditional_mass]
    cases a <;> simp [add_comm]
  unfold conditionalEntropy
  calc
    _ = ∑ a, (p.map Prod.fst a).toReal * (Real.binEntropy (2 * (t : ℝ)) / Real.log 2) := by
      change (∑ a, if h : p.map Prod.fst a ≠ 0 then
        (p.map Prod.fst a).toReal * entropy (conditionalRow p a h) else 0) = _
      exact Finset.sum_congr rfl fun a _ => by rw [dif_pos (ha a), row_entropy a]
    _ = _ := by rw [← Finset.sum_mul, sum_mass_toReal, one_mul]

private theorem symmetricBits_information_entropy (t : ℝ≥0) (ht : t ≤ 1 / 2) :
    mutualInformation (symmetricBits t ht) = 1 - Real.binEntropy (2 * (t : ℝ)) / Real.log 2 := by
  rw [(mutualInformation_conditional_entropy _).2, (symmetricBits_marginals t ht).2, fairCoin_entropy,
    symmetricBits_conditional_entropy]

/-- The finite log-ratio sum in bits, with zero-mass terms contributing zero at the endpoints. -/
theorem symmetricBits_information_formula (t : ℝ≥0) (ht : t ≤ 1 / 2) :
    mutualInformation (symmetricBits t ht) =
      2 * (t : ℝ) * Real.logb 2 (4 * (t : ℝ)) +
      2 * (1 / 2 - (t : ℝ)) * Real.logb 2 (4 * (1 / 2 - (t : ℝ))) := by
  let p := symmetricBits t ht
  have ref (ab : Bool × Bool) :
      (productLaw (p.map Prod.fst) (p.map Prod.snd) ab).toReal = 1 / 4 := by
    change (productLaw ((symmetricBits t ht).map Prod.fst) ((symmetricBits t ht).map Prod.snd) ab).toReal = _
    rw [(symmetricBits_marginals t ht).1, (symmetricBits_marginals t ht).2, productLaw_mass,
      ENNReal.toReal_mul, fairCoin_mass, fairCoin_mass]
    norm_num
  have mass (ab : Bool × Bool) : (p ab).toReal = if ab.1 = ab.2 then (t : ℝ) else 1 / 2 - (t : ℝ) :=
    symmetricBits_mass_real t ht ab.1 ab.2
  change mutualInformation p = _
  rw [mutualInformation, klDivergence_toReal _ _ (support_joint_subset_product p)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, mass, ref, if_true,
    Bool.true_eq_false, Bool.false_eq_true, if_false]
  rw [show (t : ℝ) / (1 / 4) = 4 * (t : ℝ) by ring,
    show (1 / 2 - (t : ℝ)) / (1 / 4) = 4 * (1 / 2 - (t : ℝ)) by ring]
  simp only [← Real.log_div_log]
  ring

/-- The reference product is met exactly at the uniform four-cell law. -/
theorem symmetricBits_information_eq_zero_iff (t : ℝ≥0) (ht : t ≤ 1 / 2) :
    mutualInformation (symmetricBits t ht) = 0 ↔ t = 1 / 4 := by
  rw [mutualInformation_eq_zero_iff, (symmetricBits_marginals t ht).1, (symmetricBits_marginals t ht).2]
  constructor
  · intro h
    have hm := congrArg ENNReal.toReal (h true true)
    rw [symmetricBits_mass_real, if_pos rfl, ENNReal.toReal_mul, fairCoin_mass] at hm
    apply NNReal.coe_injective
    norm_num at hm ⊢
    exact hm
  · rintro rfl a b
    apply (ENNReal.toReal_eq_toReal_iff' ((symmetricBits _ ht).apply_ne_top _)
      (ENNReal.mul_ne_top (fairCoin.apply_ne_top a) (fairCoin.apply_ne_top b))).mp
    rw [symmetricBits_mass_real, ENNReal.toReal_mul, fairCoin_mass, fairCoin_mass]
    cases a <;> cases b <;> norm_num

/-- The only maximizers are the endpoints where exactly two cells carry mass. -/
theorem symmetricBits_information_le_one_and_eq_iff (t : ℝ≥0) (ht : t ≤ 1 / 2) :
    mutualInformation (symmetricBits t ht) ≤ 1 ∧
      (mutualInformation (symmetricBits t ht) = 1 ↔ t = 0 ∨ t = 1 / 2) := by
  have hle := mutualInformation_le_min_entropy (symmetricBits t ht)
  rw [(symmetricBits_marginals t ht).1, (symmetricBits_marginals t ht).2,
    fairCoin_entropy, min_self] at hle
  refine ⟨hle, ?_⟩
  rw [symmetricBits_information_entropy]
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  constructor
  · intro h
    have hz : Real.binEntropy (2 * (t : ℝ)) / Real.log 2 = 0 := by linarith only [h]
    rcases Real.binEntropy_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right hlog) with hz | ho
    · left
      apply NNReal.coe_injective
      change (t : ℝ) = 0
      linarith only [hz]
    · right
      apply NNReal.coe_injective
      change (t : ℝ) = (1 / 2 : ℝ)
      linarith only [ho]
  · rintro (rfl | rfl) <;> norm_num

theorem symmetricBits_endpoint_values :
    mutualInformation (symmetricBits 0 (by norm_num)) = 1 ∧
      mutualInformation (symmetricBits (1 / 2) le_rfl) = 1 := by
  constructor
  · rw [symmetricBits_information_formula]
    norm_num [Real.logb_self_eq_one (by norm_num : 1 < (2 : ℝ))]
  · rw [symmetricBits_information_formula]
    norm_num [Real.logb_self_eq_one (by norm_num : 1 < (2 : ℝ))]

private theorem three_eighths_le_half : (3 / 8 : ℝ≥0) ≤ 1 / 2 := by
  change (3 / 8 : ℝ) ≤ 1 / 2
  norm_num

/-- The three-eighths table computed from the cell ratios and from the conditional entropy.
The mutual information rounds to 0.189 bit. -/
theorem binary_symmetric_table_example :
    let p := symmetricBits (3 / 8) three_eighths_le_half
    mutualInformation p = (3 / 4) * Real.logb 2 (3 / 2) + (1 / 4) * Real.logb 2 (1 / 2) ∧
      conditionalEntropy (p.map Prod.swap) = entropy biasedCoin ∧
      mutualInformation p = 1 - entropy biasedCoin ∧
      (1885 / 10000 : ℝ) < mutualInformation p ∧ mutualInformation p < (1895 / 10000 : ℝ) := by
  intro p
  let h : (3 / 8 : ℝ≥0) ≤ 1 / 2 := three_eighths_le_half
  have hc : conditionalEntropy (p.map Prod.swap) = entropy biasedCoin := by
    change conditionalEntropy ((symmetricBits (3 / 8) h).map Prod.swap) = _
    rw [symmetricBits_swap, symmetricBits_conditional_entropy, biasedCoin, entropy_bernoulli]
    congr 2
    norm_num
  have hI := (mutualInformation_conditional_entropy p).1
  change mutualInformation (symmetricBits (3 / 8) h) = _ at hI
  have hFirst : p.map Prod.fst = fairCoin := (symmetricBits_marginals (3 / 8) h).1
  have hCount : mutualInformation p = 1 - entropy biasedCoin := by
    change mutualInformation p = _ at hI
    rwa [hFirst, fairCoin_entropy, hc] at hI
  obtain ⟨_, _, _, hlo, hhi⟩ := binary_coin_entropies
  refine ⟨?_, hc, hCount, ?_, ?_⟩
  · change mutualInformation (symmetricBits (3 / 8) h) = _
    rw [symmetricBits_information_formula]
    norm_num
  · rw [hCount]
    linarith only [hhi]
  · rw [hCount]
    linarith only [hlo]

/-- Each off-diagonal term in the three-eighths example is negative, and the one-quarter
and one-half tables with the same marginals give zero and one bit. -/
theorem binary_symmetric_comparisons :
    (1 / 8 : ℝ) * Real.logb 2 (1 / 2) < 0 ∧
      mutualInformation (symmetricBits (1 / 4) (by change (1 / 4 : ℝ) ≤ 1 / 2; norm_num)) = 0 ∧
      mutualInformation (symmetricBits (1 / 2) le_rfl) = 1 := by
  refine ⟨?_, (symmetricBits_information_eq_zero_iff _ _).mpr rfl, symmetricBits_endpoint_values.2⟩
  rw [one_div (2 : ℝ), Real.logb_inv, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  norm_num

end

end MathLibrary.InformationTheory
