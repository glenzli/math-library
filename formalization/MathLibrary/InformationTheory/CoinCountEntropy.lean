import MathLibrary.InformationTheory.FiniteEntropyTables

/-! A count of heads and the information lost from recording that count. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal NNReal

noncomputable section

/-- The number of `true` outcomes for a pair of coins, represented in three labels. -/
def headsCount (z : Bool × Bool) : Fin 3 :=
  cond z.1 (cond z.2 2 1) (cond z.2 1 0)

/-- The joint record of the independent fair pair and its count. -/
def countedCoinPair : PMF ((Bool × Bool) × Fin 3) :=
  (productLaw fairCoin fairCoin).map fun z => (z, headsCount z)

theorem headsCount_mass (n : Fin 3) : (productLaw fairCoin fairCoin).map headsCount n =
    (((![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℝ≥0) n) : ℝ≥0∞) := by
  classical
  let p := productLaw fairCoin fairCoin
  let mass (z : Bool × Bool) := if n = headsCount z then p z else 0
  have hFinite (z : Bool × Bool) : mass z ≠ ∞ := by
    unfold mass
    split
    · exact p.apply_ne_top z
    · exact ENNReal.zero_ne_top
  have hMap : p.map headsCount n = ∑ z, mass z := by
    rw [PMF.map_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : n = headsCount z <;> simp [mass, hz]
  change p.map headsCount n = _
  apply (ENNReal.toReal_eq_toReal_iff' ((p.map headsCount).apply_ne_top n) ENNReal.coe_ne_top).mp
  rw [ENNReal.coe_toReal, hMap, ENNReal.toReal_sum (fun z _ => hFinite z)]
  fin_cases n <;> rw [Fintype.sum_prod_type] <;>
    norm_num [Fintype.sum_bool, mass, headsCount, Fin.reduceEq, p, productLaw_mass, fairCoin_mass,
      ENNReal.toReal_mul]
  all_goals
    norm_num [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (⟨2, by decide⟩ : Fin 3) = 2 by decide, ENNReal.toReal_mul]

private theorem countedCoinPair_fst : countedCoinPair.map Prod.fst = productLaw fairCoin fairCoin := by
  rw [countedCoinPair, PMF.map_comp]
  exact PMF.map_id _

private theorem countedCoinPair_snd : countedCoinPair.map Prod.snd =
    (productLaw fairCoin fairCoin).map headsCount := PMF.map_comp _ _ _

/-- A count row is uniform on exactly the pairs having that count. This pointwise formula,
together with the three marginal masses, specifies all three conditional laws. -/
theorem headsCount_row_mass (n : Fin 3) (h : (countedCoinPair.map Prod.swap).map Prod.fst n ≠ 0)
    (z : Bool × Bool) :
    (conditionalRow (countedCoinPair.map Prod.swap) n h z).toReal =
      if headsCount z = n then (1 / 4 : ℝ) /
        ((productLaw fairCoin fairCoin).map headsCount n).toReal else 0 := by
  classical
  have hs : (countedCoinPair.map Prod.swap).map Prod.fst = countedCoinPair.map Prod.snd :=
    PMF.map_comp _ _ _
  have hm : countedCoinPair.map Prod.swap (n, z) =
      if headsCount z = n then productLaw fairCoin fairCoin z else 0 := by
    rw [countedCoinPair, PMF.map_comp, PMF.map_apply, tsum_fintype, Finset.sum_eq_single z]
    · by_cases hz : headsCount z = n
      · simp [Prod.swap, hz]
      · have hz' : n ≠ headsCount z := Ne.symm hz
        simp [Prod.swap, hz, hz']
    · intro x _ hx
      have hpair : (n, z) ≠ (Prod.swap ∘ fun y => (y, headsCount y)) x :=
        fun he => hx (congrArg Prod.snd he).symm
      exact if_neg hpair
    · simp
  rw [conditionalRow_mass, hs, countedCoinPair_snd, hm]
  by_cases hz : headsCount z = n
  · rw [if_pos hz, if_pos hz, ENNReal.toReal_div]
    norm_num [productLaw_mass, fairCoin_mass]
  · simp [hz]

/-- The entropy of the total is one and a half bits, retaining the two endpoints as distinct labels. -/
theorem headsCount_entropy : entropy ((productLaw fairCoin fairCoin).map headsCount) = 3 / 2 := by
  have logTwo : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have logHalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
  have logQuarter : Real.log (1 / 4 : ℝ) = - (2 * Real.log 2) := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub,
      show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  rw [entropy, Fin.sum_univ_three]
  simp_rw [headsCount_mass]
  change (Real.negMulLog (1 / 4) + Real.negMulLog (1 / 2) + Real.negMulLog (1 / 4)) /
    Real.log 2 = _
  simp only [Real.negMulLog_def]
  apply (div_eq_iff logTwo).mpr
  rw [logHalf, logQuarter]
  ring

/-- The count is determined by the pair. Its reverse conditional entropy and the loss from
keeping only the count both equal one half bit by the two orders of the entropy chain rule. -/
theorem fair_coin_count_conditionals_and_loss : conditionalEntropy countedCoinPair = 0 ∧
    conditionalEntropy (countedCoinPair.map Prod.swap) = 1 / 2 ∧
    entropy (productLaw fairCoin fairCoin) - entropy ((productLaw fairCoin fairCoin).map headsCount) =
      conditionalEntropy (countedCoinPair.map Prod.swap) - conditionalEntropy countedCoinPair ∧
    entropy (productLaw fairCoin fairCoin) - entropy ((productLaw fairCoin fairCoin).map headsCount) = 1 / 2 := by
  have hforward : conditionalEntropy countedCoinPair = 0 := by
    apply (conditionalEntropy_eq_zero_iff_function _).mpr
    refine ⟨headsCount, (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr ?_⟩
    rw [countedCoinPair, PMF.support_map]
    rintro _ ⟨z, _, rfl⟩
    rfl
  have h1 := entropy_pair_chain countedCoinPair
  have h2 := entropy_pair_chain_swap countedCoinPair
  rw [countedCoinPair_fst, hforward, add_zero] at h1
  rw [countedCoinPair_snd, h1] at h2
  have hpair := independent_and_copied_coin_entropies.1
  have hreverse : conditionalEntropy (countedCoinPair.map Prod.swap) = 1 / 2 := by
    linarith only [h2, hpair, headsCount_entropy]
  exact ⟨hforward, hreverse, by linarith only [h2, hforward], by linarith only [hpair, headsCount_entropy]⟩

end

end MathLibrary.InformationTheory
