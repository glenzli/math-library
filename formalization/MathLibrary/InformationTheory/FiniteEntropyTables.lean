import MathLibrary.InformationTheory.DeterministicEntropy
import MathLibrary.InformationTheory.MaximumEntropy
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Data.Fin.VecNotation

/-! Finite entropy computations for coins and joint tables with null rows. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal NNReal

noncomputable section

variable {α β : Type*}

private theorem log_two_ne_zero : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'

private theorem log_four : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  ring

private theorem log_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]

private theorem log_quarter : Real.log (1 / 4 : ℝ) = - (2 * Real.log 2) := by
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub, log_four]

private theorem log_three_quarters : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
  rw [Real.log_div (by norm_num) (by norm_num), log_four]

/-- The standard Bernoulli entropy in natural units, converted to bits. -/
theorem entropy_bernoulli {p : ℝ≥0} (hp : p ≤ 1) :
    entropy (PMF.bernoulli p hp) = Real.binEntropy p / Real.log 2 := by
  rw [entropy, Fintype.sum_bool, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [PMF.bernoulli_apply, Bool.cond_true, Bool.cond_false, ENNReal.coe_toReal,
    NNReal.coe_sub hp, NNReal.coe_one]

/-- A fair coin with heads represented by `true`. -/
def fairCoin : PMF Bool := PMF.bernoulli (1 / 2) (by norm_num)

theorem fairCoin_mass (b : Bool) : fairCoin b = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
  have hHalf : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  have hs : (1 - 1 / 2 : ℝ≥0) = 1 / 2 := by
    apply NNReal.coe_injective
    norm_num [NNReal.coe_sub hHalf]
  cases b
  · rw [fairCoin, PMF.bernoulli_apply, Bool.cond_false, hs]
  · rw [fairCoin, PMF.bernoulli_apply, Bool.cond_true]

theorem fairCoin_entropy : entropy fairCoin = 1 := by
  rw [fairCoin, entropy_bernoulli]
  change Real.binEntropy (1 / 2 : ℝ) / Real.log 2 = 1
  rw [one_div, Real.binEntropy_two_inv, div_self log_two_ne_zero]

/-- A coin with heads probability three quarters. -/
def biasedCoin : PMF Bool := PMF.bernoulli (3 / 4) (by
  change (3 / 4 : ℝ) ≤ 1
  norm_num)

private theorem biasedCoin_entropy : entropy biasedCoin = 2 - (3 / 4) * Real.logb 2 3 := by
  rw [biasedCoin, entropy_bernoulli]
  change Real.binEntropy (3 / 4 : ℝ) / Real.log 2 = _
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, show 1 - (3 / 4 : ℝ) = 1 / 4 by norm_num]
  simp only [Real.negMulLog_def, log_three_quarters, log_quarter, ← Real.log_div_log]
  field_simp [log_two_ne_zero]
  ring

/-- Fair, biased, and constant coins give exactly the stated entropies; the biased value rounds
to 0.811 bits at three decimal places. -/
theorem binary_coin_entropies : entropy fairCoin = 1 ∧
    entropy biasedCoin = 2 - (3 / 4) * Real.logb 2 3 ∧ entropy (PMF.pure false) = 0 ∧
    (8105 / 10000 : ℝ) < entropy biasedCoin ∧ entropy biasedCoin < (8115 / 10000 : ℝ) := by
  have hb : 1 < (2 : ℝ) := by norm_num
  have lower := Real.logb_lt_logb hb (show 0 < (2 : ℝ)^84 by positivity)
    (show (2 : ℝ)^84 < 3^53 by norm_num)
  have upper := Real.logb_lt_logb hb (show 0 < (3 : ℝ)^41 by positivity)
    (show (3 : ℝ)^41 < 2^65 by norm_num)
  simp only [Real.logb_pow, Real.logb_self_eq_one hb, mul_one] at lower upper
  norm_num at lower upper
  refine ⟨fairCoin_entropy, biasedCoin_entropy, (entropy_eq_zero_iff _).mpr ⟨false, PMF.pure_apply_self _⟩,
    ?_, ?_⟩
  · rw [biasedCoin_entropy]
    linarith only [upper]
  · rw [biasedCoin_entropy]
    linarith only [lower]

/-- Every positive row of the independent product has the same second marginal. -/
theorem conditionalEntropy_productLaw [Fintype α] [Fintype β] (p : PMF α) (q : PMF β) :
    conditionalEntropy (productLaw p q) = entropy q := by
  classical
  have hrow (a : α) (ha : (productLaw p q).map Prod.fst a ≠ 0) :
      conditionalRow (productLaw p q) a ha = q := by
    have hp : p a ≠ 0 := by rwa [productLaw_fst] at ha
    ext b
    rw [conditionalRow_mass, productLaw_mass, productLaw_fst, mul_comm]
    exact ENNReal.mul_div_cancel_right hp (p.apply_ne_top a)
  unfold conditionalEntropy
  calc
    _ = ∑ a, (p a).toReal * entropy q := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : (productLaw p q).map Prod.fst a = 0
      · have hp : p a = 0 := by rwa [productLaw_fst] at ha
        simp only [dif_neg (not_not_intro ha), hp, ENNReal.toReal_zero, zero_mul]
      · simp only [dif_pos ha, hrow a ha]
        rw [productLaw_fst]
    _ = _ := by rw [← Finset.sum_mul, sum_mass_toReal, one_mul]

theorem entropy_productLaw [Fintype α] [Fintype β] (p : PMF α) (q : PMF β) :
    entropy (productLaw p q) = entropy p + entropy q := by
  rw [entropy_pair_chain, productLaw_fst, conditionalEntropy_productLaw]

/-- The law of two independent fair coins and the law obtained by recording one coin twice. -/
theorem independent_and_copied_coin_entropies :
    entropy (productLaw fairCoin fairCoin) = 2 ∧
      entropy (fairCoin.map (fun b => (b, b))) = 1 ∧
      conditionalEntropy (productLaw fairCoin fairCoin) = 1 ∧
      conditionalEntropy (fairCoin.map (fun b => (b, b))) = 0 := by
  have copiedEntropy : entropy (fairCoin.map (fun b => (b, b))) = entropy fairCoin :=
    ((entropy_map_le_and_eq_iff fairCoin (fun b => (b, b))).2).mpr
      (fun _ _ _ _ h => congrArg Prod.fst h)
  refine ⟨by rw [entropy_productLaw, fairCoin_entropy]; norm_num,
    copiedEntropy.trans fairCoin_entropy, by rw [conditionalEntropy_productLaw, fairCoin_entropy], ?_⟩
  apply (conditionalEntropy_eq_zero_iff_function _).mpr
  refine ⟨id, (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr ?_⟩
  rw [PMF.support_map]
  rintro _ ⟨a, _, rfl⟩
  rfl

theorem copied_fair_coin_joint_masses (a b : Bool) :
    fairCoin.map (fun x => (x, x)) (a, b) = if a = b then ((1 / 2 : ℝ≥0) : ℝ≥0∞) else 0 := by
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  cases a <;> cases b <;> simp [fairCoin_mass]

theorem copied_fair_coin_marginals :
    (fairCoin.map (fun x => (x, x))).map Prod.fst = fairCoin ∧
      (fairCoin.map (fun x => (x, x))).map Prod.snd = fairCoin := by
  constructor <;> rw [PMF.map_comp] <;> exact PMF.map_id _

/-- A joint table with two specified Boolean rows and one identically zero row. -/
private def sparseCoinTable (u v w t : ℝ≥0) (total : u + v + w + t = 1) : PMF (Fin 3 × Bool) :=
  PMF.ofFintype (fun ab => ↑(if ab.1 = 0 then cond ab.2 v u else
    if ab.1 = 1 then cond ab.2 t w else 0)) (by
      rw [← ENNReal.coe_finset_sum, ← ENNReal.coe_one]
      congr 1
      have h1 : (1 : Fin 3) ≠ 0 := by decide
      have h2 : (2 : Fin 3) ≠ 0 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      simpa [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, h1, h2, h21,
        add_assoc, add_left_comm, add_comm] using total)

private theorem sparseCoinTable_fst (u v w t : ℝ≥0) (total : u + v + w + t = 1) (a : Fin 3) :
    (sparseCoinTable u v w t total).map Prod.fst a =
      if a = 0 then ((u + v : ℝ≥0) : ℝ≥0∞) else if a = 1 then ((w + t : ℝ≥0) : ℝ≥0∞) else 0 := by
  rw [fst_mass, Fintype.sum_bool]
  by_cases h0 : a = 0
  · simp [sparseCoinTable, PMF.ofFintype_apply, h0, ← ENNReal.coe_add, add_comm]
  · by_cases h1 : a = 1
    · simp [sparseCoinTable, PMF.ofFintype_apply, h1, ← ENNReal.coe_add, add_comm]
    · simp [sparseCoinTable, PMF.ofFintype_apply, h0, h1]

private theorem sparseCoinTable_snd (u v w t : ℝ≥0) (total : u + v + w + t = 1) (b : Bool) :
    (sparseCoinTable u v w t total).map Prod.snd b = ((cond b (v + t) (u + w) : ℝ≥0) : ℝ≥0∞) := by
  rw [snd_mass, Fin.sum_univ_three]
  have h1 : (1 : Fin 3) ≠ 0 := by decide
  have h2 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  cases b <;> simp [sparseCoinTable, PMF.ofFintype_apply, h1, h2, h21, ← ENNReal.coe_add]

private theorem finitePMF_ext_real {p q : PMF α} (h : ∀ a, (p a).toReal = (q a).toReal) : p = q :=
  PMF.ext fun a => (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top a) (q.apply_ne_top a)).mp (h a)

private theorem entropy_pure [Fintype α] (a : α) : entropy (PMF.pure a) = 0 :=
  (entropy_eq_zero_iff _).mpr ⟨a, PMF.pure_apply_self a⟩

private theorem conditionalEntropy_three_rows [Fintype β] (p : PMF (Fin 3 × β))
    (h0 : p.map Prod.fst 0 ≠ 0) (h1 : p.map Prod.fst 1 ≠ 0) (h2 : p.map Prod.fst 2 = 0) :
    conditionalEntropy p = (p.map Prod.fst 0).toReal * entropy (conditionalRow p 0 h0) +
      (p.map Prod.fst 1).toReal * entropy (conditionalRow p 1 h1) := by
  classical
  rw [conditionalEntropy, Fin.sum_univ_three, dif_pos h0, dif_pos h1, dif_neg (not_not_intro h2), add_zero]

/-- The worked example with one deterministic row of weight three quarters, one fair row of
weight one quarter, and one null row. -/
def weightedRows : PMF (Fin 3 × Bool) := sparseCoinTable (3 / 4) 0 (1 / 8) (1 / 8) (by
  apply NNReal.coe_injective
  norm_num)

theorem weightedRows_conditional_entropy : conditionalEntropy weightedRows = 1 / 4 ∧
    ∃ h : weightedRows.map Prod.fst 1 ≠ 0,
      entropy (weightedRows.map Prod.snd) < entropy (conditionalRow weightedRows 1 h) := by
  classical
  have m0 : (weightedRows.map Prod.fst 0).toReal = 3 / 4 := by
    rw [weightedRows, sparseCoinTable_fst]
    norm_num
  have m1 : (weightedRows.map Prod.fst 1).toReal = 1 / 4 := by
    rw [weightedRows, sparseCoinTable_fst]
    norm_num [show (1 : Fin 3) ≠ 0 by decide]
  have h0 : weightedRows.map Prod.fst 0 ≠ 0 := by intro h; norm_num [h] at m0
  have h1 : weightedRows.map Prod.fst 1 ≠ 0 := by intro h; norm_num [h] at m1
  have h2 : weightedRows.map Prod.fst 2 = 0 := by
    rw [weightedRows, sparseCoinTable_fst]
    simp only [if_neg (show (2 : Fin 3) ≠ 0 by decide), if_neg (show (2 : Fin 3) ≠ 1 by decide)]
  have r0 : conditionalRow weightedRows 0 h0 = PMF.pure false := by
    apply finitePMF_ext_real
    intro b
    rw [conditionalRow_mass, ENNReal.toReal_div, m0]
    cases b <;> norm_num [weightedRows, sparseCoinTable, PMF.ofFintype_apply, PMF.pure_apply]
  have r1 : conditionalRow weightedRows 1 h1 = fairCoin := by
    apply finitePMF_ext_real
    intro b
    rw [conditionalRow_mass, ENNReal.toReal_div, m1, fairCoin_mass]
    cases b <;> norm_num [weightedRows, sparseCoinTable, PMF.ofFintype_apply, show (1 : Fin 3) ≠ 0 by decide]
  have oneBit : Real.logb 2 (Fintype.card Bool) = 1 := by
    rw [Fintype.card_bool]
    exact Real.logb_self_eq_one (by norm_num)
  have hlt : entropy (weightedRows.map Prod.snd) < 1 := by
    obtain ⟨hl, hr⟩ := entropy_support_upper_bounds (weightedRows.map Prod.snd)
    refine lt_of_le_of_ne (by simpa only [oneBit] using hl.trans hr) fun he => ?_
    have hu := (entropy_eq_log_alphabet_card_iff (weightedRows.map Prod.snd)).mp (oneBit.symm ▸ he)
    have hm := congrArg ENNReal.toReal (hu true)
    rw [weightedRows, sparseCoinTable_snd] at hm
    norm_num at hm
  refine ⟨?_, h1, ?_⟩
  · rw [conditionalEntropy_three_rows weightedRows h0 h1 h2, r0, r1, m0, m1, entropy_pure,
      fairCoin_entropy]
    norm_num
  · rwa [r1, fairCoin_entropy]

theorem weightedRows_joint_entropy : entropy weightedRows = 9 / 4 - (3 / 4) * Real.logb 2 3 := by
  have m0 : (weightedRows.map Prod.fst 0).toReal = 3 / 4 := by
    rw [weightedRows, sparseCoinTable_fst]
    norm_num
  have m1 : (weightedRows.map Prod.fst 1).toReal = 1 / 4 := by
    rw [weightedRows, sparseCoinTable_fst]
    norm_num [show (1 : Fin 3) ≠ 0 by decide]
  have m2 : (weightedRows.map Prod.fst 2).toReal = 0 := by
    rw [weightedRows, sparseCoinTable_fst]
    simp only [if_neg (show (2 : Fin 3) ≠ 0 by decide), if_neg (show (2 : Fin 3) ≠ 1 by decide),
      ENNReal.toReal_zero]
  rw [entropy_pair_chain, weightedRows_conditional_entropy.1, entropy, Fin.sum_univ_three, m0, m1, m2]
  simp only [Real.negMulLog_def, log_three_quarters, log_quarter, ← Real.log_div_log]
  field_simp [log_two_ne_zero]
  ring

/-- The three-by-two table whose zero row is omitted in the conditional average. -/
def conditioningExerciseTable : PMF (Fin 3 × Bool) := sparseCoinTable (1 / 4) (1 / 4) (1 / 2) 0 (by
  apply NNReal.coe_injective
  norm_num)

private theorem swap_table_mass [Fintype α] [Fintype β] (p : PMF (α × β)) (a : α) (b : β) :
    p.map Prod.swap (b, a) = p (a, b) := by
  classical
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (a, b)]
  · simp
  · rintro ⟨x, y⟩ _ hxy
    have h : (b, a) ≠ (y, x) := fun he => hxy ((Equiv.prodComm α β).injective he.symm)
    simp [h]
  · simp

private theorem conditioningExercise_fst (a : Fin 3) : (conditioningExerciseTable.map Prod.fst a).toReal =
    (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) a := by
  rw [conditioningExerciseTable, sparseCoinTable_fst]
  fin_cases a <;> norm_num [Fin.reduceEq]

private theorem conditioningExercise_snd (b : Bool) : (conditioningExerciseTable.map Prod.snd b).toReal =
    cond b (1 / 4 : ℝ) (3 / 4 : ℝ) := by
  rw [conditioningExerciseTable, sparseCoinTable_snd]
  cases b <;> norm_num

private theorem conditioningExercise_conditional :
    conditionalEntropy conditioningExerciseTable = 1 / 2 := by
  classical
  have m0 := conditioningExercise_fst 0
  have m1 := conditioningExercise_fst 1
  change (conditioningExerciseTable.map Prod.fst 0).toReal = (1 / 2 : ℝ) at m0
  change (conditioningExerciseTable.map Prod.fst 1).toReal = (1 / 2 : ℝ) at m1
  have h0 : conditioningExerciseTable.map Prod.fst 0 ≠ 0 := by intro h; norm_num [h] at m0
  have h1 : conditioningExerciseTable.map Prod.fst 1 ≠ 0 := by intro h; norm_num [h] at m1
  have h2 : conditioningExerciseTable.map Prod.fst 2 = 0 := by
    rw [conditioningExerciseTable, sparseCoinTable_fst]
    simp only [if_neg (show (2 : Fin 3) ≠ 0 by decide), if_neg (show (2 : Fin 3) ≠ 1 by decide)]
  have r0 : conditionalRow conditioningExerciseTable 0 h0 = fairCoin := by
    apply finitePMF_ext_real
    intro b
    rw [conditionalRow_mass, ENNReal.toReal_div, m0, fairCoin_mass]
    cases b <;> norm_num [conditioningExerciseTable, sparseCoinTable, PMF.ofFintype_apply]
  have r1 : conditionalRow conditioningExerciseTable 1 h1 = PMF.pure false := by
    apply finitePMF_ext_real
    intro b
    rw [conditionalRow_mass, ENNReal.toReal_div, m1]
    cases b <;> norm_num [conditioningExerciseTable, sparseCoinTable, PMF.ofFintype_apply, PMF.pure_apply,
      show (1 : Fin 3) ≠ 0 by decide]
  rw [conditionalEntropy_three_rows conditioningExerciseTable h0 h1 h2, r0, r1, m0, m1,
    fairCoin_entropy, entropy_pure]
  norm_num

private theorem conditioningExercise_conditional_swap :
    conditionalEntropy (conditioningExerciseTable.map Prod.swap) = (3 / 4) * Real.logb 2 3 - 1 / 2 := by
  classical
  let swapped := conditioningExerciseTable.map Prod.swap
  have hs : swapped.map Prod.fst = conditioningExerciseTable.map Prod.snd := PMF.map_comp _ _ _
  have mt : (swapped.map Prod.fst true).toReal = 1 / 4 := by
    rw [hs, conditioningExercise_snd]
    rfl
  have mf : (swapped.map Prod.fst false).toReal = 3 / 4 := by
    rw [hs, conditioningExercise_snd]
    rfl
  have ht : swapped.map Prod.fst true ≠ 0 := by intro h; norm_num [h] at mt
  have hf : swapped.map Prod.fst false ≠ 0 := by intro h; norm_num [h] at mf
  have rt : conditionalRow swapped true ht = PMF.pure 0 := by
    apply finitePMF_ext_real
    intro a
    rw [conditionalRow_mass, swap_table_mass, ENNReal.toReal_div, mt]
    fin_cases a <;> norm_num [conditioningExerciseTable, sparseCoinTable, PMF.ofFintype_apply, PMF.pure_apply,
      Fin.reduceEq]
  have rf (a : Fin 3) : (conditionalRow swapped false hf a).toReal =
      (![1 / 3, 2 / 3, 0] : Fin 3 → ℝ) a := by
    rw [conditionalRow_mass, swap_table_mass, ENNReal.toReal_div, mf]
    fin_cases a <;> norm_num [conditioningExerciseTable, sparseCoinTable, PMF.ofFintype_apply,
      Fin.reduceEq]
  have erf : entropy (conditionalRow swapped false hf) = Real.logb 2 3 - 2 / 3 := by
    have ll : Real.log (1 / 3 : ℝ) = -Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
    have lr : Real.log (2 / 3 : ℝ) = Real.log 2 - Real.log 3 :=
      Real.log_div (by norm_num) (by norm_num)
    rw [entropy, Fin.sum_univ_three]
    simp_rw [rf]
    change (Real.negMulLog (1 / 3) + Real.negMulLog (2 / 3) + Real.negMulLog 0) /
      Real.log 2 = _
    simp only [Real.negMulLog_def]
    rw [ll, lr, ← Real.log_div_log]
    field_simp [log_two_ne_zero]
    ring
  change conditionalEntropy swapped = _
  rw [conditionalEntropy, Fintype.sum_bool, dif_pos ht, dif_pos hf, rt, entropy_pure, erf, mt, mf]
  ring

/-- The marginal masses, conditional and joint entropy calculations, and the two chain-rule
checks for the table with a null row. -/
theorem conditioning_exercise_values :
    (∀ a : Fin 3, (conditioningExerciseTable.map Prod.fst a).toReal = (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) a) ∧
    (∀ b : Bool, (conditioningExerciseTable.map Prod.snd b).toReal = cond b (1 / 4 : ℝ) (3 / 4 : ℝ)) ∧
    entropy (conditioningExerciseTable.map Prod.fst) = 1 ∧
    entropy (conditioningExerciseTable.map Prod.snd) = 2 - (3 / 4) * Real.logb 2 3 ∧
    conditionalEntropy conditioningExerciseTable = 1 / 2 ∧
    conditionalEntropy (conditioningExerciseTable.map Prod.swap) = (3 / 4) * Real.logb 2 3 - 1 / 2 ∧
    entropy conditioningExerciseTable = 3 / 2 ∧
    entropy (conditioningExerciseTable.map Prod.fst) + conditionalEntropy conditioningExerciseTable = 3 / 2 ∧
    entropy (conditioningExerciseTable.map Prod.snd) + conditionalEntropy (conditioningExerciseTable.map Prod.swap) = 3 / 2 := by
  have hX : entropy (conditioningExerciseTable.map Prod.fst) = 1 := by
    rw [entropy, Fin.sum_univ_three]
    simp_rw [conditioningExercise_fst]
    change (Real.negMulLog (1 / 2) + Real.negMulLog (1 / 2) + Real.negMulLog 0) /
      Real.log 2 = _
    simp only [Real.negMulLog_def]
    apply (div_eq_iff log_two_ne_zero).mpr
    rw [log_half]
    ring
  have hY : entropy (conditioningExerciseTable.map Prod.snd) = 2 - (3 / 4) * Real.logb 2 3 := by
    rw [entropy, Fintype.sum_bool, conditioningExercise_snd, conditioningExercise_snd]
    simp only [Bool.cond_true, Bool.cond_false, Real.negMulLog_def, log_three_quarters,
      log_quarter, ← Real.log_div_log]
    field_simp [log_two_ne_zero]
    ring
  have hXY : entropy conditioningExerciseTable = 3 / 2 := by
    rw [entropy, Fintype.sum_prod_type, Fin.sum_univ_three]
    norm_num [Fintype.sum_bool, conditioningExerciseTable, sparseCoinTable, PMF.ofFintype_apply,
      Real.negMulLog_def, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide]
    apply (div_eq_iff log_two_ne_zero).mpr
    rw [log_half, log_quarter]
    ring
  exact ⟨conditioningExercise_fst, conditioningExercise_snd, hX, hY, conditioningExercise_conditional,
    conditioningExercise_conditional_swap, hXY,
    (entropy_pair_chain conditioningExerciseTable).symm.trans hXY,
    (entropy_pair_chain_swap conditioningExerciseTable).symm.trans hXY⟩

end

end MathLibrary.InformationTheory
