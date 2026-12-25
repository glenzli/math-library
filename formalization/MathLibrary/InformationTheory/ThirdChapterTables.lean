import MathLibrary.InformationTheory.ConditionalMutualInformation
import MathLibrary.InformationTheory.FiniteEntropyTables

/-! Direct finite table evaluations for the first two exercises in Chapter 3. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal NNReal Classical

noncomputable section

private theorem logarithm_two_ne_zero : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'

private theorem pmf_ext_real {α : Type*} {p q : PMF α}
    (h : ∀ a, (p a).toReal = (q a).toReal) : p = q :=
  PMF.ext fun a => (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top a) (q.apply_ne_top a)).mp (h a)

private theorem point_entropy {α : Type*} [Fintype α] (a : α) : entropy (PMF.pure a) = 0 :=
  (entropy_eq_zero_iff _).mpr ⟨a, by simp⟩

private def chainWeight (a : (Fin 3 × Bool) × Bool) : ℝ≥0 :=
  match a.1.1.val, a.1.2, a.2 with
  | 0, false, _ => 1 / 8
  | 0, true, true => 1 / 4
  | 1, false, true => 1 / 2
  | _, _, _ => 0

/-- The four specified positive cells of exercise 3.1, with all other cells zero. -/
def chainExerciseTriple : PMF ((Fin 3 × Bool) × Bool) :=
  PMF.ofFintype (fun a => ↑(chainWeight a)) (by
    rw [← ENNReal.coe_finset_sum, ← ENNReal.coe_one]
    apply ENNReal.coe_inj.mpr
    apply NNReal.coe_injective
    push_cast
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, chainWeight])

theorem chainExerciseTriple_mass_real (x : Fin 3) (y z : Bool) :
    (chainExerciseTriple ((x, y), z)).toReal =
      (match x.val, y, z with
      | 0, false, _ => (1 / 8 : ℝ)
      | 0, true, true => 1 / 4
      | 1, false, true => 1 / 2
      | _, _, _ => 0) := by
  fin_cases x <;> cases y <;> cases z <;> norm_num [chainExerciseTriple, PMF.ofFintype_apply, chainWeight]

private theorem chainExercise_pair_mass (x : Fin 3) (y : Bool) :
    ((chainExerciseTriple.map Prod.fst) (x, y)).toReal =
      if x = 0 then 1 / 4 else if x = 1 ∧ y = false then 1 / 2 else 0 := by
  rw [fst_mass, Fintype.sum_bool,
    ENNReal.toReal_add (chainExerciseTriple.apply_ne_top _) (chainExerciseTriple.apply_ne_top _),
    chainExerciseTriple_mass_real, chainExerciseTriple_mass_real]
  fin_cases x <;> cases y <;> norm_num [Fin.reduceEq]

private theorem chainExercise_pair : chainExerciseTriple.map Prod.fst = conditioningExerciseTable := by
  apply pmf_ext_real
  rintro ⟨x, y⟩
  rw [chainExercise_pair_mass]
  change _ = (↑(if x = 0 then cond y (1 / 4 : ℝ≥0) (1 / 4)
    else if x = 1 then cond y 0 (1 / 2) else 0) : ℝ≥0∞).toReal
  fin_cases x <;> cases y <;> norm_num [Fin.reduceEq]

private theorem chainExercise_last_row (x : Fin 3) (y : Bool)
    (h : chainExerciseTriple.map Prod.fst (x, y) ≠ 0) :
    conditionalRow chainExerciseTriple (x, y) h =
      if (x, y) = (0, false) then fairCoin else PMF.pure true := by
  have hpos := ENNReal.toReal_pos h ((chainExerciseTriple.map Prod.fst).apply_ne_top (x, y))
  rw [chainExercise_pair_mass] at hpos
  apply pmf_ext_real
  intro z
  rw [conditionalRow_mass, ENNReal.toReal_div, chainExerciseTriple_mass_real, chainExercise_pair_mass]
  fin_cases x <;> cases y <;> cases z
  all_goals norm_num [Fin.reduceEq] at hpos
  all_goals norm_num [Fin.reduceEq, fairCoin_mass, PMF.pure_apply]

private theorem chainExercise_last_entropy : conditionalEntropy chainExerciseTriple = 1 / 4 := by
  have hslot (x : Fin 3) (y : Bool) :
      (if h : chainExerciseTriple.map Prod.fst (x, y) ≠ 0 then
        (chainExerciseTriple.map Prod.fst (x, y)).toReal * entropy (conditionalRow chainExerciseTriple (x, y) h)
        else 0) = if (x, y) = (0, false) then 1 / 4 else 0 := by
    by_cases hxy : (x, y) = (0, false)
    · have hx : x = 0 := (Prod.mk.inj hxy).1
      have hy : y = false := (Prod.mk.inj hxy).2
      subst x
      subst y
      have h : chainExerciseTriple.map Prod.fst (0, false) ≠ 0 := by
        intro h0
        have hm := chainExercise_pair_mass 0 false
        rw [h0, ENNReal.toReal_zero] at hm
        norm_num at hm
      rw [dif_pos h, chainExercise_last_row, if_pos rfl, fairCoin_entropy, mul_one, chainExercise_pair_mass]
      simp
    · by_cases h : chainExerciseTriple.map Prod.fst (x, y) ≠ 0
      · rw [dif_pos h, chainExercise_last_row, if_neg hxy, point_entropy, mul_zero, if_neg hxy]
      · rw [dif_neg h, if_neg hxy]
  rw [conditionalEntropy, Fintype.sum_prod_type]
  simp only [hslot, Fin.sum_univ_three, Fintype.sum_bool]
  norm_num [Fin.reduceEq, show (2 : Fin 3) ≠ 0 by decide]

/-- The joint entropy computed directly from the four positive cell masses. -/
theorem chainExercise_direct_entropy : entropy chainExerciseTriple = 7 / 4 := by
  have log₈ : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have log₄ : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hl₁ : Real.log (1 / 2 : ℝ) = - Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
  have hl₂ : Real.log (1 / 4 : ℝ) = - (2 * Real.log 2) := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub, log₄]
  have hl₃ : Real.log (1 / 8 : ℝ) = - (3 * Real.log 2) := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub, log₈]
  rw [entropy, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, chainExerciseTriple_mass_real]
  apply (div_eq_iff logarithm_two_ne_zero).mpr
  norm_num [Real.negMulLog_def, hl₁, hl₂, hl₃]
  ring

/-- The three chain-rule terms are `1`, `1/2`, and `1/4`. The two stated null conditions have
zero marginal mass. -/
theorem chainExercise_chain_values :
    let xy := chainExerciseTriple.map Prod.fst
    entropy (xy.map Prod.fst) = 1 ∧ conditionalEntropy xy = 1 / 2 ∧
      conditionalEntropy chainExerciseTriple = 1 / 4 ∧
      entropy (xy.map Prod.fst) + conditionalEntropy xy + conditionalEntropy chainExerciseTriple = 7 / 4 ∧
      xy.map Prod.fst 2 = 0 ∧ xy (1, true) = 0 := by
  obtain ⟨hm, _, hx, _, hy, _⟩ := conditioning_exercise_values
  have h0 : (conditioningExerciseTable.map Prod.fst 2).toReal = 0 := hm 2
  have h1 : ((chainExerciseTriple.map Prod.fst) (1, true)).toReal = 0 := by
    rw [chainExercise_pair_mass]
    norm_num [Fin.reduceEq]
  have hz₀ : (conditioningExerciseTable.map Prod.fst) 2 = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right ((conditioningExerciseTable.map Prod.fst).apply_ne_top _)
  have hz₁ : (chainExerciseTriple.map Prod.fst) (1, true) = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp h1).resolve_right ((chainExerciseTriple.map Prod.fst).apply_ne_top _)
  refine ⟨chainExercise_pair.symm ▸ hx, chainExercise_pair.symm ▸ hy, chainExercise_last_entropy, ?_,
    chainExercise_pair.symm ▸ hz₀, hz₁⟩
  rw [chainExercise_pair, hx, hy, chainExercise_last_entropy]
  norm_num

private def unequalWeight (a : Bool × (Bool × Bool)) : ℝ≥0 :=
  if a.2.1 = a.2.2 ∧ (a.1 = true ∨ a.2.1 = false) then 1 / 3 else 0

/-- Observation zero forces `(X,Z)=(0,0)` and observation one splits equally between
the two diagonal pairs. All three listed cells have mass one third. -/
def unequalObservationTable : PMF (Bool × (Bool × Bool)) :=
  PMF.ofFintype (fun a => ↑(unequalWeight a)) (by
    rw [← ENNReal.coe_finset_sum, ← ENNReal.coe_one]
    apply ENNReal.coe_inj.mpr
    apply NNReal.coe_injective
    push_cast
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, unequalWeight])

theorem unequalObservation_mass_real (y x z : Bool) :
    (unequalObservationTable (y, (x, z))).toReal =
      if x = z ∧ (y = true ∨ x = false) then 1 / 3 else 0 := by
  cases y <;> cases x <;> cases z <;> simp [unequalObservationTable, unequalWeight, PMF.ofFintype_apply]

private theorem unequalObservation_first_mass (y : Bool) :
    (unequalObservationTable.map Prod.fst y).toReal = if y then 2 / 3 else 1 / 3 := by
  rw [fst_mass, ENNReal.toReal_sum (fun a _ => unequalObservationTable.apply_ne_top (y, a)),
    Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, unequalObservation_mass_real]
  cases y <;> norm_num

private theorem unequalObservation_positive (y : Bool) : unequalObservationTable.map Prod.fst y ≠ 0 := by
  intro h
  have hm := unequalObservation_first_mass y
  rw [h, ENNReal.toReal_zero] at hm
  cases y <;> norm_num at hm

private theorem unequalObservation_row (y : Bool) (hy : unequalObservationTable.map Prod.fst y ≠ 0) :
    conditionalRow unequalObservationTable y hy =
      if y then fairCoin.map (fun b => (b, b)) else PMF.pure (false, false) := by
  apply pmf_ext_real
  rintro ⟨x, z⟩
  rw [conditionalRow_mass, ENNReal.toReal_div, unequalObservation_first_mass, unequalObservation_mass_real]
  cases y
  · cases x <;> cases z <;> norm_num [PMF.pure_apply]
  · cases x <;> cases z <;> norm_num [copied_fair_coin_joint_masses, fairCoin_mass]

private theorem copiedCoin_kl_direct : mutualInformation (fairCoin.map fun b => (b, b)) = 1 := by
  unfold mutualInformation
  rw [klDivergence_toReal _ _ (support_joint_subset_product _)]
  simp only [copied_fair_coin_marginals.1, copied_fair_coin_marginals.2, Fintype.sum_prod_type,
    Fintype.sum_bool, copied_fair_coin_joint_masses, productLaw_mass, fairCoin_mass,
    ENNReal.toReal_mul, ENNReal.coe_toReal]
  apply (div_eq_iff logarithm_two_ne_zero).mpr
  norm_num
  ring

/-- The row KL against the product of its own marginals is zero in the point row and one bit
in the fair diagonal row. -/
theorem unequalObservation_row_kl (y : Bool) (hy : unequalObservationTable.map Prod.fst y ≠ 0) :
    mutualInformation (conditionalRow unequalObservationTable y hy) = if y then 1 else 0 := by
  rw [unequalObservation_row]
  cases y
  · apply (mutualInformation_eq_zero_iff _).mpr
    intro a b
    cases a <;> cases b <;> simp [PMF.pure_map, PMF.pure_apply]
  · exact copiedCoin_kl_direct

private theorem unequalObservation_conditional_information :
    conditionalMutualInformation unequalObservationTable = 2 / 3 := by
  rw [conditionalMutualInformation, Fintype.sum_bool, dif_pos (unequalObservation_positive true),
    dif_pos (unequalObservation_positive false), unequalObservation_row_kl, unequalObservation_row_kl,
    unequalObservation_first_mass, unequalObservation_first_mass]
  norm_num

private def unequalYX : PMF (Bool × Bool) := unequalObservationTable.map fun a => (a.1, a.2.1)

private theorem unequalYX_fst : unequalYX.map Prod.fst = unequalObservationTable.map Prod.fst :=
  PMF.map_comp _ _ _

private theorem unequalYX_conditional_entropy : conditionalEntropy unequalYX = 2 / 3 := by
  have hp (y : Bool) : unequalYX.map Prod.fst y ≠ 0 := unequalYX_fst.symm ▸ unequalObservation_positive y
  have hr (y : Bool) : conditionalRow unequalYX y (hp y) =
      if y then fairCoin else PMF.pure false := by
    have h := conditionalRow_map_second unequalObservationTable Prod.fst y (unequalObservation_positive y)
    change conditionalRow unequalYX y (hp y) = _ at h
    rw [unequalObservation_row] at h
    cases y
    · simpa only [Bool.false_eq_true, if_false, PMF.pure_map] using h
    · simpa only [if_true, copied_fair_coin_marginals.1] using h
  rw [conditionalEntropy, Fintype.sum_bool, dif_pos (hp true), dif_pos (hp false), hr, hr,
    unequalYX_fst, unequalObservation_first_mass, unequalObservation_first_mass]
  norm_num [fairCoin_entropy, point_entropy]

private theorem unequal_source_mass (x : Bool) :
    (unequalObservationTable.map (fun a => a.2.1) x).toReal = if x then 1 / 3 else 2 / 3 := by
  rw [PMF.map_apply, tsum_fintype]
  rw [ENNReal.toReal_sum, Fintype.sum_prod_type]
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    cases x <;> simp [unequalObservation_mass_real]
    all_goals norm_num
  · intro a _
    split
    · exact unequalObservationTable.apply_ne_top a
    · exact ENNReal.zero_ne_top

private theorem unequal_source_entropy :
    entropy (unequalObservationTable.map fun a => a.2.1) = Real.logb 2 3 - 2 / 3 := by
  have hl₁ : Real.log (1 / 3 : ℝ) = - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
  have hl₂ : Real.log (2 / 3 : ℝ) = Real.log 2 - Real.log 3 := Real.log_div (by norm_num) (by norm_num)
  rw [entropy, Fintype.sum_bool, unequal_source_mass, unequal_source_mass]
  simp only [Bool.false_eq_true, if_true, if_false, Real.negMulLog_def, hl₁, hl₂, ← Real.log_div_log]
  field_simp [logarithm_two_ne_zero]
  ring

private theorem unequal_xy_information :
    mutualInformation (unequalObservationTable.map fun a => (a.2.1, a.1)) =
      Real.logb 2 3 - 4 / 3 := by
  have hm : unequalYX.map Prod.swap = unequalObservationTable.map (fun a => (a.2.1, a.1)) :=
    PMF.map_comp _ _ _
  have hs : unequalYX.map Prod.snd = unequalObservationTable.map (fun a => a.2.1) := PMF.map_comp _ _ _
  rw [← hm, mutualInformation_swap, (mutualInformation_conditional_entropy unequalYX).2, hs,
    unequal_source_entropy, unequalYX_conditional_entropy]
  ring

/-- Compute the conditional mutual information by the KL average and the joint observation
information by the chain rule for this same three-cell law. -/
theorem unequalObservation_information_values :
    (unequalObservationTable.map (fun a => a.2.1) true).toReal = 1 / 3 ∧
      entropy (unequalObservationTable.map fun a => a.2.1) = Real.logb 2 3 - 2 / 3 ∧
      conditionalEntropy (unequalObservationTable.map fun a => (a.1, a.2.1)) = 2 / 3 ∧
      conditionalMutualInformation unequalObservationTable = 2 / 3 ∧
      mutualInformation (unequalObservationTable.map fun a => (a.2.1, a.1)) = Real.logb 2 3 - 4 / 3 ∧
      mutualInformation (unequalObservationTable.map fun a => (a.2.1, (a.1, a.2.2))) =
        Real.logb 2 3 - 2 / 3 := by
  refine ⟨unequal_source_mass true, unequal_source_entropy, unequalYX_conditional_entropy,
    unequalObservation_conditional_information, unequal_xy_information, ?_⟩
  rw [mutualInformation_chain_conditional, unequal_xy_information, unequalObservation_conditional_information]
  ring

/-- The second recorded bit is always the source bit on the support of this law. -/
theorem unequalObservation_joint_condition_entropy :
    conditionalEntropy (unequalObservationTable.map (fun a => ((a.1, a.2.2), a.2.1))) = 0 := by
  refine (conditionalEntropy_eq_zero_iff_function _).2 ⟨Prod.snd,
    (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr ?_⟩
  rw [PMF.support_map]
  rintro _ ⟨⟨y, x, z⟩, hsupport, rfl⟩
  change x = z
  by_contra hne
  have hmass := unequalObservation_mass_real y x z
  rw [if_neg (fun h => hne h.1)] at hmass
  have hz := ((ENNReal.toReal_eq_zero_iff _).mp hmass).resolve_right
    (unequalObservationTable.apply_ne_top (y, (x, z)))
  exact ((unequalObservationTable.mem_support_iff _).mp hsupport) hz

end

end MathLibrary.InformationTheory
