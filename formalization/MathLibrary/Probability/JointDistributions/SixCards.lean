import MathLibrary.Probability.JointDistributions.JointTables
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Distributions.Uniform

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace MathLibrary.Probability.JointDistributions

noncomputable section

/-- Scores are labeled `0,1,2` and scaled by two. `true` denotes an orange card. -/
def sixCardFace : Fin 6 → Fin 3 × Bool :=
  ![(0, false), (0, false), (1, false), (1, false), (0, true), (2, true)]

/-- The joint table is the label law of one uniformly sampled card. -/
def sixCards : PMF (Fin 3 × Bool) := (PMF.uniformOfFintype (Fin 6)).map sixCardFace

def sixCardScore (i : Fin 3) : ℝ := 2 * (i : ℕ)

theorem sixCards_cell (a : Fin 3) (b : Bool) :
    (sixCards (a,b)).toReal =
      if b then (![1/6, 0, 1/6] : Fin 3 → ℝ) a else (![2/6, 2/6, 0] : Fin 3 → ℝ) a := by
  classical
  have hsum : (sixCards (a,b)).toReal =
      ∑ k : Fin 6, if (a,b) = sixCardFace k then (1/6 : ℝ) else 0 := by
    rw [sixCards, PMF.map_apply, tsum_fintype]
    rw [ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : (a,b) = sixCardFace k
      · rw [if_pos h, if_pos h, PMF.uniformOfFintype_apply]
        norm_num [ENNReal.toReal_inv]
      · simp [h]
    · intro k _
      by_cases h : (a,b) = sixCardFace k <;> simp [h]
  rw [hsum]
  fin_cases a <;> cases b <;> norm_num [sixCardFace, Fin.sum_univ_succ,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Fin.reduceEq]
  all_goals decide

theorem sixCards_marginals :
    (∀ a : Fin 3, (sixCards.map Prod.fst a).toReal = (![1/2, 1/3, 1/6] : Fin 3 → ℝ) a) ∧
      ∀ b : Bool, (sixCards.map Prod.snd b).toReal = if b then 1/3 else 2/3 := by
  constructor
  · intro a
    rw [joint_fst_mass, tsum_fintype, ENNReal.toReal_sum (fun b _ => sixCards.apply_ne_top (a,b)),
      Fintype.sum_bool, sixCards_cell, sixCards_cell]
    fin_cases a <;> norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · intro b
    rw [joint_snd_mass, tsum_fintype, ENNReal.toReal_sum (fun a _ => sixCards.apply_ne_top (a,b)),
      Fin.sum_univ_three]
    simp_rw [sixCards_cell]
    cases b <;> norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

private theorem sixCards_color_mass_ne_zero (b : Bool) : sixCards.map Prod.snd b ≠ 0 := by
  intro h
  have he := sixCards_marginals.2 b
  cases b <;> norm_num [h] at he

theorem sixCards_conditional_scores (b : Bool) (a : Fin 3) :
    (conditionalColumn sixCards b (sixCards_color_mass_ne_zero b) a).toReal =
      if b then (![1/2, 0, 1/2] : Fin 3 → ℝ) a else (![1/2, 1/2, 0] : Fin 3 → ℝ) a := by
  rw [conditionalColumn_mass, ENNReal.toReal_div, sixCards_cell, sixCards_marginals.2]
  fin_cases a <;> cases b <;> norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

/-- Conditioning on a zero score uses its row mass, giving one third for orange. -/
theorem sixCards_orange_of_zero :
    (sixCards.toMeasure[|Prod.fst ⁻¹' {(0 : Fin 3)}]).real (Prod.snd ⁻¹' {true}) = 1/3 := by
  have hInt : Prod.fst ⁻¹' ({0} : Set (Fin 3)) ∩ Prod.snd ⁻¹' ({true} : Set Bool) = {(0,true)} := by
    ext ⟨a,b⟩
    simp
  rw [measureReal_def, cond_apply (measurable_fst (measurableSet_singleton _)), hInt,
    ← PMF.toMeasure_map_apply _ _ _ measurable_fst (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    ENNReal.toReal_mul, ENNReal.toReal_inv, sixCards_marginals.1, sixCards_cell]
  norm_num

/-- A third, unused color has zero marginal mass. -/
theorem sixCards_green_mass_zero :
    ((sixCards.map Prod.snd).map (fun b : Bool => (if b then 1 else 0 : Fin 3))) 2 = 0 := by
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp [show (2 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 0 by decide]

/-- Revealing orange preserves the zero-score probability and changes the two-point probability. -/
theorem sixCards_orange_comparison :
    (conditionalColumn sixCards true (sixCards_color_mass_ne_zero true) 0).toReal =
        (sixCards.map Prod.fst 0).toReal ∧
      (conditionalColumn sixCards true (sixCards_color_mass_ne_zero true) 1).toReal ≠
        (sixCards.map Prod.fst 1).toReal := by
  rw [sixCards_conditional_scores, sixCards_conditional_scores, sixCards_marginals.1,
    sixCards_marginals.1]
  norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

/-- The blue cards have mean one and variance one, the orange cards mean two and variance four. -/
theorem sixCards_column_moments (b : Bool) :
    columnMean sixCards sixCardScore b = (if b then 2 else 1) ∧
      columnVariance sixCards sixCardScore b = (if b then 4 else 1) := by
  classical
  let q := conditionalColumn sixCards b (sixCards_color_mass_ne_zero b)
  have hm : (∫ a, sixCardScore a ∂q.toMeasure) = (if b then 2 else 1) := by
    rw [PMF.integral_eq_sum, Fin.sum_univ_three]
    simp only [smul_eq_mul]
    cases b <;> norm_num [q, sixCards_conditional_scores, sixCardScore,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  refine ⟨?_, ?_⟩
  · rw [columnMean, dif_pos (sixCards_color_mass_ne_zero b)]
    exact hm
  · rw [columnVariance, dif_pos (sixCards_color_mass_ne_zero b)]
    change Var[sixCardScore; q.toMeasure] = _
    rw [variance_eq_integral Measurable.of_discrete.aemeasurable, hm, PMF.integral_eq_sum,
      Fin.sum_univ_three]
    cases b <;> norm_num [q, sixCards_conditional_scores, sixCardScore,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, smul_eq_mul]

/-- The weighted mean and the two variance terms on the original deck. -/
theorem sixCards_total_moments :
    (∫ z, sixCardScore z.1 ∂sixCards.toMeasure) = 4 / 3 ∧
      (∫ b, columnVariance sixCards sixCardScore b ∂(sixCards.map Prod.snd).toMeasure) = 2 ∧
      Var[columnMean sixCards sixCardScore; (sixCards.map Prod.snd).toMeasure] = 2 / 9 ∧
      Var[sixCardScore ∘ Prod.fst; sixCards.toMeasure] = 20 / 9 := by
  have hm : (∫ b, columnMean sixCards sixCardScore b ∂(sixCards.map Prod.snd).toMeasure) = 4 / 3 := by
    rw [PMF.integral_eq_sum, Fintype.sum_bool, sixCards_marginals.2, sixCards_marginals.2,
      (sixCards_column_moments true).1, (sixCards_column_moments false).1]
    norm_num [smul_eq_mul]
  have hWithin : (∫ b, columnVariance sixCards sixCardScore b ∂(sixCards.map Prod.snd).toMeasure) = 2 := by
    rw [PMF.integral_eq_sum, Fintype.sum_bool, sixCards_marginals.2, sixCards_marginals.2,
      (sixCards_column_moments true).2, (sixCards_column_moments false).2]
    norm_num [smul_eq_mul]
  have hBetween : Var[columnMean sixCards sixCardScore; (sixCards.map Prod.snd).toMeasure] = 2 / 9 := by
    rw [variance_eq_integral Measurable.of_discrete.aemeasurable, hm, PMF.integral_eq_sum,
      Fintype.sum_bool, sixCards_marginals.2, sixCards_marginals.2, (sixCards_column_moments true).1,
      (sixCards_column_moments false).1]
    norm_num [smul_eq_mul]
  refine ⟨?_, hWithin, hBetween, ?_⟩
  · rw [expectation_eq_sum_of_column_means sixCards sixCardScore Integrable.of_finite,
      ← hm, PMF.integral_eq_sum]
    simp only [smul_eq_mul]
  · rw [variance_eq_column_decomposition, hWithin, hBetween]
    norm_num

end

end MathLibrary.Probability.JointDistributions
