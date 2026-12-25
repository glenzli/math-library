import MathLibrary.Probability.JointDistributions.JointTables
import Mathlib.Probability.Distributions.Uniform

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace MathLibrary.Probability.JointDistributions

noncomputable section

/-- The first two points belong to group zero and the final two to group one. -/
def fourPointGroup (a : Fin 4) : Bool := decide (2 ≤ a.val)

def fourPointScore (a : Fin 4) : ℝ := ![-1, 1, -2, 2] a

/-- Each of the four points is picked with probability one quarter. -/
def fourPointLaw : PMF (Fin 4 × Bool) :=
  (PMF.uniformOfFintype (Fin 4)).map (fun a => (a, fourPointGroup a))

theorem fourPointLaw_cell (a : Fin 4) (b : Bool) :
    fourPointLaw (a,b) = if b = fourPointGroup a then 1 / 4 else 0 := by
  classical
  rw [fourPointLaw, PMF.map_apply]
  let f (j : Fin 4) : ℝ≥0∞ := if (a,b) = (j, fourPointGroup j) then (PMF.uniformOfFintype (Fin 4)) j else 0
  have hzero : ∀ j ≠ a, f j = 0 := by
    intro j hj
    exact if_neg (fun he => hj (congrArg Prod.fst he).symm)
  calc
    _ = ∑' j, f j := by
      refine tsum_congr fun j => ?_
      by_cases h : (a,b) = (j, fourPointGroup j)
      · simp only [f, if_pos h]
      · simp only [f, if_neg h]
    _ = _ := by
      rw [tsum_eq_single a hzero]
      simp only [f, Prod.mk.injEq, true_and, PMF.uniformOfFintype_apply]
      norm_num

theorem fourPointLaw_score_mass (a : Fin 4) : fourPointLaw.map Prod.fst a = 1 / 4 := by
  rw [joint_fst_mass, tsum_fintype, Fintype.sum_bool, fourPointLaw_cell, fourPointLaw_cell]
  cases fourPointGroup a <;> simp

theorem fourPointLaw_group_mass (b : Bool) : fourPointLaw.map Prod.snd b = 1 / 2 := by
  rw [joint_snd_mass, tsum_fintype, Fin.sum_univ_succ]
  simp only [fourPointLaw_cell]
  have hz : fourPointGroup 0 = false := rfl
  have ho : fourPointGroup 1 = false := rfl
  have ht : fourPointGroup 2 = true := rfl
  have hh : fourPointGroup 3 = true := rfl
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change (if b = fourPointGroup 0 then 1/4 else 0) + ((if b = fourPointGroup 1 then 1/4 else 0) +
    ((if b = fourPointGroup 2 then 1/4 else 0) + (if b = fourPointGroup 3 then 1/4 else 0))) = _
  rw [hz, ho, ht, hh]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  cases b <;> norm_num [ENNReal.toReal_div, ENNReal.toReal_add]

private theorem fourPointLaw_group_nonzero (b : Bool) : fourPointLaw.map Prod.snd b ≠ 0 := by
  rw [fourPointLaw_group_mass]
  norm_num

/-- Each group is uniform on its two supported scores. -/
theorem fourPointLaw_conditional_cell (a : Fin 4) (b : Bool) :
    (conditionalColumn fourPointLaw b (fourPointLaw_group_nonzero b) a).toReal =
      if b = fourPointGroup a then 1/2 else 0 := by
  rw [conditionalColumn_mass, fourPointLaw_cell, fourPointLaw_group_mass]
  split_ifs <;> norm_num [ENNReal.toReal_div]

theorem fourPointLaw_column_mean (b : Bool) : columnMean fourPointLaw fourPointScore b = 0 := by
  classical
  rw [columnMean, dif_pos (fourPointLaw_group_nonzero b), PMF.integral_eq_sum]
  simp only [smul_eq_mul, conditionalColumn_mass, fourPointLaw_cell, fourPointLaw_group_mass,
    ENNReal.toReal_div, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  cases b <;> norm_num [fourPointGroup, fourPointScore, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail, ENNReal.toReal_inv]

theorem fourPointLaw_mean : (∫ z, fourPointScore z.1 ∂fourPointLaw.toMeasure) = 0 := by
  rw [expectation_eq_sum_of_column_means fourPointLaw fourPointScore Integrable.of_finite]
  simp [fourPointLaw_column_mean]

theorem fourPointLaw_probability_at_one :
    (conditionalColumn fourPointLaw false (fourPointLaw_group_nonzero false) 1).toReal = 1/2 ∧
      (fourPointLaw.map Prod.fst 1).toReal = 1/4 := by
  rw [conditionalColumn_mass, fourPointLaw_cell, fourPointLaw_group_mass, fourPointLaw_score_mass,
    show fourPointGroup 1 = false from rfl, if_pos rfl]
  norm_num [ENNReal.toReal_div]

/-- The first score and the group are dependent even though the conditional means agree. -/
theorem fourPointLaw_score_not_independent :
    ¬IndepFun (fun z => fourPointScore z.1) Prod.snd fourPointLaw.toMeasure := by
  intro h
  have htest := h.measure_inter_preimage_eq_mul ({(1 : ℝ)} : Set ℝ) ({false} : Set Bool)
    (measurableSet_singleton _) (measurableSet_singleton _)
  have hs : (fun z : Fin 4 × Bool => fourPointScore z.1) ⁻¹' {(1 : ℝ)} =
      Prod.fst ⁻¹' ({1} : Set (Fin 4)) := by
    ext ⟨a,b⟩
    fin_cases a <;> norm_num [fourPointScore, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail]
  have ht : Prod.fst ⁻¹' ({1} : Set (Fin 4)) ∩ Prod.snd ⁻¹' ({false} : Set Bool) = {(1,false)} := by
    ext ⟨a,b⟩
    simp
  rw [hs, ht, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    ← PMF.toMeasure_map_apply _ _ _ measurable_fst (measurableSet_singleton _),
    ← PMF.toMeasure_map_apply _ _ _ measurable_snd (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    fourPointLaw_cell, fourPointLaw_score_mass, fourPointLaw_group_mass,
    show fourPointGroup 1 = false from rfl, if_pos rfl] at htest
  have hr := congrArg ENNReal.toReal htest
  norm_num [ENNReal.toReal_div, ENNReal.toReal_mul] at hr

end

end MathLibrary.Probability.JointDistributions
