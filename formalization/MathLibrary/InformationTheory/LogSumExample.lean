import MathLibrary.InformationTheory.FiniteLogSum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fin.VecNotation

/-! A zero numerator can still change the total reference mass in log-sum. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal NNReal Classical

noncomputable section

/-- The totals, exact two sides, equality, and negative range of the three-cell log-sum example. -/
theorem logSum_three_cell_example (t : ℝ≥0) :
    let a : Fin 3 → ℝ≥0 := ![0, 2, 4]
    let b : Fin 3 → ℝ≥0 := ![t, 1, 2]
    let L := ∑ i, relativeEntropyAtom (a i) (b i)
    let R := relativeEntropyAtom (∑ i, a i) (∑ i, b i)
    (∑ i, a i) = 6 ∧ (∑ i, b i) = t + 3 ∧ L = 6 ∧
      R = ((6 * Real.logb 2 (6 / ((t : ℝ) + 3)) : ℝ) : EReal) ∧
      (L = R ↔ t = 0) ∧ (R < 0 ↔ 3 < t) := by
  let a : Fin 3 → ℝ≥0 := ![0, 2, 4]
  let b : Fin 3 → ℝ≥0 := ![t, 1, 2]
  let L := ∑ i, relativeEntropyAtom (a i) (b i)
  let R := relativeEntropyAtom (∑ i, a i) (∑ i, b i)
  have hA : ∑ i, a i = 6 := by
    rw [Fin.sum_univ_three]
    change (0 : ℝ≥0) + 2 + 4 = 6
    norm_num
  have hB : ∑ i, b i = t + 3 := by
    rw [Fin.sum_univ_three]
    change t + (1 : ℝ≥0) + 2 = t + 3
    ring
  have hbase : 1 < (2 : ℝ) := by norm_num
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos hbase).ne'
  have hd₂ : relativeEntropyAtomReal 2 1 = 2 := by
    simp only [relativeEntropyAtomReal, NNReal.coe_ofNat, NNReal.coe_one, div_one]
    exact mul_div_cancel_right₀ _ hlog
  have hd₄ : relativeEntropyAtomReal 4 2 = 4 := by
    have ht := relativeEntropyAtomReal_scale 2 2 1
    norm_num at ht
    rw [ht, hd₂]
    norm_num
  have hL : L = 6 := by
    change (∑ i, relativeEntropyAtom (a i) (b i)) = _
    rw [Fin.sum_univ_three]
    change relativeEntropyAtom 0 t + relativeEntropyAtom 2 1 + relativeEntropyAtom 4 2 = 6
    have h₂ := relativeEntropyAtom_eq_coe 2 1 (by norm_num)
    have h₄ := relativeEntropyAtom_eq_coe 4 2 (by norm_num)
    rw [relativeEntropyAtom_zero, zero_add, h₂, h₄, hd₂, hd₄, ← EReal.coe_add]
    change ((2 + 4 : ℝ) : EReal) = ((6 : ℝ) : EReal)
    rw [EReal.coe_eq_coe_iff]
    norm_num
  have hp : 0 < (t : ℝ) + 3 := by positivity
  have hR : R = ((6 * Real.logb 2 (6 / ((t : ℝ) + 3)) : ℝ) : EReal) := by
    change relativeEntropyAtom (∑ i, a i) (∑ i, b i) = _
    rw [hA, hB]
    have ht : (t + 3 : ℝ≥0) ≠ 0 := by positivity
    rw [relativeEntropyAtom_eq_coe _ _ fun h => False.elim (ht h), EReal.coe_eq_coe_iff]
    simp only [relativeEntropyAtomReal, NNReal.coe_add, NNReal.coe_ofNat, Real.logb]
    ring
  have hratio : 0 < (6 : ℝ) / ((t : ℝ) + 3) := div_pos (by norm_num) hp
  refine ⟨hA, hB, hL, hR, ?_, ?_⟩
  · change L = R ↔ _
    rw [hL, hR]
    change ((6 : ℝ) : EReal) = ((6 * Real.logb 2 (6 / ((t : ℝ) + 3)) : ℝ) : EReal) ↔ t = 0
    rw [EReal.coe_eq_coe_iff]
    constructor
    · intro he
      have hl : Real.logb 2 (6 / ((t : ℝ) + 3)) = Real.logb 2 2 := by
        rw [Real.logb_self_eq_one hbase]
        linarith only [he]
      have hr := Real.logb_injOn_pos hbase (show (6 : ℝ) / ((t : ℝ) + 3) ∈ Set.Ioi 0 from hratio)
        (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num) hl
      have ht : (t : ℝ) = 0 := by linarith only [(div_eq_iff hp.ne').1 hr]
      exact_mod_cast ht
    · rintro rfl
      norm_num [Real.logb_self_eq_one hbase]
  · change R < 0 ↔ _
    rw [hR]
    change ((6 * Real.logb 2 (6 / ((t : ℝ) + 3)) : ℝ) : EReal) < ((0 : ℝ) : EReal) ↔ 3 < t
    have hm : (6 : ℝ) * Real.logb 2 (6 / ((t : ℝ) + 3)) < 0 ↔ Real.logb 2 (6 / ((t : ℝ) + 3)) < 0 := by
      conv_lhs => rw [← mul_zero (6 : ℝ)]
      exact mul_lt_mul_iff_of_pos_left (by norm_num)
    rw [EReal.coe_lt_coe_iff, hm, Real.logb_neg_iff hbase hratio,
      div_lt_one hp, ← NNReal.coe_lt_coe, NNReal.coe_ofNat]
    constructor <;> intro h <;> linarith

end

end MathLibrary.InformationTheory
