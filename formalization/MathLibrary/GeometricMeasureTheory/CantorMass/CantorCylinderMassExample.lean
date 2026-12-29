import MathLibrary.GeometricMeasureTheory.CantorMass.DyadicCantorProbability

namespace MathLibrary.GeometricMeasureTheory

open MathLibrary.Analysis.Whitney MeasureTheory Set
open scoped ENNReal

private theorem cantorSet_inter_exampleInterval_subset :
    cantorSet ∩ Icc (1 / 9 : ℝ) (2 / 3) ⊆
      (Icc (2 / 9 : ℝ) (1 / 3) ∪ {1 / 9}) ∪ {2 / 3} := by
  intro x hx
  have hLevel : x ∈ preCantorSet 2 := mem_iInter.1 hx.1 2
  rw [preCantorSet_eq_word_intervals] at hLevel
  obtain ⟨w, hLength, hxw⟩ := hLevel
  have hTarget : (1 / 9 : ℝ) ≤ x ∧ x ≤ 2 / 3 := hx.2
  rcases w with _ | ⟨d, w⟩
  · simp at hLength
  rcases w with _ | ⟨e, w⟩
  · simp at hLength
  have hEmpty : w = [] := List.length_eq_zero_iff.1 (by
    simp only [List.length_cons] at hLength
    omega)
  subst w
  simp only [mem_union, mem_singleton_iff, mem_Icc]
  cases d <;> cases e
  · norm_num [cantorRetainedInterval, cantorPrefixValue, mem_Icc] at hxw
    exact Or.inl (Or.inr (le_antisymm hxw.2 hTarget.1))
  · norm_num [cantorRetainedInterval, cantorPrefixValue, mem_Icc] at hxw
    exact Or.inl (Or.inl hxw)
  · norm_num [cantorRetainedInterval, cantorPrefixValue, mem_Icc] at hxw
    exact Or.inr (by linarith only [hxw.1, hTarget.2])
  · norm_num [cantorRetainedInterval, cantorPrefixValue, mem_Icc] at hxw
    linarith only [hxw.1, hTarget.2]

/-- The original Cantor probability gives mass one fourth to the closed interval
from one ninth to two thirds, and the mass is unchanged when the endpoints are removed.

Math Workspace anchor: h-5a2f847553506762
-/
theorem dyadicCantorProbability_example_interval :
    dyadicCantorProbability (Icc (1 / 9 : ℝ) (2 / 3)) = 1 / 4 ∧
      dyadicCantorProbability (Ioo (1 / 9 : ℝ) (2 / 3)) = 1 / 4 := by
  let target := Icc (1 / 9 : ℝ) (2 / 3)
  let included := Icc (2 / 9 : ℝ) (1 / 3)
  have hWord : cantorRetainedInterval [false, true] = included := by
    norm_num [included, cantorRetainedInterval, cantorPrefixValue]
  have hMass : dyadicCantorProbability included = 1 / 4 := by
    rw [← hWord, dyadicCantorProbability_retainedInterval]
    norm_num [List.length, one_div, ← ENNReal.inv_pow]
  have hUpper : dyadicCantorProbability target ≤ dyadicCantorProbability included := calc
    dyadicCantorProbability target = dyadicCantorProbability (cantorSet ∩ target) := by
      rw [inter_comm, measure_inter_conull dyadicCantorProbability_cantorSet_compl]
    _ ≤ dyadicCantorProbability ((included ∪ {1 / 9}) ∪ {2 / 3}) :=
      measure_mono cantorSet_inter_exampleInterval_subset
    _ ≤ dyadicCantorProbability (included ∪ {1 / 9}) + dyadicCantorProbability {2 / 3} :=
      measure_union_le _ _
    _ = dyadicCantorProbability (included ∪ {1 / 9}) := by simp
    _ ≤ dyadicCantorProbability included + dyadicCantorProbability {1 / 9} :=
      measure_union_le _ _
    _ = dyadicCantorProbability included := by simp
  have hSub : included ⊆ target := Icc_subset_Icc (by norm_num) (by norm_num)
  have hClosed : dyadicCantorProbability target = 1 / 4 :=
    (le_antisymm hUpper (measure_mono hSub)).trans hMass
  exact ⟨hClosed, (measure_congr Ioo_ae_eq_Icc).trans hClosed⟩

end MathLibrary.GeometricMeasureTheory
