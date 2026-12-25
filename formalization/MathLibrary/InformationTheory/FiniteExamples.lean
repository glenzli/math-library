import MathLibrary.InformationTheory.FiniteMutualInformation
import Mathlib.Data.Fin.VecNotation

/-! Finite probability tables with intersecting but non-nested supports. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal NNReal

noncomputable section

/-- Equal masses at the first two labels and zero at the third. -/
def halfFirstTwo : PMF (Fin 3) :=
  PMF.ofFintype (fun i => ((![1 / 2, 1 / 2, 0] : Fin 3 → ℝ≥0) i : ℝ≥0∞)) (by
    rw [← ENNReal.coe_finset_sum, ← ENNReal.coe_one]
    congr 1
    norm_num [Fin.sum_univ_succ])

/-- Equal masses at the outer labels and zero at the middle one. -/
def halfOuter : PMF (Fin 3) :=
  PMF.ofFintype (fun i => ((![1 / 2, 0, 1 / 2] : Fin 3 → ℝ≥0) i : ℝ≥0∞)) (by
    rw [← ENNReal.coe_finset_sum, ← ENNReal.coe_one]
    congr 1
    norm_num [Fin.sum_univ_succ])

/-- A law of full support, with half its mass at the last label. -/
def quarterQuarterHalf : PMF (Fin 3) :=
  PMF.ofFintype (fun i => ((![1 / 4, 1 / 4, 1 / 2] : Fin 3 → ℝ≥0) i : ℝ≥0∞)) (by
    rw [← ENNReal.coe_finset_sum, ← ENNReal.coe_one]
    congr 1
    norm_num [Fin.sum_univ_succ])

/-- The first two laws overlap at zero, but neither law supports all atoms of the other. -/
theorem three_law_supports : halfFirstTwo.support = ({0, 1} : Set (Fin 3)) ∧
    halfOuter.support = ({0, 2} : Set (Fin 3)) ∧ quarterQuarterHalf.support = Set.univ := by
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> norm_num [halfFirstTwo, PMF.ofFintype_apply, PMF.mem_support_iff]
  · ext i
    fin_cases i <;> norm_num [halfOuter, PMF.ofFintype_apply, PMF.mem_support_iff] <;> decide
  · ext i
    fin_cases i <;> norm_num [quarterQuarterHalf, PMF.ofFintype_apply, PMF.mem_support_iff]

/-- Support witnesses for the two infinite divergences, and the finite divergence of one bit. -/
theorem three_law_divergences :
    (0 : Fin 3) ∈ halfFirstTwo.support ∩ halfOuter.support ∧
      (1 : Fin 3) ∈ halfFirstTwo.support \ halfOuter.support ∧
      (2 : Fin 3) ∈ quarterQuarterHalf.support \ halfFirstTwo.support ∧
      klDivergence halfFirstTwo halfOuter = ∞ ∧
      klDivergence halfFirstTwo quarterQuarterHalf = 1 ∧
      klDivergence quarterQuarterHalf halfFirstTwo = ∞ := by
  obtain ⟨hp, hq, hr⟩ := three_law_supports
  have hzero : (0 : Fin 3) ∈ halfFirstTwo.support ∩ halfOuter.support := by simp [hp, hq]
  have hone : (1 : Fin 3) ∈ halfFirstTwo.support \ halfOuter.support := by
    rw [hp, hq]
    decide
  have htwo : (2 : Fin 3) ∈ quarterQuarterHalf.support \ halfFirstTwo.support := by
    rw [hp, hr]
    decide
  refine ⟨hzero, hone, htwo, ?_, ?_, ?_⟩
  · by_contra h
    exact hone.2 ((klDivergence_ne_top_iff _ _).mp h hone.1)
  · apply (ENNReal.toReal_eq_one_iff _).mp
    have hsub : halfFirstTwo.support ⊆ quarterQuarterHalf.support := by simp [hr]
    rw [klDivergence_toReal _ _ hsub]
    norm_num [halfFirstTwo, quarterQuarterHalf, PMF.ofFintype_apply, Fin.sum_univ_succ]
    field_simp [(Real.log_pos (by norm_num : 1 < (2 : ℝ))).ne']
    norm_num
  · by_contra h
    exact htwo.2 ((klDivergence_ne_top_iff _ _).mp h htwo.1)

end

end MathLibrary.InformationTheory
