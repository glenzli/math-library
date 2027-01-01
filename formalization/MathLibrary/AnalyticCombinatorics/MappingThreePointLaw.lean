import MathLibrary.AnalyticCombinatorics.MappingTwoPointLaw

namespace MathLibrary.AnalyticCombinatorics
open Finset

/-- Pointwise mass of the actual uniform finite-function PMF. Math Workspace anchor: h-6be45b9f8fe60515 -/
theorem mappingUniformPMF_real (n : ℕ) (f : Fin n → Fin n) :
    (mappingUniformPMF n f).toReal = ((n:ℝ)^n)⁻¹ := by
  letI : Nonempty (Fin n → Fin n) := ⟨id⟩
  rw [mappingUniformPMF,PMF.uniformOfFintype_apply,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,mappingSampleSpace_card,Nat.cast_pow]

/-- Ordinary finite-sample expectation of the actual cyclic-point random variable. Math Workspace anchor: h-6be45b9f8fe60515 -/
noncomputable def mappingCyclicExpectation (n : ℕ) : ℝ :=
  ∑ f : Fin n → Fin n, (mappingCyclicCount n f:ℝ) * (mappingUniformPMF n f).toReal

/-- Math Workspace anchor: h-6be45b9f8fe60515 -/
theorem mappingCyclicExpectation_actualSum (n : ℕ) :
    mappingCyclicExpectation n=
      (((∑ f : Fin n → Fin n, mappingCyclicCount n f):ℕ):ℝ) * ((n:ℝ)^n)⁻¹ := by
  unfold mappingCyclicExpectation
  simp_rw [mappingUniformPMF_real]
  rw [←Finset.sum_mul, Nat.cast_sum]

/-- Kernel enumeration of the actual finite sample space of 27 functions,
computing their actual periods rather than using the general closed formula. Math Workspace anchor: h-6be45b9f8fe60515 -/
theorem mappingThree_event_counts :
    mappingCyclicEventCount 3 1=9 ∧ mappingCyclicEventCount 3 2=12 ∧
      mappingCyclicEventCount 3 3=6 := by decide

/-- Math Workspace anchor: h-6be45b9f8fe60515 -/
theorem mappingThree_total : Fintype.card (Fin 3 → Fin 3)=27 := by
  rw [mappingSampleSpace_card]
  norm_num

/-- Math Workspace anchor: h-6be45b9f8fe60515 -/
theorem mappingThree_count_exhaustive (f : Fin 3 → Fin 3) :
    mappingCyclicCount 3 f=1 ∨ mappingCyclicCount 3 f=2 ∨ mappingCyclicCount 3 f=3 := by
  have hp:=mappingCyclicCount_pos 3 (by decide) f
  have hl:=mappingCyclicCount_le 3 f
  omega

/-- Math Workspace anchor: h-6be45b9f8fe60515 -/
theorem mappingThree_counts_sum :
    mappingCyclicEventCount 3 1 + mappingCyclicEventCount 3 2 + mappingCyclicEventCount 3 3 =
      Fintype.card (Fin 3 → Fin 3) := by
  rw [mappingThree_event_counts.1,mappingThree_event_counts.2.1,mappingThree_event_counts.2.2,
    mappingThree_total]

/-- Math Workspace anchor: h-6be45b9f8fe60515 -/
theorem mappingThree_probability :
    mappingCyclicProbability 3 1=1/3 ∧ mappingCyclicProbability 3 2=4/9 ∧
      mappingCyclicProbability 3 3=2/9 := by
  rw [mappingCyclicProbability_card,mappingCyclicProbability_card,mappingCyclicProbability_card,
    mappingThree_event_counts.1,mappingThree_event_counts.2.1,mappingThree_event_counts.2.2]
  norm_num

/-- The random-variable total is evaluated directly over the genuine functions,
independently of the general counting formula. Math Workspace anchor: h-6be45b9f8fe60515 -/
theorem mappingThree_statistic_sum :
    (∑ f : Fin 3 → Fin 3, mappingCyclicCount 3 f)=51 := by decide

/-- Math Workspace anchor: h-6be45b9f8fe60515 -/
theorem mappingThree_expectation : mappingCyclicExpectation 3=17/9 := by
  rw [mappingCyclicExpectation_actualSum,mappingThree_statistic_sum]
  norm_num

/-- Math Workspace anchor: h-6be45b9f8fe60515 -/
theorem mappingThree_expectation_from_probabilities :
    mappingCyclicExpectation 3 = mappingCyclicProbability 3 1 +
      2*mappingCyclicProbability 3 2 + 3*mappingCyclicProbability 3 3 := by
  rw [mappingThree_expectation,mappingThree_probability.1,mappingThree_probability.2.1,
    mappingThree_probability.2.2]
  norm_num

/-- All three masses agree with the displayed general expression, at n=3,
without presupposing the general theorem. Math Workspace anchor: h-6be45b9f8fe60515 -/
theorem mappingThree_formula_comparison :
    mappingCyclicProbability 3 1 = ((1:ℝ)/3)*((Nat.descFactorial 3 1:ℝ)/3^1) ∧
    mappingCyclicProbability 3 2 = ((2:ℝ)/3)*((Nat.descFactorial 3 2:ℝ)/3^2) ∧
    mappingCyclicProbability 3 3 = ((3:ℝ)/3)*((Nat.descFactorial 3 3:ℝ)/3^3) := by
  rw [mappingThree_probability.1,mappingThree_probability.2.1,mappingThree_probability.2.2]
  norm_num [Nat.descFactorial]

end MathLibrary.AnalyticCombinatorics
