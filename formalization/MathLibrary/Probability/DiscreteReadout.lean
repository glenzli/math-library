import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory

namespace MathLibrary.Probability

noncomputable section

/-- The five recorded values, before merging equal readings. -/
def mergedReading (i : Fin 5) : ℝ := ![-1,0,0,2,5] i

/-- The probabilities belong to the five distinguishable outcomes. -/
def mergedReadingWeight (i : Fin 5) : ℝ := ![1/8,3/8,1/4,1/4,0] i

private theorem mergedReadingWeight_nonneg (i : Fin 5) : 0 ≤ mergedReadingWeight i := by
  fin_cases i <;> norm_num [mergedReadingWeight, Matrix.vecHead, Matrix.vecTail]

/-- The law on the original five outcomes, including the fifth point of zero probability. -/
def mergedReadingPMF : PMF (Fin 5) :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (mergedReadingWeight i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mergedReadingWeight_nonneg i), ← ENNReal.ofReal_one]
    congr 1
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_two]
    change (1/8 : ℝ) + (3/8 + (1/4 + (1/4 + 0))) = 1
    norm_num)

private theorem mergedReading_pmf_real (i : Fin 5) :
    (mergedReadingPMF i).toReal = mergedReadingWeight i := by
  rw [mergedReadingPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (mergedReadingWeight_nonneg i)]

theorem mergedReading_atom (i : Fin 5) :
    mergedReadingPMF.toMeasure.real {i} = mergedReadingWeight i := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    mergedReading_pmf_real]

/-- The set of possible function values includes five even though its probability is zero. -/
theorem mergedReading_range : Set.range mergedReading = ({-1,0,2,5} : Set ℝ) := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> norm_num [mergedReading, Matrix.vecHead, Matrix.vecTail]
  · intro hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩

/-- Equal readouts contribute their summed mass; every other real value has mass zero. -/
theorem mergedReading_distribution (x : ℝ) :
    (mergedReadingPMF.toMeasure.map mergedReading).real {x} =
      if x = -1 then 1/8 else if x = 0 then 5/8 else if x = 2 then 1/4 else 0 := by
  have hEvent : mergedReading ⁻¹' {x} =
      (Finset.univ.filter (fun i : Fin 5 ↦ mergedReading i = x) : Set (Fin 5)) := by
    ext i
    simp
  rw [measureReal_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
    hEvent, PMF.toMeasure_apply_finset, ENNReal.toReal_sum (fun i _ ↦ mergedReadingPMF.apply_ne_top i),
    Finset.sum_filter]
  simp only [mergedReading_pmf_real, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change (if (-1 : ℝ) = x then 1/8 else 0) + ((if (0 : ℝ) = x then 3/8 else 0) +
    ((if (0 : ℝ) = x then 1/4 else 0) + ((if (2 : ℝ) = x then 1/4 else 0) +
      (if (5 : ℝ) = x then 0 else 0)))) = _
  by_cases h₁ : x = -1 <;> by_cases h₀ : x = 0 <;> by_cases h₂ : x = 2 <;>
    norm_num [h₁,h₀,h₂, eq_comm]

/-- The mean and second moment give variance sixty-three sixty-fourths. -/
theorem mergedReading_moments :
    (∫ i, mergedReading i ∂mergedReadingPMF.toMeasure) = 3/8 ∧
    (∫ i, mergedReading i ^ 2 ∂mergedReadingPMF.toMeasure) = 9/8 ∧
    Var[mergedReading; mergedReadingPMF.toMeasure] = 63/64 := by
  have hMean : (∫ i, mergedReading i ∂mergedReadingPMF.toMeasure) = 3/8 := by
    rw [PMF.integral_eq_sum]
    simp only [mergedReading_pmf_real, smul_eq_mul, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change (1/8 : ℝ)*(-1) + ((3/8)*0 + ((1/4)*0 + ((1/4)*2 + 0*5))) = _
    norm_num
  have hSq : (∫ i, mergedReading i ^ 2 ∂mergedReadingPMF.toMeasure) = 9/8 := by
    rw [PMF.integral_eq_sum]
    simp only [mergedReading_pmf_real, smul_eq_mul, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change (1/8 : ℝ)*(-1)^2 + ((3/8)*0^2 + ((1/4)*0^2 + ((1/4)*2^2 + 0*5^2))) = _
    norm_num
  exact ⟨hMean,hSq,by rw [variance_eq_sub MemLp.of_discrete,hMean]; simp only [Pi.pow_apply,hSq]; norm_num⟩

/-- The extra indicator reads one exactly when the original readout displays five. -/
def zeroMassReadoutIndicator (i : Fin 5) : ℝ := if mergedReading i = 5 then 1 else 0

/-- The indicator takes two values on the full sample space but is zero almost surely. -/
theorem zeroMassReadoutIndicator_properties :
    zeroMassReadoutIndicator 4 = 1 ∧ zeroMassReadoutIndicator 0 = 0 ∧
    ¬ (∃ c : ℝ, ∀ i, zeroMassReadoutIndicator i = c) ∧
    mergedReadingPMF.toMeasure.real {i | zeroMassReadoutIndicator i = 0} = 1 ∧
    (∫ i, zeroMassReadoutIndicator i ∂mergedReadingPMF.toMeasure) = 0 ∧
    Var[zeroMassReadoutIndicator; mergedReadingPMF.toMeasure] = 0 := by
  have hFour : zeroMassReadoutIndicator 4 = 1 := by
    change (if (5 : ℝ) = 5 then 1 else 0) = _
    norm_num
  have hZero : zeroMassReadoutIndicator 0 = 0 := by
    change (if (-1 : ℝ) = 5 then 1 else 0) = _
    norm_num
  have hOff : {i : Fin 5 | ¬zeroMassReadoutIndicator i = 0} = {4} := by
    ext i
    fin_cases i <;> norm_num [zeroMassReadoutIndicator, mergedReading, Matrix.vecHead, Matrix.vecTail]
    all_goals decide
  have hMass_zero : mergedReadingPMF.toMeasure ({4} : Set (Fin 5)) = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    rw [mergedReading_atom]
    rfl
  have hAlmost : zeroMassReadoutIndicator =ᵐ[mergedReadingPMF.toMeasure] (fun _ ↦ (0 : ℝ)) := by
    change ∀ᵐ i ∂mergedReadingPMF.toMeasure, zeroMassReadoutIndicator i = 0
    rw [ae_iff,hOff,hMass_zero]
  refine ⟨hFour,hZero,?_,?_,?_,?_⟩
  · rintro ⟨c,h⟩
    have h0 := h 0
    have h4 := h 4
    rw [hZero] at h0
    rw [hFour] at h4
    linarith
  · have hCompl : {i : Fin 5 | zeroMassReadoutIndicator i = 0}ᶜ = {4} := hOff
    have h : mergedReadingPMF.toMeasure.real {i : Fin 5 | zeroMassReadoutIndicator i = 0}ᶜ = 0 := by
      rw [hCompl, measureReal_def, hMass_zero, ENNReal.toReal_zero]
    rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ, sub_eq_zero] at h
    exact h.symm
  · rw [integral_congr_ae hAlmost, integral_zero]
  · rw [variance_congr hAlmost, variance_eq_integral aemeasurable_const]
    simp

end

end MathLibrary.Probability
