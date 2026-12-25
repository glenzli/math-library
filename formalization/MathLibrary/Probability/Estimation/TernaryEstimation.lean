import MathLibrary.Probability.Estimation.SampleMoments

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory

namespace MathLibrary.Probability.Estimation

noncomputable section

/-- The three possible numerical readings of exercise 5.1. -/
def ternaryReading (i : Fin 3) : ℝ := if i.val = 0 then 0 else if i.val = 1 then 1 else 3

def ternaryWeight (θ : ℝ) (i : Fin 3) : ℝ := if i.val = 0 then 1 - θ else θ / 2

private theorem ternaryWeight_nonnegative {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) (i : Fin 3) :
    0 ≤ ternaryWeight θ i := by
  unfold ternaryWeight
  split
  · exact sub_nonneg.mpr h₁
  · positivity

/-- The specified one-observation law, with real masses `(1-θ,θ/2,θ/2)`. -/
def ternaryPMF {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) : PMF (Fin 3) :=
  PMF.ofFintype (fun i => ENNReal.ofReal (ternaryWeight θ i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => ternaryWeight_nonnegative h₀ h₁ i), ← ENNReal.ofReal_one]
    congr 1
    rw [Fin.sum_univ_three]
    change (1 - θ) + θ / 2 + θ / 2 = 1
    ring)

/-- The two readings are sampled independently from this same law. -/
def ternaryPairLaw {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) : Measure (Fin 2 → Fin 3) :=
  Measure.pi (fun _ => (ternaryPMF h₀ h₁).toMeasure)

instance {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) : IsProbabilityMeasure (ternaryPairLaw h₀ h₁) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi _))

def ternaryAverage (x : Fin 2 → Fin 3) : ℝ := (∑ j, ternaryReading (x j)) / 2

private theorem ternaryPair_singleton {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) (x : Fin 2 → Fin 3) :
    (ternaryPairLaw h₀ h₁).real {x} = ternaryWeight θ (x 0) * ternaryWeight θ (x 1) := by
  rw [measureReal_def, ternaryPairLaw, Measure.pi_singleton, Fin.prod_univ_two,
    ENNReal.toReal_mul, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  change (ENNReal.ofReal (ternaryWeight θ (x 0))).toReal *
    (ENNReal.ofReal (ternaryWeight θ (x 1))).toReal = _
  rw [ENNReal.toReal_ofReal (ternaryWeight_nonnegative h₀ h₁ _),
    ENNReal.toReal_ofReal (ternaryWeight_nonnegative h₀ h₁ _)]

private theorem ternaryPair_average_three_halves_set :
    {x : Fin 2 → Fin 3 | ternaryAverage x = 3/2} =
      {(![0,2] : Fin 2 → Fin 3)} ∪ {(![2,0] : Fin 2 → Fin 3)} := by
  ext x
  have hpair (a b : Fin 3) : x = ![a,b] ↔ x 0 = a ∧ x 1 = b := by
    constructor
    · intro h
      cases h
      exact ⟨rfl,rfl⟩
    · rintro ⟨h₀,h₁⟩
      funext i
      fin_cases i
      · exact h₀
      · exact h₁
  simp only [mem_setOf_eq, mem_union, mem_singleton_iff, hpair, ternaryAverage, Fin.sum_univ_two]
  generalize x 0 = a
  generalize x 1 = b
  fin_cases a <;> fin_cases b <;> norm_num [ternaryReading, Fin.reduceEq]
  all_goals decide

/-- The sample average is three halves precisely on the two zero/three orderings. -/
theorem ternaryAverage_probability_three_halves {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) :
    (ternaryPairLaw h₀ h₁).real {x | ternaryAverage x = 3/2} = θ * (1 - θ) := by
  have hne : (![0,2] : Fin 2 → Fin 3) ≠ ![2,0] := by
    intro h
    have h₀' : (0 : Fin 3) = 2 := congrFun h 0
    exact (by decide : (0 : Fin 3) ≠ 2) h₀'
  rw [ternaryPair_average_three_halves_set,
    measureReal_union (disjoint_singleton.mpr hne) (measurableSet_singleton _),
    ternaryPair_singleton h₀ h₁, ternaryPair_singleton h₀ h₁]
  norm_num [ternaryWeight, Fin.reduceEq, Matrix.cons_val_one, Matrix.cons_val_zero, show (2 : Fin 3).val = 2 from rfl]
  ring

private theorem ternary_moments {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) :
    (∫ i, ternaryReading i ∂(ternaryPMF h₀ h₁).toMeasure) = 2 * θ ∧
      Var[ternaryReading; (ternaryPMF h₀ h₁).toMeasure] = 5 * θ - 4 * θ ^ 2 := by
  have hsum : ∀ i : Fin 3, ((ternaryPMF h₀ h₁) i).toReal = ternaryWeight θ i := by
    intro i
    rw [ternaryPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (ternaryWeight_nonnegative h₀ h₁ i)]
  have hm : (∫ i, ternaryReading i ∂(ternaryPMF h₀ h₁).toMeasure) = 2 * θ := by
    rw [PMF.integral_eq_sum]
    simp only [hsum, smul_eq_mul, Fin.sum_univ_three]
    norm_num [ternaryWeight, ternaryReading, Fin.reduceEq]
    ring
  refine ⟨hm,?_⟩
  rw [variance_eq_sub MemLp.of_discrete, hm, PMF.integral_eq_sum]
  simp only [hsum, smul_eq_mul, Fin.sum_univ_three, Pi.pow_apply]
  norm_num [ternaryWeight, ternaryReading, Fin.reduceEq]
  ring

private theorem ternaryAverage_moments {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) :
    (∫ x, ternaryAverage x ∂ternaryPairLaw h₀ h₁) = 2 * θ ∧
      Var[ternaryAverage; ternaryPairLaw h₀ h₁] = (5 * θ - 4 * θ ^ 2) / 2 := by
  have h := sample_mean_moments (ternaryPMF h₀ h₁) ternaryReading (n := 2) (by decide)
  rw [(ternary_moments h₀ h₁).1, (ternary_moments h₀ h₁).2] at h
  exact h

/-- The unscaled average has bias `θ`. For the target `θ`, exactly the scaling by one half is
unbiased simultaneously at the permitted parameters. -/
theorem ternaryAverage_bias_and_unbiased_scale (c : ℝ) :
    (∀ θ (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1),
      estimatorBias (ternaryPairLaw h₀ h₁) ternaryAverage θ = θ) ∧
      ((∀ θ (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1),
        estimatorBias (ternaryPairLaw h₀ h₁) (fun x => c * ternaryAverage x) θ = 0) ↔ c = 1/2) := by
  refine ⟨?_,?_⟩
  · intro θ h₀ h₁
    rw [estimatorBias, (ternaryAverage_moments h₀ h₁).1]
    ring
  · constructor
    · intro h
      have h' := h 1 (by norm_num) le_rfl
      rw [estimatorBias, integral_const_mul, (ternaryAverage_moments (by norm_num) (le_rfl : (1 : ℝ) ≤ 1)).1] at h'
      linarith
    · rintro rfl θ h₀ h₁
      rw [estimatorBias, integral_const_mul, (ternaryAverage_moments h₀ h₁).1]
      ring

/-- The scaled average has the stated risk, and reports three quarters for the observed pair `(0,3)`. -/
theorem ternaryScaledAverage_risk {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) :
    estimatorMSE (ternaryPairLaw h₀ h₁) (fun x => (1/2 : ℝ) * ternaryAverage x) θ =
      (5 * θ - 4 * θ ^ 2) / 8 ∧ (1/2 : ℝ) * ternaryAverage ![0,2] = 3/4 := by
  have hb := (ternaryAverage_bias_and_unbiased_scale (1/2)).2.mpr rfl θ h₀ h₁
  constructor
  · rw [estimatorMSE_eq_variance_add_bias_sq _ _ _ MemLp.of_discrete, hb,
      variance_const_mul, (ternaryAverage_moments h₀ h₁).2]
    ring
  · unfold ternaryAverage
    rw [Fin.sum_univ_two]
    change (1/2 : ℝ) * ((0 + 3) / 2) = 3/4
    norm_num

end

end MathLibrary.Probability.Estimation
