import MathLibrary.Probability.EventConditioning
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory

namespace MathLibrary.Probability

noncomputable section

/-- The twenty possible ordered pairs of different ball labels. -/
abbrev DistinctFiveBallPair := {w : Fin 5 × Fin 5 // w.1 ≠ w.2}

instance : Nonempty DistinctFiveBallPair := ⟨⟨(0,1),by decide⟩⟩

/-- The labels zero and one are red; the remaining three are blue. -/
def fiveBallRed (a : Fin 5) : Bool := decide (a.val < 2)

def fiveBallIndicator (a : Fin 5) : ℝ := cond (fiveBallRed a) 1 0

def fiveBallRedCount (w : Fin 5 × Fin 5) : ℕ :=
  (fiveBallRed w.1).toNat + (fiveBallRed w.2).toNat

def fiveBallWithoutReplacement : Measure DistinctFiveBallPair :=
  (PMF.uniformOfFintype DistinctFiveBallPair).toMeasure

private def fiveBallSingleLaw : Measure (Fin 5) := (PMF.uniformOfFintype (Fin 5)).toMeasure

private instance : IsProbabilityMeasure fiveBallSingleLaw :=
  inferInstanceAs (IsProbabilityMeasure (PMF.uniformOfFintype (Fin 5)).toMeasure)

/-- Replacing the first ball makes the joint law a product of two uniform draws. -/
def fiveBallWithReplacement : Measure (Fin 5 × Fin 5) :=
  fiveBallSingleLaw.prod fiveBallSingleLaw

instance fiveBallWithoutReplacement_isProbabilityMeasure : IsProbabilityMeasure fiveBallWithoutReplacement :=
  inferInstanceAs (IsProbabilityMeasure (PMF.uniformOfFintype DistinctFiveBallPair).toMeasure)

instance fiveBallWithReplacement_isProbabilityMeasure : IsProbabilityMeasure fiveBallWithReplacement :=
  inferInstanceAs (IsProbabilityMeasure
    ((PMF.uniformOfFintype (Fin 5)).toMeasure.prod (PMF.uniformOfFintype (Fin 5)).toMeasure))

private theorem fiveBallWithout_card : Fintype.card DistinctFiveBallPair = 20 := by
  rw [Fintype.card_subtype]
  decide

theorem fiveBallWithoutReplacement_atom (w : DistinctFiveBallPair) :
    fiveBallWithoutReplacement.real {w} = 1/20 := by
  rw [fiveBallWithoutReplacement, measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply, fiveBallWithout_card]
  norm_num [ENNReal.toReal_inv, one_div]

theorem fiveBallWithReplacement_atom (w : Fin 5 × Fin 5) :
    fiveBallWithReplacement.real {w} = 1/25 := by
  rcases w with ⟨a,b⟩
  rw [measureReal_def, fiveBallWithReplacement, ← singleton_prod_singleton, Measure.prod_prod,
    ENNReal.toReal_mul, fiveBallSingleLaw]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformOfFintype_apply]
  norm_num [ENNReal.toReal_inv, one_div]

theorem fiveBallRedCount_indicator_sum (w : Fin 5 × Fin 5) :
    (fiveBallRedCount w : ℝ) = fiveBallIndicator w.1 + fiveBallIndicator w.2 := by
  cases h₁ : fiveBallRed w.1 <;> cases h₂ : fiveBallRed w.2 <;>
    norm_num [fiveBallRedCount, fiveBallIndicator, h₁,h₂,Bool.toNat]

private theorem fiveBallWithout_count_mass (k n : ℕ)
    (h : (Finset.univ.filter fun w : DistinctFiveBallPair ↦ fiveBallRedCount w.1 = k).card = n) :
    fiveBallWithoutReplacement.real {w | fiveBallRedCount w.1 = k} = (n : ℝ) / 20 := by
  rw [fiveBallWithoutReplacement, uniform_real_event_of_card _ h,fiveBallWithout_card]
  rfl

/-- The red-count distribution for the actual no-replacement model. -/
theorem fiveBallWithoutReplacement_count_distribution :
    fiveBallWithoutReplacement.real {w | fiveBallRedCount w.1 = 0} = 3/10 ∧
    fiveBallWithoutReplacement.real {w | fiveBallRedCount w.1 = 1} = 3/5 ∧
    fiveBallWithoutReplacement.real {w | fiveBallRedCount w.1 = 2} = 1/10 := by
  refine ⟨(fiveBallWithout_count_mass 0 6 (by decide)).trans ?_,
    (fiveBallWithout_count_mass 1 12 (by decide)).trans ?_,
    (fiveBallWithout_count_mass 2 2 (by decide)).trans ?_⟩ <;> norm_num

private theorem fiveBallIndicator_eq (a : Fin 5) :
    fiveBallIndicator a = ({t | fiveBallRed t} : Set (Fin 5)).indicator (fun _ ↦ 1) a := by
  cases ha : fiveBallRed a <;> simp [fiveBallIndicator, ha]

private theorem indicator_mean_variance {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (A : Set α) :
    let I := A.indicator (fun _ ↦ (1 : ℝ))
    (∫ x, I x ∂μ) = μ.real A ∧ Var[I; μ] = μ.real A * (1 - μ.real A) := by
  let I := A.indicator (fun _ ↦ (1 : ℝ))
  have hMean : (∫ x, I x ∂μ) = μ.real A := integral_indicator_one MeasurableSet.of_discrete
  have hSquare : I ^ (2 : ℕ) = I := by
    funext x
    by_cases hx : x ∈ A <;> simp [I,hx]
  refine ⟨hMean,?_⟩
  change Var[I; μ] = _
  rw [variance_eq_sub MemLp.of_discrete,hSquare,hMean]
  ring

/-- The two indicator marginals and their joint success event in the no-replacement law. -/
theorem fiveBallWithoutReplacement_red_events :
    fiveBallWithoutReplacement.real {w | fiveBallRed w.1.1} = 2/5 ∧
    fiveBallWithoutReplacement.real {w | fiveBallRed w.1.2} = 2/5 ∧
    fiveBallWithoutReplacement.real {w | fiveBallRed w.1.1 ∧ fiveBallRed w.1.2} = 1/10 := by
  simp only [fiveBallWithoutReplacement]
  refine ⟨(uniform_real_event_of_card _ (n := 8) (by decide)).trans ?_,
    (uniform_real_event_of_card _ (n := 8) (by decide)).trans ?_,
    (uniform_real_event_of_card _ (n := 2) (by decide)).trans ?_⟩ <;>
    rw [fiveBallWithout_card] <;> norm_num

/-- The no-replacement covariance is negative, and the total count variance is nine twenty-fifths. -/
theorem fiveBallWithoutReplacement_moments :
    let μ := fiveBallWithoutReplacement
    let I : DistinctFiveBallPair → ℝ := fun w ↦ fiveBallIndicator w.1.1
    let J : DistinctFiveBallPair → ℝ := fun w ↦ fiveBallIndicator w.1.2
    (∫ w, I w ∂μ) = 2/5 ∧ (∫ w, J w ∂μ) = 2/5 ∧
    (∫ w, I w * J w ∂μ) = 1/10 ∧
    Var[I; μ] = 6/25 ∧ Var[J; μ] = 6/25 ∧
    cov[I,J; μ] = -3/50 ∧ Var[fun w ↦ (fiveBallRedCount w.1 : ℝ); μ] = 9/25 := by
  let μ := fiveBallWithoutReplacement
  let A : Set DistinctFiveBallPair := {w | fiveBallRed w.1.1}
  let B : Set DistinctFiveBallPair := {w | fiveBallRed w.1.2}
  let I : DistinctFiveBallPair → ℝ := fun w ↦ fiveBallIndicator w.1.1
  let J : DistinctFiveBallPair → ℝ := fun w ↦ fiveBallIndicator w.1.2
  have hI : I = A.indicator (fun _ ↦ 1) := by
    funext w
    simpa [I,A, indicator] using fiveBallIndicator_eq w.1.1
  have hJ : J = B.indicator (fun _ ↦ 1) := by
    funext w
    simpa [J,B, indicator] using fiveBallIndicator_eq w.1.2
  have hBoth : (I * J) = (A ∩ B).indicator (fun _ ↦ 1) := by
    rw [hI,hJ]
    funext w
    by_cases hA : w ∈ A <;> by_cases hB : w ∈ B <;> simp [hA,hB]
  obtain ⟨hA,hB,hAB⟩ := fiveBallWithoutReplacement_red_events
  obtain ⟨hMeanI,hVarI⟩ := indicator_mean_variance μ A
  obtain ⟨hMeanJ,hVarJ⟩ := indicator_mean_variance μ B
  rw [← hI] at hMeanI hVarI
  rw [← hJ] at hMeanJ hVarJ
  change μ.real A = _ at hA
  change μ.real B = _ at hB
  change μ.real (A ∩ B) = _ at hAB
  rw [hA] at hMeanI hVarI
  rw [hB] at hMeanJ hVarJ
  norm_num at hVarI hVarJ
  have hProduct : (∫ w, (I * J) w ∂μ) = 1/10 := by
    rw [hBoth]
    exact (integral_indicator_one (μ := μ) (s := A ∩ B) MeasurableSet.of_discrete).trans hAB
  have hCov : cov[I,J; μ] = -3/50 := by
    rw [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete,hProduct,hMeanI,hMeanJ]
    norm_num
  refine ⟨hMeanI,hMeanJ,hProduct,hVarI,hVarJ,hCov,?_⟩
  simp_rw [fiveBallRedCount_indicator_sum]
  change Var[fun w ↦ I w + J w; μ] = _
  rw [variance_fun_add MemLp.of_discrete MemLp.of_discrete,hVarI,hVarJ,hCov]
  norm_num

/-- Replacement keeps the single-draw probabilities, makes the indicators independent, and gives
count variance twelve twenty-fifths. -/
theorem fiveBallWithReplacement_moments :
    let μ := fiveBallWithReplacement
    let I := fiveBallIndicator ∘ Prod.fst
    let J := fiveBallIndicator ∘ Prod.snd
    IndepFun I J μ ∧ (∫ w, I w ∂μ) = 2/5 ∧ (∫ w, J w ∂μ) = 2/5 ∧
    cov[I,J; μ] = 0 ∧ Var[fun w ↦ (fiveBallRedCount w : ℝ); μ] = 12/25 := by
  let μ := fiveBallWithReplacement
  let I : Fin 5 × Fin 5 → ℝ := fiveBallIndicator ∘ Prod.fst
  let J : Fin 5 × Fin 5 → ℝ := fiveBallIndicator ∘ Prod.snd
  have hInd : IndepFun I J μ := indepFun_prod Measurable.of_discrete Measurable.of_discrete
  have hCov : cov[I,J; μ] = 0 := hInd.covariance_eq_zero MemLp.of_discrete MemLp.of_discrete
  have hLeft : μ.map Prod.fst = fiveBallSingleLaw := by
    rw [show μ = fiveBallSingleLaw.prod fiveBallSingleLaw from rfl,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hRight : μ.map Prod.snd = fiveBallSingleLaw := by
    rw [show μ = fiveBallSingleLaw.prod fiveBallSingleLaw from rfl,
      Measure.map_snd_prod, measure_univ, one_smul]
  let A : Set (Fin 5) := {i | fiveBallRed i}
  have he : fiveBallIndicator = A.indicator (fun _ ↦ 1) := funext fiveBallIndicator_eq
  have hp : fiveBallSingleLaw.real A = 2/5 := by
    change (PMF.uniformOfFintype (Fin 5)).toMeasure.real {i | fiveBallRed i} = _
    rw [uniform_real_event_of_card _ (n := 2) (by decide)]
    norm_num
  obtain ⟨hm,hv⟩ := indicator_mean_variance fiveBallSingleLaw A
  rw [← he,hp] at hm hv
  norm_num at hv
  have hMeanI : (∫ w, I w ∂μ) = 2/5 := by
    change (∫ w, fiveBallIndicator w.1 ∂μ) = _
    rw [← integral_map measurable_fst.aemeasurable Measurable.of_discrete.aestronglyMeasurable,hLeft]
    exact hm
  have hMeanJ : (∫ w, J w ∂μ) = 2/5 := by
    change (∫ w, fiveBallIndicator w.2 ∂μ) = _
    rw [← integral_map measurable_snd.aemeasurable Measurable.of_discrete.aestronglyMeasurable,hRight]
    exact hm
  have hVarI : Var[I; μ] = 6/25 := by
    change Var[fiveBallIndicator ∘ Prod.fst; μ] = _
    rw [← variance_map Measurable.of_discrete.aemeasurable measurable_fst.aemeasurable,hLeft]
    exact hv
  have hVarJ : Var[J; μ] = 6/25 := by
    change Var[fiveBallIndicator ∘ Prod.snd; μ] = _
    rw [← variance_map Measurable.of_discrete.aemeasurable measurable_snd.aemeasurable,hRight]
    exact hv
  refine ⟨hInd,hMeanI,hMeanJ,hCov,?_⟩
  simp_rw [fiveBallRedCount_indicator_sum]
  change Var[fun w ↦ I w + J w; μ] = _
  rw [variance_fun_add MemLp.of_discrete MemLp.of_discrete,hVarI,hVarJ,hCov]
  norm_num

end

end MathLibrary.Probability
