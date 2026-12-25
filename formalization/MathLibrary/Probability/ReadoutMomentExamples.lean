import MathLibrary.Probability.BernoulliTailBounds
import MathLibrary.Probability.TailInequalityBoundaries
import Mathlib.Probability.Distributions.Uniform

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace MathLibrary.Probability

open MathLibrary.Probability.DiscreteDistributions

noncomputable section

/-- The three readings minus one, zero and one on the equiprobable three-point sample. -/
def symmetricReadout (i : Fin 3) : ℝ := ![-1,0,1] i

def symmetricReadoutSquare (i : Fin 3) : ℝ := symmetricReadout i ^ 2

def symmetricReadoutLaw : Measure (Fin 3) :=
  (PMF.uniformOfFintype (Fin 3)).toMeasure

instance symmetricReadoutLaw_isProbabilityMeasure : IsProbabilityMeasure symmetricReadoutLaw :=
  inferInstanceAs (IsProbabilityMeasure (PMF.uniformOfFintype (Fin 3)).toMeasure)

private theorem symmetricReadoutLaw_point (i : Fin 3) :
    symmetricReadoutLaw.real {i} = 1/3 := by
  rw [symmetricReadoutLaw,measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply]
  norm_num [ENNReal.toReal_inv,one_div]

/-- The squared reading is determined by the first, but the opposing contributions to covariance cancel. -/
theorem symmetricReadout_zero_covariance_dependent :
    let μ := symmetricReadoutLaw
    (∫ i, symmetricReadout i ∂μ) = 0 ∧ (∫ i, symmetricReadoutSquare i ∂μ) = 2/3 ∧
      (∫ i, symmetricReadout i * symmetricReadoutSquare i ∂μ) = 0 ∧
      cov[symmetricReadout,symmetricReadoutSquare; μ] = 0 ∧
      μ.real {i | symmetricReadout i = 0 ∧ symmetricReadoutSquare i = 0} = 1/3 ∧
      μ.real {i | symmetricReadout i = 0} * μ.real {i | symmetricReadoutSquare i = 0} = 1/9 ∧
      ¬ IndepFun symmetricReadout symmetricReadoutSquare μ := by
  let μ := symmetricReadoutLaw
  have hMean : (∫ i, symmetricReadout i ∂μ) = 0 := by
    rw [show μ = (PMF.uniformOfFintype (Fin 3)).toMeasure from rfl, PMF.integral_eq_sum]
    norm_num [Fin.sum_univ_three, symmetricReadout, PMF.uniformOfFintype_apply,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, smul_eq_mul, ENNReal.toReal_inv]
  have hSquare : (∫ i, symmetricReadoutSquare i ∂μ) = 2/3 := by
    rw [show μ = (PMF.uniformOfFintype (Fin 3)).toMeasure from rfl, PMF.integral_eq_sum]
    norm_num [Fin.sum_univ_three, symmetricReadout, symmetricReadoutSquare, PMF.uniformOfFintype_apply,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, smul_eq_mul, ENNReal.toReal_inv]
  have hProduct : (∫ i, symmetricReadout i * symmetricReadoutSquare i ∂μ) = 0 := by
    rw [show μ = (PMF.uniformOfFintype (Fin 3)).toMeasure from rfl, PMF.integral_eq_sum]
    norm_num [Fin.sum_univ_three, symmetricReadout, symmetricReadoutSquare, PMF.uniformOfFintype_apply,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, smul_eq_mul, ENNReal.toReal_inv]
  have hCov : cov[symmetricReadout,symmetricReadoutSquare; μ] = 0 := by
    rw [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete, hMean,hSquare]
    simpa only [Pi.mul_apply,zero_mul,sub_zero] using hProduct
  have hX : {i | symmetricReadout i = 0} = {1} := by
    ext i
    fin_cases i <;> norm_num [symmetricReadout, Matrix.vecHead, Matrix.vecTail]
  have hY : {i | symmetricReadoutSquare i = 0} = {1} := by
    ext i
    fin_cases i <;> norm_num [symmetricReadout, symmetricReadoutSquare, Matrix.vecHead, Matrix.vecTail]
  have hBoth : {i | symmetricReadout i = 0 ∧ symmetricReadoutSquare i = 0} = {1} := by
    change {i | symmetricReadout i = 0} ∩ {i | symmetricReadoutSquare i = 0} = _
    rw [hX,hY,inter_self]
  refine ⟨hMean,hSquare,hProduct,hCov, ?_,?_,?_⟩
  · rw [hBoth]
    exact symmetricReadoutLaw_point 1
  · rw [hX,hY]
    rw [symmetricReadoutLaw_point]
    norm_num
  · intro h
    have he := h.measure_inter_preimage_eq_mul ({0} : Set ℝ) ({0} : Set ℝ)
      (measurableSet_singleton _) (measurableSet_singleton _)
    change μ ({i | symmetricReadout i = 0} ∩ {i | symmetricReadoutSquare i = 0}) =
      μ {i | symmetricReadout i = 0} * μ {i | symmetricReadoutSquare i = 0} at he
    rw [hX,hY,inter_self] at he
    have hr := congrArg ENNReal.toReal he
    simp only [ENNReal.toReal_mul, ← measureReal_def] at hr
    change symmetricReadoutLaw.real {1} = symmetricReadoutLaw.real {1} * symmetricReadoutLaw.real {1} at hr
    rw [symmetricReadoutLaw_point] at hr
    norm_num at hr

/-- The actual pair of fair coin tosses. -/
def fairDoubleTossLaw : Measure (Fin 2 → Bool) :=
  tossRecordLaw (p := 1/2) (by norm_num) 2

instance fairDoubleTossLaw_isProbabilityMeasure : IsProbabilityMeasure fairDoubleTossLaw :=
  inferInstanceAs (IsProbabilityMeasure (tossRecordLaw (p := 1/2) (by norm_num) 2))

def fairDoubleIndicator (i : Fin 2) (w : Fin 2 → Bool) : ℝ := cond (w i) 1 0

theorem fairDoubleTossLaw_point (w : Fin 2 → Bool) :
    fairDoubleTossLaw.real {w} = 1/4 := by
  rw [fairDoubleTossLaw,tossRecordLaw_atom,Fin.prod_univ_two]
  cases w 0 <;> cases w 1 <;> norm_num

/-- Each bit is fair and the two readouts are independent under the genuine product law. -/
theorem fairDoubleIndicator_marginals :
    (∀ i, fairDoubleTossLaw.real {w | fairDoubleIndicator i w = 1} = 1/2) ∧
    (∀ i, Var[fairDoubleIndicator i; fairDoubleTossLaw] = 1/4) ∧
    IndepFun (fairDoubleIndicator 0) (fairDoubleIndicator 1) fairDoubleTossLaw := by
  let q := PMF.bernoulli (1/2) (by norm_num)
  let ν := q.toMeasure
  let F : Bool → ℝ := fun b ↦ cond b 1 0
  have hEval (i : Fin 2) : fairDoubleTossLaw.map (fun w ↦ w i) = ν :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ ν) i).map_eq
  refine ⟨?_,?_,?_⟩
  · intro i
    have hSet : {w | fairDoubleIndicator i w = 1} = (fun w : Fin 2 → Bool ↦ w i) ⁻¹' {true} := by
      ext w
      cases hw : w i <;> norm_num [fairDoubleIndicator,hw]
    rw [hSet,measureReal_def, ← Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
      hEval,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    norm_num [ν,q,PMF.bernoulli_apply]
  · intro i
    change Var[F ∘ (fun w : Fin 2 → Bool ↦ w i); fairDoubleTossLaw] = _
    rw [← variance_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
      hEval]
    change Var[F; (PMF.bernoulli (1/2) (by norm_num)).toMeasure] = _
    rw [bernoulli_indicator_variance]
    norm_num
  · have h := iIndepFun_pi (μ := fun _ : Fin 2 ↦ ν) (X := fun _ ↦ F)
      (fun _ ↦ Measurable.of_discrete.aemeasurable)
    exact h.indepFun (show (0 : Fin 2) ≠ 1 by decide)

theorem fairDoubleToss_count_eq_indicators (w : Fin 2 → Bool) :
    tossHeads w = fairDoubleIndicator 0 w + fairDoubleIndicator 1 w := by
  change ((Finset.univ.filter fun i : Fin 2 ↦ w i = true).card : ℝ) = _
  rw [Finset.card_filter]
  push_cast
  rw [Fin.sum_univ_two]
  cases h₀ : w 0 <;> cases h₁ : w 1 <;> norm_num [fairDoubleIndicator,h₀,h₁]

theorem fairDoubleToss_score_moments :
    (∫ w, tossHeads w ∂fairDoubleTossLaw) = 1 ∧ Var[tossHeads; fairDoubleTossLaw] = 1/2 := by
  have h := tossHeads_moments (p := 1/2) (by norm_num) 2
  norm_num at h
  exact h

private theorem fairDoubleToss_score_mass (k : Fin 3) :
    fairDoubleTossLaw.real {w | tossHeads w = ((k.val : ℕ) : ℝ)} =
      (PMF.binomial (1/2) (by norm_num) 2 k).toReal := by
  have hSet : {w : Fin 2 → Bool | tossHeads w = (k.val : ℝ)} = successCount ⁻¹' {k} := by
    ext w
    change ((successCount w).val : ℝ) = (k.val : ℝ) ↔ successCount w = k
    rw [← Fin.val_inj]
    exact Nat.cast_inj
  rw [hSet,measureReal_def, ← Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
    fairDoubleTossLaw, tossRecordLaw, bernoulli_product_map_successCount,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

/-- The fair two-toss score has the three masses one quarter, one half and one quarter. -/
theorem fairDoubleToss_score_distribution :
    fairDoubleTossLaw.real {w | tossHeads w = 0} = 1/4 ∧
    fairDoubleTossLaw.real {w | tossHeads w = 1} = 1/2 ∧
    fairDoubleTossLaw.real {w | tossHeads w = 2} = 1/4 := by
  have hP : ((1/2 : ℝ≥0) : ℝ≥0∞) ≤ 1 := by norm_num
  have hOther : (1 - ((1/2 : ℝ≥0) : ℝ≥0∞)).toReal = 1/2 := by
    rw [ENNReal.toReal_sub_of_le hP ENNReal.coe_ne_top, ENNReal.toReal_one, ENNReal.coe_toReal]
    norm_num
  have h₀ := fairDoubleToss_score_mass 0
  have h₁ := fairDoubleToss_score_mass 1
  have h₂ := fairDoubleToss_score_mass 2
  norm_num [PMF.binomial_apply, ENNReal.toReal_mul, ENNReal.toReal_pow, hOther] at h₀ h₁ h₂
  exact ⟨h₀,h₁,h₂⟩

/-- Copying one fair bit into both positions gives mean one and variance one; a fixed score has variance zero. -/
theorem copiedFairToss_score_moments :
    let μ := (PMF.bernoulli (1/2) (by norm_num)).toMeasure
    let S : Bool → ℝ := fun b ↦ 2 * cond b 1 0
    (∫ b, S b ∂μ) = 1 ∧ Var[S; μ] = 1 ∧ (∀ b, |S b - 1| = 1) ∧
      Var[fun _ : Bool ↦ (1 : ℝ); μ] = 0 := by
  let μ := (PMF.bernoulli (1/2) (by norm_num)).toMeasure
  let I : Bool → ℝ := fun b ↦ cond b 1 0
  refine ⟨?_,?_,?_,?_⟩
  · change (∫ b, 2 * I b ∂μ) = _
    rw [integral_const_mul, PMF.bernoulli_expectation (by norm_num)]
    norm_num
  · change Var[fun b ↦ 2 * I b; μ] = _
    rw [variance_const_mul, bernoulli_indicator_variance (by norm_num)]
    norm_num
  · intro b
    cases b <;> norm_num
  · have hm : (∫ _ : Bool, (1 : ℝ) ∂μ) = 1 := by
      rw [integral_const,probReal_univ,one_smul]
    rw [variance_eq_integral aemeasurable_const,hm]
    simp

/-- The Markov event, the sharp inclusive Chebyshev event and the empty strict tail. -/
theorem fairDoubleToss_at_threshold :
    let μ := fairDoubleTossLaw
    μ.real {w | 2 ≤ tossHeads w} = 1/4 ∧ μ.real {w | 2 ≤ tossHeads w} ≤ 1/2 ∧
      μ.real {w | 1 ≤ |tossHeads w - 1|} = 1/2 ∧
      μ.real {w | 1 < |tossHeads w - 1|} = 0 := by
  let μ := fairDoubleTossLaw
  let S := tossHeads (n := 2)
  have hGe : {w | 2 ≤ S w} = {w | S w = 2} := by
    ext w
    change (2 : ℝ) ≤ ((successCount w).val : ℝ) ↔ ((successCount w).val : ℝ) = 2
    generalize successCount w = k
    fin_cases k <;> norm_num
  have hInclusive : {w | 1 ≤ |S w - 1|} = {w | S w = 0} ∪ {w | S w = 2} := by
    ext w
    change (1 : ℝ) ≤ |((successCount w).val : ℝ) - 1| ↔
      ((successCount w).val : ℝ) = 0 ∨ ((successCount w).val : ℝ) = 2
    generalize successCount w = k
    fin_cases k <;> norm_num
  have hStrict : {w | 1 < |S w - 1|} = ∅ := by
    ext w
    change (1 : ℝ) < |((successCount w).val : ℝ) - 1| ↔ False
    generalize successCount w = k
    fin_cases k <;> norm_num
  have hDisj : Disjoint {w | S w = 0} {w | S w = 2} := by
    rw [Set.disjoint_left]
    intro w h₀ h₂
    change S w = 0 at h₀
    change S w = 2 at h₂
    linarith
  obtain ⟨h₀,_,h₂⟩ := fairDoubleToss_score_distribution
  change μ.real {w | S w = 0} = _ at h₀
  change μ.real {w | S w = 2} = _ at h₂
  have hMark : (2 : ℝ) * μ.real {w | 2 ≤ S w} ≤ ∫ w, S w ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun w ↦ Nat.cast_nonneg _)) Integrable.of_finite 2
  obtain ⟨hMean,hVar⟩ := fairDoubleToss_score_moments
  change (∫ w, S w ∂μ) = 1 at hMean
  change Var[S; μ] = 1/2 at hVar
  rw [hMean] at hMark
  have hCheb := chebyshev_real_tail_le (μ := μ) (X := S) MemLp.of_discrete (by norm_num : (0 : ℝ) < 1)
  dsimp only at hCheb
  rw [hMean,hVar] at hCheb
  norm_num at hCheb
  refine ⟨hGe ▸ h₂,by linarith,le_antisymm hCheb ?_,hStrict ▸ measureReal_empty⟩
  rw [hInclusive, measureReal_union hDisj MeasurableSet.of_discrete,h₀,h₂]
  norm_num

end

end MathLibrary.Probability
