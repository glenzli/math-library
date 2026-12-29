import MathLibrary.InformationTheory.BlockCoding.RandomCoding.Empirical

/-!
# Conditional mass of the typical templates
-/

open scoped BigOperators ENNReal
open Classical Filter MeasureTheory ProbabilityTheory Topology

namespace MathLibrary.InformationTheory.BlockCoding

open PrefixCoding.ArithmeticCoding RateDistortion

noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β] {n : ℕ}

/-- A supported template that satisfies both sample-mean upper bounds. -/
def goodTemplates (p : PMF α) (d : α → β → ℝ) (W : α → PMF β) (η : ℝ)
    (x : Fin n → α) : Set (Fin n → β) :=
  {y | blockRows W x y ≠ 0 ∧
    wordDistortion d x y ≤ channelDistortion p d W + η ∧
    wordInformationDensity p W x y ≤ mutualInformation (channelJoint p W) + η}

/-- Unsupported inputs have zero mass. The other bad inputs have less than half
of their conditional probability in the good template set. -/
def badInputs (p : PMF α) (d : α → β → ℝ) (W : α → PMF β) (η : ℝ) (n : ℕ) :
    Set (Fin n → α) := {x | iidLaw p n x = 0 ∨ eventProb (blockRows W x) (goodTemplates p d W η x) < 1/2}

def splitWords (α β : Type*) (n : ℕ) : (Fin n → α × β) ≃ (Fin n → α) × (Fin n → β) where
  toFun w := (fun i => (w i).1, fun i => (w i).2)
  invFun xy i := (xy.1 i, xy.2 i)
  left_inv w := by funext i; rfl
  right_inv xy := by rfl

private theorem paired_words_real_mass (p : PMF α) (W : α → PMF β) (xy : (Fin n → α) × (Fin n → β)) :
    (iidLaw (channelJoint p W) n ((splitWords α β n).symm xy)).toReal =
      (iidLaw p n xy.1).toReal * (blockRows W xy.1 xy.2).toReal := by
  rw [iidLaw_mass_real, iidLaw_mass_real, blockRows_mass_real, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simpa only [ENNReal.toReal_mul] using congrArg ENNReal.toReal (channelJoint_mass p W (xy.1 i) (xy.2 i))

theorem joint_failure_probability_rows (p : PMF α) (W : α → PMF β) (A : (Fin n → α) → Set (Fin n → β)) :
    eventProb (iidLaw (channelJoint p W) n) {w | (splitWords α β n w).2 ∉ A (splitWords α β n w).1} =
      ∑ x, (iidLaw p n x).toReal * eventProb (blockRows W x) (A x)ᶜ := by
  classical
  let failureSet : Set (Fin n → α × β) := {w | (splitWords α β n w).2 ∉ A (splitWords α β n w).1}
  let problem := fun w => if w ∈ failureSet then (iidLaw (channelJoint p W) n w).toReal else 0
  change eventProb (iidLaw (channelJoint p W) n) failureSet = _
  rw [eventProb_sum]
  calc
    _ = ∑ w, problem w := by
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : w ∈ failureSet <;> simp [problem, hw]
    _ = _ := by
      rw [← (splitWords α β n).symm.sum_comp problem, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [eventProb_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y ∈ A x
      · simp [problem, failureSet, hy]
      · simp only [problem, failureSet, Set.mem_setOf_eq, Equiv.apply_symm_apply,
          Set.mem_compl_iff, if_pos hy]
        exact paired_words_real_mass p W (x,y)

theorem bad_inputs_le_twice_joint_failure (p : PMF α) (d : α → β → ℝ) (W : α → PMF β)
    (η : ℝ) (n : ℕ) :
    eventProb (iidLaw p n) (badInputs p d W η n) ≤ 2 *
      eventProb (iidLaw (channelJoint p W) n)
      {w | (splitWords α β n w).2 ∉ goodTemplates p d W η (splitWords α β n w).1} := by
  classical
  rw [joint_failure_probability_rows, Finset.mul_sum, eventProb_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [eventProb_compl]
  by_cases hx : x ∈ badInputs p d W η n
  · rw [if_pos hx]
    rcases hx with hx | hx
    · simp [hx]
    · calc
        _ = (iidLaw p n x).toReal * 1 := by rw [mul_one]
        _ ≤ (iidLaw p n x).toReal * (2 * (1 - eventProb (blockRows W x) (goodTemplates p d W η x))) :=
          mul_le_mul_of_nonneg_left (by linarith) ENNReal.toReal_nonneg
        _ = _ := by ring
  · rw [if_neg hx]
    have hb := eventProb_le_one (blockRows W x) (goodTemplates p d W η x)
    exact mul_nonneg (by norm_num) (mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr hb))

private theorem joint_failure_le_two_deviations (p : PMF α) (d : α → β → ℝ)
    (W : α → PMF β) (η : ℝ) (n : ℕ) :
    eventProb (iidLaw (channelJoint p W) n)
      {w | (splitWords α β n w).2 ∉ goodTemplates p d W η (splitWords α β n w).1} ≤
    eventProb (iidLaw (channelJoint p W) n)
      {w | η ≤ |sampleMean (fun z : α × β => d z.1 z.2) w - channelDistortion p d W|} +
    eventProb (iidLaw (channelJoint p W) n)
      {w | η ≤ |sampleMean (fun z : α × β => informationDensity p W z.1 z.2) w -
        mutualInformation (channelJoint p W)|} := by
  classical
  simp_rw [eventProb_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  simp only [Set.mem_setOf_eq]
  by_cases hw : (splitWords α β n w).2 ∈ goodTemplates p d W η (splitWords α β n w).1
  · rw [if_neg (not_not_intro hw)]
    split_ifs <;> positivity
  · rw [if_pos hw]
    by_cases hD : η ≤ |sampleMean (fun z : α × β => d z.1 z.2) w - channelDistortion p d W|
    · rw [if_pos hD]
      exact le_add_of_nonneg_right (by split_ifs <;> positivity)
    · by_cases hI : η ≤ |sampleMean (fun z : α × β => informationDensity p W z.1 z.2) w -
          mutualInformation (channelJoint p W)|
      · rw [if_neg hD, if_pos hI, zero_add]
      · have hDgood : sampleMean (fun z : α × β => d z.1 z.2) w ≤ channelDistortion p d W + η :=
          by linarith [le_abs_self (sampleMean (fun z : α × β => d z.1 z.2) w - channelDistortion p d W)]
        have hIgood : sampleMean (fun z : α × β => informationDensity p W z.1 z.2) w ≤
            mutualInformation (channelJoint p W) + η := by
          linarith [le_abs_self (sampleMean (fun z : α × β => informationDensity p W z.1 z.2) w -
            mutualInformation (channelJoint p W))]
        have hRows : blockRows W (splitWords α β n w).1 (splitWords α β n w).2 = 0 :=
          by
            by_contra hn
            exact hw ⟨hn, hDgood, hIgood⟩
        have hmass : (iidLaw (channelJoint p W) n w).toReal = 0 := by
          simpa [hRows] using paired_words_real_mass p W (splitWords α β n w)
        rw [hmass, if_neg hD, if_neg hI, add_zero]

theorem distortion_letter_mean (p : PMF α) (d : α → β → ℝ) (W : α → PMF β) :
    letterMean (channelJoint p W) (fun z => d z.1 z.2) = channelDistortion p d W := by
  rw [letterMean, channelDistortion, jointDistortion, Fintype.sum_prod_type]

theorem density_letter_mean (p : PMF α) (W : α → PMF β) :
    letterMean (channelJoint p W) (fun z => informationDensity p W z.1 z.2) =
      mutualInformation (channelJoint p W) :=
  informationDensity_mean p W

/-- Math Workspace anchor: #h-027dbf938d2d7105

Under the independent joint letter law, the empirical distortion and the
empirical information density both converge in probability to their actual
means, the channel distortion and the mutual information.
-/
theorem test_channel_sample_means_converge (p : PMF α) (d : α → β → ℝ) (W : α → PMF β)
    (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n : ℕ => eventProb (iidLaw (channelJoint p W) n)
      {w | η ≤ |sampleMean (fun z => d z.1 z.2) w - channelDistortion p d W|}) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => eventProb (iidLaw (channelJoint p W) n)
      {w | η ≤ |sampleMean (fun z => informationDensity p W z.1 z.2) w -
        mutualInformation (channelJoint p W)|}) atTop (𝓝 0) := by
  letI : MeasurableSpace (α × β) := ⊤
  letI : MeasurableSingletonClass (α × β) := ⟨fun _ => trivial⟩
  constructor
  · simpa only [distortion_letter_mean] using
      iid_sample_mean_converges (channelJoint p W) (fun z => d z.1 z.2) η hη
  · simpa only [density_letter_mean] using
      iid_sample_mean_converges (channelJoint p W) (fun z => informationDensity p W z.1 z.2) η hη

variable [MeasurableSpace (α × β)] [MeasurableSingletonClass (α × β)]

/-- The coefficient in the finite Chebyshev estimate for conditional bad rows. -/
def badInputsCoefficient (p : PMF α) (d : α → β → ℝ) (W : α → PMF β) (η : ℝ) : ℝ :=
  2 * (variance (fun z => d z.1 z.2) (channelJoint p W).toMeasure +
    variance (fun z => informationDensity p W z.1 z.2) (channelJoint p W).toMeasure) / η ^ 2

theorem bad_inputs_vanish_bound (p : PMF α) (d : α → β → ℝ) (W : α → PMF β)
    (η : ℝ) (hη : 0 < η) (hn : 0 < n) :
    eventProb (iidLaw p n) (badInputs p d W η n) ≤ badInputsCoefficient p d W η / n := by
  have hd := iid_sample_deviation_le (channelJoint p W) (fun z => d z.1 z.2) hn η hη
  have hi := iid_sample_deviation_le (channelJoint p W) (fun z => informationDensity p W z.1 z.2) hn η hη
  rw [distortion_letter_mean] at hd
  rw [density_letter_mean] at hi
  refine (bad_inputs_le_twice_joint_failure p d W η n).trans ?_
  refine (mul_le_mul_of_nonneg_left ((joint_failure_le_two_deviations p d W η n).trans
    (add_le_add hd hi)) (by norm_num)).trans_eq ?_
  unfold badInputsCoefficient
  ring

end

end MathLibrary.InformationTheory.BlockCoding
