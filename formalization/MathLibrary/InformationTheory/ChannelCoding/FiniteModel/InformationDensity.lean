import MathLibrary.InformationTheory.ChannelCoding.FiniteModel.CodeModel

/-!
# Information density including zero conditional mass
-/

open scoped BigOperators ENNReal
open Classical

namespace MathLibrary.InformationTheory.ChannelCoding

open BlockCoding PrefixCoding.ArithmeticCoding

noncomputable section

variable {α β : Type*} {n : ℕ}

/-- Base-two logarithm of a nonnegative likelihood ratio. A ratio of zero
contributes negative infinity to a block sum. -/
def logLikelihood (s : ℝ) : WithBot ℝ :=
  if 0 < s then (Real.logb 2 s : WithBot ℝ) else ⊥

theorem logLikelihood_zero : logLikelihood 0 = ⊥ := by simp [logLikelihood]

theorem logLikelihood_pos (s : ℝ) (hs : 0 < s) :
    logLikelihood s = (Real.logb 2 s : WithBot ℝ) := if_pos hs

theorem logLikelihood_one : logLikelihood 1 = 0 := by
  simp [logLikelihood, ← WithBot.coe_zero]

theorem logLikelihood_mul (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    logLikelihood (s * t) = logLikelihood s + logLikelihood t := by
  rcases eq_or_lt_of_le hs with h | h
  · simp [← h, logLikelihood_zero]
  rcases eq_or_lt_of_le ht with h' | h'
  · simp [← h', logLikelihood_zero]
  · rw [logLikelihood_pos _ (mul_pos h h'), logLikelihood_pos _ h,
      logLikelihood_pos _ h', Real.logb_mul h.ne' h'.ne', WithBot.coe_add]

theorem logLikelihood_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    logLikelihood (∏ i ∈ s, f i) = ∑ i ∈ s, logLikelihood (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [logLikelihood_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      logLikelihood_mul _ _ (hf i) (Finset.prod_nonneg (fun k _ => hf k)), ih]

theorem threshold_lt_logLikelihood (a s : ℝ) (hs : 0 ≤ s) :
    (a : WithBot ℝ) < logLikelihood s ↔ (2 : ℝ) ^ a < s := by
  rcases eq_or_lt_of_le hs with h | h
  · rw [← h, logLikelihood_zero]
    simp [not_lt_of_ge (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)]
  · rw [logLikelihood_pos _ h, WithBot.coe_lt_coe]
    exact Real.lt_logb_iff_rpow_lt (by norm_num) h

/-- The real likelihood ratio, with an irrelevant value of zero on
output letters of zero marginal mass. -/
def likelihoodRatio (p : PMF α) (W : α → PMF β) (x : α) (y : β) : ℝ :=
  (W x y).toReal / (p.bind W y).toReal

def bitDensity (p : PMF α) (W : α → PMF β) (x : α) (y : β) : WithBot ℝ :=
  logLikelihood (likelihoodRatio p W x y)

theorem likelihoodRatio_nonneg (p : PMF α) (W : α → PMF β) (x : α) (y : β) :
    0 ≤ likelihoodRatio p W x y :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem bitDensity_of_positive_cell [Fintype α] (p : PMF α) (W : α → PMF β) (x : α) (y : β)
    (hx : p x ≠ 0) (hy : W x y ≠ 0) :
    bitDensity p W x y = (informationDensity p W x y : WithBot ℝ) := by
  have hq := output_mass_ne_zero_of_positive_cell p W x y hx hy
  exact logLikelihood_pos _ (div_pos (ENNReal.toReal_pos hy ((W x).apply_ne_top y))
    (ENNReal.toReal_pos hq ((p.bind W).apply_ne_top y)))

theorem bitDensity_of_zero_row (p : PMF α) (W : α → PMF β) (x : α) (y : β)
    (hy : W x y = 0) : bitDensity p W x y = ⊥ := by
  simp [bitDensity, likelihoodRatio, hy, logLikelihood_zero]

def wordBitDensity (p : PMF α) (W : α → PMF β) (x : Fin n → α) (y : Fin n → β) : WithBot ℝ :=
  ∑ i, bitDensity p W (x i) (y i)

variable [Fintype β]

def wordLikelihoodRatio (p : PMF α) (W : α → PMF β) (x : Fin n → α) (y : Fin n → β) : ℝ :=
  (blockRows W x y).toReal / (iidLaw (p.bind W) n y).toReal

theorem wordLikelihoodRatio_nonneg (p : PMF α) (W : α → PMF β) (x : Fin n → α) (y : Fin n → β) :
    0 ≤ wordLikelihoodRatio p W x y :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem wordLikelihoodRatio_prod (p : PMF α) (W : α → PMF β) (x : Fin n → α) (y : Fin n → β) :
    wordLikelihoodRatio p W x y = ∏ i, likelihoodRatio p W (x i) (y i) := by
  unfold wordLikelihoodRatio likelihoodRatio
  rw [blockRows_mass_real, iidLaw_mass_real, Finset.prod_div_distrib]

/-- Math Workspace anchor: #h-13a2dbfe6c4f8841

The sum of the letter information densities is the extended logarithm of
the conditional word mass divided by the product output mass.
-/
theorem wordBitDensity_eq_logLikelihood (p : PMF α) (W : α → PMF β)
    (x : Fin n → α) (y : Fin n → β) :
    wordBitDensity p W x y = logLikelihood (wordLikelihoodRatio p W x y) := by
  rw [wordLikelihoodRatio_prod, logLikelihood_prod _ _ (fun i => likelihoodRatio_nonneg p W (x i) (y i))]
  rfl

theorem word_pass_iff (p : PMF α) (W : α → PMF β) (a : ℝ) (x : Fin n → α) (y : Fin n → β) :
    (a : WithBot ℝ) < wordBitDensity p W x y ↔ (2 : ℝ) ^ a < wordLikelihoodRatio p W x y := by
  rw [wordBitDensity_eq_logLikelihood, threshold_lt_logLikelihood a _ (wordLikelihoodRatio_nonneg p W x y)]

variable [Fintype α]

theorem bitDensity_joint_expectation (p : PMF α) (W : α → PMF β) :
    (∑ z, (channelJoint p W z).toReal * (bitDensity p W z.1 z.2).unbotD 0) =
      mutualInformation (channelJoint p W) := by
  rw [← informationDensity_mean p W]
  refine Finset.sum_congr rfl fun ⟨x,y⟩ _ => ?_
  by_cases h : channelJoint p W (x,y) = 0
  · simp [h]
  · have hcell : p x * W x y ≠ 0 := by simpa only [channelJoint_mass] using h
    have hx : p x ≠ 0 := fun hx => hcell (by rw [hx, zero_mul])
    have hy : W x y ≠ 0 := fun hy => hcell (by rw [hy, mul_zero])
    simp only [bitDensity_of_positive_cell p W x y hx hy, WithBot.unbotD_coe]

theorem block_output_law (p : PMF α) (W : α → PMF β) (n : ℕ) :
    (iidLaw p n).bind (blockRows W) = iidLaw (p.bind W) n := by
  apply PMF.ext
  intro y
  rw [PMF.bind_apply, tsum_fintype, iidLaw_mass]
  have hrow (i : Fin n) : p.bind W (y i) = ∑ a, p a * W a (y i) := by
    rw [PMF.bind_apply, tsum_fintype]
  simp_rw [hrow, Fintype.prod_sum, iidLaw_mass, blockRows_mass, ← Finset.prod_mul_distrib]

theorem independent_word_likelihood_mean (p : PMF α) (W : α → PMF β) (y : Fin n → β)
    (hy : iidLaw (p.bind W) n y ≠ 0) :
    (∑ x, (iidLaw p n x).toReal * wordLikelihoodRatio p W x y) = 1 := by
  have hsum : (∑ x, (iidLaw p n x).toReal * (blockRows W x y).toReal) =
      (iidLaw (p.bind W) n y).toReal := by
    rw [← block_output_law p W n, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
    · simp only [ENNReal.toReal_mul]
    · exact fun x _ => ENNReal.mul_ne_top ((iidLaw p n).apply_ne_top x) ((blockRows W x).apply_ne_top y)
  simp_rw [wordLikelihoodRatio, ← mul_div_assoc, ← Finset.sum_div]
  rw [hsum, div_self (ENNReal.toReal_pos hy ((iidLaw (p.bind W) n).apply_ne_top y)).ne']

theorem independent_word_threshold_bound (p : PMF α) (W : α → PMF β) (a : ℝ) (y : Fin n → β) :
    eventProb (iidLaw p n) {x | (a : WithBot ℝ) < wordBitDensity p W x y} ≤ (2 : ℝ) ^ (-a) := by
  rw [eventProb_sum]
  have hc : 0 < (2 : ℝ) ^ a := Real.rpow_pos_of_pos (by norm_num) _
  by_cases hy : iidLaw (p.bind W) n y = 0
  · have hw (x : Fin n → α) : ¬ (a : WithBot ℝ) < wordBitDensity p W x y := by
      rw [word_pass_iff, wordLikelihoodRatio, hy, ENNReal.toReal_zero, div_zero]
      exact hc.not_gt
    simp only [Set.mem_setOf_eq, if_neg (hw _), Finset.sum_const_zero]
    positivity
  · calc
      _ ≤ ∑ x, (iidLaw p n x).toReal * wordLikelihoodRatio p W x y / (2 : ℝ) ^ a := by
        refine Finset.sum_le_sum fun x _ => ?_
        simp only [Set.mem_setOf_eq]
        by_cases hx : (a : WithBot ℝ) < wordBitDensity p W x y
        · rw [if_pos hx, le_div_iff₀ hc]
          exact mul_le_mul_of_nonneg_left ((word_pass_iff p W a x y).1 hx).le ENNReal.toReal_nonneg
        · rw [if_neg hx]
          exact div_nonneg (mul_nonneg ENNReal.toReal_nonneg (wordLikelihoodRatio_nonneg p W x y)) hc.le
      _ = _ := by
        rw [← Finset.sum_div, independent_word_likelihood_mean p W y hy, Real.rpow_neg (by norm_num), one_div]

end

end MathLibrary.InformationTheory.ChannelCoding
