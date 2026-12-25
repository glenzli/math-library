import MathLibrary.InformationTheory.FiniteChannelCapacity
import MathLibrary.InformationTheory.ErasureAndFlipExamples

/-! An input-independent erasure preserves the prior on the erased output. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal NNReal Classical

noncomputable section

variable {α : Type*}

/-- Output the input label when the erasure coin is false, and the distinguished empty label
otherwise. -/
def erasureChannel (e : ℝ≥0) (he : e ≤ 1) (x : α) : PMF (Option α) :=
  (PMF.bernoulli e he).map fun erase => if erase then none else some x

theorem erasureChannel_none_mass (e : ℝ≥0) (he : e ≤ 1) (x : α) : erasureChannel e he x none = e := by
  rw [erasureChannel, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp

theorem erasureChannel_some_mass (e : ℝ≥0) (he : e ≤ 1) (x y : α) :
    erasureChannel e he x (some y) = if y = x then ((1 - e : ℝ≥0) : ℝ≥0∞) else 0 := by
  rw [erasureChannel, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp

private theorem erasureChannel_swap_fst (e : ℝ≥0) (he : e ≤ 1) (p : PMF α) :
    ((channelJoint p (erasureChannel e he)).map Prod.swap).map Prod.fst =
      (channelJoint p (erasureChannel e he)).map Prod.snd := PMF.map_comp _ _ _

variable [Fintype α]

/-- The erased output has the same mass as the erasure coin for every input prior. -/
theorem erasureChannel_output_none (e : ℝ≥0) (he : e ≤ 1) (p : PMF α) :
    ((channelJoint p (erasureChannel e he)).map Prod.snd) none = e := by
  rw [channelOutput_mass]
  simp only [erasureChannel_none_mass, ← Finset.sum_mul]
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [h, one_mul]

/-- The only input that can produce a visible label is that label itself. -/
theorem erasureChannel_output_some (e : ℝ≥0) (he : e ≤ 1) (p : PMF α) (x : α) :
    ((channelJoint p (erasureChannel e he)).map Prod.snd) (some x) = p x * ((1 - e : ℝ≥0) : ℝ≥0∞) := by
  classical
  rw [channelOutput_mass, Finset.sum_eq_single x]
  · rw [erasureChannel_some_mass, if_pos rfl]
  · intro a _ ha
    rw [erasureChannel_some_mass, if_neg (Ne.symm ha), mul_zero]
  · simp

/-- An erased observation leaves the entire prior distribution unchanged. -/
theorem erasureChannel_erased_posterior (e : ℝ≥0) (he : e ≤ 1) (p : PMF α)
    (h : ((channelJoint p (erasureChannel e he)).map Prod.swap).map Prod.fst none ≠ 0) :
    conditionalRow ((channelJoint p (erasureChannel e he)).map Prod.swap) none h = p := by
  have hz : (e : ℝ≥0∞) ≠ 0 := by
    rwa [erasureChannel_swap_fst, erasureChannel_output_none] at h
  apply PMF.ext
  intro x
  rw [conditionalRow_mass, channelJoint_swap_mass, erasureChannel_swap_fst, erasureChannel_output_none,
    erasureChannel_none_mass]
  exact ENNReal.mul_div_cancel_right hz ENNReal.coe_ne_top

/-- A supported visible output leaves a point-mass posterior. -/
theorem erasureChannel_visible_posterior (e : ℝ≥0) (he : e ≤ 1) (p : PMF α) (y : α)
    (h : ((channelJoint p (erasureChannel e he)).map Prod.swap).map Prod.fst (some y) ≠ 0) :
    conditionalRow ((channelJoint p (erasureChannel e he)).map Prod.swap) (some y) h = PMF.pure y := by
  have hz : p y * ((1 - e : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
    rwa [erasureChannel_swap_fst, erasureChannel_output_some] at h
  apply PMF.ext
  intro x
  rw [conditionalRow_mass, channelJoint_swap_mass, erasureChannel_swap_fst, erasureChannel_output_some,
    erasureChannel_some_mass, PMF.pure_apply]
  by_cases hx : x = y
  · subst x
    rw [if_pos rfl, if_pos rfl]
    exact ENNReal.div_self hz (ENNReal.mul_ne_top (p.apply_ne_top y) ENNReal.coe_ne_top)
  · simp [hx, Ne.symm hx]

/-- Only the erased observation contributes to conditional entropy. The formula includes the
two endpoints of the erasure parameter and all input priors. -/
theorem erasureChannel_information (e : ℝ≥0) (he : e ≤ 1) (p : PMF α) :
    conditionalEntropy ((channelJoint p (erasureChannel e he)).map Prod.swap) = (e : ℝ) * entropy p ∧
      mutualInformation (channelJoint p (erasureChannel e he)) = (1 - (e : ℝ)) * entropy p := by
  classical
  let J := channelJoint p (erasureChannel e he)
  let J' := J.map Prod.swap
  have hs : J'.map Prod.fst none = e := by
    change ((channelJoint p (erasureChannel e he)).map Prod.swap).map Prod.fst none = e
    rw [erasureChannel_swap_fst, erasureChannel_output_none]
  have hc : conditionalEntropy J' = (e : ℝ) * entropy p := by
    unfold conditionalEntropy
    rw [Fintype.sum_option]
    have hvis : (∑ y : α, if h : J'.map Prod.fst (some y) ≠ 0 then
        (J'.map Prod.fst (some y)).toReal * entropy (conditionalRow J' (some y) h) else 0) = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      split
      · have hzero : entropy (PMF.pure y) = 0 := (entropy_eq_zero_iff _).2 ⟨y, by simp⟩
        rw [erasureChannel_visible_posterior, hzero, mul_zero]
      · rfl
    rw [hvis, add_zero]
    split
    · rw [erasureChannel_erased_posterior, hs, ENNReal.coe_toReal]
    · rename_i h
      have hz := not_ne_iff.mp h
      rw [hs, ENNReal.coe_eq_zero] at hz
      simp [hz]
  refine ⟨hc, ?_⟩
  rw [(mutualInformation_conditional_entropy J).1, channelJoint_fst, hc]
  ring

/-- For a Bernoulli prior the entropy in the erasure formula is the binary entropy in bits. -/
theorem binaryErasureChannel_information (e θ : ℝ≥0) (he : e ≤ 1) (hθ : θ ≤ 1) :
    let p := PMF.bernoulli θ hθ
    let J := channelJoint p (erasureChannel e he)
    conditionalEntropy (J.map Prod.swap) = (e : ℝ) * (Real.binEntropy θ / Real.log 2) ∧
      mutualInformation J = (1 - (e : ℝ)) * (Real.binEntropy θ / Real.log 2) := by
  simpa only [entropy_bernoulli hθ] using erasureChannel_information e he (PMF.bernoulli θ hθ)

/-- The earlier fair-coin erasure record is the joint law of the same channel, in output-first
order. -/
theorem erasureChannel_fair_record (e : ℝ≥0) (he : e ≤ 1) :
    (channelJoint fairCoin (erasureChannel e he)).map Prod.swap = erasureRecord e he := by
  apply PMF.ext
  rintro ⟨y, x⟩
  rw [channelJoint_swap_mass, erasureRecord_mass]
  rcases y with _ | y
  · rw [erasureChannel_none_mass, mul_comm]
  · rw [erasureChannel_some_mass]
    by_cases h : y = x
    · simp [h, mul_comm]
    · simp [h]

private theorem bool_entropy_eq_one_iff (p : PMF Bool) : entropy p = 1 ↔ p = fairCoin := by
  have h := entropy_eq_log_alphabet_card_iff p
  rw [Fintype.card_bool] at h
  have hlog : Real.logb 2 (↑(2 : ℕ)) = 1 := by norm_num [Real.logb_self_eq_one]
  rw [hlog] at h
  rw [h]
  constructor
  · intro he
    apply PMF.ext
    intro b
    rw [he b, fairCoin_mass]
    norm_num
  · intro he b
    rw [he, fairCoin_mass]
    norm_num

/-- The capacity and all capacity-achieving priors of the binary erasure channel. -/
theorem binaryErasureChannel_capacity (e : ℝ≥0) (he : e ≤ 1) :
    let W : Bool → PMF (Option Bool) := erasureChannel e he
    channelCapacity W = 1 - (e : ℝ) ∧
      ∀ p : PMF Bool, (mutualInformation (channelJoint p W) = channelCapacity W ↔ e = 1 ∨ p = fairCoin) := by
  let W : Bool → PMF (Option Bool) := erasureChannel e he
  have he' : (e : ℝ) ≤ 1 := by exact_mod_cast he
  have hm (p : PMF Bool) : mutualInformation (channelJoint p W) = (1 - (e : ℝ)) * entropy p :=
    (erasureChannel_information e he p).2
  have hU : mutualInformation (channelJoint fairCoin W) = 1 - (e : ℝ) := by
    rw [hm, fairCoin_entropy, mul_one]
  have hcap : channelCapacity W = 1 - (e : ℝ) := by
    rw [channelCapacity_eq_of_maximizer W fairCoin]
    · exact hU
    · intro p
      rw [hm, hU]
      have hb := (entropy_support_upper_bounds p).1.trans (entropy_support_upper_bounds p).2
      rw [Fintype.card_bool] at hb
      calc
        _ ≤ (1 - (e : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left (by simpa [Real.logb_self_eq_one] using hb) (sub_nonneg.mpr he')
        _ = _ := mul_one _
  refine ⟨hcap, fun p => ?_⟩
  rw [hm, hcap]
  by_cases h : e = 1
  · simp [h]
  · have hpos : 0 < 1 - (e : ℝ) := sub_pos.mpr (by exact_mod_cast (lt_of_le_of_ne he h))
    have heq : (1 - (e : ℝ)) * entropy p = 1 - (e : ℝ) ↔ entropy p = 1 := by
      constructor
      · intro hp
        exact mul_left_cancel₀ hpos.ne' (hp.trans (mul_one _).symm)
      · intro hp
        rw [hp, mul_one]
    rw [heq, bool_entropy_eq_one_iff]
    simp [h]

/-- The shortfall from binary erasure capacity is the remaining transmission fraction times
the input's entropy shortfall. -/
theorem binaryErasureChannel_capacity_gap (e : ℝ≥0) (he : e ≤ 1) (p : PMF Bool) :
    let W : Bool → PMF (Option Bool) := erasureChannel e he
    channelCapacity W - mutualInformation (channelJoint p W) = (1 - (e : ℝ)) * (1 - entropy p) := by
  dsimp only
  rw [(binaryErasureChannel_capacity e he).1, (erasureChannel_information e he p).2]
  ring

end

end MathLibrary.InformationTheory
