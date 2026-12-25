import MathLibrary.InformationTheory.FiniteErasureChannel
import MathLibrary.InformationTheory.DeterministicChannel

/-! Exact inference of input and erasure parameters in the Chapter 5 examples. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal NNReal

noncomputable section

private theorem quarter_le_one : (1 / 4 : ℝ≥0) ≤ 1 := by
  change (1 / 4 : ℝ) ≤ 1
  norm_num

private theorem third_le_one : (1 / 3 : ℝ≥0) ≤ 1 := by
  change (1 / 3 : ℝ) ≤ 1
  norm_num

private theorem two_thirds_le_one : (2 / 3 : ℝ≥0) ≤ 1 := by
  change (2 / 3 : ℝ) ≤ 1
  norm_num

/-- With zero erasure, the unused empty output label does not prevent noiseless transmission. -/
theorem erasureZero_noiseless :
    FiniteNoiseless (erasureChannel 0 zero_le_one : Bool → PMF (Option Bool)) := by
  refine ⟨some, Option.some_injective _, fun x => ?_⟩
  rw [erasureChannel_some_mass, if_pos rfl]
  norm_num

private theorem quarter_prior_entropy :
    entropy (PMF.bernoulli (1 / 4) quarter_le_one) = 2 - (3 / 4) * Real.logb 2 3 := by
  have h := binary_coin_entropies.2.1
  rw [biasedCoin, entropy_bernoulli] at h
  change Real.binEntropy (3 / 4 : ℝ) / Real.log 2 = _ at h
  rw [entropy_bernoulli]
  change Real.binEntropy (1 / 4 : ℝ) / Real.log 2 = _
  rw [← Real.binEntropy_one_sub (3 / 4 : ℝ)] at h
  norm_num at h ⊢
  exact h

set_option exponentiation.threshold 500 in
private theorem logb_three_erasure_rounding :
    (84 : ℝ) / 53 < Real.logb 2 3 ∧ Real.logb 2 3 < (485 : ℝ) / 306 := by
  have hb : 1 < (2 : ℝ) := by norm_num
  have h₁ := Real.logb_lt_logb hb (show 0 < (2 : ℝ) ^ 84 by positivity)
    (show (2 : ℝ) ^ 84 < 3 ^ 53 by norm_num)
  have h₂ := Real.logb_lt_logb hb (show 0 < (3 : ℝ) ^ 306 by positivity)
    (show (3 : ℝ) ^ 306 < 2 ^ 485 by
      exact_mod_cast (show (3 : ℕ) ^ 306 < 2 ^ 485 by decide))
  simp only [Real.logb_pow, Real.logb_self_eq_one hb, mul_one] at h₁ h₂
  norm_num at h₁ h₂
  exact ⟨by linarith, by linarith⟩

/-- The two priors in Example 5.4 have different exact information even at the same erasure rate. -/
theorem erasure_quarter_two_priors :
    let W : Bool → PMF (Option Bool) := erasureChannel (1 / 4) quarter_le_one
    let p := PMF.bernoulli (1 / 4) quarter_le_one
    let J := channelJoint p W
    mutualInformation (channelJoint fairCoin W) = 3 / 4 ∧
      (J (true, none)).toReal = 1 / 16 ∧
      (∃ h : (J.map Prod.swap).map Prod.fst none ≠ 0,
        (conditionalRow (J.map Prod.swap) none h true).toReal = 1 / 4) ∧
      mutualInformation J = (3 / 4) * (2 - (3 / 4) * Real.logb 2 3) ∧
      (0.60845 : ℝ) < mutualInformation J ∧ mutualInformation J < (0.60855 : ℝ) := by
  let W : Bool → PMF (Option Bool) := erasureChannel (1 / 4) quarter_le_one
  let p := PMF.bernoulli (1 / 4) quarter_le_one
  let J := channelJoint p W
  have hi : mutualInformation J = (3 / 4) * (2 - (3 / 4) * Real.logb 2 3) := by
    change mutualInformation (channelJoint p (erasureChannel (1 / 4) quarter_le_one)) = _
    rw [(erasureChannel_information _ _ _).2, quarter_prior_entropy]
    norm_num
  refine ⟨?_, ?_, ?_, hi, ?_, ?_⟩
  · change mutualInformation (channelJoint fairCoin (erasureChannel (1 / 4) quarter_le_one)) = _
    rw [(erasureChannel_information _ _ _).2, fairCoin_entropy]
    norm_num
  · change (channelJoint p W (true, none)).toReal = _
    rw [channelJoint_mass]
    change (p true * erasureChannel (1 / 4) quarter_le_one true none).toReal = _
    rw [erasureChannel_none_mass, ENNReal.toReal_mul]
    norm_num [p]
  · change ∃ h : (J.map Prod.swap).map Prod.fst none ≠ 0,
      (conditionalRow (J.map Prod.swap) none h true).toReal = 1 / 4
    have hproj : (J.map Prod.swap).map Prod.fst = J.map Prod.snd := PMF.map_comp _ _ _
    have h : (J.map Prod.swap).map Prod.fst none ≠ 0 := by
      rw [hproj]
      change (channelJoint p (erasureChannel (1 / 4) quarter_le_one)).map Prod.snd none ≠ 0
      rw [erasureChannel_output_none]
      norm_num
    refine ⟨h, ?_⟩
    rw [erasureChannel_erased_posterior]
    norm_num [p]
  · rw [hi]
    linarith only [logb_three_erasure_rounding.2]
  · rw [hi]
    linarith only [logb_three_erasure_rounding.1]

/-- The erased and visible-one marginal probabilities identify both parameters when the
observed erasure frequency is one third. -/
theorem erasure_thirds_identifiable (e θ : ℝ≥0) (he : e ≤ 1) (hθ : θ ≤ 1)
    (h₀ : ((channelJoint (PMF.bernoulli θ hθ) (erasureChannel e he)).map Prod.snd none).toReal = 1 / 3)
    (h₁ : ((channelJoint (PMF.bernoulli θ hθ) (erasureChannel e he)).map Prod.snd (some true)).toReal = 4 / 9) :
    (e : ℝ) = 1 / 3 ∧ (θ : ℝ) = 2 / 3 := by
  rw [erasureChannel_output_none, ENNReal.coe_toReal] at h₀
  rw [erasureChannel_output_some, ENNReal.toReal_mul, PMF.bernoulli_apply, Bool.cond_true,
    ENNReal.coe_toReal, ENNReal.coe_toReal, NNReal.coe_sub he, NNReal.coe_one, h₀] at h₁
  exact ⟨h₀, by linarith⟩

private theorem two_thirds_prior_entropy :
    entropy (PMF.bernoulli (2 / 3) two_thirds_le_one) = Real.logb 2 3 - 2 / 3 := by
  have h₁ : Real.log (1 / 3 : ℝ) = -Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
  have h₂ : Real.log (2 / 3 : ℝ) = Real.log 2 - Real.log 3 := Real.log_div (by norm_num) (by norm_num)
  rw [entropy_bernoulli]
  change Real.binEntropy (2 / 3 : ℝ) / Real.log 2 = _
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, show 1 - (2 / 3 : ℝ) = 1 / 3 by norm_num]
  simp only [Real.negMulLog_def, h₁, h₂, ← Real.log_div_log]
  field_simp [(Real.log_pos (by norm_num : 1 < (2 : ℝ))).ne']
  ring

/-- The inferred parameters reproduce every cell of the exercise's joint table and its two
information quantities. -/
theorem erasure_thirds_inferred_values :
    let p := PMF.bernoulli (2 / 3) two_thirds_le_one
    let J := channelJoint p (erasureChannel (1 / 3) third_le_one)
    (∀ (x : Bool) (y : Option Bool), (J (x, y)).toReal = match x, y with
      | false, some false => 2 / 9
      | true, some true => 4 / 9
      | false, none => 1 / 9
      | true, none => 2 / 9
      | _, _ => 0) ∧
      conditionalEntropy (J.map Prod.swap) = (1 / 3) * (Real.logb 2 3 - 2 / 3) ∧
      mutualInformation J = (2 / 3) * (Real.logb 2 3 - 2 / 3) := by
  let p := PMF.bernoulli (2 / 3) two_thirds_le_one
  let J := channelJoint p (erasureChannel (1 / 3) third_le_one)
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    change (channelJoint p (erasureChannel (1 / 3) third_le_one) (x, y)).toReal = _
    rw [channelJoint_mass]
    have hc : (1 - (2 / 3 : ℝ≥0)) = 1 / 3 := by
      apply NNReal.eq
      rw [NNReal.coe_sub two_thirds_le_one]
      norm_num
    cases y with
    | none => rw [erasureChannel_none_mass]; cases x <;> norm_num [p, hc, ENNReal.toReal_mul]
    | some y => rw [erasureChannel_some_mass]; cases x <;> cases y <;> norm_num [p, hc, ENNReal.toReal_mul]
  · change conditionalEntropy ((channelJoint p (erasureChannel (1 / 3) third_le_one)).map Prod.swap) = _
    rw [(erasureChannel_information _ _ _).1, two_thirds_prior_entropy]
    norm_num
  · change mutualInformation (channelJoint p (erasureChannel (1 / 3) third_le_one)) = _
    rw [(erasureChannel_information _ _ _).2, two_thirds_prior_entropy]
    norm_num

/-- Complete erasure determines the erasure parameter, without distinguishing any prior. -/
theorem erasure_all_erased_iff (e θ : ℝ≥0) (he : e ≤ 1) (hθ : θ ≤ 1) :
    ((channelJoint (PMF.bernoulli θ hθ) (erasureChannel e he)).map Prod.snd = PMF.pure none ↔ e = 1) ∧
      (e = 1 → mutualInformation (channelJoint (PMF.bernoulli θ hθ) (erasureChannel e he)) = 0) := by
  constructor
  · constructor
    · intro hh
      have h := congrArg (fun r : PMF (Option Bool) => r none) hh
      change (channelJoint (PMF.bernoulli θ hθ) (erasureChannel e he)).map Prod.snd none = PMF.pure none none at h
      rw [erasureChannel_output_none, PMF.pure_apply_self, ← ENNReal.coe_one, ENNReal.coe_inj] at h
      exact h
    · rintro rfl
      apply PMF.ext
      rintro (_ | y)
      · rw [erasureChannel_output_none, ENNReal.coe_one, PMF.pure_apply_self]
      · rw [erasureChannel_output_some]
        simp
  · rintro rfl
    rw [(erasureChannel_information _ _ _).2]
    simp

end

end MathLibrary.InformationTheory
