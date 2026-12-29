import MathLibrary.InformationTheory.RateDistortion.Binary.ErrorModel
import MathLibrary.InformationTheory.RateDistortion.Finite.Optimization
import Mathlib.Probability.Distributions.Uniform

/-!
# A ternary source with two reproduction symbols and squared error
-/

open scoped BigOperators ENNReal NNReal

namespace MathLibrary.InformationTheory.RateDistortion

noncomputable section

def ternarySource : PMF (Fin 3) := PMF.uniformOfFintype (Fin 3)

/-- The two output labels stand for the numerical reproduction values 0 and 2. -/
def ternarySquaredError (x : Fin 3) (y : Bool) : ℝ :=
  ((x.val : ℝ) - if y then 2 else 0) ^ 2

/-- The two outer input symbols reproduce exactly; the center has any binary law. -/
def ternaryRows (center : PMF Bool) (x : Fin 3) : PMF Bool :=
  if x = 0 then PMF.pure false else if x = 2 then PMF.pure true else center

@[simp] theorem ternaryRows_zero (center : PMF Bool) :
    ternaryRows center 0 = PMF.pure false := by
  simp [ternaryRows]

@[simp] theorem ternaryRows_one (center : PMF Bool) :
    ternaryRows center 1 = center := by
  rw [ternaryRows, if_neg (by decide : (1 : Fin 3) ≠ 0), if_neg (by decide : (1 : Fin 3) ≠ 2)]

@[simp] theorem ternaryRows_two (center : PMF Bool) :
    ternaryRows center 2 = PMF.pure true := by
  rw [ternaryRows, if_neg (by decide : (2 : Fin 3) ≠ 0), if_pos rfl]

private theorem ternary_mass (x : Fin 3) : (ternarySource x).toReal = 1 / 3 := by
  norm_num [ternarySource, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, one_div]

theorem ternary_distortion_formula (W : Fin 3 → PMF Bool) :
    channelDistortion ternarySource ternarySquaredError W =
      1 / 3 + (4 / 3) * ((W 0 true).toReal + (W 2 false).toReal) := by
  rw [channelDistortion_rows, Fin.sum_univ_three]
  simp only [ternary_mass, Fintype.sum_bool]
  norm_num [ternarySquaredError]
  rw [bool_false_mass (W 1)]
  ring

theorem ternaryRows_distortion (center : PMF Bool) :
    channelDistortion ternarySource ternarySquaredError (ternaryRows center) = 1 / 3 := by
  rw [ternary_distortion_formula]
  norm_num [PMF.pure_apply]

theorem ternary_minimumDistortion :
    minimumDistortion ternarySource ternarySquaredError = 1 / 3 := by
  apply le_antisymm
  · exact (minimumDistortion_le _ _ (ternaryRows fairCoin)).trans_eq (ternaryRows_distortion fairCoin)
  · obtain ⟨W, hW⟩ := minimumDistortion_attained ternarySource ternarySquaredError
    rw [← hW, ternary_distortion_formula]
    have h₀ : 0 ≤ (W 0 true).toReal := ENNReal.toReal_nonneg
    have h₂ : 0 ≤ (W 2 false).toReal := ENNReal.toReal_nonneg
    linarith

private theorem ternary_constantDistortion (y : Bool) :
    constantDistortion ternarySource ternarySquaredError y = 5 / 3 := by
  have h := channelDistortion_deterministic ternarySource ternarySquaredError (fun _ => y)
  change channelDistortion ternarySource ternarySquaredError (fun _ => PMF.pure y) =
    constantDistortion ternarySource ternarySquaredError y at h
  rw [← h, ternary_distortion_formula]
  cases y <;> norm_num [PMF.pure_apply]

theorem ternary_zeroRateBudget : zeroRateBudget ternarySource ternarySquaredError = 5 / 3 := by
  apply le_antisymm
  · exact (zeroRateBudget_le _ _ false).trans_eq (ternary_constantDistortion false)
  · unfold zeroRateBudget
    apply Finset.le_inf'
    intro y _
    rw [ternary_constantDistortion]

/-- At the minimum budget, neither outer input can use its costly reproduction. -/
theorem ternaryRows_of_minimum_budget (W : Fin 3 → PMF Bool)
    (hW : channelDistortion ternarySource ternarySquaredError W ≤ 1 / 3) :
    W = ternaryRows (W 1) := by
  rw [ternary_distortion_formula] at hW
  have hn₀ : 0 ≤ (W 0 true).toReal := ENNReal.toReal_nonneg
  have hn₂ : 0 ≤ (W 2 false).toReal := ENNReal.toReal_nonneg
  have hz₀ : (W 0 true).toReal = 0 := by linarith
  have hz₂ : (W 2 false).toReal = 0 := by linarith
  have hleft : W 0 = PMF.pure false := by
    apply bool_pmf_ext_true
    rw [hz₀]
    simp [PMF.pure_apply]
  have hright : W 2 = PMF.pure true := by
    apply bool_pmf_ext_true
    have htrue : (W 2 true).toReal = 1 := by linarith [bool_false_mass (W 2)]
    rw [htrue]
    simp
  funext x
  fin_cases x
  · simpa using hleft
  · simp
  · simpa using hright

private theorem ternaryRows_output_true (center : PMF Bool) :
    ((channelJoint ternarySource (ternaryRows center)).map Prod.snd true).toReal =
      (1 + (center true).toReal) / 3 := by
  rw [channelOutput_mass, ENNReal.toReal_sum (fun x _ =>
    ENNReal.mul_ne_top (ternarySource.apply_ne_top x) ((ternaryRows center x).apply_ne_top true)),
    Fin.sum_univ_three]
  simp only [ENNReal.toReal_mul, ternary_mass]
  norm_num [PMF.pure_apply]
  ring

private theorem entropy_bool_pure (y : Bool) : entropy (PMF.pure y) = 0 :=
  (entropy_eq_zero_iff _).mpr ⟨y, PMF.pure_apply_self y⟩

theorem ternaryRows_information (center : PMF Bool) :
    mutualInformation (channelJoint ternarySource (ternaryRows center)) =
      binaryEntropyBits ((1 + (center true).toReal) / 3) - binaryEntropyBits (center true).toReal / 3 := by
  rw [channel_mutualInformation_rows, ← channelJoint_snd ternarySource (ternaryRows center),
    entropy_bool_true_mass ((channelJoint ternarySource (ternaryRows center)).map Prod.snd),
    ternaryRows_output_true, Fin.sum_univ_three]
  simp only [ternary_mass]
  norm_num [entropy_bool_pure]
  rw [entropy_bool_true_mass center]
  ring

private def reflectedRow (P : PMF Bool) : PMF Bool := P.map Bool.not

private theorem reflected_true (P : PMF Bool) : (reflectedRow P true).toReal = 1 - (P true).toReal := by
  rw [reflectedRow, PMF.map_apply, tsum_fintype, Fintype.sum_bool, ← bool_false_mass]
  simp

private theorem binaryEntropyBits_one_sub (x : ℝ) :
    binaryEntropyBits (1 - x) = binaryEntropyBits x := by
  simp only [binaryEntropyBits, Real.binEntropy_one_sub]

private theorem ternaryRows_reflection_information (P : PMF Bool) :
    mutualInformation (channelJoint ternarySource (ternaryRows (reflectedRow P))) =
      mutualInformation (channelJoint ternarySource (ternaryRows P)) := by
  rw [ternaryRows_information, ternaryRows_information, reflected_true,
    show (1 + (1 - (P true).toReal)) / 3 = 1 - (1 + (P true).toReal) / 3 by ring,
    binaryEntropyBits_one_sub, binaryEntropyBits_one_sub]

private theorem half_weights : (1 / 2 : ℝ≥0) + 1 / 2 = 1 := by
  apply NNReal.eq
  norm_num

private theorem fair_true : (fairCoin true).toReal = 1 / 2 := by
  rw [fairCoin_mass, ENNReal.coe_toReal]
  norm_num

private theorem ternary_mix_reflection (P : PMF Bool) :
    mixChannel (1 / 2) (1 / 2) half_weights (ternaryRows P) (ternaryRows (reflectedRow P)) =
      ternaryRows fairCoin := by
  funext x
  apply bool_pmf_ext_true
  rw [mixChannel_mass, ENNReal.toReal_add
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ((ternaryRows P x).apply_ne_top true))
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ((ternaryRows (reflectedRow P) x).apply_ne_top true))]
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal]
  have hx : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> decide
  rcases hx with rfl | rfl | rfl <;> norm_num [PMF.pure_apply, reflected_true, fair_true]
  all_goals ring

theorem ternaryRows_fair_minimizes (center : PMF Bool) :
    mutualInformation (channelJoint ternarySource (ternaryRows fairCoin)) ≤
      mutualInformation (channelJoint ternarySource (ternaryRows center)) := by
  have h := mixChannel_information_le ternarySource (1 / 2) (1 / 2) half_weights
    (ternaryRows center) (ternaryRows (reflectedRow center))
  rw [ternary_mix_reflection, ternaryRows_reflection_information] at h
  norm_num at h
  linarith

private theorem binaryEntropyBits_half : binaryEntropyBits (1 / 2) = 1 := by
  rw [binaryEntropyBits, one_div, Real.binEntropy_two_inv, div_self (Real.log_pos (by norm_num)).ne']

theorem ternaryRows_fair_information :
    mutualInformation (channelJoint ternarySource (ternaryRows fairCoin)) = 2 / 3 := by
  rw [ternaryRows_information, fair_true, show (1 + (1 / 2 : ℝ)) / 3 = 1 / 2 by norm_num,
    binaryEntropyBits_half]
  norm_num

/-- Math Workspace anchor: #h-330e68823df71d92

The two threshold budgets and the attained rate at minimum distortion,
with the fair middle row selected by convexity and reflection.
-/
theorem ternary_squared_error_example :
    minimumDistortion ternarySource ternarySquaredError = 1 / 3 ∧
    zeroRateBudget ternarySource ternarySquaredError = 5 / 3 ∧
    (rateDistortion ternarySource ternarySquaredError (minimumDistortion ternarySource ternarySquaredError)).toReal =
      2 / 3 := by
  have hRate : rateDistortion ternarySource ternarySquaredError (1 / 3) =
      ENNReal.ofReal (mutualInformation (channelJoint ternarySource (ternaryRows fairCoin))) := by
    refine rateDistortion_eq_of_optimal _ _ (ternaryRows fairCoin) (ternaryRows_distortion fairCoin).le ?_
    intro W hW
    rw [ternaryRows_of_minimum_budget W hW]
    exact ternaryRows_fair_minimizes (W 1)
  refine ⟨ternary_minimumDistortion, ternary_zeroRateBudget, ?_⟩
  rw [ternary_minimumDistortion, hRate, ternaryRows_fair_information, ENNReal.toReal_ofReal (by norm_num)]

end

end MathLibrary.InformationTheory.RateDistortion
