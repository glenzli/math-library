import MathLibrary.InformationTheory.ChannelCoding.InformationRadius.Optimum
import MathLibrary.InformationTheory.FiniteEntropyTables

/-!
# Strict information gain from opening a previously absent output
-/

open scoped BigOperators ENNReal NNReal
open Classical

namespace MathLibrary.InformationTheory.ChannelCoding

noncomputable section

def twoRowChannel : Bool → PMF Bool
  | false => PMF.pure false
  | true => fairCoin

private theorem pure_false_entropy : entropy (PMF.pure false) = 0 :=
  (entropy_eq_zero_iff _).mpr ⟨false, PMF.pure_apply_self false⟩

private theorem half_input_le_one (ε : ℝ≥0) (he : ε ≤ 1) : ε / 2 ≤ 1 :=
  (div_le_self (zero_le ε) (by norm_num : (1 : ℝ≥0) ≤ 2)).trans he

theorem twoRow_output (ε : ℝ≥0) (he : ε ≤ 1) :
    (PMF.bernoulli ε he).bind twoRowChannel = PMF.bernoulli (ε/2) (half_input_le_one ε he) := by
  apply PMF.ext
  intro b
  apply (ENNReal.toReal_eq_toReal_iff' (((PMF.bernoulli ε he).bind twoRowChannel).apply_ne_top b)
    ((PMF.bernoulli (ε/2) (half_input_le_one ε he)).apply_ne_top b)).mp
  rw [channelOutput_real_mass, Fintype.sum_bool]
  have hε : (ε:ℝ≥0∞) ≤ 1 := by exact_mod_cast he
  have hhalf : (ε:ℝ≥0∞)/2 ≤ 1 := by
    rw [← ENNReal.coe_two, ← ENNReal.coe_div (by norm_num), ← ENNReal.coe_one, ENNReal.coe_le_coe]
    exact half_input_le_one ε he
  cases b
  · simp [PMF.bernoulli_apply, twoRowChannel, PMF.pure_apply, fairCoin_mass]
    rw [ENNReal.toReal_sub_of_le hε ENNReal.one_ne_top,
      ENNReal.toReal_sub_of_le hhalf ENNReal.one_ne_top]
    simp only [ENNReal.toReal_one, ENNReal.coe_toReal, ENNReal.toReal_div, ENNReal.toReal_ofNat]
    ring
  · simp [PMF.bernoulli_apply, twoRowChannel, PMF.pure_apply, fairCoin_mass, div_eq_mul_inv]

theorem twoRow_output_real_masses (ε : ℝ≥0) (he : ε ≤ 1) :
    (((PMF.bernoulli ε he).bind twoRowChannel) false).toReal = 1-(ε:ℝ)/2 ∧
      (((PMF.bernoulli ε he).bind twoRowChannel) true).toReal = (ε:ℝ)/2 := by
  rw [twoRow_output ε he]
  simp only [PMF.bernoulli_apply, Bool.cond_false, Bool.cond_true, ENNReal.coe_toReal,
    NNReal.coe_sub (half_input_le_one ε he), NNReal.coe_one, NNReal.coe_div, NNReal.coe_ofNat, and_self]

theorem twoRow_conditionalEntropy (ε : ℝ≥0) (he : ε ≤ 1) :
    conditionalEntropy (channelJoint (PMF.bernoulli ε he) twoRowChannel) = (ε:ℝ) := by
  rw [channel_conditionalEntropy, Fintype.sum_bool]
  simp [twoRowChannel, fairCoin_entropy, pure_false_entropy]

theorem twoRow_information (ε : ℝ≥0) (he : ε ≤ 1) :
    mutualInformation (channelJoint (PMF.bernoulli ε he) twoRowChannel) =
      Real.binEntropy ((ε:ℝ)/2) / Real.log 2 - (ε:ℝ) := by
  rw [(mutualInformation_conditional_entropy _).2, channelJoint_snd,
    twoRow_output, entropy_bernoulli, twoRow_conditionalEntropy]
  norm_num

theorem twoRow_missing_output_initially :
    (PMF.pure false).bind twoRowChannel = PMF.pure false ∧
      mutualInformation (channelJoint (PMF.pure false) twoRowChannel) = 0 ∧
      ¬ CoversChannelOutput twoRowChannel ((PMF.pure false).bind twoRowChannel) := by
  have hout : (PMF.pure false).bind twoRowChannel = PMF.pure false := by
    rw [PMF.pure_bind, twoRowChannel]
  refine ⟨hout, ?_, ?_⟩
  · rw [channel_mutualInformation_rows, hout, Fintype.sum_bool]
    simp [twoRowChannel, PMF.pure_apply, pure_false_entropy]
  · intro hc
    have hy : true ∈ (twoRowChannel true).support := by
      rw [PMF.mem_support_iff, twoRowChannel, fairCoin_mass]
      norm_num
    have hz := (PMF.mem_support_iff _ _).mp (hc true hy)
    exact hz (by simp [hout, PMF.pure_apply])

theorem twoRow_binary_entropy_lower (ε : ℝ≥0) (he : ε ≤ 1) (hε : 0 < ε) :
    (ε:ℝ)/2 * Real.logb 2 (2/(ε:ℝ)) ≤ Real.binEntropy ((ε:ℝ)/2) / Real.log 2 := by
  have he' : (ε:ℝ) ≤ 1 := by exact_mod_cast he
  have hε' : (0:ℝ) < ε := by exact_mod_cast hε
  have hl := Real.negMulLog_nonneg (x := 1-(ε:ℝ)/2) (by linarith) (by linarith)
  have hInv : 2/(ε:ℝ) = ((ε:ℝ)/2)⁻¹ := by
    rw [inv_div]
  have hterm : Real.negMulLog ((ε:ℝ)/2) / Real.log 2 =
      (ε:ℝ)/2 * Real.logb 2 (2/(ε:ℝ)) := by
    rw [hInv, Real.logb, Real.log_inv, Real.negMulLog_def]
    ring
  rw [← hterm, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right hl) (Real.log_nonneg (by norm_num))

/-- Math Workspace anchor: #h-07406743d98e64a6

A small positive use of the fair row creates a second output and strictly
beats the mutual information of the original constant input. -/
theorem twoRow_strict_information_gain (ε : ℝ≥0) (he : ε ≤ 1) (hε : 0 < ε)
    (hsmall : (ε:ℝ) < 1/2) :
    (ε:ℝ) < Real.binEntropy ((ε:ℝ)/2) / Real.log 2 ∧
      mutualInformation (channelJoint (PMF.pure false) twoRowChannel) <
        mutualInformation (channelJoint (PMF.bernoulli ε he) twoRowChannel) := by
  have hε' : (0:ℝ) < ε := by exact_mod_cast hε
  have h4 : (4:ℝ) < 2/(ε:ℝ) := (lt_div_iff₀ hε').2 (by linarith)
  have hlog := Real.logb_lt_logb (show (1:ℝ) < 2 by norm_num) (show (0:ℝ) < 4 by norm_num) h4
  have hlog4 : Real.logb 2 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  rw [hlog4] at hlog
  have hlin : (ε:ℝ) < (ε:ℝ)/2 * Real.logb 2 (2/(ε:ℝ)) := by
    have h := mul_lt_mul_of_pos_left hlog (show 0 < (ε:ℝ)/2 by positivity)
    linarith only [h]
  have hgain := hlin.trans_le (twoRow_binary_entropy_lower ε he hε)
  refine ⟨hgain, ?_⟩
  rw [twoRow_missing_output_initially.2.1, twoRow_information]
  exact sub_pos.mpr hgain

end

end MathLibrary.InformationTheory.ChannelCoding
