import MathLibrary.InformationTheory.ChannelCoding.InformationRadius.Optimum
import MathLibrary.InformationTheory.FiniteEntropyTables

/-!
# A capacity-achieving prior that omits one row
-/

open scoped BigOperators ENNReal NNReal
open Classical Set

namespace MathLibrary.InformationTheory.ChannelCoding

noncomputable section

def threeRowChannel (x : Fin 3) : PMF Bool :=
  if x = 0 then PMF.pure false else if x = 1 then PMF.pure true else fairCoin

def threeRowInput : PMF (Fin 3) := fairCoin.map (fun b => if b then 1 else 0)

theorem threeRowInput_masses :
    threeRowInput 0 = ((1/2 : ℝ≥0) : ℝ≥0∞) ∧
      threeRowInput 1 = ((1/2 : ℝ≥0) : ℝ≥0∞) ∧ threeRowInput 2 = 0 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  simp [threeRowInput, PMF.map_apply, tsum_fintype, fairCoin_mass,
    h01, h01.symm, h02.symm, h12.symm]

private theorem threeRow_pure_false : threeRowChannel 0 = PMF.pure false := by simp [threeRowChannel]
private theorem threeRow_pure_true : threeRowChannel 1 = PMF.pure true := by
  simp [threeRowChannel, show (1 : Fin 3) ≠ 0 by decide]
private theorem threeRow_fair : threeRowChannel 2 = fairCoin := by
  simp [threeRowChannel, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

private theorem binary_pure_entropy (b : Bool) : entropy (PMF.pure b) = 0 :=
  (entropy_eq_zero_iff _).mpr ⟨b, PMF.pure_apply_self b⟩

private theorem binary_output_entropy_le_one (p : PMF Bool) : entropy p ≤ 1 := by
  have h := (entropy_support_upper_bounds p).1.trans (entropy_support_upper_bounds p).2
  rw [Fintype.card_bool] at h
  simpa only [Nat.cast_ofNat, Real.logb_self_eq_one (show 1 < (2 : ℝ) by norm_num)] using h

theorem threeRow_output : threeRowInput.bind threeRowChannel = fairCoin := by
  obtain ⟨h0,h1,h2⟩ := threeRowInput_masses
  apply PMF.ext
  intro b
  rw [← channelJoint_snd, channelOutput_mass, Fin.sum_univ_three, h0, h1, h2,
    threeRow_pure_false, threeRow_pure_true, fairCoin_mass]
  cases b <;> simp [PMF.pure_apply]

theorem threeRow_channel_information :
    conditionalEntropy (channelJoint threeRowInput threeRowChannel) = 0 ∧
      mutualInformation (channelJoint threeRowInput threeRowChannel) = 1 := by
  have hcond : conditionalEntropy (channelJoint threeRowInput threeRowChannel) = 0 := by
    rw [channel_conditionalEntropy, Fin.sum_univ_three, threeRow_pure_false, threeRow_pure_true,
      binary_pure_entropy, binary_pure_entropy, threeRowInput_masses.2.2]
    simp
  refine ⟨hcond, ?_⟩
  rw [(mutualInformation_conditional_entropy _).2, channelJoint_snd, threeRow_output,
    fairCoin_entropy, hcond, sub_zero]

private theorem pure_kl_fairCoin (b : Bool) : klDivergence (PMF.pure b) fairCoin = 1 := by
  have h : (PMF.pure b).support ⊆ fairCoin.support := by
    intro y _
    rw [PMF.mem_support_iff, fairCoin_mass]
    norm_num
  apply (ENNReal.toReal_eq_toReal_iff' ((klDivergence_ne_top_iff _ _).mpr h) ENNReal.one_ne_top).mp
  rw [klDivergence_toReal _ _ h, Fintype.sum_bool, ENNReal.toReal_one]
  cases b <;> simp [PMF.pure_apply, fairCoin_mass, (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']

/-- Math Workspace anchor: #h-1935c6afd11ee062

Two noiseless inputs attain capacity. The unused fair row has zero
divergence from the optimal fair output reference. -/
theorem threeRow_capacity_and_divergences :
    channelCapacity threeRowChannel = 1 ∧
      mutualInformation (channelJoint threeRowInput threeRowChannel) = channelCapacity threeRowChannel ∧
      threeRowInput.bind threeRowChannel = fairCoin ∧
      klDivergence (threeRowChannel 0) fairCoin = 1 ∧
      klDivergence (threeRowChannel 1) fairCoin = 1 ∧
      klDivergence (threeRowChannel 2) fairCoin = 0 := by
  have hI := threeRow_channel_information.2
  have hcap : channelCapacity threeRowChannel = mutualInformation (channelJoint threeRowInput threeRowChannel) := by
    apply channelCapacity_eq_of_maximizer
    intro p
    rw [hI]
    exact ((mutualInformation_le_min_entropy _).trans (min_le_right _ _)).trans (binary_output_entropy_le_one _)
  refine ⟨hcap.trans hI,hcap.symm,threeRow_output,?_,?_,?_⟩
  · rw [threeRow_pure_false, pure_kl_fairCoin]
  · rw [threeRow_pure_true, pure_kl_fairCoin]
  · rw [threeRow_fair, klDivergence_eq_zero_iff]

end

end MathLibrary.InformationTheory.ChannelCoding
