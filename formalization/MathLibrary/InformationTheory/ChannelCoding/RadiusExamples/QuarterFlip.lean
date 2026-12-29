import MathLibrary.InformationTheory.ChannelCoding.StrongConverse.ReferenceMoments
import MathLibrary.InformationTheory.ErasureFillCapacity

/-!
# An exact variance for the quarter-flip channel
-/

open scoped BigOperators ENNReal NNReal
open Classical MeasureTheory ProbabilityTheory

namespace MathLibrary.InformationTheory.ChannelCoding

noncomputable section

attribute [local instance] referenceDiscrete referenceSingletons

private theorem quarter_le_one : (1/4 : ℝ≥0) ≤ 1 := by
  exact_mod_cast (show (1/4 : ℝ) ≤ 1 by norm_num)

def quarterFlipChannel : Bool → PMF Bool := binaryFlipChannel (1/4) quarter_le_one

theorem quarterFlip_mass_real (x y : Bool) :
    (quarterFlipChannel x y).toReal = if y = x then 3/4 else 1/4 := by
  rw [quarterFlipChannel, binaryFlipChannel_row_mass]
  by_cases h : y = x
  · rw [if_pos h, if_pos h, ENNReal.coe_toReal, NNReal.coe_sub quarter_le_one]
    norm_num
  · rw [if_neg h, if_neg h, ENNReal.coe_toReal]
    norm_num

theorem quarterFlip_fair_output : fairCoin.bind quarterFlipChannel = fairCoin := by
  apply PMF.ext
  intro y
  apply (ENNReal.toReal_eq_toReal_iff' ((fairCoin.bind quarterFlipChannel).apply_ne_top y)
    (fairCoin.apply_ne_top y)).mp
  rw [channelOutput_real_mass, Fintype.sum_bool]
  simp only [quarterFlip_mass_real, fairCoin_mass, ENNReal.coe_toReal]
  cases y <;> norm_num

theorem quarterFlip_reference_bits (x y : Bool) :
    referenceBits (quarterFlipChannel x) fairCoin y =
      if y = x then Real.logb 2 (3/2) else Real.logb 2 (1/2) := by
  rw [referenceBits, quarterFlip_mass_real, fairCoin_mass, ENNReal.coe_toReal]
  by_cases h : y = x
  · rw [if_pos h, if_pos h]
    congr 1
    norm_num
  · rw [if_neg h, if_neg h]
    congr 1
    norm_num

theorem quarterFlip_rowVariance (x : Bool) :
    referenceRowVariance (quarterFlipChannel x) fairCoin = (3/16) * (Real.logb 2 3)^2 := by
  have hgap : Real.logb 2 (3/2) - Real.logb 2 (1/2) = Real.logb 2 3 := by
    rw [← Real.logb_div (by norm_num : (3/2:ℝ) ≠ 0) (by norm_num : (1/2:ℝ) ≠ 0)]
    congr 1
    norm_num
  rw [referenceRowVariance, variance_eq_integral
    (measurable_of_countable (referenceBits (quarterFlipChannel x) fairCoin)).aemeasurable]
  simp_rw [PMF.integral_eq_sum, Fintype.sum_bool, smul_eq_mul, quarterFlip_reference_bits,
    quarterFlip_mass_real, ← hgap]
  cases x <;> simp <;> ring

/-- Math Workspace anchor: #h-7aea4b27d22c7ae7

Exact capacity, attaining fair output reference, and maximum conditional
variance for the binary symmetric channel with flip probability one quarter. -/
theorem quarterFlip_capacity_variance :
    channelCapacity quarterFlipChannel = 1 - Real.binEntropy (1/4) / Real.log 2 ∧
      mutualInformation (channelJoint fairCoin quarterFlipChannel) = channelCapacity quarterFlipChannel ∧
      fairCoin.bind quarterFlipChannel = fairCoin ∧
      referenceVarianceMaximum quarterFlipChannel fairCoin = (3/16) * (Real.logb 2 3)^2 := by
  obtain ⟨hcap,hfair⟩ := binaryFlip_capacity (1/4) quarter_le_one
  have harg : ((1/4 : ℝ≥0) : ℝ) = 1/4 := by norm_num
  rw [harg] at hcap
  refine ⟨hcap, hfair, quarterFlip_fair_output, le_antisymm ?_ ?_⟩
  · exact Finset.sup'_le _ _ fun x _ => (quarterFlip_rowVariance x).le
  · rw [← quarterFlip_rowVariance false]
    exact referenceRowVariance_le_maximum _ _ false

end

end MathLibrary.InformationTheory.ChannelCoding
