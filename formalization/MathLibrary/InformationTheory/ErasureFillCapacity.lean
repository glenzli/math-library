import MathLibrary.InformationTheory.ChannelMutualInformation
import MathLibrary.InformationTheory.FiniteErasureChannel

/-! Fill only the erased label, preserving every visible input label. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal NNReal Classical

noncomputable section

variable {α : Type*}

/-- On erasure draw from `r`; otherwise output the visible label unchanged. -/
def fillErasure (r : PMF α) : Option α → PMF α
  | none => r
  | some x => PMF.pure x

/-- The composed row is the mixture of the replacement PMF and the unchanged visible label. -/
theorem fillErasure_composed_mass [Fintype α] (r : PMF α) (e : ℝ≥0) (he : e ≤ 1) (x z : α) :
    channelCompose (erasureChannel e he) (fillErasure r) x z =
      (e : ℝ≥0∞) * r z + ((1 - e : ℝ≥0) : ℝ≥0∞) * PMF.pure x z := by
  rw [channelCompose_mass, Fintype.sum_option, erasureChannel_none_mass]
  change (e : ℝ≥0∞) * r z + (∑ y : α, erasureChannel e he x (some y) * PMF.pure y z) = _
  rw [Finset.sum_eq_single x]
  · rw [erasureChannel_some_mass, if_pos rfl]
  · intro y _ hy
    rw [erasureChannel_some_mass, if_neg hy, zero_mul]
  · simp

private theorem bool_output_entropy_le_one (p : PMF Bool) : entropy p ≤ 1 := by
  have h := (entropy_support_upper_bounds p).1.trans (entropy_support_upper_bounds p).2
  rw [Fintype.card_bool] at h
  simpa [Real.logb_self_eq_one (show 1 < (2 : ℝ) by norm_num)] using h

/-- The replacement stage alone can transmit one bit by using its two visible input labels. -/
theorem fillErasure_bit_capacity (r : PMF Bool) : channelCapacity (fillErasure r) = 1 := by
  let p := fairCoin.map some
  have hOut : p.bind (fillErasure r) = fairCoin := by
    change (fairCoin.map some).bind (fillErasure r) = fairCoin
    rw [PMF.bind_map]
    exact PMF.bind_pure fairCoin
  have hn : p none = 0 := by simp [p, PMF.map_apply]
  have hVisible (y : Bool) : entropy (fillErasure r (some y)) = 0 :=
    (entropy_eq_zero_iff _).2 ⟨y, PMF.pure_apply_self y⟩
  have hI : mutualInformation (channelJoint p (fillErasure r)) = 1 := by
    rw [channel_mutualInformation_rows, hOut, fairCoin_entropy, Fintype.sum_option, hn,
      ENNReal.toReal_zero, zero_mul, zero_add]
    simp only [hVisible, mul_zero, Finset.sum_const_zero, sub_zero]
  rw [channelCapacity_eq_of_maximizer _ p]
  · exact hI
  · intro μ
    rw [hI]
    exact ((mutualInformation_le_min_entropy _).trans (min_le_right _ _)).trans (bool_output_entropy_le_one _)

/-- A bit is flipped independently with probability `t`. -/
def binaryFlipChannel (t : ℝ≥0) (ht : t ≤ 1) (x : Bool) : PMF Bool :=
  (PMF.bernoulli t ht).map fun flip => if flip then !x else x

theorem binaryFlipChannel_row_mass (t : ℝ≥0) (ht : t ≤ 1) (x z : Bool) :
    binaryFlipChannel t ht x z = if z = x then ((1 - t : ℝ≥0) : ℝ≥0∞) else (t : ℝ≥0∞) := by
  rw [binaryFlipChannel, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  cases x <;> cases z <;> simp

private theorem half_erasure_le_one (e : ℝ≥0) (he : e ≤ 1) : e / 2 ≤ 1 :=
  (div_le_self (zero_le e) (by norm_num : (1 : ℝ≥0) ≤ 2)).trans he

/-- A fair fill after erasure has exactly the bit-flip channel with flip probability `e/2`. -/
theorem fairFillErasure_channel (e : ℝ≥0) (he : e ≤ 1) :
    channelCompose (erasureChannel e he) (fillErasure fairCoin) = binaryFlipChannel (e / 2) (half_erasure_le_one e he) := by
  have h₀ : (↑e : ℝ≥0∞) * ((↑(1 / 2 : ℝ≥0)) : ℝ≥0∞) = ((↑(e / 2 : ℝ≥0)) : ℝ≥0∞) := by
    rw [← ENNReal.coe_mul, mul_one_div]
  have h₁ : e / 2 + (1 - e) = (1 - e / 2 : ℝ≥0) := by
    apply NNReal.eq
    rw [NNReal.coe_add, NNReal.coe_sub he, NNReal.coe_sub (half_erasure_le_one e he),
      NNReal.coe_one, NNReal.coe_div, NNReal.coe_ofNat]
    ring
  funext x
  apply PMF.ext
  intro z
  rw [fillErasure_composed_mass, binaryFlipChannel_row_mass, fairCoin_mass, h₀, PMF.pure_apply]
  by_cases h : z = x
  · rw [if_pos h, if_pos h, mul_one, ← ENNReal.coe_add, h₁]
  · rw [if_neg h, if_neg h, mul_zero, add_zero]

private theorem binaryFlip_entropy (t : ℝ≥0) (ht : t ≤ 1) (x : Bool) :
    entropy (binaryFlipChannel t ht x) = Real.binEntropy (t : ℝ) / Real.log 2 := by
  have hi : Function.Injective fun b : Bool => if b then !x else x := by
    intro a b hab
    cases a <;> cases b <;> cases x <;> simp_all
  rw [binaryFlipChannel, (entropy_map_le_and_eq_iff _ _).2.2 hi.injOn, entropy_bernoulli]

private theorem binaryFlip_fair_output (t : ℝ≥0) (ht : t ≤ 1) :
    fairCoin.bind (binaryFlipChannel t ht) = fairCoin := by
  have ht' : ((↑(1 - t : ℝ≥0)) : ℝ≥0∞) + (↑t : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_add, tsub_add_cancel_of_le ht, ENNReal.coe_one]
  apply PMF.ext
  intro z
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [fairCoin_mass, binaryFlipChannel_row_mass]
  cases z
  · rw [if_neg (by decide : false ≠ true), if_pos rfl, ← mul_add, add_comm (↑t : ℝ≥0∞), ht', mul_one]
  · rw [if_pos rfl, if_neg (by decide : true ≠ false), ← mul_add, ht', mul_one]

private theorem binaryFlip_information (p : PMF Bool) (t : ℝ≥0) (ht : t ≤ 1) :
    mutualInformation (channelJoint p (binaryFlipChannel t ht)) =
      entropy (p.bind (binaryFlipChannel t ht)) - Real.binEntropy (t : ℝ) / Real.log 2 := by
  rw [channel_mutualInformation_rows]
  simp only [binaryFlip_entropy, ← Finset.sum_mul, sum_mass_toReal, one_mul]

/-- A fair input achieves the bit-flip channel's one-minus-row-entropy capacity. -/
theorem binaryFlip_capacity (t : ℝ≥0) (ht : t ≤ 1) :
    channelCapacity (binaryFlipChannel t ht) = 1 - Real.binEntropy (t : ℝ) / Real.log 2 ∧
      mutualInformation (channelJoint fairCoin (binaryFlipChannel t ht)) = channelCapacity (binaryFlipChannel t ht) := by
  have hf : mutualInformation (channelJoint fairCoin (binaryFlipChannel t ht)) =
      1 - Real.binEntropy (t : ℝ) / Real.log 2 := by
    rw [binaryFlip_information, binaryFlip_fair_output, fairCoin_entropy]
  have hcap : channelCapacity (binaryFlipChannel t ht) = mutualInformation (channelJoint fairCoin (binaryFlipChannel t ht)) := by
    apply channelCapacity_eq_of_maximizer
    intro q
    rw [binaryFlip_information, hf]
    exact sub_le_sub_right (bool_output_entropy_le_one _) _
  exact ⟨hcap.trans hf, hcap.symm⟩

/-- The capacities of erasure, fair replacement alone, and their cascade. -/
theorem fairFillErasure_capacities (e : ℝ≥0) (he : e ≤ 1) :
    channelCapacity (erasureChannel e he : Bool → PMF (Option Bool)) = 1 - (e : ℝ) ∧
      channelCapacity (fillErasure fairCoin) = 1 ∧
      channelCapacity (channelCompose (erasureChannel e he) (fillErasure fairCoin)) =
        1 - Real.binEntropy ((e : ℝ) / 2) / Real.log 2 := by
  refine ⟨(binaryErasureChannel_capacity e he).1, fillErasure_bit_capacity fairCoin, ?_⟩
  rw [fairFillErasure_channel, (binaryFlip_capacity (e / 2) (half_erasure_le_one e he)).1]
  rfl

/-- Under a fair prior the observed zero and the erased symbol both lead to final zero.
Their source posteriors disagree, giving strict loss at every interior erasure rate. -/
theorem fairFillErasure_capacity_strict (e : ℝ≥0) (he : e ≤ 1) (he₀ : 0 < e) (he₁ : e < 1) :
    channelCapacity (channelCompose (erasureChannel e he) (fillErasure fairCoin)) <
      channelCapacity (erasureChannel e he : Bool → PMF (Option Bool)) := by
  let W : Bool → PMF (Option Bool) := erasureChannel e he
  let V := fillErasure fairCoin
  let q := fairCoin.bind W
  have hCW : channelCapacity W = mutualInformation (channelJoint fairCoin W) := by
    have hi := (erasureChannel_information e he fairCoin).2
    rw [fairCoin_entropy, mul_one] at hi
    exact (binaryErasureChannel_capacity e he).1.trans hi.symm
  have hCU : channelCapacity (channelCompose W V) = mutualInformation (channelJoint fairCoin (channelCompose W V)) := by
    change channelCapacity (channelCompose (erasureChannel e he) (fillErasure fairCoin)) = _
    rw [fairFillErasure_channel, ← (binaryFlip_capacity (e / 2) (half_erasure_le_one e he)).2]
  have hle := (channelCompose_information_by_KL fairCoin W V).1
  rw [hCU, hCW]
  apply lt_of_le_of_ne hle
  intro heq
  have hcols := (channelCompose_information_eq_iff_posteriors fairCoin W V).1 heq
  have hVisible : q (some false) ≠ 0 := by
    change fairCoin.bind (erasureChannel e he) (some false) ≠ 0
    rw [← channelJoint_snd, erasureChannel_output_some, fairCoin_mass]
    exact mul_ne_zero (ENNReal.coe_ne_zero.mpr (by norm_num))
      (ENNReal.coe_ne_zero.mpr (tsub_pos_of_lt he₁).ne')
  have hErased : q none ≠ 0 := by
    change fairCoin.bind (erasureChannel e he) none ≠ 0
    rw [← channelJoint_snd, erasureChannel_output_none]
    exact ENNReal.coe_ne_zero.mpr he₀.ne'
  have hv : V (some false) false ≠ 0 := by simp [V, fillErasure]
  have hn : V none false ≠ 0 := by
    change fairCoin false ≠ 0
    rw [fairCoin_mass]
    exact ENNReal.coe_ne_zero.mpr (by norm_num)
  obtain ⟨hy₁, _, hs⟩ := hcols (some false) false (mul_ne_zero hVisible hv)
  obtain ⟨hy₂, _, ht⟩ := hcols none false (mul_ne_zero hErased hn)
  have h₀ := erasureChannel_visible_posterior e he fairCoin false hy₁
  have h₁ := erasureChannel_erased_posterior e he fairCoin hy₂
  have hbad : PMF.pure false = fairCoin := h₀.symm.trans (hs.trans (ht.symm.trans h₁))
  have hmass := congrArg (fun p : PMF Bool => p true) hbad
  change PMF.pure false true = fairCoin true at hmass
  rw [PMF.pure_apply_of_ne _ _ (by decide), fairCoin_mass] at hmass
  exact (ENNReal.coe_ne_zero.mpr (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)) hmass.symm

/-- Both endpoint rates attain the cascade bound. The composed capacities there are one and
zero bits. -/
theorem fairFillErasure_capacity_endpoints :
    let U₀ := channelCompose (erasureChannel 0 zero_le_one) (fillErasure fairCoin)
    let U₁ := channelCompose (erasureChannel 1 le_rfl) (fillErasure fairCoin)
    channelCapacity U₀ = 1 ∧ channelCapacity U₁ = 0 ∧
      channelCapacity U₀ = min (channelCapacity (erasureChannel 0 zero_le_one : Bool → PMF (Option Bool)))
        (channelCapacity (fillErasure fairCoin)) ∧
      channelCapacity U₁ = min (channelCapacity (erasureChannel 1 le_rfl : Bool → PMF (Option Bool)))
        (channelCapacity (fillErasure fairCoin)) := by
  dsimp only
  rw [(fairFillErasure_capacities 0 zero_le_one).2.2, (fairFillErasure_capacities 1 le_rfl).2.2,
    (binaryErasureChannel_capacity 0 zero_le_one).1, (binaryErasureChannel_capacity 1 le_rfl).1,
    fillErasure_bit_capacity]
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hhalf : Real.binEntropy (1 / 2 : ℝ) = Real.log 2 := by rw [one_div, Real.binEntropy_two_inv]
  norm_num [hhalf, hlog]

end

end MathLibrary.InformationTheory
