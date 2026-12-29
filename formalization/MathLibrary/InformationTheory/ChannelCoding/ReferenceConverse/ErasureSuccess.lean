import MathLibrary.InformationTheory.ChannelCoding.ReferenceConverse.ReferenceBound
import MathLibrary.InformationTheory.ChannelCoding.FiniteModel.ErasureDensity
import MathLibrary.InformationTheory.ChannelCoding.RandomBound.LikelihoodBound
import MathLibrary.InformationTheory.BernoulliBinomialCounts

/-!
# An exact binomial success bound for the half-erasure channel
-/

open scoped BigOperators ENNReal NNReal
open Classical Set

namespace MathLibrary.InformationTheory.ChannelCoding

open BlockCoding PrefixCoding.ArithmeticCoding

noncomputable section

private theorem half_le_one : (1/2 : ℝ≥0) ≤ 1 := by
  exact_mod_cast (show (1/2 : ℝ) ≤ 1 by norm_num)

private theorem half_pos : 0 < (1/2 : ℝ≥0) := by
  exact_mod_cast (show (0 : ℝ) < 1/2 by norm_num)

private theorem half_lt_one : (1/2 : ℝ≥0) < 1 := by
  exact_mod_cast (show (1/2 : ℝ) < 1 by norm_num)

def halfErasureChannel : Bool → PMF (Option Bool) :=
  erasureChannel (1/2) half_le_one

def halfErasureReference : PMF (Option Bool) :=
  fairCoin.bind halfErasureChannel

theorem halfErasure_reference_masses :
    halfErasureReference none = (1/2 : ℝ≥0∞) ∧
      ∀ b, halfErasureReference (some b) = (1/4 : ℝ≥0∞) := by
  constructor
  · rw [halfErasureReference, ← channelJoint_snd, halfErasureChannel, erasureChannel_output_none]
    norm_num
  · intro b
    rw [halfErasureReference, ← channelJoint_snd, halfErasureChannel,
      erasureChannel_output_some, fairCoin_mass]
    norm_num
    rw [← ENNReal.mul_inv (a := 2) (b := 2) (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num

theorem halfErasureReference_optimal :
    CoversChannelOutput halfErasureChannel halfErasureReference ∧
      channelInformationRadius halfErasureChannel halfErasureReference =
        ENNReal.ofReal (channelCapacity halfErasureChannel) := by
  have hI : mutualInformation (channelJoint fairCoin halfErasureChannel) = 1 - ((1/2 : ℝ≥0) : ℝ) := by
    rw [halfErasureChannel, (erasureChannel_information (1/2) half_le_one fairCoin).2,
      fairCoin_entropy, mul_one]
  have hC : channelCapacity halfErasureChannel = 1 - ((1/2 : ℝ≥0) : ℝ) :=
    (binaryErasureChannel_capacity (1/2) half_le_one).1
  have hopt := hI.trans hC.symm
  exact ⟨optimal_output_covers fairCoin halfErasureChannel hopt,
    (channel_capacity_information_radius fairCoin halfErasureChannel hopt).1⟩

private def sendIfVisible (b visible : Bool) : Option Bool :=
  if visible then some b else none

private theorem halfErasure_row_from_coin (b : Bool) :
    (PMF.bernoulli (1/2) half_le_one).map (sendIfVisible b) = halfErasureChannel b := by
  apply PMF.ext
  intro y
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  cases y with
  | none =>
    rw [halfErasureChannel, erasureChannel_none_mass]
    norm_num [sendIfVisible, PMF.bernoulli_apply]
    simp
  | some y =>
    rw [halfErasureChannel, erasureChannel_some_mass]
    by_cases hy : y = b <;> simp [sendIfVisible, PMF.bernoulli_apply, hy]

private def emitWord {n : ℕ} (x visible : Fin n → Bool) : Fin n → Option Bool :=
  fun i => sendIfVisible (x i) (visible i)

theorem halfErasure_block_from_coins {n : ℕ} (x : Fin n → Bool) :
    (iidLaw (PMF.bernoulli (1/2) half_le_one) n).map (emitWord x) = blockRows halfErasureChannel x := by
  let P := PMF.bernoulli (1/2) half_le_one
  apply PMF.ext
  intro y
  have hs : (emitWord x) ⁻¹' {y} = {w | ∀ i, w i ∈ (sendIfVisible (x i)) ⁻¹' {y i}} := by
    ext w
    simp only [mem_preimage, mem_singleton_iff, mem_setOf_eq]
    exact funext_iff
  have hreal : (((iidLaw P n).map (emitWord x)) y).toReal =
      (blockRows halfErasureChannel x y).toReal := by
    rw [← eventProb_singleton ((iidLaw P n).map (emitWord x)), eventProb_map_event, hs,
      eventProb_iid_coordinates P n, blockRows_mass_real]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← eventProb_map_event, eventProb_singleton, halfErasure_row_from_coin]
  exact le_antisymm
    ((ENNReal.toReal_le_toReal (((iidLaw P n).map (emitWord x)).apply_ne_top _)
      ((blockRows halfErasureChannel x).apply_ne_top _)).1 hreal.le)
    ((ENNReal.toReal_le_toReal ((blockRows halfErasureChannel x).apply_ne_top _)
      (((iidLaw P n).map (emitWord x)).apply_ne_top _)).1 hreal.ge)

theorem halfErasure_reference_density_count {n : ℕ} (x visible : Fin n → Bool) :
    referenceWordDensity halfErasureChannel halfErasureReference x (emitWord x visible) =
      (((bernoulliSuccesses visible : ℕ) : ℝ) : WithBot ℝ) := by
  have hcell (i : Fin n) : referenceDensity (halfErasureChannel (x i)) halfErasureReference
      (emitWord x visible i) = (((if visible i then 1 else 0) : ℝ) : WithBot ℝ) := by
    change bitDensity fairCoin (erasureChannel (1/2) half_le_one) (x i) (sendIfVisible (x i) (visible i)) = _
    cases visible i
    · simp only [sendIfVisible, Bool.false_eq_true, if_false, WithBot.coe_zero]
      exact erasure_bitDensity_none fairCoin _ half_le_one half_pos _
    · simp only [sendIfVisible, if_true]
      have hpos : fairCoin (x i) ≠ 0 := by rw [fairCoin_mass]; norm_num
      rw [erasure_bitDensity_visible fairCoin _ half_le_one half_lt_one _ hpos,
        fairCoin_mass, ENNReal.coe_toReal]
      norm_num [Real.logb_self_eq_one]
  change (∑ i, referenceDensity (halfErasureChannel (x i)) halfErasureReference
    (emitWord x visible i)) = _
  simp_rw [hcell, bernoulliSuccesses_cast]
  let coeMap : ℝ →+ WithBot ℝ :=
    { toFun := fun x => x, map_zero' := rfl, map_add' := fun a b => WithBot.coe_add a b }
  exact (map_sum coeMap _ _).symm

theorem halfErasure_reference_upper_tail {n : ℕ} (x : Fin n → Bool) (k : ℕ) :
    eventProb (blockRows halfErasureChannel x)
      {y | ((k : ℝ) : WithBot ℝ) < referenceWordDensity halfErasureChannel halfErasureReference x y} =
      ∑ j : Fin (n+1), if k+1 ≤ j.val then
        (1/2:ℝ)^j.val * (1-(1/2:ℝ))^(n-j.val) * (n.choose j.val : ℝ) else 0 := by
  rw [← halfErasure_block_from_coins x, eventProb_map_event]
  have hs : (emitWord x) ⁻¹' {y | ((k : ℝ) : WithBot ℝ) <
      referenceWordDensity halfErasureChannel halfErasureReference x y} =
      {w | k+1 ≤ bernoulliSuccesses w} := by
    ext w
    simp only [mem_preimage, mem_setOf_eq, halfErasure_reference_density_count,
      WithBot.coe_lt_coe, Nat.cast_lt]
    omega
  rw [hs]
  change eventProb (independentBernoulliLaw n (1/2) half_le_one) {w | k+1 ≤ bernoulliSuccesses w} = _
  rw [eventProb, independentBernoulliLaw_integer_tail]
  norm_num

theorem halfErasure_twenty_reference_tail (x : Fin 20 → Bool) :
    eventProb (blockRows halfErasureChannel x)
      {y | ((14:ℝ) : WithBot ℝ) < referenceWordDensity halfErasureChannel halfErasureReference x y} =
        21700/1048576 := by
  refine (halfErasure_reference_upper_tail x 14).trans ?_
  let f (j : ℕ) : ℝ := (1/2:ℝ)^j * (1-(1/2:ℝ))^(20-j) * (((20 : ℕ).choose j) : ℝ)
  change (∑ j : Fin 21, if 15 ≤ j.val then f j.val else 0) = _
  rw [Fin.sum_univ_eq_sum_range (fun j => if 15 ≤ j then f j else 0), ← Finset.sum_filter]
  have hs : (Finset.range 21).filter (fun j => 15 ≤ j) = {15, 16, 17, 18, 19, 20} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hs]
  have h15 : (20 : ℕ).choose 15 = 15504 := by decide
  have h16 : (20 : ℕ).choose 16 = 4845 := by decide
  have h17 : (20 : ℕ).choose 17 = 1140 := by decide
  have h18 : (20 : ℕ).choose 18 = 190 := by decide
  have h19 : (20 : ℕ).choose 19 = 20 := by decide
  have h20 : (20 : ℕ).choose 20 = 1 := by decide
  norm_num [Finset.sum_insert, f, h15, h16, h17, h18, h19, h20]

/-- Math Workspace anchor: #h-16a3787d5ac4c306

The exact binomial tail and common reference budget for arbitrary twenty-use
codes on the half-erasure channel. -/
theorem halfErasure_success_exercise (C : ChannelCode Bool (Option Bool) 20 (2^16)) :
    C.successProbability halfErasureChannel ≤ 21700/1048576 + 1/4 ∧
      (27065/100000 : ℝ) < 21700/1048576 + 1/4 ∧
      (21700/1048576 + 1/4 : ℝ) < 27075/100000 := by
  have h := C.reference_success_bound halfErasureChannel halfErasureReference
    halfErasureReference_optimal.1 14
  have hh (m : Fin (2^16)) : eventProb (C.outputLaw halfErasureChannel m)
        {y | ((14:ℝ):WithBot ℝ) < referenceWordDensity halfErasureChannel
          halfErasureReference (C.encode m) y} = 21700/1048576 :=
    halfErasure_twenty_reference_tail (C.encode m)
  simp only [hh, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat] at h
  norm_num [Real.rpow_ofNat] at h
  refine ⟨?_, by norm_num, by norm_num⟩
  exact h.trans (by norm_num)

end

end MathLibrary.InformationTheory.ChannelCoding
