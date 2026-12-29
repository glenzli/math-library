import MathLibrary.InformationTheory.ChannelCoding.RandomBound.RandomTable
import MathLibrary.InformationTheory.ChannelCoding.FiniteModel.ErasureDensity
import MathLibrary.InformationTheory.BlockCoding.RandomCoding.Typical
import MathLibrary.InformationTheory.BernoulliBinomialCounts
import MathLibrary.InformationTheory.RateDistortion.Binary.ErrorModel

/-!
# The four-use binary erasure-channel threshold bound
-/

open scoped BigOperators ENNReal NNReal
open Classical Set

namespace MathLibrary.InformationTheory.ChannelCoding

open BlockCoding PrefixCoding.ArithmeticCoding RateDistortion

noncomputable section

private theorem same_event_on_support {δ : Type*} (P : PMF δ) (s t : Set δ)
    (h : ∀ z ∈ P.support, z ∈ s ↔ z ∈ t) : eventProb P s = eventProb P t := by
  rw [eventProb, eventProb]
  congr 1
  refine P.toOuterMeasure_apply_eq_of_inter_support_eq ?_
  ext z
  constructor
  · exact fun hz => ⟨(h z hz.2).1 hz.1, hz.2⟩
  · exact fun hz => ⟨(h z hz.2).2 hz.1, hz.2⟩

theorem iidLaw_map_coordinatewise {σ τ : Type*} [Fintype σ] [Fintype τ]
    (P : PMF σ) (f : σ → τ) (n : ℕ) :
    (iidLaw P n).map (fun w i => f (w i)) = iidLaw (P.map f) n := by
  apply PMF.ext
  intro y
  let F := fun w : Fin n → σ => fun i => f (w i)
  have hs : F ⁻¹' {y} = {w | ∀ i, w i ∈ f ⁻¹' {y i}} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq, F]
    exact funext_iff
  have h : (((iidLaw P n).map F) y).toReal = (iidLaw (P.map f) n y).toReal := by
    rw [← eventProb_singleton ((iidLaw P n).map F), eventProb_map_event,
      hs, eventProb_iid_coordinates, iidLaw_mass_real]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← eventProb_map_event, eventProb_singleton]
  exact le_antisymm
    ((ENNReal.toReal_le_toReal (((iidLaw P n).map F).apply_ne_top _) ((iidLaw (P.map f) n).apply_ne_top _)).1 h.le)
    ((ENNReal.toReal_le_toReal ((iidLaw (P.map f) n).apply_ne_top _) (((iidLaw P n).map F).apply_ne_top _)).1 h.ge)

theorem block_joint_from_independent_pairs {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (W : α → PMF β) (n : ℕ) :
    (iidLaw (channelJoint p W) n).map (splitWords α β n) =
      channelJoint (iidLaw p n) (blockRows W) := by
  apply PMF.ext
  intro xy
  let e := splitWords α β n
  change ((iidLaw (channelJoint p W) n).map e) xy = _
  rw [PMF.map_apply, tsum_eq_single (e.symm xy)]
  · rw [if_pos (e.apply_symm_apply xy).symm, channelJoint_mass, iidLaw_mass, iidLaw_mass,
      blockRows_mass, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => channelJoint_mass p W (xy.1 i) (xy.2 i)
  · intro z hz
    have hn : xy ≠ e z := fun h => hz (e.injective (h ▸ (e.apply_symm_apply xy).symm))
    rw [if_neg hn]

private theorem quarter_le_one : (1/4 : ℝ≥0) ≤ 1 := by
  exact_mod_cast (show (1/4 : ℝ) ≤ 1 by norm_num)

private theorem three_quarters_le_one : (3/4 : ℝ≥0) ≤ 1 := by
  exact_mod_cast (show (3/4 : ℝ) ≤ 1 by norm_num)

def erasureQuarterChannel : Bool → PMF (Option Bool) := erasureChannel (1/4 : ℝ≥0) quarter_le_one

private theorem visible_coin_law :
    (channelJoint fairCoin erasureQuarterChannel).map (fun z => z.2.isSome) =
      PMF.bernoulli (3/4 : ℝ≥0) three_quarters_le_one := by
  apply bool_pmf_ext_true
  have hm : (channelJoint fairCoin erasureQuarterChannel).map (fun z => z.2.isSome) =
      ((channelJoint fairCoin erasureQuarterChannel).map Prod.snd).map Option.isSome :=
    (PMF.map_comp (Prod.snd : Bool × Option Bool → Option Bool)
      (channelJoint fairCoin erasureQuarterChannel) Option.isSome).symm
  rw [hm, PMF.map_apply, tsum_fintype, Fintype.sum_option]
  simp only [Option.isSome_none, Bool.true_eq_false, if_false, zero_add, Option.isSome_some, if_true]
  unfold erasureQuarterChannel
  simp_rw [erasureChannel_output_some, ← Finset.sum_mul]
  have hs : ∑ b, fairCoin b = 1 := by simpa only [tsum_fintype] using fairCoin.tsum_coe
  rw [hs, one_mul, ENNReal.coe_toReal]
  simp [PMF.bernoulli_apply]
  norm_num

private theorem fair_erasure_letter_density (z : Bool × Option Bool)
    (hz : channelJoint fairCoin erasureQuarterChannel z ≠ 0) :
    bitDensity fairCoin erasureQuarterChannel z.1 z.2 =
      (((if z.2.isSome then 1 else 0) : ℝ) : WithBot ℝ) := by
  rcases z with ⟨x, _ | y⟩
  · change bitDensity fairCoin erasureQuarterChannel x none = _
    have hp : (0 : ℝ≥0) < 1/4 := by exact_mod_cast (show (0 : ℝ) < 1/4 by norm_num)
    rw [erasureQuarterChannel, erasure_bitDensity_none fairCoin (1/4) quarter_le_one hp]
    rfl
  · by_cases hy : y = x
    · subst y
      have hf : fairCoin x ≠ 0 := by rw [fairCoin_mass]; norm_num
      have hl : (1/4 : ℝ≥0) < 1 := by exact_mod_cast (show (1/4 : ℝ) < 1 by norm_num)
      change bitDensity fairCoin erasureQuarterChannel x (some x) = ((1 : ℝ) : WithBot ℝ)
      rw [erasureQuarterChannel, erasure_bitDensity_visible fairCoin (1/4) quarter_le_one hl x hf,
        fairCoin_mass, ENNReal.coe_toReal]
      norm_num [Real.logb_self_eq_one]
    · have he : channelJoint fairCoin erasureQuarterChannel (x,some y) = 0 := by
        rw [channelJoint_mass, erasureQuarterChannel, erasureChannel_some_mass, if_neg hy, mul_zero]
      exact (hz he).elim

private theorem fair_erasure_count (n : ℕ) (w : Fin n → Bool × Option Bool)
    (hw : w ∈ (iidLaw (channelJoint fairCoin erasureQuarterChannel) n).support) :
    wordBitDensity fairCoin erasureQuarterChannel ((splitWords _ _ n w).1) ((splitWords _ _ n w).2) =
      (((bernoulliSuccesses (fun i => (w i).2.isSome) : ℕ) : ℝ) : WithBot ℝ) := by
  rw [PMF.mem_support_iff, iidLaw_mass, Finset.prod_ne_zero_iff] at hw
  change (∑ i, bitDensity fairCoin erasureQuarterChannel (w i).1 (w i).2) = _
  have he (i : Fin n) := fair_erasure_letter_density (w i) (hw i (Finset.mem_univ i))
  simp_rw [he, bernoulliSuccesses_cast]
  let coeMap : ℝ →+ WithBot ℝ :=
    { toFun := fun x => x, map_zero' := rfl, map_add' := fun a b => WithBot.coe_add a b }
  exact (map_sum coeMap _ _).symm

theorem fair_erasure_visibility_law (n : ℕ) :
    (iidLaw (channelJoint fairCoin erasureQuarterChannel) n).map
      (fun w i => (w i).2.isSome) = independentBernoulliLaw n (3/4 : ℝ≥0) three_quarters_le_one := by
  calc
    _ = iidLaw ((channelJoint fairCoin erasureQuarterChannel).map (fun z => z.2.isSome)) n :=
      iidLaw_map_coordinatewise (channelJoint fairCoin erasureQuarterChannel) (fun z => z.2.isSome) n
    _ = _ := by rw [visible_coin_law]; rfl

private theorem four_visible_upper_tail :
    eventProb (independentBernoulliLaw 4 (3/4 : ℝ≥0) three_quarters_le_one)
      {w | 3 ≤ bernoulliSuccesses w} = 189/256 := by
  rw [eventProb, independentBernoulliLaw_integer_tail]
  norm_num [Fin.sum_univ_succ, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]

theorem four_erasure_true_word_miss :
    trueWordMiss fairCoin erasureQuarterChannel 4 2 = 67/256 := by
  let P := iidLaw (channelJoint fairCoin erasureQuarterChannel) 4
  let e := splitWords Bool (Option Bool) 4
  have hm : eventProb P (e ⁻¹' {z | wordBitDensity fairCoin erasureQuarterChannel z.1 z.2 ≤ (2 : WithBot ℝ)}) =
      eventProb P {w | ¬ 3 ≤ bernoulliSuccesses (fun i => (w i).2.isSome)} := by
    refine same_event_on_support P _ _ (fun w hw => ?_)
    simp only [Set.mem_preimage, Set.mem_setOf_eq, e, fair_erasure_count 4 w hw]
    change (((bernoulliSuccesses (fun i => (w i).2.isSome) : ℕ) : ℝ) : WithBot ℝ) ≤
      (((2 : ℕ) : ℝ) : WithBot ℝ) ↔ ¬ 3 ≤ bernoulliSuccesses (fun i => (w i).2.isSome)
    rw [WithBot.coe_le_coe, Nat.cast_le]
    omega
  change eventProb (channelJoint (iidLaw fairCoin 4) (blockRows erasureQuarterChannel))
    {z | wordBitDensity fairCoin erasureQuarterChannel z.1 z.2 ≤ (2 : WithBot ℝ)} = _
  rw [← block_joint_from_independent_pairs fairCoin erasureQuarterChannel 4,
    eventProb_map_event, hm]
  change eventProb P ((fun w i => (w i).2.isSome) ⁻¹' {w | ¬ 3 ≤ bernoulliSuccesses w}) = _
  rw [← eventProb_map_event, fair_erasure_visibility_law]
  rw [show {w : Fin 4 → Bool | ¬ 3 ≤ bernoulliSuccesses w} = {w | 3 ≤ bernoulliSuccesses w}ᶜ by rfl,
    eventProb_compl, four_visible_upper_tail]
  norm_num

private def countFour (b : Fin 4 → Bool) : Fin 5 :=
  ⟨bernoulliSuccesses b, by
    have h : (∑ i : Fin 4, if b i then (1 : ℕ) else 0) ≤ ∑ _i : Fin 4, (1 : ℕ) :=
      Finset.sum_le_sum (fun i _ => by split <;> omega)
    simpa [bernoulliSuccesses] using (Nat.lt_succ_of_le h)⟩

theorem four_erasure_count_binomial :
    (iidLaw (channelJoint fairCoin erasureQuarterChannel) 4).map
      (fun w => countFour (fun i => (w i).2.isSome)) = PMF.binomial (3/4 : ℝ≥0) three_quarters_le_one 4 := by
  change (iidLaw (channelJoint fairCoin erasureQuarterChannel) 4).map
    (countFour ∘ fun w i => (w i).2.isSome) = _
  rw [← PMF.map_comp, fair_erasure_visibility_law 4]
  exact independentBernoulliLaw_count_binomial 4 (3/4) three_quarters_le_one

/-- Math Workspace anchor: #h-7aafd4b49685dfad

A fair input on the four-use quarter-erasure channel has the stated
binomial true-word information density and both exact contributions to
the finite random-codebook bound.
-/
theorem four_erasure_threshold_exercise :
    trueWordMiss fairCoin erasureQuarterChannel 4 2 = 67/256 ∧
      ((2 : ℝ) - 1) * 2 ^ (-(2 : ℝ)) = 1/4 ∧
      trueWordMiss fairCoin erasureQuarterChannel 4 2 + ((2 : ℝ) - 1) * 2 ^ (-(2 : ℝ)) = 131/256 := by
  have hr : ((2 : ℝ) - 1) * 2 ^ (-(2 : ℝ)) = 1/4 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Real.rpow_ofNat]
  exact ⟨four_erasure_true_word_miss, hr, by rw [four_erasure_true_word_miss, hr]; norm_num⟩

end

end MathLibrary.InformationTheory.ChannelCoding
