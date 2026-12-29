import MathLibrary.InformationTheory.ChannelCoding.Achievability.Expurgation
import MathLibrary.InformationTheory.ChannelCoding.RandomBound.ErasureExample
import MathLibrary.InformationTheory.FiniteChannelCapacity

/-!
# Positive rates below capacity, with vanishing average or maximum error
-/

open scoped BigOperators ENNReal Topology
open Classical Filter MeasureTheory ProbabilityTheory Set

namespace MathLibrary.InformationTheory.ChannelCoding

open BlockCoding PrefixCoding.ArithmeticCoding

noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β]

private theorem eventProb_supported_subset {σ : Type*} (P : PMF σ) (s t : Set σ)
    (h : ∀ x ∈ P.support, x ∈ s → x ∈ t) : eventProb P s ≤ eventProb P t := by
  have hfin : P.toOuterMeasure t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (outerMeasure_univ P ▸ P.toOuterMeasure.mono (subset_univ t))
  exact ENNReal.toReal_mono hfin (P.toOuterMeasure_mono (fun _ hx => h _ hx.2 hx.1))

private theorem true_word_density_on_support (p : PMF α) (W : α → PMF β) (n : ℕ)
    (w : Fin n → α × β) (hw : w ∈ (iidLaw (channelJoint p W) n).support) :
    wordBitDensity p W (splitWords α β n w).1 (splitWords α β n w).2 =
      ((∑ i, informationDensity p W (w i).1 (w i).2 : ℝ) : WithBot ℝ) := by
  rw [PMF.mem_support_iff, iidLaw_mass, Finset.prod_ne_zero_iff] at hw
  have hb (i : Fin n) :
      bitDensity p W (w i).1 (w i).2 = (informationDensity p W (w i).1 (w i).2 : WithBot ℝ) := by
    have hi := hw i (Finset.mem_univ i)
    have hcell : p (w i).1 * W (w i).1 (w i).2 ≠ 0 := by
      simpa only [← channelJoint_mass] using hi
    have hx : p (w i).1 ≠ 0 := fun hx => hcell (by rw [hx, zero_mul])
    have hy : W (w i).1 (w i).2 ≠ 0 := fun hy => hcell (by rw [hy, mul_zero])
    exact bitDensity_of_positive_cell p W _ _ hx hy
  change (∑ i, bitDensity p W (w i).1 (w i).2) = _
  simp_rw [hb]
  let coeMap : ℝ →+ WithBot ℝ :=
    { toFun := fun x => x, map_zero' := rfl, map_add' := fun a b => WithBot.coe_add a b }
  exact (map_sum coeMap _ _).symm

/-- Chebyshev bounds the true-word miss when the normalized threshold is
strictly below the test input's mutual information. -/
theorem true_word_miss_tends_zero (p : PMF α) (W : α → PMF β) (B : ℝ)
    (hB : B < mutualInformation (channelJoint p W)) :
    Tendsto (fun n : ℕ => trueWordMiss p W n ((n : ℝ) * B)) atTop (𝓝 0) := by
  letI : MeasurableSpace (α × β) := ⊤
  letI : MeasurableSingletonClass (α × β) := ⟨fun _ => trivial⟩
  let J := channelJoint p W
  let f (z : α × β) := informationDensity p W z.1 z.2
  let I := mutualInformation J
  let η := I - B
  have hη : 0 < η := sub_pos.mpr hB
  have hm : letterMean J f = I := informationDensity_mean p W
  have hlimit := iid_sample_mean_converges J f η hη
  refine squeeze_zero' (Eventually.of_forall fun _ => eventProb_nonneg _ _) ?_ hlimit
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  change eventProb (channelJoint (iidLaw p n) (blockRows W))
      {z | wordBitDensity p W z.1 z.2 ≤ (((n : ℝ) * B) : WithBot ℝ)} ≤ _
  rw [← block_joint_from_independent_pairs p W n, eventProb_map_event]
  refine eventProb_supported_subset _ _ _ (fun w hw h => ?_)
  change wordBitDensity p W (splitWords α β n w).1 (splitWords α β n w).2 ≤
      (((n : ℝ) * B) : WithBot ℝ) at h
  rw [true_word_density_on_support p W n w hw, ← WithBot.coe_mul, WithBot.coe_le_coe] at h
  change (∑ i, f (w i)) ≤ (n : ℝ) * B at h
  have he : sampleMean f w ≤ B := (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (by simpa [mul_comm] using h)
  change η ≤ |sampleMean f w - letterMean J f|
  rw [hm]
  exact (by linarith : η ≤ -(sampleMean f w - I)).trans (neg_le_abs _)

private def rateTableSize (n : ℕ) (R : ℝ) : ℕ :=
  ⌊(2 : ℝ) ^ ((n : ℝ) * R)⌋₊

private theorem rateTableSize_pos (n : ℕ) (R : ℝ) (hR : 0 ≤ R) : 0 < rateTableSize n R := by
  have hpow : (1 : ℝ) ≤ 2 ^ ((n : ℝ) * R) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (mul_nonneg (Nat.cast_nonneg n) hR)
  exact Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ _ by simpa only [Nat.cast_one] using hpow)

private theorem rateTableSize_rate (n : ℕ) (hn : 0 < n) (R : ℝ) (hR : 0 ≤ R) :
    R - 1 / n ≤ indexRate n (rateTableSize n R) ∧ indexRate n (rateTableSize n R) ≤ R := by
  let X := (2 : ℝ) ^ ((n : ℝ) * R)
  have hX : 0 < X := by dsimp [X]; positivity
  have hM : (0 : ℝ) < rateTableSize n R := Nat.cast_pos.mpr (rateTableSize_pos n R hR)
  have hFloor : (rateTableSize n R : ℝ) ≤ X := Nat.floor_le hX.le
  have hFloor' : X < (rateTableSize n R : ℝ) + 1 := Nat.lt_floor_add_one X
  have h1 : (1 : ℝ) ≤ rateTableSize n R := by exact_mod_cast (rateTableSize_pos n R hR)
  have hHalf : X / 2 ≤ (rateTableSize n R : ℝ) := by linarith
  have hl := (Real.logb_le_logb (b := 2) (by norm_num) (by positivity : 0 < X / 2) hM).mpr hHalf
  have hu := (Real.logb_le_logb (b := 2) (by norm_num) hM hX).mpr hFloor
  have hlogX : Real.logb 2 X = (n : ℝ) * R := Real.logb_rpow (by norm_num) (by norm_num)
  have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  rw [Real.logb_div hX.ne' (by norm_num), hlogX, hlog2] at hl
  rw [hlogX] at hu
  have hN : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  constructor
  · apply (le_div_iff₀ hN).mpr
    rwa [sub_mul, div_mul_cancel₀ _ hN.ne', mul_comm R]
  · exact (div_le_iff₀ hN).mpr (by rwa [mul_comm R])

private theorem false_candidate_term_tends_zero (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (2 : ℝ) ^ (-(n : ℝ) * δ)) atTop (𝓝 0) := by
  have hbase : (2 : ℝ) ^ (-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hδ)
  have he (n : ℕ) : (2 : ℝ) ^ (-(n : ℝ) * δ) = ((2 : ℝ) ^ (-δ)) ^ n := by
    rw [show -(n : ℝ) * δ = (-δ) * n by ring, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  simpa only [he] using tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ (2 : ℝ) ^ (-δ)) hbase

theorem reliable_average_below_information (p : PMF α) (W : α → PMF β) (R : ℝ)
    (hR : 0 < R) (hI : R < mutualInformation (channelJoint p W)) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ (M : ℕ) (hM : 0 < M) (C : ChannelCode α β n M),
      R - ε ≤ C.rate ∧ C.rate ≤ R ∧
      (letI : NeZero M := ⟨hM.ne'⟩; C.averageError W ≤ ε) := by
  let δ := (mutualInformation (channelJoint p W) - R) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hI)
  have hRI : R + δ < mutualInformation (channelJoint p W) := by dsimp [δ]; linarith
  have ht := (true_word_miss_tends_zero p W (R + δ) hRI).add (false_candidate_term_tends_zero δ hδ)
  rw [add_zero] at ht
  have hεn := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually (gt_mem_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop (1 : ℕ)).and
    ((ht.eventually (gt_mem_nhds hε)).and hεn))
  refine ⟨N, fun n hnN => ?_⟩
  obtain ⟨hn, hErr, hRate⟩ := hN n hnN
  let M := rateTableSize n R
  have hM : 0 < M := rateTableSize_pos n R hR.le
  letI : NeZero M := ⟨hM.ne'⟩
  let a := (n : ℝ) * (R + δ)
  obtain ⟨T, hT⟩ := threshold_random_code_exists p W a (⟨0,hM⟩ : Fin M)
  let C := thresholdCode p W a T ⟨0,hM⟩
  obtain ⟨hlo, hhi⟩ := rateTableSize_rate n hn R hR.le
  refine ⟨M,hM,C,by exact (show R - ε ≤ R - 1 / n by linarith).trans hlo, hhi, ?_⟩
  have hMle : (M : ℝ) - 1 ≤ (2 : ℝ) ^ ((n : ℝ) * R) :=
    (sub_le_self _ zero_le_one).trans (Nat.floor_le (by positivity))
  have hrp : (2 : ℝ) ^ ((n : ℝ) * R) * 2 ^ (-a) = 2 ^ (-(n : ℝ) * δ) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    dsimp [a]
    congr 1
    ring
  have hWrong := mul_le_mul_of_nonneg_right hMle (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-a))
  rw [hrp] at hWrong
  exact (hT.trans (add_le_add le_rfl hWrong)).trans hErr.le

/-- Math Workspace anchor: #h-619d1a98ac4b7461

Every positive rate below capacity is approximated at all sufficiently
large block lengths, with arbitrarily small average or maximum block error.
-/
theorem finite_channel_achievable_below_capacity [Nonempty α] (W : α → PMF β)
    (R : ℝ) (hR : 0 < R) (hC : R < channelCapacity W) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      (∃ (M : ℕ) (hM : 0 < M) (C : ChannelCode α β n M), R - ε ≤ C.rate ∧ C.rate ≤ R ∧
        (letI : NeZero M := ⟨hM.ne'⟩; C.averageError W ≤ ε)) ∧
      (∃ (K : ℕ) (C : ChannelCode α β n K), 0 < K ∧ R - ε ≤ C.rate ∧ C.rate ≤ R ∧
        ∀ m, C.messageError W m ≤ ε) := by
  obtain ⟨p, hp⟩ := channelCapacity_attained W
  have hI : R < mutualInformation (channelJoint p W) := hp ▸ hC
  obtain ⟨N, hN⟩ := reliable_average_below_information p W R hR hI (ε/2) (half_pos hε)
  have hRate := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨N', hN'⟩ := eventually_atTop.mp ((eventually_ge_atTop (1 : ℕ)).and hRate)
  refine ⟨max N N', fun n hn => ?_⟩
  obtain ⟨M,hM,C,hlo,hhi,hErr⟩ := hN n ((le_max_left _ _).trans hn)
  obtain ⟨hn₀,hOne⟩ := hN' n ((le_max_right _ _).trans hn)
  letI : NeZero M := ⟨hM.ne'⟩
  constructor
  · exact ⟨M,hM,C,by linarith,hhi,hErr.trans (half_le_self hε.le)⟩
  · obtain ⟨K, e, fallback, hhalf, hNew⟩ := expurgate_half_messages C W
    let D := restrictCode C e fallback
    have hLoss := restrictCode_rate_loss C e fallback hn₀ hM hhalf
    have hRateUpper : D.rate ≤ C.rate := by
      have hKK := Fintype.card_le_of_injective e e.injective
      simp only [Fintype.card_fin] at hKK
      have hl := (Real.logb_le_logb (b := 2) (by norm_num) (Nat.cast_pos.mpr fallback.isLt.pos)
        (Nat.cast_pos.mpr hM)).mpr (by exact_mod_cast hKK)
      exact div_le_div_of_nonneg_right hl (Nat.cast_nonneg n)
    exact ⟨K,D,fallback.isLt.pos,by linarith,hRateUpper.trans hhi,fun m => (hNew m).trans (by linarith)⟩

end

end MathLibrary.InformationTheory.ChannelCoding
