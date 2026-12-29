import MathLibrary.InformationTheory.ChannelCoding.Converse.FiniteFano
import MathLibrary.InformationTheory.ChannelCoding.Achievability.BelowCapacity

/-!
# The finite memoryless channel converse and its capacity consequence
-/

open scoped BigOperators ENNReal Topology
open Classical Filter Set

namespace MathLibrary.InformationTheory.ChannelCoding

open BlockCoding RateDistortion

noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β] {n M : ℕ}

omit [Fintype α] in
private theorem blockRows_coordinate (W : α → PMF β) (x : Fin n → α) (i : Fin n) :
    (blockRows W x).map (fun w => w i) = W (x i) := by
  apply PMF.ext
  intro a
  rw [PMF.map_apply, tsum_fintype]
  let weight (j : Fin n) (b : β) : ℝ≥0∞ :=
    if j = i then (if a = b then W (x j) b else 0) else W (x j) b
  have hterm (w : Fin n → β) : (if a = w i then blockRows W x w else 0) = ∏ j, weight j (w j) := by
    calc
      _ = ∏ j, W (x j) (w j) * (if j = i then (if a = w j then 1 else 0) else 1) := by
        rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq', blockRows_mass]
        by_cases h : a = w i <;> simp [h]
      _ = _ := by
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases h : j = i
        · subst j
          by_cases ha : a = w i <;> simp [weight, ha]
        · simp [weight, h]
  have hsum (j : Fin n) : (∑ b, weight j b) = if j = i then W (x i) a else 1 := by
    have hw : ∑ b, W (x j) b = 1 := by simpa only [tsum_fintype] using (W (x j)).tsum_coe
    by_cases h : j = i <;> simp [weight, h, hw]
  simp_rw [hterm]
  rw [← Fintype.prod_sum weight]
  simp_rw [hsum]
  rw [Fintype.prod_ite_eq']

omit [Fintype α] in
theorem blockRows_entropy (W : α → PMF β) (x : Fin n → α) :
    entropy (blockRows W x) = ∑ i, entropy (W (x i)) := by
  induction n with
  | zero =>
    have hup := (entropy_support_upper_bounds (blockRows W x)).1.trans
      (entropy_support_upper_bounds (blockRows W x)).2
    have hzero : entropy (blockRows W x) ≤ 0 := by
      simpa only [Fintype.card_fun, Fintype.card_fin, pow_zero, Nat.cast_one, Real.logb_one] using hup
    simpa only [Fin.sum_univ_zero] using hzero.antisymm (entropy_nonneg (blockRows W x))
  | succ n ih =>
    let e := (Fin.consEquiv (fun _ : Fin (n + 1) => β)).symm
    let W0 := W (x 0)
    let xt := fun i : Fin n => x i.succ
    have hprod : (blockRows W x).map e = productLaw W0 (blockRows W xt) := by
      apply PMF.ext
      intro z
      rw [PMF.map_apply, tsum_eq_single (e.symm z)]
      · rw [if_pos (e.apply_symm_apply z).symm, productLaw_mass, blockRows_mass, blockRows_mass,
          Fin.prod_univ_succ]
        rfl
      · intro u hu
        have h : z ≠ e u := fun he => hu (e.injective (he ▸ (e.apply_symm_apply z).symm))
        exact if_neg h
    rw [← entropy_map_equiv e, hprod, entropy_productLaw, ih, Fin.sum_univ_succ]

omit [Fintype α] in
theorem memoryless_output_coordinate (p : PMF (Fin n → α)) (W : α → PMF β) (i : Fin n) :
    (p.bind (blockRows W)).map (fun w => w i) = (p.map (fun w => w i)).bind W := by
  rw [PMF.map_bind, PMF.bind_map]
  congr 1
  funext x
  exact blockRows_coordinate W x i

/-- The mutual information for arbitrary correlated channel input words is
bounded by the sum of their single-coordinate mutual informations. -/
theorem memoryless_information_le_coordinate_sum (p : PMF (Fin n → α)) (W : α → PMF β) :
    mutualInformation (channelJoint p (blockRows W)) ≤
      ∑ i, mutualInformation (channelJoint (p.map (fun w => w i)) W) := by
  have hy := vector_entropy_le_coordinates (p.bind (blockRows W))
  simp_rw [memoryless_output_coordinate] at hy
  have hx : (∑ x, (p x).toReal * entropy (blockRows W x)) =
      ∑ i, ∑ a, (p.map (fun w => w i) a).toReal * entropy (W a) := by
    simp_rw [blockRows_entropy, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => (expect_map p (fun w => w i) (fun a => entropy (W a))).symm)
  simp_rw [channel_mutualInformation_rows]
  rw [hx, Finset.sum_sub_distrib]
  linarith

variable [NeZero M]

/-- A deterministic encoder preserves exactly the mutual information relevant
to the channel output; different messages may use the same input word. -/
theorem encoded_word_information (C : ChannelCode α β n M) (W : α → PMF β) :
    mutualInformation (C.messageOutput W) =
      mutualInformation (channelJoint ((uniformMessages M).map C.encode) (blockRows W)) := by
  rw [ChannelCode.messageOutput, channel_mutualInformation_rows, channel_mutualInformation_rows]
  have hout : (uniformMessages M).bind (C.outputLaw W) =
      ((uniformMessages M).map C.encode).bind (blockRows W) := by
    rw [PMF.bind_map]
    rfl
  rw [hout]
  congr 1
  exact (expect_map (uniformMessages M) C.encode (fun x => entropy (blockRows W x))).symm

theorem uniformMessages_entropy (M : ℕ) [NeZero M] :
    entropy (uniformMessages M) = Real.logb 2 (M : ℝ) := by
  have h := (entropy_eq_log_alphabet_card_iff (uniformMessages M)).2
    (fun m => PMF.uniformOfFintype_apply m)
  simpa only [Fintype.card_fin] using h

theorem message_information_le_capacity (C : ChannelCode α β n M) (W : α → PMF β) :
    mutualInformation (C.messageOutput W) ≤ (n : ℝ) * channelCapacity W := by
  have hSingle (q : PMF α) : mutualInformation (channelJoint q W) ≤ channelCapacity W := by
    apply le_csSup
    · use Real.logb 2 (Fintype.card α)
      rintro _ ⟨r,rfl⟩
      exact ((mutualInformation_le_min_entropy _).trans (min_le_left _ _)).trans
        (by simpa only [channelJoint_fst] using
          (entropy_support_upper_bounds r).1.trans (entropy_support_upper_bounds r).2)
    · exact ⟨q,rfl⟩
  rw [encoded_word_information]
  calc
    _ ≤ ∑ i, mutualInformation (channelJoint
      (((uniformMessages M).map C.encode).map (fun w => w i)) W) :=
      memoryless_information_le_coordinate_sum _ W
    _ ≤ ∑ _i : Fin n, channelCapacity W := Finset.sum_le_sum fun _ _ => hSingle _
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Math Workspace anchor: #h-90a6a6b173266e56

The finite block error satisfies the Fano converse with the genuine
one-use capacity and the binary entropy of the actual message error.
-/
theorem finite_channel_weak_converse (C : ChannelCode α β n M) (W : α → PMF β) (hM : 2 ≤ M) :
    (1 - C.averageError W) * Real.logb 2 (M : ℝ) ≤
      (n : ℝ) * channelCapacity W + binaryEntropyBits (C.averageError W) := by
  have hF : conditionalEntropy ((C.messageOutput W).map Prod.swap) ≤
      binaryEntropyBits (C.averageError W) + C.averageError W * Real.logb 2 ((M - 1 : ℕ) : ℝ) :=
    finite_fano (C.messageOutput W) C.decode
  have hI := (mutualInformation_conditional_entropy (C.messageOutput W)).1
  have hMarg : (C.messageOutput W).map Prod.fst = uniformMessages M := channelJoint_fst _ _
  rw [hMarg, uniformMessages_entropy M] at hI
  have hbound := message_information_le_capacity C W
  have h1 : 0 < M - 1 := by omega
  have hlog := (Real.logb_le_logb (b := 2) (by norm_num) (Nat.cast_pos.mpr h1)
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M)))).2
    (by exact_mod_cast (Nat.sub_le M 1))
  have he : 0 ≤ C.averageError W := eventProb_nonneg _ _
  have hmul := mul_le_mul_of_nonneg_left hlog he
  linarith

theorem binaryEntropyBits_le_one (p : ℝ) : binaryEntropyBits p ≤ 1 :=
  (div_le_iff₀ (Real.log_pos (by norm_num))).mpr
    (by simpa only [one_mul] using (Real.binEntropy_le_log_two (p := p)))

/-- Math Workspace anchor: #h-dc068732c32e62c7

At one hundred uses with capacity two fifths and sixty index bits, the
actual average block error is at least nineteen sixtieths.
-/
theorem channel_fano_numeric_exercise (C : ChannelCode α β 100 (2 ^ 60)) (W : α → PMF β)
    (hW : channelCapacity W = 2 / 5) : 19 / 60 ≤ C.averageError W := by
  have h := finite_channel_weak_converse C W (by norm_num)
  have hlog : Real.logb 2 (((2 ^ 60 : ℕ) : ℝ)) = 60 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.logb_rpow (by norm_num) (by norm_num)
  rw [hW, hlog] at h
  have hbin := binaryEntropyBits_le_one (C.averageError W)
  linarith

end

end MathLibrary.InformationTheory.ChannelCoding
