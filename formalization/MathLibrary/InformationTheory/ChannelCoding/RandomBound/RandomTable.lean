import MathLibrary.InformationTheory.ChannelCoding.RandomBound.LikelihoodBound

/-!
# Finite random coding bound for memoryless channels
-/

open scoped BigOperators ENNReal
open Classical Set

namespace MathLibrary.InformationTheory.ChannelCoding

open BlockCoding PrefixCoding.ArithmeticCoding

noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β] {n M : ℕ}

private theorem integrate_condition_in_either_order {σ τ : Type*} [Fintype σ] [Fintype τ]
    (p : PMF σ) (q : PMF τ) (A : τ → Set σ) :
    (∑ x, (p x).toReal * eventProb q {y | x ∈ A y}) =
      ∑ y, (q y).toReal * eventProb p (A y) := by
  simp only [eventProb_sum, Set.mem_setOf_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ A y <;> simp [h, mul_comm]

/-- The template words are drawn independently. Only the transmitted
word's channel row generates the noisy observation. -/
def tableObservation (p : PMF α) (W : α → PMF β) (m : Fin M) :
    PMF ((Fin M → Fin n → α) × (Fin n → β)) :=
  channelJoint (iidLaw (iidLaw p n) M) (fun T => blockRows W (T m))

/-- The probability that the true word does not strictly pass the threshold. -/
def trueWordMiss (p : PMF α) (W : α → PMF β) (n : ℕ) (a : ℝ) : ℝ :=
  eventProb (channelJoint (iidLaw p n) (blockRows W)) {z | wordBitDensity p W z.1 z.2 ≤ (a : WithBot ℝ)}

set_option maxHeartbeats 800000 in
theorem table_true_word_miss (p : PMF α) (W : α → PMF β) (a : ℝ) (m : Fin M) :
    eventProb (tableObservation (n := n) p W m) {z | wordBitDensity p W (z.1 m) z.2 ≤ (a : WithBot ℝ)} =
      trueWordMiss p W n a := by
  let F (x : Fin n → α) := eventProb (blockRows W x) {y | wordBitDensity p W x y ≤ (a : WithBot ℝ)}
  calc
    _ = ∑ T, (iidLaw (iidLaw p n) M T).toReal * F (T m) :=
      joint_event_probability_rows (iidLaw (iidLaw p n) M) (fun T => blockRows W (T m))
        (fun T => {y | wordBitDensity p W (T m) y ≤ (a : WithBot ℝ)})
    _ = ∑ x, (iidLaw p n x).toReal * F x := by
      rw [← expect_map (iidLaw (iidLaw p n) M) (fun w => w m) F, iidLaw_map_eval]
    _ = _ := (joint_event_probability_rows (iidLaw p n) (blockRows W) (fun x =>
      {y | wordBitDensity p W x y ≤ (a : WithBot ℝ)})).symm

set_option maxHeartbeats 800000 in
theorem table_wrong_word_pass (p : PMF α) (W : α → PMF β) (a : ℝ) (m j : Fin M) (hj : j ≠ m) :
    eventProb (tableObservation (n := n) p W m) {z | (a : WithBot ℝ) < wordBitDensity p W (z.1 j) z.2} ≤
      (2 : ℝ) ^ (-a) := by
  let F (z : (Fin n → α) × (Fin n → α)) :=
    eventProb (blockRows W z.1) {y | (a : WithBot ℝ) < wordBitDensity p W z.2 y}
  let Q := iidLaw p n
  have hrow (x : Fin n → α) :
      (∑ x', (Q x').toReal * F (x,x')) ≤ (2 : ℝ) ^ (-a) := by
    calc
      _ = ∑ y, (blockRows W x y).toReal *
          eventProb Q {x' | (a : WithBot ℝ) < wordBitDensity p W x' y} :=
        integrate_condition_in_either_order Q (blockRows W x)
          (fun y => {x' | (a : WithBot ℝ) < wordBitDensity p W x' y})
      _ ≤ ∑ y, (blockRows W x y).toReal * (2 : ℝ) ^ (-a) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
          (independent_word_threshold_bound p W a y) ENNReal.toReal_nonneg
      _ = _ := by rw [← Finset.sum_mul, sum_mass_toReal, one_mul]
  calc
    _ = ∑ T, (iidLaw Q M T).toReal * F (T m, T j) :=
      joint_event_probability_rows (iidLaw Q M) (fun T => blockRows W (T m))
        (fun T => {y | (a : WithBot ℝ) < wordBitDensity p W (T j) y})
    _ = ∑ z, (productLaw Q Q z).toReal * F z := by
      rw [← expect_map (iidLaw Q M) (fun T => (T m, T j)) F,
        iidLaw_pair_of_distinct_indices Q m j (Ne.symm hj)]
    _ = ∑ x, (Q x).toReal * ∑ x', (Q x').toReal * F (x,x') := by
      rw [Fintype.sum_prod_type]
      simp only [productLaw_mass, ENNReal.toReal_mul, mul_assoc, ← Finset.mul_sum]
    _ ≤ ∑ x, (Q x).toReal * (2 : ℝ) ^ (-a) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hrow x) ENNReal.toReal_nonneg
    _ = _ := by rw [← Finset.sum_mul, sum_mass_toReal, one_mul]

theorem table_message_error_bound (p : PMF α) (W : α → PMF β) (a : ℝ) (fallback m : Fin M) :
    (∑ T, (iidLaw (iidLaw p n) M T).toReal * (thresholdCode p W a T fallback).messageError W m) ≤
      trueWordMiss p W n a + ((M : ℝ) - 1) * (2 : ℝ) ^ (-a) := by
  let P := tableObservation (n := n) p W m
  let bad : Set ((Fin M → Fin n → α) × (Fin n → β)) :=
    {z | (thresholdCode p W a z.1 fallback).decode z.2 ≠ m}
  let miss : Set ((Fin M → Fin n → α) × (Fin n → β)) :=
    {z | wordBitDensity p W (z.1 m) z.2 ≤ (a : WithBot ℝ)}
  let rival (j : Fin M) : Set ((Fin M → Fin n → α) × (Fin n → β)) :=
    {z | (a : WithBot ℝ) < wordBitDensity p W (z.1 j) z.2}
  have hcover : ∀ z ∈ bad, z ∈ miss ∨ ∃ j ∈ Finset.univ.erase m, z ∈ rival j := by
    intro z hz
    by_cases ht : (a : WithBot ℝ) < wordBitDensity p W (z.1 m) z.2
    · right
      by_contra! hw
      exact hz (thresholdDecoder_correct p W a z.1 fallback m z.2 ht
        (fun j hj => hw j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)))
    · exact Or.inl (le_of_not_gt ht)
  calc
    _ = eventProb P bad :=
      (joint_event_probability_rows _ _ (fun T => {y | (thresholdCode p W a T fallback).decode y ≠ m})).symm
    _ ≤ eventProb P miss + ∑ j ∈ Finset.univ.erase m, eventProb P (rival j) :=
      eventProb_le_of_cover P bad miss (Finset.univ.erase m) rival hcover
    _ ≤ trueWordMiss p W n a + ∑ j ∈ Finset.univ.erase m, (2 : ℝ) ^ (-a) :=
      add_le_add (table_true_word_miss p W a m).le
        (Finset.sum_le_sum fun j hj => table_wrong_word_pass (n := n) p W a m j (Finset.ne_of_mem_erase hj))
    _ = _ := by
      have hM : 1 ≤ M := Nat.zero_lt_of_lt m.isLt
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hM, Nat.cast_one]

variable [NeZero M]

theorem threshold_random_average_bound (p : PMF α) (W : α → PMF β) (a : ℝ) (fallback : Fin M) :
    (∑ T, (iidLaw (iidLaw p n) M T).toReal * (thresholdCode p W a T fallback).averageError W) ≤
      trueWordMiss p W n a + ((M : ℝ) - 1) * (2 : ℝ) ^ (-a) := by
  let B := trueWordMiss p W n a + ((M : ℝ) - 1) * (2 : ℝ) ^ (-a)
  let g (T : Fin M → Fin n → α) (m : Fin M) := (thresholdCode p W a T fallback).messageError W m
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  calc
    _ = (∑ m, ∑ T, (iidLaw (iidLaw p n) M T).toReal * g T m) / M := by
      simp only [ChannelCode.averageError_eq_mean, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum, g]
      rw [Finset.sum_comm]
    _ ≤ (∑ _m : Fin M, B) / M :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ => table_message_error_bound p W a fallback m) hM.le
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel_left₀ _ hM.ne']

/-- Math Workspace anchor: #h-635a62de22dc7d62

There is a deterministic threshold-decoded table whose actual average
message error is bounded by the true-word miss probability plus the sum
of the wrong-word bounds.
-/
theorem threshold_random_code_exists (p : PMF α) (W : α → PMF β) (a : ℝ) (fallback : Fin M) :
    ∃ T : Fin M → Fin n → α,
      (thresholdCode p W a T fallback).averageError W ≤
        trueWordMiss p W n a + ((M : ℝ) - 1) * (2 : ℝ) ^ (-a) := by
  let P := iidLaw (iidLaw p n) M
  let f (T : Fin M → Fin n → α) := (thresholdCode p W a T fallback).averageError W
  have hn : (Finset.univ : Finset (Fin M → Fin n → α)).Nonempty := by
    obtain ⟨T, _⟩ := P.support_nonempty
    exact ⟨T, Finset.mem_univ T⟩
  obtain ⟨T, _, hT⟩ := Finset.exists_min_image Finset.univ f hn
  refine ⟨T, ?_⟩
  calc
    f T = ∑ t, (P t).toReal * f T := by rw [← Finset.sum_mul, sum_mass_toReal, one_mul]
    _ ≤ ∑ t, (P t).toReal * f t :=
      Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hT t ht) ENNReal.toReal_nonneg
    _ ≤ _ := threshold_random_average_bound p W a fallback

end

end MathLibrary.InformationTheory.ChannelCoding
