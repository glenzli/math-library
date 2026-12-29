import MathLibrary.InformationTheory.ChannelCoding.StrongConverse.ReferenceMoments
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Strong converse for finite memoryless channels
-/

open scoped BigOperators ENNReal Topology
open Classical Filter MeasureTheory

namespace MathLibrary.InformationTheory.ChannelCoding

open BlockCoding

noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] {n M : ℕ}

attribute [local instance] referenceDiscrete

omit [Nonempty α] in
theorem optimal_reference_mean_le (p : PMF α) (W : α → PMF β)
    (hopt : mutualInformation (channelJoint p W) = channelCapacity W) (x : Fin n → α) :
    (∫ y, referenceSum W (p.bind W) x y ∂(blockRows W x).toMeasure) ≤ (n:ℝ) * channelCapacity W := by
  obtain ⟨h, hrow, _⟩ := optimal_output_rows p W hopt
  have hC : 0 ≤ channelCapacity W := hopt ▸ mutualInformation_nonneg _
  rw [referenceSum_integral W (p.bind W) h]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun i _ => by
    simpa only [ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hrow (x i))
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum

theorem optimal_reference_word_tail (p : PMF α) (W : α → PMF β)
    (hopt : mutualInformation (channelJoint p W) = channelCapacity W)
    (x : Fin n → α) (hn : 0 < n) (d : ℝ) (hd : 0 < d) :
    eventProb (blockRows W x)
      {y | ((((n:ℝ) * (channelCapacity W+d)) : ℝ) : WithBot ℝ) <
        referenceWordDensity W (p.bind W) x y} ≤
      referenceVarianceMaximum W (p.bind W) / ((n:ℝ) * d^2) := by
  have hnr : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hm := optimal_reference_mean_le p W hopt x
  have h := referenceDensity_supported_event_le W (p.bind W) (optimal_output_covers p W hopt)
    x ((n:ℝ) * (channelCapacity W+d)) ((n:ℝ)*d) (mul_pos hnr hd) (by linarith)
  refine h.trans ((div_le_div_of_nonneg_right (referenceSum_variance_le W (p.bind W) x)
    (sq_nonneg _)).trans_eq ?_)
  field_simp [hnr.ne',hd.ne']

variable [NeZero M]

/-- The finite success bound for each code with a prescribed gap above capacity. -/
theorem ChannelCode.strong_converse_bound (C : ChannelCode α β n M) (W : α → PMF β) (p : PMF α)
    (hopt : mutualInformation (channelJoint p W) = channelCapacity W)
    (hn : 0 < n) (d : ℝ) (hd : 0 < d) (hRate : channelCapacity W + 2*d ≤ C.rate) :
    C.successProbability W ≤ referenceVarianceMaximum W (p.bind W) / ((n:ℝ)*d^2) +
      (2:ℝ)^(-(n:ℝ)*d) := by
  let a := (n:ℝ) * (channelCapacity W+d)
  let V := referenceVarianceMaximum W (p.bind W)
  have hnr : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hM : (0:ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hsum : (∑ m, eventProb (C.outputLaw W m)
      {y | (a : WithBot ℝ) < referenceWordDensity W (p.bind W) (C.encode m) y}) / M ≤ V / ((n:ℝ)*d^2) := by
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M)))
      (fun m _ => optimal_reference_word_tail p W hopt (C.encode m) hn d hd)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    exact (div_le_iff₀ hM).2 (by simpa only [mul_comm] using hh)
  have hlog : (n:ℝ) * (channelCapacity W + 2*d) ≤ Real.logb 2 (M:ℝ) := by
    change channelCapacity W + 2*d ≤ Real.logb 2 (M:ℝ) / n at hRate
    simpa only [mul_comm] using (le_div_iff₀ hnr).1 hRate
  have hPow : (2:ℝ)^((n:ℝ)*(channelCapacity W+2*d)) ≤ M := by
    refine (Real.logb_le_logb (b := 2) (by norm_num) (by positivity) hM).1 ?_
    rw [Real.logb_rpow (by norm_num) (by norm_num)]
    exact hlog
  have hpenalty : (2:ℝ)^a / M ≤ (2:ℝ)^(-(n:ℝ)*d) := by
    apply (div_le_iff₀ hM).2
    calc
      (2:ℝ)^a = (2:ℝ)^(-(n:ℝ)*d) * (2:ℝ)^((n:ℝ)*(channelCapacity W+2*d)) := by
        rw [← Real.rpow_add (by norm_num)]
        dsimp [a]
        congr 1
        ring
      _ ≤ (2:ℝ)^(-(n:ℝ)*d) * (M:ℝ) :=
        mul_le_mul_of_nonneg_left hPow (by positivity)
  exact (C.reference_success_bound W (p.bind W) (optimal_output_covers p W hopt) a).trans
    (add_le_add hsum hpenalty)

omit [NeZero M] in
def successSequence (M : ℕ → ℕ) (hM : ∀ n, 0 < M n)
    (C : ∀ n, ChannelCode α β n (M n)) (W : α → PMF β) (n : ℕ) : ℝ :=
  letI : NeZero (M n) := ⟨(hM n).ne'⟩
  (C n).successProbability W

omit [NeZero M] in
def averageErrorSequence (M : ℕ → ℕ) (hM : ∀ n, 0 < M n)
    (C : ∀ n, ChannelCode α β n (M n)) (W : α → PMF β) (n : ℕ) : ℝ :=
  letI : NeZero (M n) := ⟨(hM n).ne'⟩
  (C n).averageError W

omit [NeZero M] in
def maximumErrorSequence (M : ℕ → ℕ) (hM : ∀ n, 0 < M n)
    (C : ∀ n, ChannelCode α β n (M n)) (W : α → PMF β) (n : ℕ) : ℝ :=
  letI : NeZero (M n) := ⟨(hM n).ne'⟩
  (C n).maximumError W

omit [NeZero M] [Fintype α] [Nonempty α] in
theorem error_sequences_of_vanishing_success (M : ℕ → ℕ) (hM : ∀ n, 0 < M n)
    (C : ∀ n, ChannelCode α β n (M n)) (W : α → PMF β)
    (hs : Tendsto (successSequence M hM C W) atTop (𝓝 0)) :
    Tendsto (averageErrorSequence M hM C W) atTop (𝓝 1) ∧
      Tendsto (maximumErrorSequence M hM C W) atTop (𝓝 1) := by
  have havg : Tendsto (averageErrorSequence M hM C W) atTop (𝓝 1) := by
    have heq : averageErrorSequence M hM C W = fun n => 1 - successSequence M hM C W n := by
      funext n
      letI : NeZero (M n) := ⟨(hM n).ne'⟩
      simp only [averageErrorSequence, successSequence, ChannelCode.success_eq_one_sub_error, sub_sub_cancel]
    rw [heq]
    simpa only [sub_zero] using hs.const_sub (1:ℝ)
  refine ⟨havg, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro r hr
    filter_upwards [havg.eventually (lt_mem_nhds hr)] with n hn
    letI : NeZero (M n) := ⟨(hM n).ne'⟩
    exact hn.trans_le ((C n).averageError_le_maximum W)
  · intro r hr
    refine Eventually.of_forall fun n => ?_
    letI : NeZero (M n) := ⟨(hM n).ne'⟩
    have hmax : (C n).maximumError W ≤ 1 := Finset.sup'_le _ _ fun m _ => (C n).messageError_le_one W m
    exact hmax.trans_lt hr

omit [NeZero M] [Fintype α] [Nonempty α] in
theorem binaryDecay_tendsto_zero (a : ℕ → ℝ) (ha : Tendsto a atTop atTop) :
    Tendsto (fun n => (2 : ℝ)^(-a n)) atTop (𝓝 0) := by
  have hz : Tendsto (fun n => Real.log 2 * -(a n)) atTop atBot := by
    have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h := tendsto_neg_atTop_atBot.comp (ha.atTop_mul_const hpos)
    simpa only [Function.comp_def, neg_mul, mul_neg, mul_comm] using h
  simpa only [Function.comp_def, Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), mul_comm] using
    Real.tendsto_exp_atBot.comp hz

omit [NeZero M] in
theorem strong_converse_with_margins (M : ℕ → ℕ) (hM : ∀ n, 0 < M n)
    (C : ∀ n, ChannelCode α β n (M n)) (W : α → PMF β) (p : PMF α)
    (hopt : mutualInformation (channelJoint p W) = channelCapacity W)
    (d : ℕ → ℝ) (hd : ∀ᶠ n in atTop, 0 < d n)
    (hRate : ∀ᶠ n in atTop, channelCapacity W + 2*d n ≤ (C n).rate)
    (hQuad : Tendsto (fun n : ℕ => (n:ℝ)*(d n)^2) atTop atTop)
    (hLinear : Tendsto (fun n : ℕ => (n:ℝ)*d n) atTop atTop) :
    Tendsto (successSequence M hM C W) atTop (𝓝 0) := by
  let V := referenceVarianceMaximum W (p.bind W)
  have hfirst : Tendsto (fun n : ℕ => V / ((n:ℝ)*(d n)^2)) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hQuad).const_mul V
    simpa only [Function.comp_def, ← div_eq_mul_inv, mul_zero] using h
  have hsecond : Tendsto (fun n : ℕ => (2:ℝ)^(-(n:ℝ)*d n)) atTop (𝓝 0) := by
    simpa only [neg_mul] using binaryDecay_tendsto_zero _ hLinear
  refine squeeze_zero' (Eventually.of_forall (fun n => ?_)) ?_
    (by simpa only [add_zero] using hfirst.add hsecond)
  · letI : NeZero (M n) := ⟨(hM n).ne'⟩
    exact eventProb_nonneg _ _
  · filter_upwards [eventually_ge_atTop (1:ℕ), hd, hRate] with n hn hn₀ hr
    letI : NeZero (M n) := ⟨(hM n).ne'⟩
    exact (C n).strong_converse_bound W p hopt hn (d n) hn₀ hr

omit [NeZero M] in
/-- Math Workspace anchor: #h-15ca51134ff98fed

At every fixed positive gap above finite channel capacity, the success
probability tends to zero and both error criteria tend to one. -/
theorem strong_converse_fixed_gap (M : ℕ → ℕ) (hM : ∀ n, 0 < M n)
    (C : ∀ n, ChannelCode α β n (M n)) (W : α → PMF β)
    (d : ℝ) (hd : 0 < d) (hRate : ∀ᶠ n in atTop, channelCapacity W + 2*d ≤ (C n).rate) :
    Tendsto (successSequence M hM C W) atTop (𝓝 0) ∧
      Tendsto (averageErrorSequence M hM C W) atTop (𝓝 1) ∧
      Tendsto (maximumErrorSequence M hM C W) atTop (𝓝 1) := by
  obtain ⟨p, hp⟩ := channelCapacity_attained W
  have hNat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs := strong_converse_with_margins M hM C W p hp (fun _ => d)
    (Eventually.of_forall fun _ => hd) hRate (hNat.atTop_mul_const (sq_pos_of_pos hd))
    (hNat.atTop_mul_const hd)
  exact ⟨hs, error_sequences_of_vanishing_success M hM C W hs⟩

end

end MathLibrary.InformationTheory.ChannelCoding
