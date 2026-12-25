import MathLibrary.InformationTheory.ErasureFillCapacity

/-! Capacity when a half-erased bit is always filled with zero. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal NNReal Classical

noncomputable section

private theorem half_erase_le_one : (1 / 2 : ℝ≥0) ≤ 1 := by
  change (1 / 2 : ℝ) ≤ 1
  norm_num

/-- A half-erased bit, with every erased symbol replaced by zero. -/
def zeroFilledErasure : Bool → PMF Bool :=
  channelCompose (erasureChannel (1 / 2) half_erase_le_one) (fillErasure (PMF.pure false))

theorem zeroFilledErasure_rows : zeroFilledErasure false = PMF.pure false ∧ zeroFilledErasure true = fairCoin := by
  have hhalf : (1 - 1 / 2 : ℝ≥0) = 1 / 2 := by
    apply NNReal.eq
    rw [NNReal.coe_sub half_erase_le_one]
    norm_num
  constructor
  · apply PMF.ext
    intro z
    rw [zeroFilledErasure, fillErasure_composed_mass, hhalf, ← add_mul, ← ENNReal.coe_add]
    have hh : (1 / 2 + 1 / 2 : ℝ≥0) = 1 := by norm_num
    rw [hh, ENNReal.coe_one, one_mul]
  · apply PMF.ext
    intro z
    rw [zeroFilledErasure, fillErasure_composed_mass, hhalf, fairCoin_mass]
    cases z <;> simp [PMF.pure_apply]

theorem zeroFilledErasure_output_true (p : PMF Bool) :
    p.bind zeroFilledErasure true = p true * ((↑(1 / 2 : ℝ≥0)) : ℝ≥0∞) := by
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, zeroFilledErasure_rows.1, zeroFilledErasure_rows.2,
    fairCoin_mass, PMF.pure_apply_of_ne _ _ (by decide), mul_zero, add_zero]

private theorem bool_false_mass (p : PMF Bool) : p false = 1 - p true := by
  have h : p false + p true = 1 := by
    rw [add_comm]
    simpa only [tsum_fintype, Fintype.sum_bool] using p.tsum_coe
  rw [← h, ENNReal.add_sub_cancel_right (p.apply_ne_top true)]

private theorem bool_entropy_of_true_mass (p : PMF Bool) :
    entropy p = Real.binEntropy (p true).toReal / Real.log 2 := by
  let t := (p true).toNNReal
  have hn : (t : ℝ≥0∞) = p true := ENNReal.coe_toNNReal (p.apply_ne_top true)
  have ht : t ≤ 1 := by
    rw [← ENNReal.coe_le_coe, hn, ENNReal.coe_one]
    exact p.coe_le_one true
  have hp : p = PMF.bernoulli t ht := by
    apply PMF.ext
    intro x
    cases x
    · rw [bool_false_mass, PMF.bernoulli_apply, Bool.cond_false, ENNReal.coe_sub, ENNReal.coe_one, hn]
    · rw [PMF.bernoulli_apply, Bool.cond_true, hn]
  calc
    entropy p = entropy (PMF.bernoulli t ht) := congrArg entropy hp
    _ = _ := entropy_bernoulli ht

/-- At true-input probability `θ`, the final observation has true probability `θ/2`, and the
average of the two row entropies is `θ`. -/
theorem zeroFilledErasure_information (p : PMF Bool) :
    mutualInformation (channelJoint p zeroFilledErasure) =
      Real.binEntropy ((p true).toReal / 2) / Real.log 2 - (p true).toReal := by
  have hf : entropy (PMF.pure false) = 0 := (entropy_eq_zero_iff _).2 ⟨false, PMF.pure_apply_self _⟩
  rw [channel_mutualInformation_rows, bool_entropy_of_true_mass, zeroFilledErasure_output_true,
    ENNReal.toReal_mul, ENNReal.coe_toReal, Fintype.sum_bool, zeroFilledErasure_rows.1,
    zeroFilledErasure_rows.2, hf, fairCoin_entropy, mul_zero, mul_one, add_zero]
  congr 2
  congr 1
  change (p true).toReal * (1 / 2 : ℝ) = (p true).toReal / 2
  ring

/-- The real single-use objective expressed in the final true probability. -/
def zeroFillObjective (t : ℝ) : ℝ := Real.binEntropy t / Real.log 2 - 2 * t

private theorem zeroFillObjective_continuous : Continuous zeroFillObjective := by
  unfold zeroFillObjective
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub']
  fun_prop

/-- The derivative on the positive interior, in bits. -/
theorem zeroFillObjective_derivative (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    HasDerivAt zeroFillObjective (Real.logb 2 ((1 - t) / t) - 2) t := by
  have hd := (Real.hasDerivAt_binEntropy ht₀.ne' ht₁.ne).div_const (Real.log 2)
  have ht : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id t).const_mul 2
  simpa only [zeroFillObjective, Real.logb, Real.log_div (sub_pos.mpr ht₁).ne' ht₀.ne'] using hd.sub ht

private theorem logb_four_bits : Real.logb 2 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
    Real.logb_self_eq_one (show 1 < (2 : ℝ) by norm_num)]
  norm_num

/-- The objective strictly increases up to `1/5`, then strictly decreases on the rest of the
allowed interval. Continuity includes both original endpoints. -/
theorem zeroFillObjective_monotonicity :
    StrictMonoOn zeroFillObjective (Set.Icc 0 (1 / 5)) ∧
      StrictAntiOn zeroFillObjective (Set.Icc (1 / 5) (1 / 2)) := by
  have hb : 1 < (2 : ℝ) := by norm_num
  constructor
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _) zeroFillObjective_continuous.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    have ht₀ : 0 < t := ht.1
    have ht₁ : t < 1 := by linarith only [ht.2]
    rw [(zeroFillObjective_derivative t ht₀ ht₁).deriv, sub_pos]
    have hR : (4 : ℝ) < (1 - t) / t := (lt_div_iff₀ ht₀).2 (by linarith only [ht.2])
    calc
      (2 : ℝ) = Real.logb 2 4 := logb_four_bits.symm
      _ < _ := Real.logb_lt_logb hb (by norm_num) hR
  · apply strictAntiOn_of_deriv_neg (convex_Icc _ _) zeroFillObjective_continuous.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    have ht₀ : 0 < t := by linarith only [ht.1]
    have ht₁ : t < 1 := by linarith only [ht.2]
    rw [(zeroFillObjective_derivative t ht₀ ht₁).deriv, sub_neg]
    have hR : (1 - t) / t < (4 : ℝ) := (div_lt_iff₀ ht₀).2 (by linarith only [ht.1])
    calc
      _ < Real.logb 2 4 := Real.logb_lt_logb hb (div_pos (sub_pos.mpr ht₁) ht₀) hR
      _ = 2 := logb_four_bits

theorem zeroFillObjective_max (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1 / 2) :
    zeroFillObjective t ≤ zeroFillObjective (1 / 5) ∧
      (zeroFillObjective t = zeroFillObjective (1 / 5) ↔ t = 1 / 5) := by
  have hpeak₀ : (1 / 5 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨by norm_num, le_rfl⟩
  have hpeak₁ : (1 / 5 : ℝ) ∈ Set.Icc (1 / 5 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  have hs (hn : t ≠ 1 / 5) : zeroFillObjective t < zeroFillObjective (1 / 5) := by
    rcases lt_or_gt_of_ne hn with h | h
    · exact zeroFillObjective_monotonicity.1 ⟨ht₀, h.le⟩ hpeak₀ h
    · exact zeroFillObjective_monotonicity.2 hpeak₁ ⟨h.le, ht₁⟩ h
  by_cases h : t = 1 / 5
  · simp [h]
  · exact ⟨(hs h).le, ⟨fun he => False.elim (ne_of_lt (hs h) he), fun hh => False.elim (h hh)⟩⟩

private theorem zeroFillObjective_peak : zeroFillObjective (1 / 5) = Real.logb 2 (5 / 4) := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have h₄ : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [zeroFillObjective, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.logb,
    show 1 - (1 / 5 : ℝ) = 4 / 5 by norm_num]
  simp only [Real.negMulLog_def]
  rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (5 : ℝ) ≠ 0),
    Real.log_div (by norm_num : (4 : ℝ) ≠ 0) (by norm_num : (5 : ℝ) ≠ 0),
    Real.log_div (by norm_num : (5 : ℝ) ≠ 0) (by norm_num : (4 : ℝ) ≠ 0), h₄, Real.log_one]
  field_simp [hlog]
  ring

/-- The zero-fill cascade has capacity log₂(5/4), attained at exactly the stated input masses.
This is strictly below its first-stage erasure capacity of one half bit. -/
theorem zeroFilledErasure_capacity :
    channelCapacity zeroFilledErasure = Real.logb 2 (5 / 4) ∧
      (∀ p : PMF Bool, mutualInformation (channelJoint p zeroFilledErasure) = channelCapacity zeroFilledErasure ↔
        p false = ((↑(3 / 5 : ℝ≥0)) : ℝ≥0∞) ∧ p true = ((↑(2 / 5 : ℝ≥0)) : ℝ≥0∞)) ∧
      channelCapacity zeroFilledErasure < channelCapacity (erasureChannel (1 / 2) half_erase_le_one : Bool → PMF (Option Bool)) := by
  have hopt : (2 / 5 : ℝ≥0) ≤ 1 := by change (2 / 5 : ℝ) ≤ 1; norm_num
  let p₀ := PMF.bernoulli (2 / 5) hopt
  have htwo : (p₀ true).toReal / 2 = 1 / 5 := by simp [p₀]; norm_num
  have hI (p : PMF Bool) : mutualInformation (channelJoint p zeroFilledErasure) =
      zeroFillObjective ((p true).toReal / 2) := by
    rw [zeroFilledErasure_information, zeroFillObjective]
    ring
  have hupper (p : PMF Bool) : (p true).toReal / 2 ≤ 1 / 2 := by
    have h := (ENNReal.toReal_le_toReal (p.apply_ne_top true) ENNReal.one_ne_top).2 (p.coe_le_one true)
    simp only [ENNReal.toReal_one] at h
    linarith
  have hmax (p : PMF Bool) := zeroFillObjective_max ((p true).toReal / 2) (by positivity) (hupper p)
  have hcap : channelCapacity zeroFilledErasure = zeroFillObjective (1 / 5) := by
    rw [channelCapacity_eq_of_maximizer _ p₀]
    · rw [hI, htwo]
    · intro p
      rw [hI, hI, htwo]
      exact (hmax p).1
  refine ⟨hcap.trans zeroFillObjective_peak, fun p => ?_, ?_⟩
  · rw [hI, hcap, (hmax p).2]
    constructor
    · intro ht
      have hr : p true = ((↑(2 / 5 : ℝ≥0)) : ℝ≥0∞) := by
        apply (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top true) ENNReal.coe_ne_top).1
        rw [ENNReal.coe_toReal]
        change (p true).toReal = 2 / 5
        linarith only [ht]
      refine ⟨?_, hr⟩
      rw [bool_false_mass, hr, ← ENNReal.coe_one, ← ENNReal.coe_sub, ENNReal.coe_inj]
      have hh : (1 - 2 / 5 : ℝ≥0) = 3 / 5 := by
        apply NNReal.eq
        rw [NNReal.coe_sub hopt]
        norm_num
      exact hh
    · rintro ⟨_, ht⟩
      rw [ht, ENNReal.coe_toReal]
      norm_num
  · rw [hcap, zeroFillObjective_peak, (binaryErasureChannel_capacity (1 / 2) half_erase_le_one).1]
    have hbase : 1 < (2 : ℝ) := by norm_num
    have hs := Real.logb_lt_logb hbase (show 0 < (5 / 4 : ℝ) ^ (2 : ℕ) by positivity)
      (show (5 / 4 : ℝ) ^ (2 : ℕ) < 2 by norm_num)
    rw [Real.logb_pow, Real.logb_self_eq_one hbase] at hs
    norm_num at hs ⊢
    linarith

end

end MathLibrary.InformationTheory
